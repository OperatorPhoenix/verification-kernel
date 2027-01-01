"""Pure compiler for the declared finite constructed atlas ``C0``.

The compiler consumes strict, already-read P1--P5 and terminal records.  It has
no model, backend, forward, callback, rollout helper, or random-source route.
Every stage preserves the supplied parent wires and derives only ordered atlas
incidence, reverse indexes, and canonical identity/digest records.
"""
from __future__ import annotations

import math
import struct
from collections import OrderedDict
from copy import deepcopy
from dataclasses import dataclass, fields, is_dataclass
from threading import RLock, local
from typing import Any, Mapping

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..policy.adapters import policy_sufficiency_parents_from_mapping
from ..policy.boundary import (
    FinitePolicyBoundarySpec,
    PhysicalReachabilityRecord,
    PolicyBoundaryCertificate,
    derive_policy_eligibility,
    policy_boundary_from_mapping,
    policy_boundary_identity_projection,
    restrict_boundary_costs,
    select_policy_boundary,
    validate_policy_boundary,
)
from ..policy.cycle_obstruction import (
    PolicyCycleObstructionCertificate,
    policy_cycle_obstruction_certificate_from_mapping,
    recover_policy_sufficiency_parent,
    validate_policy_cycle_obstruction,
)
from ..policy.future_state import (
    ConstructedFutureQuotientCertificate,
    constructed_future_quotient_certificate_from_mapping,
    validate_constructed_future_quotient,
)
from ..policy.schema import _thaw_json, strict_json_snapshot, type_exact_equal
from ..policy.tape import PolicyTape
from ..policy.terminal_join import (
    LegacyRolloutSnapshot,
    TerminalPolicyJoinCertificate,
    TerminalPolicyBindingSpec,
    legacy_rollout_snapshot_from_mapping,
    recover_policy_step_parent,
    recover_terminal_parent,
    terminal_policy_binding_spec_from_mapping,
    terminal_policy_join_from_mapping,
    validate_terminal_policy_join,
)
from ..protocol.manifest import HASH_RE, manifest_digest
from ..sufficiency.state_fiber import ScoreFiberQuotient
from ..terminal.schema import (
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)
from ..terminal.structural import (
    FiniteTerminalCertificate,
    validate_finite_terminal_certificate,
)
from .schema import (
    CONSTRUCTED_ATLAS_SCHEMA_VERSION,
    ConstructedAtlasCertificate,
    ConstructedAtlasCore,
    ConstructedAtlasRefusal,
    ConstructedAtlasSpec,
    ConstructedBoundaryCertificatePopulation,
    ConstructedBoundaryInputPopulation,
    _boundary_parent_digests,
    _boundary_residuals,
    _contains_numerical_leaf,
    _core_parent_digests,
    _core_residuals,
    _digest,
    _final_residuals,
    constructed_atlas_certificate_from_mapping,
    constructed_atlas_core_from_mapping,
    constructed_atlas_spec_from_mapping,
    constructed_boundary_certificate_population_from_mapping,
    constructed_boundary_input_population_from_mapping,
)


__all__ = [
    "constructed_boundary_input_identity_projection",
    "constructed_boundary_population_identity_projection",
    "constructed_atlas_core_identity_projection",
    "constructed_atlas_identity_projection",
    "compile_constructed_boundary_population",
    "compile_constructed_atlas_core",
    "attach_constructed_cycle_section",
    "compile_constructed_atlas",
    "validate_constructed_boundary_population",
    "validate_constructed_atlas_core",
    "validate_constructed_atlas",
    "recover_constructed_atlas_parents",
]


_INHERITED_VALIDATION_CACHE_SCHEMA = "constructed_atlas.inherited_validation_cache.v2"
_INHERITED_VALIDATION_CACHE_MAX_ENTRIES = 128


class _InheritedValidationMerkleCounters:
    """Process-local structural counters for the private validation-key path."""

    def __init__(self) -> None:
        self._lock = RLock()
        self.clear()

    def clear(self) -> None:
        with self._lock:
            self._key_computations = 0
            self._nodes_hashed = 0
            self._memo_hits = 0
            self._full_wire_key_expansions = 0

    def record_key(self, *, nodes_hashed: int, memo_hits: int) -> None:
        with self._lock:
            self._key_computations += 1
            self._nodes_hashed += nodes_hashed
            self._memo_hits += memo_hits

    def record_full_wire_key_expansion(self) -> None:
        with self._lock:
            self._full_wire_key_expansions += 1

    def stats(self) -> dict[str, int]:
        with self._lock:
            return {
                "merkle_key_computations": self._key_computations,
                "merkle_nodes_hashed": self._nodes_hashed,
                "merkle_memo_hits": self._memo_hits,
                "full_wire_key_expansions": self._full_wire_key_expansions,
            }


_INHERITED_VALIDATION_MERKLE_COUNTERS = _InheritedValidationMerkleCounters()
_INHERITED_VALIDATION_KEY_LOCAL = local()


def _validation_merkle_type_token(value_type: type) -> str:
    return f"{value_type.__module__}.{value_type.__qualname__}"


class _InheritedValidationMerkle:
    """Exact content-Merkle builder scoped to one cache-key computation."""

    def __init__(self) -> None:
        self._memo: dict[int, tuple[Any, str]] = {}
        self._active: dict[int, Any] = {}
        self.nodes_hashed = 0
        self.memo_hits = 0

    def _node(self, tag: str, *parts: Any) -> str:
        self.nodes_hashed += 1
        return manifest_digest({
            "validation_merkle_node": {
                "schema_version": 2,
                "tag": tag,
                # This list is the exact order carrier.  Canonical mapping-key
                # sorting cannot erase dataclass, sequence, or mapping order.
                "ordered_parts": list(parts),
            }
        })

    def digest(self, value: Any) -> str:
        object_id = id(value)
        memoized = self._memo.get(object_id)
        if memoized is not None and memoized[0] is value:
            self.memo_hits += 1
            return memoized[1]
        if object_id in self._active and self._active[object_id] is value:
            raise ValueError("inherited validation cache key contains a cycle")
        self._active[object_id] = value
        try:
            token = self._digest_uncached(value)
        finally:
            self._active.pop(object_id, None)
        self._memo[object_id] = (value, token)
        return token

    def _digest_uncached(self, value: Any) -> str:
        value_type = type(value)
        type_token = _validation_merkle_type_token(value_type)

        if value is None:
            return self._node("null", type_token)
        if value_type is bool:
            return self._node("bool", type_token, value)
        if value_type is int:
            return self._node("int", type_token, str(value))
        if value_type is float:
            if not math.isfinite(value):
                raise ValueError(
                    "inherited validation cache key contains nonfinite float"
                )
            return self._node("float64", type_token, struct.pack("!d", value).hex())
        if value_type is str:
            return self._node("str", type_token, value)
        if value_type is bytes:
            return self._node("bytes", type_token, value.hex())
        if isinstance(value, np.generic):
            if (
                value.dtype.hasobject
                or value.dtype.fields is not None
                or value.dtype.subdtype is not None
            ):
                raise ValueError(
                    "inherited validation cache key contains unsupported "
                    "structured, subarray, or object scalar"
                )
            if value.dtype.kind in "fc" and not bool(np.isfinite(value)):
                raise ValueError(
                    "inherited validation cache key contains nonfinite scalar"
                )
            if value.dtype.kind in "mM" and bool(np.isnat(value)):
                raise ValueError(
                    "inherited validation cache key contains nonfinite scalar"
                )
            return self._node(
                "numpy_scalar",
                type_token,
                value.dtype.str,
                value.tobytes().hex(),
            )
        if value_type is np.ndarray:
            if (
                value.dtype.hasobject
                or value.dtype.fields is not None
                or value.dtype.subdtype is not None
            ):
                raise ValueError(
                    "inherited validation cache key contains unsupported "
                    "structured, subarray, or object array"
                )
            if value.dtype.kind in "fc" and not bool(np.all(np.isfinite(value))):
                raise ValueError(
                    "inherited validation cache key contains nonfinite array"
                )
            if value.dtype.kind in "mM" and bool(np.any(np.isnat(value))):
                raise ValueError(
                    "inherited validation cache key contains nonfinite array"
                )
            order = (
                "CF"
                if value.flags.c_contiguous and value.flags.f_contiguous
                else "C"
                if value.flags.c_contiguous
                else "F"
                if value.flags.f_contiguous
                else "S"
            )
            metadata = value.dtype.metadata
            return self._node(
                "ndarray",
                type_token,
                value.dtype.str,
                self.digest(value.dtype.descr),
                self.digest(metadata),
                self.digest(tuple(value.shape)),
                order,
                self.digest(tuple(value.strides)),
                value.tobytes(order="A").hex(),
            )
        if is_dataclass(value) and not isinstance(value, type):
            parts: list[Any] = [type_token]
            for field in fields(value):
                parts.append(field.name)
                parts.append(self.digest(getattr(value, field.name)))
            return self._node("dataclass", *parts)
        if value_type is tuple or value_type is list:
            return self._node(
                "tuple" if value_type is tuple else "list",
                type_token,
                *(self.digest(item) for item in value),
            )
        if isinstance(value, Mapping):
            parts = [type_token]
            for key, item in value.items():
                parts.append(self.digest(key))
                parts.append(self.digest(item))
            return self._node("mapping", *parts)
        raise ValueError(
            "inherited validation cache key contains unsupported value "
            f"{value_type.__module__}.{value_type.__qualname__}"
        )


def _inherited_validation_cache_key_preflight(
    profile: str,
    record: Any,
    expected_type: type,
    expected_call_context: Mapping[str, Any],
) -> None:
    if type(profile) is not str or not profile:
        raise ValueError("inherited validation cache profile mismatch")
    if type(record) is not expected_type:
        raise ValueError("inherited validation cache record type mismatch")
    if type(expected_call_context) is not dict:
        raise ValueError("inherited validation cache context type mismatch")


def _inherited_validation_cache_key(
    profile: str,
    record: Any,
    expected_type: type,
    expected_call_context: Mapping[str, Any],
) -> tuple[Any, ...]:
    """Bind one success to the live record graph and exact detached context."""
    _inherited_validation_cache_key_preflight(
        profile, record, expected_type, expected_call_context
    )
    builder = _InheritedValidationMerkle()
    previous_depth = getattr(_INHERITED_VALIDATION_KEY_LOCAL, "depth", 0)
    _INHERITED_VALIDATION_KEY_LOCAL.depth = previous_depth + 1
    try:
        record_token = builder.digest(record)
        context_token = builder.digest(expected_call_context)
    finally:
        _INHERITED_VALIDATION_KEY_LOCAL.depth = previous_depth
        _INHERITED_VALIDATION_MERKLE_COUNTERS.record_key(
            nodes_hashed=builder.nodes_hashed,
            memo_hits=builder.memo_hits,
        )
    return (
        _INHERITED_VALIDATION_CACHE_SCHEMA,
        profile,
        expected_type.__module__,
        expected_type.__qualname__,
        record_token,
        context_token,
    )


class _InheritedValidationSuccessLRU:
    """Bounded, process-local set of exact inherited-validator successes."""

    def __init__(self, max_entries: int) -> None:
        if type(max_entries) is not int or max_entries <= 0:
            raise ValueError("inherited validation cache capacity mismatch")
        self._max_entries = max_entries
        self._entries: OrderedDict[tuple[Any, ...], None] = OrderedDict()
        self._lock = RLock()
        self._hits = 0
        self._misses = 0
        self._admissions = 0
        self._evictions = 0

    def contains(self, key: tuple[Any, ...]) -> bool:
        with self._lock:
            if key not in self._entries:
                self._misses += 1
                return False
            self._entries.move_to_end(key)
            self._hits += 1
            return True

    def admit(self, key: tuple[Any, ...]) -> None:
        with self._lock:
            if key in self._entries:
                self._entries.move_to_end(key)
                return
            self._entries[key] = None
            self._admissions += 1
            while len(self._entries) > self._max_entries:
                self._entries.popitem(last=False)
                self._evictions += 1

    def clear(self) -> None:
        with self._lock:
            self._entries.clear()
            self._hits = 0
            self._misses = 0
            self._admissions = 0
            self._evictions = 0

    def stats(self) -> dict[str, int]:
        with self._lock:
            return {
                "max_entries": self._max_entries,
                "size": len(self._entries),
                "hits": self._hits,
                "misses": self._misses,
                "admissions": self._admissions,
                "evictions": self._evictions,
            }


_INHERITED_VALIDATION_CACHE = _InheritedValidationSuccessLRU(
    _INHERITED_VALIDATION_CACHE_MAX_ENTRIES
)


def _clear_inherited_validation_cache() -> None:
    """Clear the process-local inherited-parent success cache for gate probes."""
    _INHERITED_VALIDATION_CACHE.clear()
    _INHERITED_VALIDATION_MERKLE_COUNTERS.clear()


def _inherited_validation_cache_stats() -> dict[str, int]:
    """Return detached counters for cache-cold/warm gate probes."""
    return {
        **_INHERITED_VALIDATION_CACHE.stats(),
        **_INHERITED_VALIDATION_MERKLE_COUNTERS.stats(),
    }


def _hex(value: Any) -> bool:
    return type(value) is str and HASH_RE.fullmatch(value) is not None


def _wire(value: Any) -> dict[str, Any]:
    if getattr(_INHERITED_VALIDATION_KEY_LOCAL, "depth", 0) > 0:
        _INHERITED_VALIDATION_MERKLE_COUNTERS.record_full_wire_key_expansion()
    wire = value.as_dict()
    if type(wire) is not dict:
        raise ValueError("parent wire must be an exact built-in dict")
    # Every admitted certificate serializer authors a fresh JSON-native graph.
    # Retain that one exact snapshot; strict loaders make their own owned copy.
    return wire


def _identity_wire(value: Any) -> dict[str, Any]:
    # Identity-bearing records freeze this field at construction.  Thaw and
    # validate just the field instead of serializing the complete parent.
    wire = strict_json_snapshot(
        _thaw_json(value.identity_binding),
        path="constructed_atlas.parent_identity_binding",
    )
    if type(wire) is not dict or tuple(wire) != IDENTITY_MEMBERS:
        raise ValueError("parent identity wire mismatch")
    return wire


def _owned_mapping_wire(value: Any, field: str, *, path: str) -> dict[str, Any]:
    """Strictly thaw one constructor-owned frozen mapping without a full wire."""
    if type(field) is not str or not field:
        raise ValueError("owned mapping field mismatch")
    wire = strict_json_snapshot(_thaw_json(getattr(value, field)), path=path)
    if type(wire) is not dict:
        raise ValueError(f"{path} requires an exact built-in dict")
    return wire


def _ordered(values: Mapping[str, Any]) -> dict[str, Any]:
    if type(values) is not dict or tuple(values) != IDENTITY_MEMBERS:
        raise ValueError("identity projection member/order mismatch")
    return strict_json_snapshot(values, path="constructed_atlas.identity_projection")


def _fiber_residual_summary(value: Mapping[str, Any]) -> dict[str, Any]:
    """Expose the fixed live residual fields without copying its null VOID slot."""
    keys = (
        "within",
        "between",
        "total",
        "residual_share",
        "n_fibers",
        "fiber_sizes",
        "singleton_share",
        "max_within_fiber_spread",
        "r_alg",
        "binning_spec",
        "n",
        "n_outputs",
    )
    if type(value) is not dict or any(key not in value for key in keys) or value.get("void") is not None:
        raise ValueError("constructed atlas requires a live P5-A residual")
    return {key: deepcopy(value[key]) for key in keys}


def _clone_spec(value: Any) -> ConstructedAtlasSpec:
    if type(value) is not ConstructedAtlasSpec:
        raise ValueError("constructed atlas spec type mismatch")
    return constructed_atlas_spec_from_mapping(_wire(value))


def _clone_inputs(value: Any) -> ConstructedBoundaryInputPopulation:
    if type(value) is not ConstructedBoundaryInputPopulation:
        raise ValueError("constructed boundary input type mismatch")
    return constructed_boundary_input_population_from_mapping(_wire(value))


def _clone_future(value: Any) -> ConstructedFutureQuotientCertificate:
    if type(value) is not ConstructedFutureQuotientCertificate:
        raise ValueError("constructed future certificate type mismatch")
    return constructed_future_quotient_certificate_from_mapping(_wire(value))


def _clone_boundary(value: Any) -> PolicyBoundaryCertificate:
    if type(value) is not PolicyBoundaryCertificate:
        raise ValueError("policy boundary certificate type mismatch")
    return policy_boundary_from_mapping(_wire(value))


def _clone_terminal(value: Any) -> FiniteTerminalCertificate:
    if type(value) is not FiniteTerminalCertificate:
        raise ValueError("finite terminal certificate type mismatch")
    return FiniteTerminalCertificate.from_mapping(_wire(value))


def _clone_join(value: Any) -> TerminalPolicyJoinCertificate:
    if type(value) is not TerminalPolicyJoinCertificate:
        raise ValueError("terminal-policy join certificate type mismatch")
    return terminal_policy_join_from_mapping(_wire(value))


def _clone_cycle(value: Any) -> PolicyCycleObstructionCertificate:
    if type(value) is not PolicyCycleObstructionCertificate:
        raise ValueError("policy cycle certificate type mismatch")
    return policy_cycle_obstruction_certificate_from_mapping(_wire(value))


def _refusal(
    reason: str,
    stage: str,
    error: Exception | None = None,
    *,
    binding: Mapping[str, Any] | None = None,
    attempted_binding: Mapping[str, Any] | None = None,
) -> ConstructedAtlasRefusal:
    detail: dict[str, Any] = {}
    if error is not None:
        detail["error"] = type(error).__name__
    if binding is not None:
        try:
            candidate = deepcopy(dict(binding))
            if not identity_binding_issues(
                candidate, identity_schema_version=IDENTITY_SCHEMA_VERSION
            ):
                return ConstructedAtlasRefusal(
                    reason,
                    stage,
                    detail,
                    "BOUND",
                    None,
                    candidate,
                )
        except Exception:
            pass
    attempted: dict[str, Any] | None = None
    if type(attempted_binding) is dict:
        try:
            candidate = strict_json_snapshot(
                attempted_binding,
                path="constructed_atlas.refusal.attempted_identity_binding",
            )
            if (
                tuple(candidate) == IDENTITY_MEMBERS
                and not _contains_numerical_leaf(candidate)
                and not identity_binding_issues(
                    candidate, identity_schema_version=IDENTITY_SCHEMA_VERSION
                )
            ):
                attempted = candidate
        except Exception:
            attempted = None
    return ConstructedAtlasRefusal(
        reason,
        stage,
        detail,
        "UNBOUND",
        attempted,
        None,
    )


def _bound_identity(
    supplied_payloads: Any,
    supplied_binding: Any,
    expected_payloads: Mapping[str, Any],
) -> tuple[dict[str, Any], dict[str, Any]]:
    if type(supplied_payloads) is not dict or tuple(supplied_payloads) != IDENTITY_MEMBERS:
        raise ValueError("identity payload member/order mismatch")
    if type(supplied_binding) is not dict or tuple(supplied_binding) != IDENTITY_MEMBERS:
        raise ValueError("identity binding member/order mismatch")
    payloads = strict_json_snapshot(
        supplied_payloads, path="constructed_atlas.identity_payloads"
    )
    binding = strict_json_snapshot(
        supplied_binding, path="constructed_atlas.identity_binding"
    )
    expected = strict_json_snapshot(
        expected_payloads, path="constructed_atlas.expected_identity_payloads"
    )
    canonical = canonical_identity_binding(payloads)
    if (
        not type_exact_equal(payloads, expected)
        or identity_binding_issues(
            binding,
            expected=canonical,
            identity_schema_version=IDENTITY_SCHEMA_VERSION,
        )
        or not type_exact_equal(binding, canonical)
    ):
        raise ValueError("identity projection/binding mismatch")
    return payloads, binding


def _detached_digest(value: Any, actual: str, *, name: str) -> None:
    if not _hex(value) or value != actual:
        raise ValueError(f"{name} detached digest mismatch")


def _pin_matches(
    spec: ConstructedAtlasSpec,
    position: int,
    *,
    parent_id: str,
    record_type: str,
    record_digest: str,
    identity_binding: Mapping[str, Any],
) -> None:
    pin = spec.parent_pins[position]
    if (
        pin.parent_id != parent_id
        or pin.record_type != record_type
        or pin.record_digest != record_digest
        or not type_exact_equal(_thaw_json(pin.identity_binding), dict(identity_binding))
    ):
        raise ValueError("constructed atlas detached parent pin mismatch")


def constructed_boundary_input_identity_projection(
    population_id: str,
    row_order: tuple[str, ...],
    physicals: tuple[PhysicalReachabilityRecord, ...],
    specs: tuple[FinitePolicyBoundarySpec, ...],
) -> dict[str, Any]:
    """Project all-nine identity for the already-authored P3 input roster."""
    if (
        type(population_id) is not str
        or not population_id
        or type(row_order) is not tuple
        or len(row_order) != 16
        or len(set(row_order)) != 16
        or any(type(item) is not str or not item for item in row_order)
        or type(physicals) is not tuple
        or type(specs) is not tuple
        or len(physicals) != 16
        or len(specs) != 16
        or any(type(item) is not PhysicalReachabilityRecord for item in physicals)
        or any(type(item) is not FinitePolicyBoundarySpec for item in specs)
    ):
        raise ValueError("constructed boundary input identity parent mismatch")
    rows = [
        {
            "row_id": row_id,
            "physical_digest": physical.record_digest,
            "boundary_spec_digest": spec.spec_digest,
            "event_order": [item.as_dict() for item in spec.event_order],
        }
        for row_id, physical, spec in zip(row_order, physicals, specs)
    ]
    values = {
        "source": {
            "population_id": population_id,
            "physical_roster_digests": [item.record_digest for item in physicals],
        },
        "frame": {
            "row_order": list(row_order),
            "frame_ids": [
                [witness.frame_id for witness in physical.witnesses]
                for physical in physicals
            ],
        },
        "consumer": {
            "boundary_spec_ids": [item.spec_id for item in specs],
            "event_orders": [
                [event.as_dict() for event in item.event_order] for item in specs
            ],
        },
        "committee": {"NA": "row_specific_committees_bind_in_p3_parents"},
        "branch": {"NA": "row_specific_branches_bind_in_p3_parents"},
        "metric": {
            "cost_metric_ids": [item.cost_metric_id for item in specs],
            "selector_rules": [item.selector_rule for item in specs],
        },
        "artifact": {
            "population_id": population_id,
            "ordered_rows": rows,
            "schema_version": CONSTRUCTED_ATLAS_SCHEMA_VERSION,
        },
        "reference": {"NA": "no_external_reference_object"},
        "policy": {
            "program_digests": [item.program_digest for item in specs],
            "state_digests": [item.state_digest for item in specs],
            "event_roster_rule": "FULL_PROGRAM_CANDIDATE_ORDER",
        },
    }
    return _ordered({member: values[member] for member in IDENTITY_MEMBERS})


def constructed_boundary_population_identity_projection(
    spec: ConstructedAtlasSpec,
    future_parents: tuple[ConstructedFutureQuotientCertificate, ...],
    inputs: ConstructedBoundaryInputPopulation,
    certificates: tuple[PolicyBoundaryCertificate, ...],
) -> dict[str, Any]:
    """Project all-nine identity for the aligned retained P3 population."""
    if (
        type(spec) is not ConstructedAtlasSpec
        or type(inputs) is not ConstructedBoundaryInputPopulation
        or
        type(future_parents) is not tuple
        or len(future_parents) != 2
        or type(certificates) is not tuple
        or len(certificates) != 16
        or any(type(item) is not ConstructedFutureQuotientCertificate for item in future_parents)
        or any(type(item) is not PolicyBoundaryCertificate for item in certificates)
    ):
        raise ValueError("constructed boundary population identity roster mismatch")
    spec_clone = spec
    input_clone = inputs
    futures = future_parents
    boundaries = certificates
    future_identities = tuple(_identity_wire(item) for item in futures)
    boundary_identities = tuple(_identity_wire(item) for item in boundaries)
    values = {
        "source": {
            "boundary_inputs": input_clone.record_digest,
            "future_sources": [
                identity["source"] for identity in future_identities
            ],
        },
        "frame": {
            "row_order": list(spec_clone.boundary_row_order),
            "future_frames": [
                identity["frame"] for identity in future_identities
            ],
        },
        "consumer": {
            "atlas_id": spec_clone.atlas_id,
            "class_id": spec_clone.class_id,
            "boundary_consumers": [
                identity["consumer"] for identity in boundary_identities
            ],
        },
        "committee": {
            "ordered_boundary_committees": [
                identity["committee"] for identity in boundary_identities
            ]
        },
        "branch": {
            "ordered_boundary_branches": [
                identity["branch"] for identity in boundary_identities
            ]
        },
        "metric": {
            "ordered_boundary_metrics": [
                identity["metric"] for identity in boundary_identities
            ]
        },
        "artifact": {
            "atlas_spec_digest": spec_clone.spec_digest,
            "future_certificates": [item.certificate_digest for item in futures],
            "boundary_inputs": input_clone.record_digest,
            "boundary_certificates": [
                item.certificate_digest for item in boundaries
            ],
        },
        "reference": {"NA": "no_external_reference_object"},
        "policy": {
            "event_roster_rule": spec_clone.event_roster_rule,
            "population_order": list(spec_clone.population_order),
            "ordered_boundary_policies": [
                identity["policy"] for identity in boundary_identities
            ],
        },
    }
    return _ordered({member: values[member] for member in IDENTITY_MEMBERS})


def _finite_terminal_validation_issues(
    certificate: FiniteTerminalCertificate,
) -> tuple[str, ...]:
    expected_program_digest = certificate.program.program_digest
    expected_identity_binding = _identity_wire(certificate)
    expected_certificate_digest = certificate.certificate_digest
    context = {
        "expected_program_digest": expected_program_digest,
        "expected_identity_binding": expected_identity_binding,
        "expected_certificate_digest": expected_certificate_digest,
    }
    key = _inherited_validation_cache_key(
        "finite_terminal.v1",
        certificate,
        FiniteTerminalCertificate,
        context,
    )
    if _INHERITED_VALIDATION_CACHE.contains(key):
        return ()
    issues = validate_finite_terminal_certificate(
        certificate,
        expected_program_digest=expected_program_digest,
        expected_identity_binding=expected_identity_binding,
        expected_certificate_digest=expected_certificate_digest,
    )
    if not issues:
        _INHERITED_VALIDATION_CACHE.admit(key)
    return tuple(issues)


def _replay_future_parent_bundle(
    certificate: ConstructedFutureQuotientCertificate,
    retained_wire: dict[str, Any],
) -> tuple[
    tuple[TerminalPolicyJoinCertificate, ...],
    tuple[PolicyTape, ...],
    ScoreFiberQuotient,
]:
    """Strictly replay P5-A once, then recover each retained parent family."""
    if type(certificate) is not ConstructedFutureQuotientCertificate:
        raise ValueError("constructed future parent replay type mismatch")
    if type(retained_wire) is not dict:
        raise ValueError("constructed future retained wire type mismatch")
    replay = constructed_future_quotient_certificate_from_mapping(retained_wire)
    replay_wire = replay.as_dict()
    if type(replay_wire) is not dict:
        raise ValueError("constructed future replay wire type mismatch")
    if not type_exact_equal(replay_wire, retained_wire):
        raise ValueError("constructed future strict replay mismatch")

    recovered_joins = replay.joins
    recovered_tapes = replay.tapes
    recovered_score_fiber = replay.score_fiber_parent
    if (
        type(recovered_joins) is not tuple
        or len(recovered_joins) != len(retained_wire["joins"])
        or any(type(item) is not TerminalPolicyJoinCertificate for item in recovered_joins)
        or not type_exact_equal(
            replay_wire["joins"], retained_wire["joins"]
        )
    ):
        raise ValueError("constructed future join-roster recovery mismatch")
    if (
        type(recovered_tapes) is not tuple
        or len(recovered_tapes) != len(retained_wire["tapes"])
        or any(type(item) is not PolicyTape for item in recovered_tapes)
        or not type_exact_equal(
            replay_wire["tapes"], retained_wire["tapes"]
        )
    ):
        raise ValueError("constructed future tape-roster recovery mismatch")
    if (
        type(recovered_score_fiber) is not ScoreFiberQuotient
        or not type_exact_equal(
            replay_wire["score_fiber_parent"],
            retained_wire["score_fiber_parent"],
        )
    ):
        raise ValueError("constructed future score-fiber recovery mismatch")
    return recovered_joins, recovered_tapes, recovered_score_fiber


def _validate_future(
    certificate: ConstructedFutureQuotientCertificate,
) -> dict[str, Any]:
    expected_spec_digest = certificate.spec.spec_digest
    expected_join_digests = tuple(
        item.certificate_digest for item in certificate.joins
    )
    expected_join_identity_bindings = tuple(
        _identity_wire(item) for item in certificate.joins
    )
    expected_tape_digests = tuple(item.record_digest for item in certificate.tapes)
    expected_tape_identity_bindings = tuple(
        _identity_wire(item) for item in certificate.tapes
    )
    expected_identity_binding = _identity_wire(certificate)
    expected_quotient_digest = certificate.expected_quotient_digest
    expected_certificate_digest = certificate.certificate_digest
    context = {
        "expected_spec_digest": expected_spec_digest,
        "expected_join_digests": list(expected_join_digests),
        "expected_join_identity_bindings": list(
            expected_join_identity_bindings
        ),
        "expected_tape_digests": list(expected_tape_digests),
        "expected_tape_identity_bindings": list(
            expected_tape_identity_bindings
        ),
        "expected_identity_binding": expected_identity_binding,
        "expected_quotient_digest": expected_quotient_digest,
        "expected_certificate_digest": expected_certificate_digest,
    }
    key = _inherited_validation_cache_key(
        "constructed_future_quotient.v1",
        certificate,
        ConstructedFutureQuotientCertificate,
        context,
    )
    cache_hit = _INHERITED_VALIDATION_CACHE.contains(key)
    if not cache_hit:
        issues = validate_constructed_future_quotient(
            certificate,
            expected_spec_digest=expected_spec_digest,
            expected_join_digests=expected_join_digests,
            expected_join_identity_bindings=expected_join_identity_bindings,
            expected_tape_digests=expected_tape_digests,
            expected_tape_identity_bindings=expected_tape_identity_bindings,
            expected_identity_binding=expected_identity_binding,
            expected_quotient_digest=expected_quotient_digest,
            expected_certificate_digest=expected_certificate_digest,
        )
        if issues:
            raise ValueError("constructed future parent validation mismatch")

    certificate_wire = _wire(certificate)
    _replay_future_parent_bundle(certificate, certificate_wire)

    if not cache_hit:
        _INHERITED_VALIDATION_CACHE.admit(key)
    return certificate_wire


def _boundary_context(
    spec: ConstructedAtlasSpec,
    futures: tuple[ConstructedFutureQuotientCertificate, ...],
    inputs: ConstructedBoundaryInputPopulation,
    boundaries: tuple[PolicyBoundaryCertificate, ...],
) -> tuple[
    tuple[TerminalPolicyJoinCertificate, ...],
    tuple[Any, ...],
    tuple[dict[str, Any], ...],
]:
    for population_id, future in zip(spec.population_order, futures):
        if (
            len(future.spec.population_order) != 8
            or len(future.joins) != 8
            or len(future.tapes) != 8
            or any(
                row_id != f"{population_id}.row{index}"
                for index, row_id in enumerate(future.spec.population_order)
            )
        ):
            raise ValueError("constructed future population order mismatch")
    joins = tuple(join for future in futures for join in future.joins)
    tapes = tuple(tape for future in futures for tape in future.tapes)
    flattened_rows = tuple(
        row_id for future in futures for row_id in future.spec.population_order
    )
    if (
        flattened_rows != spec.boundary_row_order
        or inputs.row_order != spec.boundary_row_order
        or len(joins) != 16
        or len(tapes) != 16
    ):
        raise ValueError("constructed boundary flattened row mismatch")
    entries: list[dict[str, Any]] = []
    offset = 0
    for population_index, (population_id, future) in enumerate(
        zip(spec.population_order, futures)
    ):
        for local_row in range(len(future.joins)):
            index = offset + local_row
            row_id = spec.boundary_row_order[index]
            boundary = boundaries[index]
            join = joins[index]
            tape = tapes[index]
            expected_eligibility = derive_policy_eligibility(
                boundary.physical, boundary.spec, boundary.step
            )
            expected_costs = restrict_boundary_costs(
                boundary.physical, expected_eligibility, boundary.spec
            )
            expected_selection = select_policy_boundary(
                expected_eligibility, expected_costs, boundary.spec
            )
            expected_identity = policy_boundary_identity_projection(
                boundary.physical,
                boundary.spec,
                boundary.step,
                expected_eligibility,
                expected_costs,
                expected_selection,
            )
            if (
                not type_exact_equal(boundary.physical.as_dict(), inputs.physicals[index].as_dict())
                or not type_exact_equal(boundary.spec.as_dict(), inputs.specs[index].as_dict())
                or not type_exact_equal(boundary.step.as_dict(), join.step.as_dict())
                or not type_exact_equal(
                    boundary.eligibility.as_dict(), expected_eligibility.as_dict()
                )
                or not type_exact_equal(boundary.costs.as_dict(), expected_costs.as_dict())
                or not type_exact_equal(
                    boundary.boundary_selection.as_dict(), expected_selection.as_dict()
                )
            ):
                raise ValueError("constructed boundary row parent alignment mismatch")
            if not type_exact_equal(
                _owned_mapping_wire(
                    boundary,
                    "identity_payloads",
                    path="constructed_atlas.boundary.identity_payloads",
                ),
                expected_identity,
            ):
                raise ValueError("constructed boundary row parent alignment mismatch")
            boundary_identity_binding = _identity_wire(boundary)
            if (
                not type_exact_equal(
                    boundary_identity_binding,
                    canonical_identity_binding(expected_identity),
                )
                or tuple(item.as_dict() for item in boundary.spec.event_order)
                != tuple(item.as_dict() for item in boundary.step.program.candidate_order)
            ):
                raise ValueError("constructed boundary row parent alignment mismatch")
            expected_physical_digest = inputs.physicals[index].record_digest
            expected_spec_digest = inputs.specs[index].spec_digest
            expected_program_digest = join.step.program.program_record_digest
            expected_step_digest = join.step.record_digest
            expected_step_identity_binding = _identity_wire(join.step)
            expected_boundary_identity_binding = boundary_identity_binding
            expected_certificate_digest = boundary.certificate_digest
            validation_context = {
                "expected_physical_digest": expected_physical_digest,
                "expected_spec_digest": expected_spec_digest,
                "expected_program_digest": expected_program_digest,
                "expected_step_digest": expected_step_digest,
                "expected_step_identity_binding": expected_step_identity_binding,
                "expected_identity_binding": expected_boundary_identity_binding,
                "expected_certificate_digest": expected_certificate_digest,
            }
            validation_key = _inherited_validation_cache_key(
                "policy_boundary.v1",
                boundary,
                PolicyBoundaryCertificate,
                validation_context,
            )
            if not _INHERITED_VALIDATION_CACHE.contains(validation_key):
                issues = validate_policy_boundary(
                    boundary,
                    expected_physical_digest=expected_physical_digest,
                    expected_spec_digest=expected_spec_digest,
                    expected_program_digest=expected_program_digest,
                    expected_step_digest=expected_step_digest,
                    expected_step_identity_binding=expected_step_identity_binding,
                    expected_identity_binding=expected_boundary_identity_binding,
                    expected_certificate_digest=expected_certificate_digest,
                )
                if issues:
                    raise ValueError("constructed boundary P3 validation mismatch")
                _INHERITED_VALIDATION_CACHE.admit(validation_key)
            entries.append({
                "row_id": row_id,
                "population_id": population_id,
                "local_row": local_row,
                "future_certificate_digest": future.certificate_digest,
                "join_digest": join.certificate_digest,
                "tape_digest": tape.record_digest,
                "boundary_certificate_digest": boundary.certificate_digest,
                "physical_digest": boundary.physical.record_digest,
                "boundary_spec_digest": boundary.spec.spec_digest,
                "step_digest": boundary.step.record_digest,
                "event_order": [item.as_dict() for item in boundary.spec.event_order],
                "physical_mask": list(boundary.eligibility.physical_mask),
                "eligible_mask": list(boundary.eligibility.eligible_mask),
                "policy_reachable_mask": list(
                    boundary.eligibility.policy_reachable_mask
                ),
                "boundary_owner_event_ids": [
                    item.as_dict()
                    for item in boundary.boundary_selection.owner_event_ids
                ],
                "boundary_selected_event_id": (
                    boundary.boundary_selection.selected_event_id.as_dict()
                ),
                "realized_selected_event_id": (
                    boundary.step.selection.selected_event_id.as_dict()
                ),
            })
        offset += len(future.joins)
    return joins, tapes, tuple(entries)


def compile_constructed_boundary_population(
    spec: ConstructedAtlasSpec,
    future_parents: tuple[ConstructedFutureQuotientCertificate, ...],
    inputs: ConstructedBoundaryInputPopulation,
    certificates: tuple[PolicyBoundaryCertificate, ...],
    *,
    expected_spec_digest: str,
    identity_payloads: Mapping[str, Any],
    expected_identity_binding: Mapping[str, Any],
    expected_certificate_digest: str | None = None,
) -> ConstructedBoundaryCertificatePopulation | ConstructedAtlasRefusal:
    """Validate and retain the exact sixteen supplied P3 parents; never build P3."""
    binding: Mapping[str, Any] | None = None
    try:
        if type(spec) is not ConstructedAtlasSpec:
            raise ValueError("constructed atlas spec type mismatch")
        spec_clone = spec
        _detached_digest(expected_spec_digest, spec_clone.spec_digest, name="atlas spec")
        if (
            type(inputs) is not ConstructedBoundaryInputPopulation
            or
            type(future_parents) is not tuple
            or len(future_parents) != 2
            or type(certificates) is not tuple
            or len(certificates) != 16
            or any(type(item) is not ConstructedFutureQuotientCertificate for item in future_parents)
            or any(type(item) is not PolicyBoundaryCertificate for item in certificates)
        ):
            raise ValueError("constructed boundary roster cardinality mismatch")
        inputs_clone = inputs
        futures = future_parents
        boundaries = certificates
        for index, (population_id, future) in enumerate(
            zip(spec_clone.population_order, futures)
        ):
            _pin_matches(
                spec_clone,
                4 + index,
                parent_id=population_id,
                record_type="ConstructedFutureQuotientCertificate",
                record_digest=future.certificate_digest,
                identity_binding=_identity_wire(future),
            )
        _pin_matches(
            spec_clone,
            6,
            parent_id=inputs_clone.population_id,
            record_type="ConstructedBoundaryInputPopulation",
            record_digest=inputs_clone.record_digest,
            identity_binding=_identity_wire(inputs_clone),
        )
        for index, (row_id, boundary) in enumerate(
            zip(spec_clone.boundary_row_order, boundaries)
        ):
            _pin_matches(
                spec_clone,
                7 + index,
                parent_id=row_id,
                record_type="PolicyBoundaryCertificate",
                record_digest=boundary.certificate_digest,
                identity_binding=_identity_wire(boundary),
            )
        expected_input_payloads = constructed_boundary_input_identity_projection(
            inputs_clone.population_id,
            inputs_clone.row_order,
            inputs_clone.physicals,
            inputs_clone.specs,
        )
        if (
            not type_exact_equal(
                _owned_mapping_wire(
                    inputs_clone,
                    "identity_payloads",
                    path="constructed_atlas.boundary_inputs.identity_payloads",
                ),
                expected_input_payloads,
            )
            or not type_exact_equal(
                _identity_wire(inputs_clone),
                canonical_identity_binding(expected_input_payloads),
            )
        ):
            raise ValueError("constructed boundary input identity mismatch")
        for future in futures:
            _validate_future(future)
        _, _, entries = _boundary_context(
            spec_clone, futures, inputs_clone, boundaries
        )
        expected_payloads = constructed_boundary_population_identity_projection(
            spec_clone, futures, inputs_clone, boundaries
        )
        payloads, bound = _bound_identity(
            identity_payloads, expected_identity_binding, expected_payloads
        )
        binding = bound
        record = ConstructedBoundaryCertificatePopulation(
            spec_clone,
            futures,
            inputs_clone,
            spec_clone.boundary_row_order,
            boundaries,
            entries,
            _boundary_parent_digests(
                spec_clone, futures, inputs_clone, boundaries
            ),
            _boundary_residuals(),
            payloads,
            bound,
        )
        if expected_certificate_digest is not None:
            _detached_digest(
                expected_certificate_digest,
                record.certificate_digest,
                name="boundary population",
            )
        return record
    except Exception as exc:
        return _refusal(
            "boundary_population_refused",
            "constructed_atlas.boundary_population",
            exc,
            binding=binding,
            attempted_binding=expected_identity_binding,
        )


def constructed_atlas_core_identity_projection(
    spec: ConstructedAtlasSpec,
    terminal_exemplars: tuple[FiniteTerminalCertificate, ...],
    witness_joins: tuple[TerminalPolicyJoinCertificate, ...],
    future_parents: tuple[ConstructedFutureQuotientCertificate, ...],
    boundary_population: ConstructedBoundaryCertificatePopulation,
) -> dict[str, Any]:
    """Project the all-nine identity of the cycle-free C0 atlas core."""
    if (
        type(spec) is not ConstructedAtlasSpec
        or
        type(terminal_exemplars) is not tuple
        or len(terminal_exemplars) != 2
        or type(witness_joins) is not tuple
        or len(witness_joins) != 2
        or type(future_parents) is not tuple
        or len(future_parents) != 2
        or type(boundary_population) is not ConstructedBoundaryCertificatePopulation
        or any(type(item) is not FiniteTerminalCertificate for item in terminal_exemplars)
        or any(type(item) is not TerminalPolicyJoinCertificate for item in witness_joins)
        or any(type(item) is not ConstructedFutureQuotientCertificate for item in future_parents)
    ):
        raise ValueError("constructed atlas core identity roster mismatch")
    spec_clone = spec
    terminals = terminal_exemplars
    joins = witness_joins
    futures = future_parents
    boundary = boundary_population
    terminal_identities = tuple(_identity_wire(item) for item in terminals)
    join_identities = tuple(_identity_wire(item) for item in joins)
    future_identities = tuple(_identity_wire(item) for item in futures)
    boundary_identity = _identity_wire(boundary)
    values = {
        "source": {
            "native_terminal_sources": [
                identity["source"] for identity in terminal_identities
            ],
            "future_sources": [
                identity["source"] for identity in future_identities
            ],
            "boundary_source": boundary_identity["source"],
        },
        "frame": {
            "native_frames": [
                identity["frame"] for identity in terminal_identities
            ],
            "future_frames": [
                identity["frame"] for identity in future_identities
            ],
            "boundary_frame": boundary_identity["frame"],
        },
        "consumer": {
            "atlas_id": spec_clone.atlas_id,
            "class_id": spec_clone.class_id,
            "native_consumers": [
                identity["consumer"] for identity in join_identities
            ],
            "boundary_consumer": boundary_identity["consumer"],
        },
        "committee": {
            "native_committees": [
                identity["committee"] for identity in join_identities
            ],
            "future_committees": [
                identity["committee"] for identity in future_identities
            ],
        },
        "branch": {
            "native_branches": [
                identity["branch"] for identity in join_identities
            ],
            "future_branches": [
                identity["branch"] for identity in future_identities
            ],
        },
        "metric": {
            "family_order": list(spec_clone.family_order),
            "family_ranks": list(spec_clone.family_ranks),
            "boundary_metric": boundary_identity["metric"],
        },
        "artifact": {
            "atlas_spec_digest": spec_clone.spec_digest,
            "native_terminal_digests": [
                item.certificate_digest for item in terminals
            ],
            "native_join_digests": [item.certificate_digest for item in joins],
            "future_certificate_digests": [
                item.certificate_digest for item in futures
            ],
            "boundary_population_digest": boundary.certificate_digest,
        },
        "reference": {"NA": "no_external_reference_object"},
        "policy": {
            "event_roster_rule": spec_clone.event_roster_rule,
            "future_rule": spec_clone.future_rule,
            "population_order": list(spec_clone.population_order),
            "boundary_policy": boundary_identity["policy"],
        },
    }
    return _ordered({member: values[member] for member in IDENTITY_MEMBERS})


def _validate_join(certificate: TerminalPolicyJoinCertificate) -> None:
    expected_terminal_program_digest = certificate.terminal.program.program_digest
    expected_terminal_identity_binding = _identity_wire(certificate.terminal)
    expected_terminal_certificate_digest = certificate.terminal.certificate_digest
    expected_policy_program_digest = certificate.step.program.program_record_digest
    expected_step_identity_binding = _identity_wire(certificate.step)
    expected_step_digest = certificate.step.record_digest
    expected_spec_digest = certificate.spec.spec_digest
    expected_rollout_digest = certificate.rollout.snapshot_digest
    expected_identity_binding = _identity_wire(certificate)
    expected_certificate_digest = certificate.certificate_digest
    context = {
        "expected_terminal_program_digest": expected_terminal_program_digest,
        "expected_terminal_identity_binding": expected_terminal_identity_binding,
        "expected_terminal_certificate_digest": expected_terminal_certificate_digest,
        "expected_policy_program_digest": expected_policy_program_digest,
        "expected_step_identity_binding": expected_step_identity_binding,
        "expected_step_digest": expected_step_digest,
        "expected_spec_digest": expected_spec_digest,
        "expected_rollout_digest": expected_rollout_digest,
        "expected_identity_binding": expected_identity_binding,
        "expected_certificate_digest": expected_certificate_digest,
    }
    key = _inherited_validation_cache_key(
        "terminal_policy_join.v1",
        certificate,
        TerminalPolicyJoinCertificate,
        context,
    )
    if _INHERITED_VALIDATION_CACHE.contains(key):
        return
    issues = validate_terminal_policy_join(
        certificate,
        expected_terminal_program_digest=expected_terminal_program_digest,
        expected_terminal_identity_binding=expected_terminal_identity_binding,
        expected_terminal_certificate_digest=expected_terminal_certificate_digest,
        expected_policy_program_digest=expected_policy_program_digest,
        expected_step_identity_binding=expected_step_identity_binding,
        expected_step_digest=expected_step_digest,
        expected_spec_digest=expected_spec_digest,
        expected_rollout_digest=expected_rollout_digest,
        expected_identity_binding=expected_identity_binding,
        expected_certificate_digest=expected_certificate_digest,
    )
    if issues:
        raise ValueError("terminal-policy join validation mismatch")
    _INHERITED_VALIDATION_CACHE.admit(key)


def _validate_boundary_population_parent(
    boundary: ConstructedBoundaryCertificatePopulation,
) -> None:
    rebuilt = compile_constructed_boundary_population(
        boundary.spec,
        boundary.future_parents,
        boundary.inputs,
        boundary.certificates,
        expected_spec_digest=boundary.spec.spec_digest,
        identity_payloads=_owned_mapping_wire(
            boundary,
            "identity_payloads",
            path="constructed_atlas.boundary_population.identity_payloads",
        ),
        expected_identity_binding=_identity_wire(boundary),
        expected_certificate_digest=boundary.certificate_digest,
    )
    if (
        type(rebuilt) is not ConstructedBoundaryCertificatePopulation
        or not type_exact_equal(rebuilt.as_dict(), boundary.as_dict())
    ):
        raise ValueError("constructed boundary population validation mismatch")


def _qualified_fibers(
    population_id: str,
    row_ids: tuple[str, ...],
    keys: tuple[int, ...],
) -> list[dict[str, Any]]:
    groups: list[dict[str, Any]] = []
    for row_id, key in zip(row_ids, keys):
        match: dict[str, Any] | None = None
        for group in groups:
            if group["local_key"] == key:
                match = group
                break
        if match is None:
            match = {
                "population_id": population_id,
                "local_key": key,
                "row_ids": [],
            }
            groups.append(match)
        match["row_ids"].append(row_id)
    return groups


def _core_entries(
    spec: ConstructedAtlasSpec,
    terminals: tuple[FiniteTerminalCertificate, ...],
    witness_joins: tuple[TerminalPolicyJoinCertificate, ...],
    futures: tuple[ConstructedFutureQuotientCertificate, ...],
    future_wires: tuple[dict[str, Any], ...],
    boundary: ConstructedBoundaryCertificatePopulation,
) -> tuple[
    tuple[dict[str, Any], ...],
    tuple[dict[str, Any], ...],
    tuple[dict[str, Any], ...],
    tuple[dict[str, Any], ...],
    dict[str, Any],
    dict[str, Any],
]:
    if (
        type(future_wires) is not tuple
        or len(future_wires) != len(futures)
        or any(type(wire) is not dict for wire in future_wires)
    ):
        raise ValueError("constructed atlas future wire roster mismatch")
    row_joins = tuple(join for future in futures for join in future.joins)
    tapes = tuple(tape for future in futures for tape in future.tapes)
    if len(row_joins) != 16 or len(tapes) != 16:
        raise ValueError("constructed atlas row parent cardinality mismatch")

    terminal_entries: list[dict[str, Any]] = []
    for case_id, terminal, join in zip(
        spec.terminal_exemplar_order, terminals, witness_joins
    ):
        terminal_entries.append({
            "occurrence_id": f"native:{case_id}",
            "occurrence_kind": "NETWORK_WITNESS",
            "network_case_id": case_id,
            "population_id": {"NA": "network_witness_not_population_row"},
            "row_id": {"NA": "network_witness_not_population_row"},
            "terminal_digest": terminal.certificate_digest,
            "join_digest": join.certificate_digest,
            "step_digest": join.step.record_digest,
        })
    for index, (row_id, join) in enumerate(zip(spec.boundary_row_order, row_joins)):
        population_index = 0 if index < 8 else 1
        population_id = spec.population_order[population_index]
        terminal_entries.append({
            "occurrence_id": row_id,
            "occurrence_kind": "PRIMARY_ROW",
            "network_case_id": {"NA": "primary_row_not_network_witness"},
            "population_id": population_id,
            "row_id": row_id,
            "terminal_digest": join.terminal.certificate_digest,
            "join_digest": join.certificate_digest,
            "step_digest": join.step.record_digest,
        })

    source_entries: list[dict[str, Any]] = []
    selector_entries: list[dict[str, Any]] = []
    incidence_rows: list[dict[str, Any]] = []
    for index, (row_id, join, tape, boundary_certificate) in enumerate(
        zip(spec.boundary_row_order, row_joins, tapes, boundary.certificates)
    ):
        population_index = 0 if index < 8 else 1
        population_id = spec.population_order[population_index]
        local_row = index % 8
        source_entries.append({
            "row_id": row_id,
            "population_id": population_id,
            "local_row": local_row,
            "tape_digest": tape.record_digest,
            "source_digest": tape.source.source_digest,
            "source": tape.source.as_dict(),
            "consumed_slice_digests": list(tape.consumed_slice_digests),
            "schedule": tape.schedule.as_dict(),
            "resolution_digest": tape.resolution.resolution_digest,
            "resolution_status": tape.resolution.status,
            "resolution_tau_star": tape.resolution.tau_star,
            "resolution_owner_event_keys": list(
                tape.resolution.owner_event_keys
            ),
            "resolution_outcomes": [
                {
                    "event_key": outcome[0],
                    "tau": outcome[1],
                    "status": outcome[2],
                }
                for outcome in tape.resolution.outcomes
            ],
            "time_path": list(tape.time_path),
            "cursor_path": list(tape.cursor_path),
        })
        step_entries = [
            {
                "step_index": step_index,
                "step_digest": step.record_digest,
                "selected_event_id": step.selection.selected_event_id.as_dict(),
                "pre_time": step.pre_state.time,
                "post_time": step.post_state.time,
                "tape_start": step.tape_slice.start,
                "tape_end": step.tape_slice.end,
                "transition_digest": step.transition.result_digest,
                "transition_pre_state_digest": step.transition.pre_state_digest,
                "transition_post_state_digest": step.transition.next_state_digest,
                "guard_digest": step.guard.result_digest,
                "guard_disposition": step.guard.disposition,
                "guard_evaluated_clause_ids": list(
                    step.guard.evaluated_clause_ids
                ),
                "guard_matching_clause_ids": list(step.guard.matching_clause_ids),
                "guard_owner_clause_ids": list(step.guard.owner_clause_ids),
                "guard_route": (
                    {"NA": "continue_has_no_route_target"}
                    if step.guard.route_target is None
                    else {"BOUND": step.guard.route_target}
                ),
                "disposition": step.disposition,
            }
            for step_index, step in enumerate(tape.steps)
        ]
        selector_entries.append({
            "row_id": row_id,
            "population_id": population_id,
            "local_row": local_row,
            "boundary_certificate_digest": boundary_certificate.certificate_digest,
            "realized_first_event_id": join.step.selection.selected_event_id.as_dict(),
            "boundary_owner_event_ids": [
                item.as_dict()
                for item in boundary_certificate.boundary_selection.owner_event_ids
            ],
            "boundary_selected_event_id": (
                boundary_certificate.boundary_selection.selected_event_id.as_dict()
            ),
            "steps": step_entries,
        })
        incidence_rows.append({
            "row_id": row_id,
            "population_id": population_id,
            "local_row": local_row,
            "terminal_entry_index": index + 2,
            "source_entry_index": index,
            "selector_entry_index": index,
            "state_entry_index": population_index,
            "terminal_digest": join.terminal.certificate_digest,
            "join_digest": join.certificate_digest,
            "tape_digest": tape.record_digest,
            "boundary_certificate_digest": boundary_certificate.certificate_digest,
        })

    state_entries: list[dict[str, Any]] = []
    score_fibers: list[dict[str, Any]] = []
    future_fibers: list[dict[str, Any]] = []
    for population_id, future, future_wire in zip(
        spec.population_order, futures, future_wires
    ):
        row_ids = tuple(future.spec.population_order)
        qualified_score = [
            {"population_id": population_id, "local_key": key}
            for key in future.score_keys
        ]
        qualified_future = [
            {"population_id": population_id, "local_key": key}
            for key in future.future_fiber_keys
        ]
        state_entries.append({
            "population_id": population_id,
            "row_order": list(row_ids),
            "future_certificate_digest": future.certificate_digest,
            "score_quotient_digest": future.score_fiber_parent.quotient_digest,
            "qualified_score_keys": qualified_score,
            "qualified_future_keys": qualified_future,
            "base_future_residual": _fiber_residual_summary(
                future_wire["base_future_residual"]
            ),
            "refined_future_residual": _fiber_residual_summary(
                future_wire["refined_future_residual"]
            ),
        })
        score_fibers.extend(
            _qualified_fibers(population_id, row_ids, tuple(future.score_keys))
        )
        future_fibers.extend(
            _qualified_fibers(
                population_id, row_ids, tuple(future.future_fiber_keys)
            )
        )

    forward = {
        "family_order": list(spec.family_order),
        "family_ranks": list(spec.family_ranks),
        "network_order": list(spec.terminal_exemplar_order),
        "population_order": list(spec.population_order),
        "row_order": list(spec.boundary_row_order),
        "rows": incidence_rows,
    }
    reverse = {
        "family_occurrences": [
            {
                "family_id": spec.family_order[0],
                "rank": spec.family_ranks[0],
                "occurrence_ids": [item["occurrence_id"] for item in terminal_entries],
            },
            {
                "family_id": spec.family_order[1],
                "rank": spec.family_ranks[1],
                "occurrence_ids": [item["row_id"] for item in source_entries],
            },
            {
                "family_id": spec.family_order[2],
                "rank": spec.family_ranks[2],
                "occurrence_ids": [item["row_id"] for item in selector_entries],
            },
            {
                "family_id": spec.family_order[3],
                "rank": spec.family_ranks[3],
                "occurrence_ids": [item["population_id"] for item in state_entries],
            },
        ],
        "population_rows": [
            {
                "population_id": population_id,
                "row_ids": list(spec.boundary_row_order[index * 8:(index + 1) * 8]),
            }
            for index, population_id in enumerate(spec.population_order)
        ],
        "score_fibers": score_fibers,
        "future_fibers": future_fibers,
        "terminal_digest_to_occurrences": [
            {
                "terminal_digest": item["terminal_digest"],
                "occurrence_ids": [item["occurrence_id"]],
            }
            for item in terminal_entries
        ],
        "join_digest_to_occurrences": [
            {
                "join_digest": item["join_digest"],
                "occurrence_ids": [item["occurrence_id"]],
            }
            for item in terminal_entries
        ],
        "tape_digest_to_rows": [
            {"tape_digest": item["tape_digest"], "row_ids": [item["row_id"]]}
            for item in source_entries
        ],
        "boundary_digest_to_rows": [
            {
                "boundary_certificate_digest": item["boundary_certificate_digest"],
                "row_ids": [item["row_id"]],
            }
            for item in selector_entries
        ],
    }
    return (
        tuple(terminal_entries),
        tuple(source_entries),
        tuple(selector_entries),
        tuple(state_entries),
        forward,
        reverse,
    )


@dataclass(frozen=True)
class _ConstructedAtlasCoreDerivation:
    """Canonical scientific derivation shared by core compile and replay."""

    spec: ConstructedAtlasSpec
    terminal_exemplars: tuple[FiniteTerminalCertificate, ...]
    witness_joins: tuple[TerminalPolicyJoinCertificate, ...]
    future_parents: tuple[ConstructedFutureQuotientCertificate, ...]
    boundary_population: ConstructedBoundaryCertificatePopulation
    network_witnesses: tuple[dict[str, Any], ...]
    terminal_entries: tuple[dict[str, Any], ...]
    source_entries: tuple[dict[str, Any], ...]
    selector_entries: tuple[dict[str, Any], ...]
    state_entries: tuple[dict[str, Any], ...]
    forward_incidence: dict[str, Any]
    reverse_indexes: dict[str, Any]
    parent_digests: dict[str, Any]
    section_digests: dict[str, Any]
    residuals: dict[str, Any]
    identity_payloads: dict[str, Any]
    identity_binding: dict[str, Any]


def _derive_constructed_atlas_core(
    spec: ConstructedAtlasSpec,
    terminal_exemplars: tuple[FiniteTerminalCertificate, ...],
    witness_joins: tuple[TerminalPolicyJoinCertificate, ...],
    future_parents: tuple[ConstructedFutureQuotientCertificate, ...],
    boundary_population: ConstructedBoundaryCertificatePopulation,
    *,
    expected_spec_digest: str,
    identity_payloads: Mapping[str, Any],
    expected_identity_binding: Mapping[str, Any],
) -> _ConstructedAtlasCoreDerivation:
    """Freshly enforce P6 core parents and derive every P6-owned field."""
    if type(spec) is not ConstructedAtlasSpec:
        raise ValueError("constructed atlas spec type mismatch")
    spec_clone = spec
    _detached_digest(expected_spec_digest, spec_clone.spec_digest, name="atlas spec")
    if (
        type(terminal_exemplars) is not tuple
        or len(terminal_exemplars) != 2
        or type(witness_joins) is not tuple
        or len(witness_joins) != 2
        or type(future_parents) is not tuple
        or len(future_parents) != 2
        or type(boundary_population) is not ConstructedBoundaryCertificatePopulation
        or any(
            type(item) is not FiniteTerminalCertificate
            for item in terminal_exemplars
        )
        or any(
            type(item) is not TerminalPolicyJoinCertificate
            for item in witness_joins
        )
        or any(
            type(item) is not ConstructedFutureQuotientCertificate
            for item in future_parents
        )
    ):
        raise ValueError("constructed atlas core roster cardinality mismatch")
    terminals = terminal_exemplars
    joins = witness_joins
    futures = future_parents
    boundary = boundary_population
    if not type_exact_equal(boundary.spec.as_dict(), spec_clone.as_dict()):
        raise ValueError("constructed atlas core spec mismatch")
    for index, (case_id, terminal, join) in enumerate(
        zip(spec_clone.terminal_exemplar_order, terminals, joins)
    ):
        _pin_matches(
            spec_clone,
            index,
            parent_id=case_id,
            record_type="FiniteTerminalCertificate",
            record_digest=terminal.certificate_digest,
            identity_binding=_identity_wire(terminal),
        )
        _pin_matches(
            spec_clone,
            2 + index,
            parent_id=f"{case_id}.join",
            record_type="TerminalPolicyJoinCertificate",
            record_digest=join.certificate_digest,
            identity_binding=_identity_wire(join),
        )
    for index, (population_id, future) in enumerate(
        zip(spec_clone.population_order, futures)
    ):
        _pin_matches(
            spec_clone,
            4 + index,
            parent_id=population_id,
            record_type="ConstructedFutureQuotientCertificate",
            record_digest=future.certificate_digest,
            identity_binding=_identity_wire(future),
        )
    _pin_matches(
        spec_clone,
        6,
        parent_id=boundary.inputs.population_id,
        record_type="ConstructedBoundaryInputPopulation",
        record_digest=boundary.inputs.record_digest,
        identity_binding=_identity_wire(boundary.inputs),
    )
    for index, (row_id, item) in enumerate(
        zip(spec_clone.boundary_row_order, boundary.certificates)
    ):
        _pin_matches(
            spec_clone,
            7 + index,
            parent_id=row_id,
            record_type="PolicyBoundaryCertificate",
            record_digest=item.certificate_digest,
            identity_binding=_identity_wire(item),
        )
    for terminal in terminals:
        if _finite_terminal_validation_issues(terminal):
            raise ValueError("native terminal validation mismatch")
    for terminal, join in zip(terminals, joins):
        _validate_join(join)
        if not type_exact_equal(
            recover_terminal_parent(join).as_dict(), terminal.as_dict()
        ):
            raise ValueError("native terminal/join recovery mismatch")
    future_wires = tuple(_validate_future(future) for future in futures)
    if any(
        not type_exact_equal(left_wire, right.as_dict())
        for left_wire, right in zip(future_wires, boundary.future_parents)
    ):
        raise ValueError("atlas core future/boundary population mismatch")
    _, _, recomposed_boundary_entries = _boundary_context(
        spec_clone,
        futures,
        boundary.inputs,
        boundary.certificates,
    )
    expected_input_payloads = constructed_boundary_input_identity_projection(
        boundary.inputs.population_id,
        boundary.inputs.row_order,
        boundary.inputs.physicals,
        boundary.inputs.specs,
    )
    expected_boundary_payloads = constructed_boundary_population_identity_projection(
        spec_clone,
        futures,
        boundary.inputs,
        boundary.certificates,
    )
    if (
        not type_exact_equal(
            list(recomposed_boundary_entries),
            [_thaw_json(item) for item in boundary.entries],
        )
        or not type_exact_equal(
            _owned_mapping_wire(
                boundary.inputs,
                "identity_payloads",
                path="constructed_atlas.boundary_inputs.identity_payloads",
            ),
            expected_input_payloads,
        )
        or not type_exact_equal(
            _identity_wire(boundary.inputs),
            canonical_identity_binding(expected_input_payloads),
        )
        or not type_exact_equal(
            _owned_mapping_wire(
                boundary,
                "identity_payloads",
                path="constructed_atlas.boundary_population.identity_payloads",
            ),
            expected_boundary_payloads,
        )
        or not type_exact_equal(
            _identity_wire(boundary),
            canonical_identity_binding(expected_boundary_payloads),
        )
    ):
        raise ValueError("atlas core boundary population recomposition mismatch")
    (
        terminal_entries,
        source_entries,
        selector_entries,
        state_entries,
        forward,
        reverse,
    ) = _core_entries(
        spec_clone, terminals, joins, futures, future_wires, boundary
    )
    witnesses = tuple(
        {
            "network_case_id": case_id,
            "terminal_digest": terminal.certificate_digest,
            "join_digest": join.certificate_digest,
        }
        for case_id, terminal, join in zip(
            spec_clone.terminal_exemplar_order, terminals, joins
        )
    )
    parent_digests = _core_parent_digests(
        spec_clone, terminals, joins, futures, boundary
    )
    sections = {
        "network_witnesses": _digest(
            "atlas_network_witnesses", {"entries": list(witnesses)}
        ),
        "terminal": _digest(
            "atlas_terminal_entries", {"entries": list(terminal_entries)}
        ),
        "source": _digest(
            "atlas_source_entries", {"entries": list(source_entries)}
        ),
        "selector": _digest(
            "atlas_selector_entries", {"entries": list(selector_entries)}
        ),
        "state": _digest(
            "atlas_state_entries", {"entries": list(state_entries)}
        ),
        "forward_incidence": _digest("atlas_forward_incidence", forward),
        "reverse_indexes": _digest("atlas_reverse_indexes", reverse),
    }
    residuals = _core_residuals()
    expected_payloads = constructed_atlas_core_identity_projection(
        spec_clone, terminals, joins, futures, boundary
    )
    payloads, bound = _bound_identity(
        identity_payloads, expected_identity_binding, expected_payloads
    )
    return _ConstructedAtlasCoreDerivation(
        spec_clone,
        terminals,
        joins,
        futures,
        boundary,
        witnesses,
        terminal_entries,
        source_entries,
        selector_entries,
        state_entries,
        forward,
        reverse,
        parent_digests,
        sections,
        residuals,
        payloads,
        bound,
    )


def _constructed_atlas_core_wire(
    derivation: _ConstructedAtlasCoreDerivation,
) -> dict[str, Any]:
    """Materialize the complete canonical core wire without a core constructor."""
    if type(derivation) is not _ConstructedAtlasCoreDerivation:
        raise ValueError("constructed atlas core derivation type mismatch")
    semantic = {
        "spec": derivation.spec.as_dict(),
        "terminal_exemplars": [
            item.as_dict() for item in derivation.terminal_exemplars
        ],
        "witness_joins": [item.as_dict() for item in derivation.witness_joins],
        "future_parents": [item.as_dict() for item in derivation.future_parents],
        "boundary_population": derivation.boundary_population.as_dict(),
        "network_witnesses": deepcopy(list(derivation.network_witnesses)),
        "terminal_entries": deepcopy(list(derivation.terminal_entries)),
        "source_entries": deepcopy(list(derivation.source_entries)),
        "selector_entries": deepcopy(list(derivation.selector_entries)),
        "state_entries": deepcopy(list(derivation.state_entries)),
        "forward_incidence": deepcopy(derivation.forward_incidence),
        "reverse_indexes": deepcopy(derivation.reverse_indexes),
        "parent_digests": deepcopy(derivation.parent_digests),
        "section_digests": deepcopy(derivation.section_digests),
        "residuals": deepcopy(derivation.residuals),
        "identity_payloads": deepcopy(derivation.identity_payloads),
        "identity_binding": deepcopy(derivation.identity_binding),
        "identity_schema_version": IDENTITY_SCHEMA_VERSION,
        "schema_version": CONSTRUCTED_ATLAS_SCHEMA_VERSION,
        "identity_binding_digest": identity_binding_digest(
            derivation.identity_binding
        ),
    }
    return {
        **semantic,
        "certificate_digest": _digest("constructed_atlas_core", semantic),
    }


def compile_constructed_atlas_core(
    spec: ConstructedAtlasSpec,
    terminal_exemplars: tuple[FiniteTerminalCertificate, ...],
    witness_joins: tuple[TerminalPolicyJoinCertificate, ...],
    future_parents: tuple[ConstructedFutureQuotientCertificate, ...],
    boundary_population: ConstructedBoundaryCertificatePopulation,
    *,
    expected_spec_digest: str,
    identity_payloads: Mapping[str, Any],
    expected_identity_binding: Mapping[str, Any],
    expected_certificate_digest: str | None = None,
) -> ConstructedAtlasCore | ConstructedAtlasRefusal:
    """Compile every C0 section except the separately typed P5-B cycle family."""
    binding: Mapping[str, Any] | None = None
    try:
        derivation = _derive_constructed_atlas_core(
            spec,
            terminal_exemplars,
            witness_joins,
            future_parents,
            boundary_population,
            expected_spec_digest=expected_spec_digest,
            identity_payloads=identity_payloads,
            expected_identity_binding=expected_identity_binding,
        )
        binding = derivation.identity_binding
        record = ConstructedAtlasCore(
            derivation.spec,
            derivation.terminal_exemplars,
            derivation.witness_joins,
            derivation.future_parents,
            derivation.boundary_population,
            derivation.network_witnesses,
            derivation.terminal_entries,
            derivation.source_entries,
            derivation.selector_entries,
            derivation.state_entries,
            derivation.forward_incidence,
            derivation.reverse_indexes,
            derivation.parent_digests,
            derivation.section_digests,
            derivation.residuals,
            derivation.identity_payloads,
            derivation.identity_binding,
        )
        if expected_certificate_digest is not None:
            _detached_digest(
                expected_certificate_digest,
                record.certificate_digest,
                name="atlas core",
            )
        return record
    except Exception as exc:
        return _refusal(
            "atlas_core_refused",
            "constructed_atlas.core",
            exc,
            binding=binding,
            attempted_binding=expected_identity_binding,
        )


def constructed_atlas_identity_projection(
    core: ConstructedAtlasCore,
    cycle_parents: tuple[PolicyCycleObstructionCertificate, ...],
) -> dict[str, Any]:
    """Project all-nine identity for the final core-plus-cycle certificate."""
    if (
        type(core) is not ConstructedAtlasCore
        or
        type(cycle_parents) is not tuple
        or len(cycle_parents) != 3
        or any(type(item) is not PolicyCycleObstructionCertificate for item in cycle_parents)
    ):
        raise ValueError("constructed atlas cycle identity roster mismatch")
    core_clone = core
    cycles = cycle_parents
    core_identity = _identity_wire(core_clone)
    cycle_identities = tuple(_identity_wire(item) for item in cycles)
    values = {
        "source": {
            "atlas_core": core_identity["source"],
            "cycle_sources": [
                identity["source"] for identity in cycle_identities
            ],
        },
        "frame": {
            "atlas_core": core_identity["frame"],
            "cycle_frames": [
                identity["frame"] for identity in cycle_identities
            ],
        },
        "consumer": {
            "atlas_id": core_clone.spec.atlas_id,
            "class_id": core_clone.spec.class_id,
            "cycle_consumers": [
                identity["consumer"] for identity in cycle_identities
            ],
        },
        "committee": {
            "atlas_core": core_identity["committee"],
            "cycle_committees": [
                identity["committee"] for identity in cycle_identities
            ],
        },
        "branch": {
            "atlas_core": core_identity["branch"],
            "cycle_branches": [
                identity["branch"] for identity in cycle_identities
            ],
        },
        "metric": {
            "atlas_core": core_identity["metric"],
            "cycle_metrics": [
                identity["metric"] for identity in cycle_identities
            ],
            "cycle_rule": core_clone.spec.cycle_rule,
        },
        "artifact": {
            "atlas_core_digest": core_clone.certificate_digest,
            "cycle_certificate_digests": [
                item.certificate_digest for item in cycles
            ],
            "cycle_case_order": list(core_clone.spec.cycle_case_order),
        },
        "reference": {"NA": "no_external_reference_object"},
        "policy": {
            "atlas_core": core_identity["policy"],
            "cycle_policies": [
                identity["policy"] for identity in cycle_identities
            ],
            "cycle_core_relation": "SEPARATE_FM507_OBSTRUCTION",
        },
    }
    return _ordered({member: values[member] for member in IDENTITY_MEMBERS})


def _assert_core_recomposition(core: ConstructedAtlasCore) -> None:
    """Recompute every derived core wire from its retained parents."""
    spec = core.spec
    terminals = core.terminal_exemplars
    joins = core.witness_joins
    futures = core.future_parents
    boundary = core.boundary_population
    for index, (case_id, terminal, join) in enumerate(
        zip(spec.terminal_exemplar_order, terminals, joins)
    ):
        _pin_matches(
            spec,
            index,
            parent_id=case_id,
            record_type="FiniteTerminalCertificate",
            record_digest=terminal.certificate_digest,
            identity_binding=_identity_wire(terminal),
        )
        _pin_matches(
            spec,
            index + 2,
            parent_id=f"{case_id}.join",
            record_type="TerminalPolicyJoinCertificate",
            record_digest=join.certificate_digest,
            identity_binding=_identity_wire(join),
        )
    for index, (population_id, future) in enumerate(zip(spec.population_order, futures)):
        _pin_matches(
            spec,
            index + 4,
            parent_id=population_id,
            record_type="ConstructedFutureQuotientCertificate",
            record_digest=future.certificate_digest,
            identity_binding=_identity_wire(future),
        )
    _pin_matches(
        spec,
        6,
        parent_id=boundary.inputs.population_id,
        record_type="ConstructedBoundaryInputPopulation",
        record_digest=boundary.inputs.record_digest,
        identity_binding=_identity_wire(boundary.inputs),
    )
    for index, (row_id, item) in enumerate(
        zip(spec.boundary_row_order, boundary.certificates)
    ):
        _pin_matches(
            spec,
            index + 7,
            parent_id=row_id,
            record_type="PolicyBoundaryCertificate",
            record_digest=item.certificate_digest,
            identity_binding=_identity_wire(item),
        )
    for terminal in terminals:
        if _finite_terminal_validation_issues(terminal):
            raise ValueError("atlas core retained terminal validation mismatch")
    for join in joins:
        _validate_join(join)
    future_wires = tuple(_validate_future(future) for future in futures)
    if any(
        not type_exact_equal(left_wire, right.as_dict())
        for left_wire, right in zip(future_wires, boundary.future_parents)
    ):
        raise ValueError("atlas core retained future mismatch")
    expected_input_payloads = constructed_boundary_input_identity_projection(
        boundary.inputs.population_id,
        boundary.inputs.row_order,
        boundary.inputs.physicals,
        boundary.inputs.specs,
    )
    if (
        not type_exact_equal(
            _owned_mapping_wire(
                boundary.inputs,
                "identity_payloads",
                path="constructed_atlas.boundary_inputs.identity_payloads",
            ),
            expected_input_payloads,
        )
        or not type_exact_equal(
            _identity_wire(boundary.inputs),
            canonical_identity_binding(expected_input_payloads),
        )
    ):
        raise ValueError("atlas core boundary input identity mismatch")
    _, _, expected_boundary_entries = _boundary_context(
        spec, futures, boundary.inputs, boundary.certificates
    )
    expected_boundary_payloads = constructed_boundary_population_identity_projection(
        spec, futures, boundary.inputs, boundary.certificates
    )
    if (
        not type_exact_equal(
            [_thaw_json(item) for item in boundary.entries],
            list(expected_boundary_entries),
        )
        or not type_exact_equal(
            _owned_mapping_wire(
                boundary,
                "identity_payloads",
                path="constructed_atlas.boundary_population.identity_payloads",
            ),
            expected_boundary_payloads,
        )
        or not type_exact_equal(
            _identity_wire(boundary),
            canonical_identity_binding(expected_boundary_payloads),
        )
    ):
        raise ValueError("atlas core boundary population mismatch")
    for index, (case_id, terminal, join) in enumerate(
        zip(spec.terminal_exemplar_order, terminals, joins)
    ):
        if not type_exact_equal(
            recover_terminal_parent(join).as_dict(), terminal.as_dict()
        ):
            raise ValueError("atlas core native terminal recovery mismatch")
    expected = _core_entries(
        spec, terminals, joins, futures, future_wires, boundary
    )
    actual = (
        tuple(_thaw_json(item) for item in core.terminal_entries),
        tuple(_thaw_json(item) for item in core.source_entries),
        tuple(_thaw_json(item) for item in core.selector_entries),
        tuple(_thaw_json(item) for item in core.state_entries),
        _thaw_json(core.forward_incidence),
        _thaw_json(core.reverse_indexes),
    )
    if not type_exact_equal(actual, expected):
        raise ValueError("atlas core derived entry/index mismatch")
    expected_witnesses = tuple({
        "network_case_id": case_id,
        "terminal_digest": terminal.certificate_digest,
        "join_digest": join.certificate_digest,
    } for case_id, terminal, join in zip(spec.terminal_exemplar_order, terminals, joins))
    if not type_exact_equal(
        tuple(_thaw_json(item) for item in core.network_witnesses),
        expected_witnesses,
    ):
        raise ValueError("atlas core network witness mismatch")
    expected_payloads = constructed_atlas_core_identity_projection(
        spec, terminals, joins, futures, boundary
    )
    if (
        not type_exact_equal(
            _owned_mapping_wire(
                core,
                "identity_payloads",
                path="constructed_atlas.core.identity_payloads",
            ),
            expected_payloads,
        )
        or not type_exact_equal(
            _identity_wire(core), canonical_identity_binding(expected_payloads)
        )
    ):
        raise ValueError("atlas core identity recomposition mismatch")


def _validate_cycle(certificate: PolicyCycleObstructionCertificate) -> None:
    expected_parent_record_digest = certificate.parent_record_digest
    expected_parent_certificate_digest = certificate.parent_certificate_digest
    expected_parent_identity_binding = _identity_wire(certificate.parent)
    expected_consumer_spec_digest = certificate.consumer_spec_digest
    expected_consumer_spec_identity_binding = _identity_wire(
        certificate.consumer_spec
    )
    expected_identity_binding = _identity_wire(certificate)
    expected_certificate_digest = certificate.certificate_digest
    context = {
        "expected_parent_record_digest": expected_parent_record_digest,
        "expected_parent_certificate_digest": expected_parent_certificate_digest,
        "expected_parent_identity_binding": expected_parent_identity_binding,
        "expected_consumer_spec_digest": expected_consumer_spec_digest,
        "expected_consumer_spec_identity_binding": (
            expected_consumer_spec_identity_binding
        ),
        "expected_identity_binding": expected_identity_binding,
        "expected_certificate_digest": expected_certificate_digest,
    }
    key = _inherited_validation_cache_key(
        "policy_cycle_obstruction.v1",
        certificate,
        PolicyCycleObstructionCertificate,
        context,
    )
    cache_hit = _INHERITED_VALIDATION_CACHE.contains(key)
    if not cache_hit:
        issues = validate_policy_cycle_obstruction(
            certificate,
            expected_parent_record_digest=expected_parent_record_digest,
            expected_parent_certificate_digest=expected_parent_certificate_digest,
            expected_parent_identity_binding=expected_parent_identity_binding,
            expected_consumer_spec_digest=expected_consumer_spec_digest,
            expected_consumer_spec_identity_binding=(
                expected_consumer_spec_identity_binding
            ),
            expected_identity_binding=expected_identity_binding,
            expected_certificate_digest=expected_certificate_digest,
        )
        if issues:
            raise ValueError("policy cycle parent validation mismatch")

    # Cache only the intrinsic P5-B validation fact.  Strict parent recovery and
    # exact retained-wire comparison remain fresh on every public compiler call.
    certificate_wire = _wire(certificate)
    retained_parent_wire = certificate_wire["parent"]
    recovered = policy_sufficiency_parents_from_mapping(
        retained_parent_wire
    )
    if (
        not type_exact_equal(recovered.as_dict(), retained_parent_wire)
    ):
        raise ValueError("policy cycle sufficiency-parent recovery mismatch")
    if not cache_hit:
        _INHERITED_VALIDATION_CACHE.admit(key)


@dataclass(frozen=True)
class _ConstructedAtlasFinalDerivation:
    """Canonical owned final section over a separately proved core and cycles."""

    core: ConstructedAtlasCore
    cycle_parents: tuple[PolicyCycleObstructionCertificate, ...]
    cycle_entries: tuple[dict[str, Any], ...]
    parent_digests: dict[str, Any]
    section_digests: dict[str, Any]
    residuals: dict[str, Any]
    identity_payloads: dict[str, Any]
    identity_binding: dict[str, Any]


def _derive_constructed_cycle_section(
    core: ConstructedAtlasCore,
    cycle_parents: tuple[PolicyCycleObstructionCertificate, ...],
    *,
    identity_payloads: Mapping[str, Any],
    expected_identity_binding: Mapping[str, Any],
) -> _ConstructedAtlasFinalDerivation:
    """Derive every final owned field, then bind the all-nine identity."""
    if (
        type(core) is not ConstructedAtlasCore
        or type(cycle_parents) is not tuple
        or len(cycle_parents) != 3
        or any(
            type(item) is not PolicyCycleObstructionCertificate
            for item in cycle_parents
        )
    ):
        raise ValueError("constructed atlas final derivation roster mismatch")
    cycles = cycle_parents
    cycle_entries = tuple(
        {
            "cycle_case_id": case_id,
            "certificate_digest": cycle.certificate_digest,
            "parent_record_digest": cycle.parent_record_digest,
            "parent_certificate_digest": cycle.parent_certificate_digest,
            "consumer_spec_digest": cycle.consumer_spec_digest,
            "cycle_residue": _owned_mapping_wire(
                cycle,
                "cycle_residue",
                path="constructed_atlas.cycle_parent.cycle_residue",
            ),
            "residuals": _owned_mapping_wire(
                cycle,
                "residuals",
                path="constructed_atlas.cycle_parent.residuals",
            ),
        }
        for case_id, cycle in zip(core.spec.cycle_case_order, cycles)
    )
    parent_digests = {
        "atlas_core": core.certificate_digest,
        "cycle_certificates": [item.certificate_digest for item in cycles],
    }
    section_digests = {
        **_owned_mapping_wire(
            core,
            "section_digests",
            path="constructed_atlas.core.section_digests",
        ),
        "cycle": _digest(
            "atlas_cycle_entries", {"entries": list(cycle_entries)}
        ),
    }
    residuals = _final_residuals(core)
    expected_payloads = constructed_atlas_identity_projection(core, cycles)
    payloads, bound = _bound_identity(
        identity_payloads, expected_identity_binding, expected_payloads
    )
    return _ConstructedAtlasFinalDerivation(
        core,
        cycles,
        cycle_entries,
        parent_digests,
        section_digests,
        residuals,
        payloads,
        bound,
    )


def _constructed_atlas_certificate_wire(
    derivation: _ConstructedAtlasFinalDerivation,
) -> dict[str, Any]:
    """Materialize the complete canonical final wire without a constructor."""
    if type(derivation) is not _ConstructedAtlasFinalDerivation:
        raise ValueError("constructed atlas final derivation type mismatch")
    semantic = {
        "core": derivation.core.as_dict(),
        "cycle_parents": [item.as_dict() for item in derivation.cycle_parents],
        "cycle_entries": deepcopy(list(derivation.cycle_entries)),
        "parent_digests": deepcopy(derivation.parent_digests),
        "section_digests": deepcopy(derivation.section_digests),
        "residuals": deepcopy(derivation.residuals),
        "identity_payloads": deepcopy(derivation.identity_payloads),
        "identity_binding": deepcopy(derivation.identity_binding),
        "identity_schema_version": IDENTITY_SCHEMA_VERSION,
        "schema_version": CONSTRUCTED_ATLAS_SCHEMA_VERSION,
        "identity_binding_digest": identity_binding_digest(
            derivation.identity_binding
        ),
    }
    return {
        **semantic,
        "certificate_digest": _digest(
            "constructed_atlas_certificate", semantic
        ),
    }


def attach_constructed_cycle_section(
    core: ConstructedAtlasCore,
    cycle_parents: tuple[PolicyCycleObstructionCertificate, ...],
    *,
    expected_core_digest: str,
    identity_payloads: Mapping[str, Any],
    expected_identity_binding: Mapping[str, Any],
    expected_certificate_digest: str | None = None,
) -> ConstructedAtlasCertificate | ConstructedAtlasRefusal:
    """Attach P5-B as a separate section without entering future arithmetic."""
    binding: Mapping[str, Any] | None = None
    try:
        if type(core) is not ConstructedAtlasCore:
            raise ValueError("constructed atlas cycle attach core type mismatch")
        core_clone = core
        _detached_digest(
            expected_core_digest, core_clone.certificate_digest, name="atlas core"
        )
        if (
            type(cycle_parents) is not tuple
            or len(cycle_parents) != 3
            or any(
                type(item) is not PolicyCycleObstructionCertificate
                for item in cycle_parents
            )
        ):
            raise ValueError("constructed atlas cycle roster cardinality mismatch")
        cycles = cycle_parents
        for index, (case_id, cycle) in enumerate(
            zip(core_clone.spec.cycle_case_order, cycles)
        ):
            _pin_matches(
                core_clone.spec,
                23 + index,
                parent_id=case_id,
                record_type="PolicyCycleObstructionCertificate",
                record_digest=cycle.certificate_digest,
                identity_binding=_identity_wire(cycle),
            )
        _assert_core_recomposition(core_clone)
        for cycle in cycles:
            _validate_cycle(cycle)
        derivation = _derive_constructed_cycle_section(
            core_clone,
            cycles,
            identity_payloads=identity_payloads,
            expected_identity_binding=expected_identity_binding,
        )
        binding = derivation.identity_binding
        record = ConstructedAtlasCertificate(
            derivation.core,
            derivation.cycle_parents,
            derivation.cycle_entries,
            derivation.parent_digests,
            derivation.section_digests,
            derivation.residuals,
            derivation.identity_payloads,
            derivation.identity_binding,
        )
        if expected_certificate_digest is not None:
            _detached_digest(
                expected_certificate_digest,
                record.certificate_digest,
                name="constructed atlas",
            )
        return record
    except Exception as exc:
        return _refusal(
            "cycle_section_refused",
            "constructed_atlas.cycle_section",
            exc,
            binding=binding,
            attempted_binding=expected_identity_binding,
        )


def compile_constructed_atlas(
    spec: ConstructedAtlasSpec,
    terminal_exemplars: tuple[FiniteTerminalCertificate, ...],
    witness_joins: tuple[TerminalPolicyJoinCertificate, ...],
    future_parents: tuple[ConstructedFutureQuotientCertificate, ...],
    boundary_inputs: ConstructedBoundaryInputPopulation,
    boundary_certificates: tuple[PolicyBoundaryCertificate, ...],
    cycle_parents: tuple[PolicyCycleObstructionCertificate, ...],
    *,
    expected_spec_digest: str,
    identity_payloads: Mapping[str, Any],
    expected_identity_binding: Mapping[str, Any],
    expected_certificate_digest: str | None = None,
) -> ConstructedAtlasCertificate | ConstructedAtlasRefusal:
    """Run the three frozen stages while deriving only intermediate identities."""
    try:
        boundary_payloads = constructed_boundary_population_identity_projection(
            spec, future_parents, boundary_inputs, boundary_certificates
        )
        boundary = compile_constructed_boundary_population(
            spec,
            future_parents,
            boundary_inputs,
            boundary_certificates,
            expected_spec_digest=expected_spec_digest,
            identity_payloads=boundary_payloads,
            expected_identity_binding=canonical_identity_binding(boundary_payloads),
        )
        if type(boundary) is not ConstructedBoundaryCertificatePopulation:
            return boundary
        core_payloads = constructed_atlas_core_identity_projection(
            spec,
            terminal_exemplars,
            witness_joins,
            future_parents,
            boundary,
        )
        core = compile_constructed_atlas_core(
            spec,
            terminal_exemplars,
            witness_joins,
            future_parents,
            boundary,
            expected_spec_digest=expected_spec_digest,
            identity_payloads=core_payloads,
            expected_identity_binding=canonical_identity_binding(core_payloads),
        )
        if type(core) is not ConstructedAtlasCore:
            return core
        return attach_constructed_cycle_section(
            core,
            cycle_parents,
            expected_core_digest=core.certificate_digest,
            identity_payloads=identity_payloads,
            expected_identity_binding=expected_identity_binding,
            expected_certificate_digest=expected_certificate_digest,
        )
    except Exception as exc:
        return _refusal(
            "atlas_compile_refused",
            "constructed_atlas.compile",
            exc,
            attempted_binding=expected_identity_binding,
        )


def validate_constructed_boundary_population(
    certificate: ConstructedBoundaryCertificatePopulation,
    *,
    expected_spec_digest: str,
    expected_identity_binding: Mapping[str, Any],
    expected_certificate_digest: str | None = None,
) -> tuple[str, ...]:
    """Strictly replay the retained P5-A/input/P3 boundary population."""
    if type(certificate) is not ConstructedBoundaryCertificatePopulation:
        return ("CERTIFICATE_TYPE",)
    try:
        wire = _wire(certificate)
        replay = constructed_boundary_certificate_population_from_mapping(wire)
        if (
            not _hex(expected_spec_digest)
            or expected_spec_digest != replay.spec.spec_digest
        ):
            return ("RECOMPILE_BOUNDARY_POPULATION_REFUSED",)
        rebuilt = compile_constructed_boundary_population(
            replay.spec,
            replay.future_parents,
            replay.inputs,
            replay.certificates,
            expected_spec_digest=expected_spec_digest,
            identity_payloads=wire["identity_payloads"],
            expected_identity_binding=expected_identity_binding,
            expected_certificate_digest=expected_certificate_digest,
        )
    except Exception:
        return ("STRICT_WIRE",)
    if type(rebuilt) is not ConstructedBoundaryCertificatePopulation:
        return (f"RECOMPILE_{rebuilt.reason.upper()}",)
    issues: list[str] = []
    if not type_exact_equal(rebuilt.as_dict(), wire):
        issues.append("CERTIFICATE_RECOMPOSITION")
    return tuple(issues)


def validate_constructed_atlas_core(
    certificate: ConstructedAtlasCore,
    *,
    expected_spec_digest: str,
    expected_identity_binding: Mapping[str, Any],
    expected_certificate_digest: str | None = None,
) -> tuple[str, ...]:
    """Strictly replay the complete cycle-free C0 core."""
    if type(certificate) is not ConstructedAtlasCore:
        return ("CERTIFICATE_TYPE",)
    try:
        wire = _wire(certificate)
        replay = constructed_atlas_core_from_mapping(wire)
    except Exception:
        return ("STRICT_WIRE",)
    if (
        not _hex(expected_spec_digest)
        or expected_spec_digest != replay.spec.spec_digest
    ):
        return ("RECOMPILE_ATLAS_CORE_REFUSED",)
    try:
        derivation = _derive_constructed_atlas_core(
            replay.spec,
            replay.terminal_exemplars,
            replay.witness_joins,
            replay.future_parents,
            replay.boundary_population,
            expected_spec_digest=expected_spec_digest,
            identity_payloads=wire["identity_payloads"],
            expected_identity_binding=expected_identity_binding,
        )
        canonical_wire = _constructed_atlas_core_wire(derivation)
        if expected_certificate_digest is not None:
            _detached_digest(
                expected_certificate_digest,
                canonical_wire["certificate_digest"],
                name="atlas core",
            )
    except Exception:
        return ("RECOMPILE_ATLAS_CORE_REFUSED",)
    issues: list[str] = []
    if not type_exact_equal(canonical_wire, wire):
        issues.append("CERTIFICATE_RECOMPOSITION")
    return tuple(issues)


def _validate_constructed_atlas_with_replay(
    certificate: ConstructedAtlasCertificate,
    *,
    expected_spec_digest: str,
    expected_core_digest: str,
    expected_identity_binding: Mapping[str, Any],
    expected_certificate_digest: str | None = None,
) -> tuple[tuple[str, ...], ConstructedAtlasCertificate | None]:
    """Validate once and retain only this invocation's exact strict replay."""
    if type(certificate) is not ConstructedAtlasCertificate:
        return ("CERTIFICATE_TYPE",), None
    try:
        wire = _wire(certificate)
        replay = constructed_atlas_certificate_from_mapping(wire)
        _detached_digest(
            expected_spec_digest, replay.spec.spec_digest, name="atlas spec"
        )
    except Exception:
        return ("STRICT_WIRE",), None
    if (
        not _hex(expected_core_digest)
        or expected_core_digest != replay.core.certificate_digest
    ):
        return ("CORE_RECOMPILE_ATLAS_CORE_REFUSED",), None

    cycles = replay.cycle_parents
    try:
        if (
            type(cycles) is not tuple
            or len(cycles) != 3
            or any(
                type(item) is not PolicyCycleObstructionCertificate
                for item in cycles
            )
        ):
            raise ValueError("constructed atlas cycle roster cardinality mismatch")
        for index, (case_id, cycle) in enumerate(
            zip(replay.spec.cycle_case_order, cycles)
        ):
            _pin_matches(
                replay.spec,
                23 + index,
                parent_id=case_id,
                record_type="PolicyCycleObstructionCertificate",
                record_digest=cycle.certificate_digest,
                identity_binding=_identity_wire(cycle),
            )
    except Exception:
        return ("RECOMPILE_CYCLE_SECTION_REFUSED",), None

    try:
        core_derivation = _derive_constructed_atlas_core(
            replay.core.spec,
            replay.core.terminal_exemplars,
            replay.core.witness_joins,
            replay.core.future_parents,
            replay.core.boundary_population,
            expected_spec_digest=expected_spec_digest,
            identity_payloads=wire["core"]["identity_payloads"],
            expected_identity_binding=wire["core"]["identity_binding"],
        )
        canonical_core_wire = _constructed_atlas_core_wire(core_derivation)
        if not type_exact_equal(canonical_core_wire, wire["core"]):
            raise ValueError("constructed atlas retained core recomposition mismatch")
    except Exception:
        return ("CORE_RECOMPILE_ATLAS_CORE_REFUSED",), None

    try:
        for cycle in cycles:
            _validate_cycle(cycle)
        derivation = _derive_constructed_cycle_section(
            replay.core,
            cycles,
            identity_payloads=wire["identity_payloads"],
            expected_identity_binding=expected_identity_binding,
        )
        canonical_wire = _constructed_atlas_certificate_wire(derivation)
        if expected_certificate_digest is not None:
            _detached_digest(
                expected_certificate_digest,
                canonical_wire["certificate_digest"],
                name="constructed atlas",
            )
    except Exception:
        return ("RECOMPILE_CYCLE_SECTION_REFUSED",), None
    issues: list[str] = []
    if not type_exact_equal(canonical_wire, wire):
        issues.append("CERTIFICATE_RECOMPOSITION")
    result = tuple(issues)
    return result, replay if not result else None


def validate_constructed_atlas(
    certificate: ConstructedAtlasCertificate,
    *,
    expected_spec_digest: str,
    expected_core_digest: str,
    expected_identity_binding: Mapping[str, Any],
    expected_certificate_digest: str | None = None,
) -> tuple[str, ...]:
    """Strictly replay the final atlas under detached spec/core/identity pins."""
    issues, _ = _validate_constructed_atlas_with_replay(
        certificate,
        expected_spec_digest=expected_spec_digest,
        expected_core_digest=expected_core_digest,
        expected_identity_binding=expected_identity_binding,
        expected_certificate_digest=expected_certificate_digest,
    )
    return issues


def recover_constructed_atlas_parents(
    certificate: ConstructedAtlasCertificate,
) -> dict[str, Any]:
    """Recover every direct and transitive retained C0 parent from one strict wire."""
    if type(certificate) is not ConstructedAtlasCertificate:
        raise ValueError("constructed atlas recovery requires exact certificate")
    issues, replay = _validate_constructed_atlas_with_replay(
        certificate,
        expected_spec_digest=certificate.spec.spec_digest,
        expected_core_digest=certificate.core.certificate_digest,
        expected_identity_binding=_identity_wire(certificate),
        expected_certificate_digest=certificate.certificate_digest,
    )
    if issues or replay is None:
        raise ValueError("constructed atlas recovery validation mismatch")
    core = replay.core
    future_parent_bundles = tuple(
        _replay_future_parent_bundle(future, _wire(future))
        for future in core.future_parents
    )
    row_joins = tuple(
        join
        for joins, _, _ in future_parent_bundles
        for join in joins
    )
    tapes = tuple(
        tape
        for _, recovered_tapes, _ in future_parent_bundles
        for tape in recovered_tapes
    )
    score_fibers = tuple(
        score_fiber for _, _, score_fiber in future_parent_bundles
    )
    row_steps = tuple(step for tape in tapes for step in tape.steps)
    sufficiency_parents = tuple(
        recover_policy_sufficiency_parent(
            cycle,
            expected_certificate_digest=cycle.certificate_digest,
            expected_identity_binding=_identity_wire(cycle),
        )
        for cycle in replay.cycle_parents
    )
    if any(
        not hasattr(item, "as_dict")
        or not type_exact_equal(item.as_dict(), cycle.parent.as_dict())
        for item, cycle in zip(sufficiency_parents, replay.cycle_parents)
    ):
        raise ValueError("constructed atlas cycle parent recovery mismatch")
    native_binding_specs = tuple(
        terminal_policy_binding_spec_from_mapping(_wire(item.spec))
        for item in core.witness_joins
    )
    native_rollouts = tuple(
        legacy_rollout_snapshot_from_mapping(_wire(item.rollout))
        for item in core.witness_joins
    )
    row_binding_specs = tuple(
        terminal_policy_binding_spec_from_mapping(_wire(item.spec))
        for item in row_joins
    )
    row_rollouts = tuple(
        legacy_rollout_snapshot_from_mapping(_wire(item.rollout))
        for item in row_joins
    )
    return {
        "spec": constructed_atlas_spec_from_mapping(_wire(core.spec)),
        "atlas_core": constructed_atlas_core_from_mapping(_wire(core)),
        "terminal_exemplars": tuple(
            _clone_terminal(item) for item in core.terminal_exemplars
        ),
        "witness_joins": tuple(_clone_join(item) for item in core.witness_joins),
        "future_parents": tuple(_clone_future(item) for item in core.future_parents),
        "boundary_population": constructed_boundary_certificate_population_from_mapping(
            _wire(core.boundary_population)
        ),
        "boundary_inputs": _clone_inputs(core.boundary_population.inputs),
        "boundary_certificates": tuple(
            _clone_boundary(item)
            for item in core.boundary_population.certificates
        ),
        "cycle_parents": tuple(_clone_cycle(item) for item in replay.cycle_parents),
        "row_joins": row_joins,
        "row_tapes": tapes,
        "score_fiber_parents": score_fibers,
        "native_terminal_parents": tuple(
            recover_terminal_parent(item) for item in core.witness_joins
        ),
        "native_policy_steps": tuple(
            recover_policy_step_parent(item) for item in core.witness_joins
        ),
        "native_binding_specs": native_binding_specs,
        "native_rollouts": native_rollouts,
        "row_terminal_parents": tuple(
            recover_terminal_parent(item) for item in row_joins
        ),
        "row_policy_steps": row_steps,
        "row_binding_specs": row_binding_specs,
        "row_rollouts": row_rollouts,
        "row_sources": tuple(tape.source for tape in tapes),
        "row_schedules": tuple(tape.schedule for tape in tapes),
        "row_resolutions": tuple(tape.resolution for tape in tapes),
        "row_transitions": tuple(step.transition for step in row_steps),
        "row_guards": tuple(step.guard for step in row_steps),
        "cycle_sufficiency_parents": sufficiency_parents,
    }

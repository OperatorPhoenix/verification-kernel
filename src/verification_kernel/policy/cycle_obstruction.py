"""Strict P5-B wrapper for the finite policy cycle obstruction.

This module consumes one already-read :class:`PolicySufficiencyParents` record and one
declared consumer bank.  It deeply recovers the complete P2 parent, delegates the FM.507
arithmetic unchanged to :func:`atlas_tools.sufficiency.cycle_residue`, and retains the
complete result without reporting a sufficiency Boolean.  No model, backend, forward route,
callback, hook, or caller RNG is accepted; the only RNG is ``cycle_residue``'s replayed fixed
local basis-invariance seed.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, field
from typing import Any, Mapping

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..protocol.manifest import manifest_digest
from ..sufficiency.residue import CycleResidue, cycle_residue
from ..sufficiency.void import Void
from ..terminal.schema import (
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)
from .adapters import (
    PolicySufficiencyParents,
    policy_sufficiency_parents_from_mapping,
    recover_policy_sufficiency_parents,
)
from .schema import (
    POLICY_SCHEMA_VERSION,
    PolicyRefusal,
    _freeze_json,
    _hex_digest,
    _snapshot_array,
    _thaw_json,
    array_from_wire,
    array_wire,
    post_binding_refusal,
    pre_binding_refusal,
    strict_json_snapshot,
    type_exact_equal,
)


POLICY_CYCLE_OBSTRUCTION_SCHEMA_VERSION = 1
POLICY_CYCLE_SEED = 20260713
POLICY_CYCLE_RANK_TOL = 1e-9


__all__ = [
    "POLICY_CYCLE_OBSTRUCTION_SCHEMA_VERSION",
    "POLICY_CYCLE_SEED",
    "POLICY_CYCLE_RANK_TOL",
    "PolicyCycleConsumerSpec",
    "PolicyCycleObstructionCertificate",
    "policy_cycle_consumer_identity_projection",
    "policy_cycle_obstruction_identity_projection",
    "policy_cycle_consumer_spec_from_mapping",
    "policy_cycle_obstruction_certificate_from_mapping",
    "compile_policy_cycle_obstruction",
    "validate_policy_cycle_obstruction",
    "recover_policy_sufficiency_parent",
]


_CYCLE_FIELDS = (
    "R_C",
    "rank",
    "basis_invariance_residual",
    "cycle_basis_dim",
    "per_consumer_rank",
    "silent_modes",
    "r_alg",
    "potential_fit_residual",
    "circulation_norm",
    "n_vertices",
    "n_edges",
    "n_components",
    "memory_dim",
    "void",
)


def _digest(tag: str, payload: Any) -> str:
    return manifest_digest({
        tag: payload,
        "policy_schema_version": POLICY_SCHEMA_VERSION,
        "policy_cycle_obstruction_schema_version": POLICY_CYCLE_OBSTRUCTION_SCHEMA_VERSION,
    })


def _strict_id(name: str, value: Any) -> str:
    if type(value) is not str or not value or value.strip() != value:
        raise ValueError(f"{name} must be a nonempty trimmed built-in string")
    return value


def _exact_mapping(value: Any, keys: tuple[str, ...], *, name: str) -> dict[str, Any]:
    if type(value) is not dict or tuple(value) != keys:
        raise ValueError(f"{name} wire mismatch")
    return value


def _attempt_value(value: Any) -> Any:
    if type(value) in {str, int, float, bool} or value is None:
        return value
    return {"type": type(value).__name__}


def _program_digest(parent: Any) -> str | None:
    try:
        value = parent.certificate.tape.program_digest
    except Exception:
        return None
    return value if _hex_digest(value) else None


def _matrix_snapshots(
    consumer_ids: Any,
    consumer_matrices: Any,
) -> tuple[tuple[str, ...], tuple[np.ndarray, ...], int]:
    if type(consumer_ids) is not tuple or not consumer_ids:
        raise ValueError("cycle consumers require a nonempty exact tuple of IDs")
    ids = tuple(_strict_id("cycle consumer ID", item) for item in consumer_ids)
    if len(set(ids)) != len(ids):
        raise ValueError("cycle consumer IDs must be ordered and unique")
    if type(consumer_matrices) is not tuple or len(consumer_matrices) != len(ids):
        raise ValueError("cycle consumer matrices must be an ID-aligned exact tuple")
    matrices: list[np.ndarray] = []
    width: int | None = None
    for matrix in consumer_matrices:
        snapshot = _snapshot_array(matrix, dtype=np.float64, ndim=2)
        if snapshot.shape[0] == 0 or snapshot.shape[1] == 0:
            raise ValueError("cycle consumer matrices require positive row and increment widths")
        if width is None:
            width = int(snapshot.shape[1])
        elif snapshot.shape[1] != width:
            raise ValueError("cycle consumer matrices require one common increment width")
        matrices.append(snapshot)
    if not (width is not None):
        raise AssertionError('width is not None')
    return ids, tuple(matrices), width


def _validate_cycle_constants(seed: Any, rank_tol: Any) -> tuple[int, float]:
    if type(seed) is not int or seed != POLICY_CYCLE_SEED:
        raise ValueError(f"cycle seed must be the fixed built-in integer {POLICY_CYCLE_SEED}")
    if type(rank_tol) is not float or not type_exact_equal(rank_tol, POLICY_CYCLE_RANK_TOL):
        raise ValueError(f"cycle rank_tol must be the fixed built-in float {POLICY_CYCLE_RANK_TOL}")
    return seed, rank_tol


def _consumer_projection_unchecked(
    consumer_ids: tuple[str, ...],
    consumer_matrices: tuple[np.ndarray, ...],
    memory_width: int,
    seed: int,
    rank_tol: float,
) -> dict[str, Any]:
    matrix_wires = [array_wire(matrix) for matrix in consumer_matrices]
    values: dict[str, Any] = {
        "source": {"NA": "bound_by_policy_sufficiency_parent"},
        "frame": {
            "increment_coordinate_width": memory_width,
            "consumer_matrix_dtype": np.dtype(np.float64).str,
            "consumer_matrix_order": "C",
        },
        "consumer": {
            "ordered_consumer_ids": list(consumer_ids),
            "consumer_matrices": matrix_wires,
        },
        "committee": {"NA": "bound_by_policy_sufficiency_parent"},
        "branch": {"NA": "bound_by_policy_sufficiency_parent"},
        "metric": {
            "operation": "cycle_residue",
            "cycle_basis": "declared_order_integer_fundamental_basis",
            "seed": seed,
            "rank_tol": rank_tol,
        },
        "artifact": {
            "certificate_domain": "policy_cycle_consumer_spec",
            "schema_version": POLICY_CYCLE_OBSTRUCTION_SCHEMA_VERSION,
            "consumer_ids": list(consumer_ids),
            "consumer_matrices": matrix_wires,
        },
        "reference": {"NA": "no_external_reference"},
        "policy": {
            "operation": "policy_cycle_obstruction",
            "consumer_order": list(consumer_ids),
            "seed": seed,
            "rank_tol": rank_tol,
        },
    }
    ordered = {member: values[member] for member in IDENTITY_MEMBERS}
    return strict_json_snapshot(ordered, path="policy_cycle_consumer.identity_projection")


def policy_cycle_consumer_identity_projection(
    consumer_ids: tuple[str, ...],
    consumer_matrices: tuple[np.ndarray, ...],
    *,
    seed: int = POLICY_CYCLE_SEED,
    rank_tol: float = POLICY_CYCLE_RANK_TOL,
) -> dict[str, Any]:
    """Return the fixed all-nine identity payload for one declared consumer bank."""
    ids, matrices, width = _matrix_snapshots(consumer_ids, consumer_matrices)
    checked_seed, checked_tol = _validate_cycle_constants(seed, rank_tol)
    return _consumer_projection_unchecked(ids, matrices, width, checked_seed, checked_tol)


@dataclass(frozen=True)
class PolicyCycleConsumerSpec:
    """Strict declared consumer maps and the fixed local cycle-reader configuration."""

    consumer_ids: tuple[str, ...]
    consumer_matrices: tuple[np.ndarray, ...]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    seed: int = POLICY_CYCLE_SEED
    rank_tol: float = POLICY_CYCLE_RANK_TOL
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = POLICY_CYCLE_OBSTRUCTION_SCHEMA_VERSION
    memory_width: int = field(init=False)
    identity_binding_digest: str = field(init=False)
    spec_digest: str = field(init=False)

    def __post_init__(self) -> None:
        ids, matrices, width = _matrix_snapshots(self.consumer_ids, self.consumer_matrices)
        seed, rank_tol = _validate_cycle_constants(self.seed, self.rank_tol)
        if (
            type(self.identity_schema_version) is not str
            or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
            or type(self.schema_version) is not int
            or self.schema_version != POLICY_CYCLE_OBSTRUCTION_SCHEMA_VERSION
        ):
            raise ValueError("cycle consumer spec schema mismatch")
        if type(self.identity_payloads) is not dict or type(self.identity_binding) is not dict:
            raise ValueError("cycle consumer identity wires require exact built-in dicts")
        payloads = strict_json_snapshot(
            self.identity_payloads, path="policy_cycle_consumer.identity_payloads"
        )
        binding = strict_json_snapshot(
            self.identity_binding, path="policy_cycle_consumer.identity_binding"
        )
        projection = _consumer_projection_unchecked(ids, matrices, width, seed, rank_tol)
        canonical = canonical_identity_binding(projection)
        if tuple(payloads) != IDENTITY_MEMBERS or not type_exact_equal(payloads, projection):
            raise ValueError("cycle consumer identity projection mismatch")
        if (
            tuple(binding) != IDENTITY_MEMBERS
            or identity_binding_issues(
                binding,
                expected=canonical,
                identity_schema_version=self.identity_schema_version,
            )
            or not type_exact_equal(binding, canonical)
        ):
            raise ValueError("cycle consumer identity binding mismatch")
        object.__setattr__(self, "consumer_ids", ids)
        object.__setattr__(self, "consumer_matrices", matrices)
        object.__setattr__(self, "memory_width", width)
        object.__setattr__(self, "identity_payloads", _freeze_json(payloads))
        object.__setattr__(self, "identity_binding", _freeze_json(binding))
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(binding))
        object.__setattr__(self, "spec_digest", _digest(
            "policy_cycle_consumer_spec", self.semantic_dict()
        ))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "consumer_ids": list(self.consumer_ids),
            "consumer_matrices": [array_wire(matrix) for matrix in self.consumer_matrices],
            "memory_width": self.memory_width,
            "seed": self.seed,
            "rank_tol": self.rank_tol,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "spec_digest": self.spec_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "PolicyCycleConsumerSpec":
        return policy_cycle_consumer_spec_from_mapping(value)


def policy_cycle_consumer_spec_from_mapping(value: Any) -> PolicyCycleConsumerSpec:
    keys = (
        "consumer_ids",
        "consumer_matrices",
        "memory_width",
        "seed",
        "rank_tol",
        "identity_payloads",
        "identity_binding",
        "identity_binding_digest",
        "identity_schema_version",
        "schema_version",
        "spec_digest",
    )
    wire = _exact_mapping(value, keys, name="PolicyCycleConsumerSpec")
    if type(wire["consumer_ids"]) is not list or type(wire["consumer_matrices"]) is not list:
        raise ValueError("PolicyCycleConsumerSpec tuple wire mismatch")
    matrices = tuple(
        array_from_wire(item, dtype=np.float64, ndim=2)
        for item in wire["consumer_matrices"]
    )
    record = PolicyCycleConsumerSpec(
        consumer_ids=tuple(wire["consumer_ids"]),
        consumer_matrices=matrices,
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        seed=wire["seed"],
        rank_tol=wire["rank_tol"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if (
        record.memory_width != wire["memory_width"]
        or record.identity_binding_digest != wire["identity_binding_digest"]
        or record.spec_digest != wire["spec_digest"]
        or not type_exact_equal(record.as_dict(), wire)
    ):
        raise ValueError("PolicyCycleConsumerSpec digest/wire mismatch")
    return record


def _void_wire(value: Void) -> dict[str, Any]:
    if type(value) is not Void or type(value.detail) is not dict:
        raise ValueError("cycle VOID requires the exact typed Void record")
    return {
        "__void__": value.reason,
        "detail": strict_json_snapshot(value.detail, path="policy_cycle.void.detail"),
    }


def _void_from_wire(value: Any) -> Void:
    wire = _exact_mapping(value, ("__void__", "detail"), name="PolicyCycleVoid")
    if type(wire["__void__"]) is not str or type(wire["detail"]) is not dict:
        raise ValueError("PolicyCycleVoid field mismatch")
    return Void(
        wire["__void__"],
        strict_json_snapshot(wire["detail"], path="policy_cycle.void.detail"),
    )


def _quantity_wire(value: Any) -> Any:
    if type(value) is Void:
        return _void_wire(value)
    if type(value) is np.ndarray:
        return array_wire(value)
    if type(value) is int or type(value) is float:
        return value
    raise ValueError(f"unsupported cycle quantity type {type(value).__name__}")


def _silent_modes_wire(value: Any, consumer_ids: tuple[str, ...]) -> Any:
    if type(value) is Void:
        return _void_wire(value)
    if type(value) is not dict or tuple(value) != consumer_ids:
        raise ValueError("cycle silent-mode consumer order mismatch")
    wire: dict[str, Any] = {}
    for consumer_id in consumer_ids:
        mode = value[consumer_id]
        keys = ("silent_dim", "basis", "visible_to", "observability_split")
        if type(mode) is not dict or tuple(mode) != keys:
            raise ValueError("cycle silent-mode wire mismatch")
        if (
            type(mode["silent_dim"]) is not int
            or type(mode["visible_to"]) is not list
            or any(type(item) is not str for item in mode["visible_to"])
            or type(mode["observability_split"]) is not bool
        ):
            raise ValueError("cycle silent-mode field mismatch")
        basis = _snapshot_array(mode["basis"], dtype=np.float64, ndim=2)
        wire[consumer_id] = {
            "silent_dim": mode["silent_dim"],
            "basis": array_wire(basis),
            "visible_to": list(mode["visible_to"]),
            "observability_split": mode["observability_split"],
        }
    return wire


def _consumer_ranks_wire(value: Any, consumer_ids: tuple[str, ...]) -> Any:
    if type(value) is Void:
        return _void_wire(value)
    if type(value) is not dict or tuple(value) != consumer_ids:
        raise ValueError("cycle consumer-rank order mismatch")
    if any(type(value[name]) is not int or value[name] < 0 for name in consumer_ids):
        raise ValueError("cycle consumer ranks require nonnegative built-in integers")
    return {name: value[name] for name in consumer_ids}


def _cycle_residue_wire(
    result: CycleResidue,
    consumer_ids: tuple[str, ...],
) -> dict[str, Any]:
    if type(result) is not CycleResidue:
        raise ValueError("cycle reader returned an unexpected result type")
    for name in ("cycle_basis_dim", "n_vertices", "n_edges", "n_components", "memory_dim"):
        value = getattr(result, name)
        if type(value) is not int or value < 0:
            raise ValueError(f"cycle result {name} must be a nonnegative built-in integer")
    if result.void is None:
        if type(result.R_C) is not np.ndarray:
            raise ValueError("live cycle result requires an exact R_C array")
        void_wire: Any = {"status": "LIVE"}
    else:
        if type(result.void) is not Void:
            raise ValueError("cycle result VOID type mismatch")
        void_wire = _void_wire(result.void)
    wire = {
        "R_C": _quantity_wire(result.R_C),
        "rank": _quantity_wire(result.rank),
        "basis_invariance_residual": _quantity_wire(result.basis_invariance_residual),
        "cycle_basis_dim": result.cycle_basis_dim,
        "per_consumer_rank": _consumer_ranks_wire(result.per_consumer_rank, consumer_ids),
        "silent_modes": _silent_modes_wire(result.silent_modes, consumer_ids),
        "r_alg": _quantity_wire(result.r_alg),
        "potential_fit_residual": _quantity_wire(result.potential_fit_residual),
        "circulation_norm": _quantity_wire(result.circulation_norm),
        "n_vertices": result.n_vertices,
        "n_edges": result.n_edges,
        "n_components": result.n_components,
        "memory_dim": result.memory_dim,
        "void": void_wire,
    }
    return strict_json_snapshot(wire, path="policy_cycle.cycle_residue")


def _decode_quantity(value: Any) -> Any:
    if type(value) is dict and tuple(value) == ("__void__", "detail"):
        return _void_from_wire(value)
    if type(value) is dict and tuple(value) == ("descriptor", "values"):
        return array_from_wire(value)
    return value


def _decode_silent_modes(value: Any) -> Any:
    if type(value) is dict and tuple(value) == ("__void__", "detail"):
        return _void_from_wire(value)
    if type(value) is not dict:
        raise ValueError("stored silent modes are malformed")
    result: dict[str, Any] = {}
    for name, mode in value.items():
        if type(mode) is not dict:
            raise ValueError("stored silent mode is malformed")
        result[name] = {
            "silent_dim": mode["silent_dim"],
            "basis": array_from_wire(mode["basis"], dtype=np.float64, ndim=2),
            "visible_to": list(mode["visible_to"]),
            "observability_split": mode["observability_split"],
        }
    return result


def _deep_recover_parent(parent: Any) -> PolicySufficiencyParents:
    if type(parent) is not PolicySufficiencyParents:
        raise ValueError("cycle obstruction requires exact PolicySufficiencyParents")
    wire = deepcopy(parent.as_dict())
    replay = policy_sufficiency_parents_from_mapping(wire)
    recovered = recover_policy_sufficiency_parents(
        replay.certificate,
        expected_certificate_digest=replay.certificate_digest,
        expected_identity_binding=_thaw_json(replay.identity_binding),
    )
    if isinstance(recovered, PolicyRefusal):
        raise ValueError(f"policy sufficiency parent recovery refused: {recovered.reason}")
    if type(recovered) is not PolicySufficiencyParents:
        raise ValueError("policy sufficiency parent recovery returned an unexpected type")
    if not type_exact_equal(recovered.as_dict(), wire):
        raise ValueError("policy sufficiency parent did not recover byte-for-byte")
    return recovered


def _spec_clone(spec: Any) -> PolicyCycleConsumerSpec:
    if type(spec) is not PolicyCycleConsumerSpec:
        raise ValueError("cycle obstruction requires exact PolicyCycleConsumerSpec")
    return policy_cycle_consumer_spec_from_mapping(deepcopy(spec.as_dict()))


def _obstruction_projection_unchecked(
    parent: PolicySufficiencyParents,
    spec: PolicyCycleConsumerSpec,
) -> dict[str, Any]:
    parent_payloads = _thaw_json(parent.identity_payloads)
    spec_payloads = _thaw_json(spec.identity_payloads)
    graph = {
        "vertices": list(parent.vertices),
        "edges": [[tail, head] for tail, head in parent.edges],
        "increment_descriptor": array_wire(parent.increments)["descriptor"],
    }
    values: dict[str, Any] = {
        "source": {
            "parent": parent_payloads["source"],
            "policy_sufficiency_parent_digest": parent.record_digest,
            "telescope_certificate_digest": parent.certificate_digest,
        },
        "frame": {
            "parent": parent_payloads["frame"],
            "declared_graph": graph,
        },
        "consumer": {
            "parent": parent_payloads["consumer"],
            "cycle_consumer_spec_digest": spec.spec_digest,
            "declared_consumer": spec_payloads["consumer"],
        },
        "committee": {"parent": parent_payloads["committee"]},
        "branch": {"parent": parent_payloads["branch"]},
        "metric": {
            "parent": parent_payloads["metric"],
            "cycle_metric": spec_payloads["metric"],
        },
        "artifact": {
            "parent": parent_payloads["artifact"],
            "policy_sufficiency_parent_digest": parent.record_digest,
            "raw_sufficiency_parent_wire_digest": parent.raw_sufficiency_parent_wire_digest,
            "cycle_consumer_spec_digest": spec.spec_digest,
            "certificate_domain": "policy_cycle_obstruction",
            "schema_version": POLICY_CYCLE_OBSTRUCTION_SCHEMA_VERSION,
        },
        "reference": {"parent": parent_payloads["reference"]},
        "policy": {
            "parent": parent_payloads["policy"],
            "cycle_policy": spec_payloads["policy"],
            "program_digest": parent.certificate.tape.program_digest,
        },
    }
    ordered = {member: values[member] for member in IDENTITY_MEMBERS}
    return strict_json_snapshot(ordered, path="policy_cycle_obstruction.identity_projection")


def policy_cycle_obstruction_identity_projection(
    parent: PolicySufficiencyParents,
    spec: PolicyCycleConsumerSpec,
) -> dict[str, Any]:
    """Return the fixed all-nine identity after direct parent/spec replay."""
    checked_parent = _deep_recover_parent(parent)
    checked_spec = _spec_clone(spec)
    if checked_spec.memory_width != checked_parent.increments.shape[0]:
        raise ValueError("cycle consumer width does not match the recovered increment parent")
    return _obstruction_projection_unchecked(checked_parent, checked_spec)


def _consumer_bank(spec: PolicyCycleConsumerSpec) -> dict[str, np.ndarray]:
    return {
        consumer_id: matrix
        for consumer_id, matrix in zip(spec.consumer_ids, spec.consumer_matrices)
    }


def _certificate_residuals(cycle_wire: Mapping[str, Any]) -> dict[str, Any]:
    return {
        "r_alg": deepcopy(cycle_wire["r_alg"]),
        "r_parent": {
            "policy_sufficiency_parent": 0.0,
            "cycle_consumer_spec": 0.0,
        },
        "r_identity": 0.0,
        "r_time": 0.0,
        "r_policy": 0.0,
        "r_native": {"NA": "pure_array_over_already_read_policy_sufficiency_parent"},
        "r_endpoint": {"NA": "no_intervention"},
    }


@dataclass(frozen=True)
class PolicyCycleObstructionCertificate:
    """Frozen exact P5-B certificate over one recovered finite event graph."""

    parent: PolicySufficiencyParents
    parent_record_digest: str
    parent_certificate_digest: str
    parent_identity_binding_digest: str
    consumer_spec: PolicyCycleConsumerSpec
    consumer_spec_digest: str
    cycle_residue: Mapping[str, Any]
    cycle_residue_digest: str
    parent_recovery_residual: float
    residuals: Mapping[str, Any]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = POLICY_CYCLE_OBSTRUCTION_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    certificate_digest: str = field(init=False)

    def __post_init__(self) -> None:
        parent = _deep_recover_parent(self.parent)
        spec = _spec_clone(self.consumer_spec)
        if (
            not _hex_digest(self.parent_record_digest)
            or self.parent_record_digest != parent.record_digest
            or not _hex_digest(self.parent_certificate_digest)
            or self.parent_certificate_digest != parent.certificate_digest
            or not _hex_digest(self.parent_identity_binding_digest)
            or self.parent_identity_binding_digest != parent.identity_binding_digest
        ):
            raise ValueError("cycle obstruction parent pins mismatch")
        if (
            not _hex_digest(self.consumer_spec_digest)
            or self.consumer_spec_digest != spec.spec_digest
            or spec.memory_width != parent.increments.shape[0]
        ):
            raise ValueError("cycle obstruction consumer spec mismatch")
        if (
            type(self.identity_schema_version) is not str
            or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
            or type(self.schema_version) is not int
            or self.schema_version != POLICY_CYCLE_OBSTRUCTION_SCHEMA_VERSION
        ):
            raise ValueError("cycle obstruction schema mismatch")
        if type(self.cycle_residue) is not dict:
            raise ValueError("cycle obstruction residue requires an exact built-in dict wire")
        supplied_cycle = strict_json_snapshot(
            self.cycle_residue, path="policy_cycle_obstruction.cycle_residue"
        )
        if tuple(supplied_cycle) != _CYCLE_FIELDS:
            raise ValueError("cycle obstruction residue field order mismatch")
        replayed = cycle_residue(
            parent.vertices,
            parent.edges,
            parent.increments,
            consumers=_consumer_bank(spec),
            rank_tol=spec.rank_tol,
            seed=spec.seed,
        )
        replayed_cycle = _cycle_residue_wire(replayed, spec.consumer_ids)
        if not type_exact_equal(supplied_cycle, replayed_cycle):
            raise ValueError("cycle obstruction delegate replay mismatch")
        expected_cycle_digest = _digest("policy_cycle_residue", replayed_cycle)
        if (
            not _hex_digest(self.cycle_residue_digest)
            or self.cycle_residue_digest != expected_cycle_digest
        ):
            raise ValueError("cycle obstruction residue digest mismatch")
        if type(self.parent_recovery_residual) is not float or self.parent_recovery_residual != 0.0:
            raise ValueError("cycle obstruction parent recovery residual must be exact zero")
        if (
            type(self.residuals) is not dict
            or type(self.identity_payloads) is not dict
            or type(self.identity_binding) is not dict
        ):
            raise ValueError("cycle obstruction JSON wires require exact built-in dicts")
        residuals = strict_json_snapshot(
            self.residuals, path="policy_cycle_obstruction.residuals"
        )
        payloads = strict_json_snapshot(
            self.identity_payloads, path="policy_cycle_obstruction.identity_payloads"
        )
        binding = strict_json_snapshot(
            self.identity_binding, path="policy_cycle_obstruction.identity_binding"
        )
        projection = _obstruction_projection_unchecked(parent, spec)
        canonical = canonical_identity_binding(projection)
        if not type_exact_equal(residuals, _certificate_residuals(replayed_cycle)):
            raise ValueError("cycle obstruction residual ownership mismatch")
        if tuple(payloads) != IDENTITY_MEMBERS or not type_exact_equal(payloads, projection):
            raise ValueError("cycle obstruction identity projection mismatch")
        if (
            tuple(binding) != IDENTITY_MEMBERS
            or identity_binding_issues(
                binding,
                expected=canonical,
                identity_schema_version=self.identity_schema_version,
            )
            or not type_exact_equal(binding, canonical)
        ):
            raise ValueError("cycle obstruction identity binding mismatch")
        object.__setattr__(self, "parent", parent)
        object.__setattr__(self, "consumer_spec", spec)
        object.__setattr__(self, "cycle_residue", _freeze_json(replayed_cycle))
        object.__setattr__(self, "residuals", _freeze_json(residuals))
        object.__setattr__(self, "identity_payloads", _freeze_json(payloads))
        object.__setattr__(self, "identity_binding", _freeze_json(binding))
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(binding))
        object.__setattr__(self, "certificate_digest", _digest(
            "policy_cycle_obstruction_certificate", self.semantic_dict()
        ))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "parent": self.parent.as_dict(),
            "parent_record_digest": self.parent_record_digest,
            "parent_certificate_digest": self.parent_certificate_digest,
            "parent_identity_binding_digest": self.parent_identity_binding_digest,
            "consumer_spec": self.consumer_spec.as_dict(),
            "consumer_spec_digest": self.consumer_spec_digest,
            "cycle_residue": _thaw_json(self.cycle_residue),
            "cycle_residue_digest": self.cycle_residue_digest,
            "parent_recovery_residual": self.parent_recovery_residual,
            "residuals": _thaw_json(self.residuals),
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "certificate_digest": self.certificate_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "PolicyCycleObstructionCertificate":
        return policy_cycle_obstruction_certificate_from_mapping(value)

    @property
    def R_C(self) -> Any:
        return _decode_quantity(_thaw_json(self.cycle_residue)["R_C"])

    @property
    def rank(self) -> Any:
        return _decode_quantity(_thaw_json(self.cycle_residue)["rank"])

    @property
    def basis_invariance_residual(self) -> Any:
        return _decode_quantity(
            _thaw_json(self.cycle_residue)["basis_invariance_residual"]
        )

    @property
    def cycle_basis_dim(self) -> int:
        return self.cycle_residue["cycle_basis_dim"]

    @property
    def per_consumer_rank(self) -> Any:
        return _decode_quantity(_thaw_json(self.cycle_residue)["per_consumer_rank"])

    @property
    def silent_modes(self) -> Any:
        return _decode_silent_modes(_thaw_json(self.cycle_residue)["silent_modes"])

    @property
    def r_alg(self) -> Any:
        return _decode_quantity(_thaw_json(self.cycle_residue)["r_alg"])

    @property
    def potential_fit_residual(self) -> Any:
        return _decode_quantity(
            _thaw_json(self.cycle_residue)["potential_fit_residual"]
        )

    @property
    def circulation_norm(self) -> Any:
        return _decode_quantity(_thaw_json(self.cycle_residue)["circulation_norm"])

    @property
    def n_vertices(self) -> int:
        return self.cycle_residue["n_vertices"]

    @property
    def n_edges(self) -> int:
        return self.cycle_residue["n_edges"]

    @property
    def n_components(self) -> int:
        return self.cycle_residue["n_components"]

    @property
    def memory_dim(self) -> int:
        return self.cycle_residue["memory_dim"]

    @property
    def void(self) -> Void | None:
        value = _thaw_json(self.cycle_residue)["void"]
        if type(value) is dict and tuple(value) == ("status",) and value["status"] == "LIVE":
            return None
        return _void_from_wire(value)


def policy_cycle_obstruction_certificate_from_mapping(
    value: Any,
) -> PolicyCycleObstructionCertificate:
    keys = (
        "parent",
        "parent_record_digest",
        "parent_certificate_digest",
        "parent_identity_binding_digest",
        "consumer_spec",
        "consumer_spec_digest",
        "cycle_residue",
        "cycle_residue_digest",
        "parent_recovery_residual",
        "residuals",
        "identity_payloads",
        "identity_binding",
        "identity_binding_digest",
        "identity_schema_version",
        "schema_version",
        "certificate_digest",
    )
    wire = _exact_mapping(value, keys, name="PolicyCycleObstructionCertificate")
    if type(wire["cycle_residue"]) is not dict:
        raise ValueError("PolicyCycleObstructionCertificate cycle residue wire mismatch")
    record = PolicyCycleObstructionCertificate(
        parent=policy_sufficiency_parents_from_mapping(wire["parent"]),
        parent_record_digest=wire["parent_record_digest"],
        parent_certificate_digest=wire["parent_certificate_digest"],
        parent_identity_binding_digest=wire["parent_identity_binding_digest"],
        consumer_spec=policy_cycle_consumer_spec_from_mapping(wire["consumer_spec"]),
        consumer_spec_digest=wire["consumer_spec_digest"],
        cycle_residue=wire["cycle_residue"],
        cycle_residue_digest=wire["cycle_residue_digest"],
        parent_recovery_residual=wire["parent_recovery_residual"],
        residuals=wire["residuals"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if (
        record.identity_binding_digest != wire["identity_binding_digest"]
        or record.certificate_digest != wire["certificate_digest"]
        or not type_exact_equal(record.as_dict(), wire)
    ):
        raise ValueError("PolicyCycleObstructionCertificate digest/wire mismatch")
    return record


def _pre_refusal(
    reason: str,
    stage: str,
    detail: Mapping[str, Any],
    *,
    parent: Any,
    identity_payloads: Any,
    identity_binding: Any,
) -> PolicyRefusal:
    return pre_binding_refusal(
        reason,
        stage,
        detail,
        attempted_identity_payloads=identity_payloads,
        attempted_identity_binding=identity_binding,
        program_digest=_program_digest(parent),
    )


def _pins_match(
    parent: PolicySufficiencyParents,
    spec: PolicyCycleConsumerSpec,
    *,
    expected_parent_record_digest: Any,
    expected_parent_certificate_digest: Any,
    expected_parent_identity_binding: Any,
    expected_consumer_spec_digest: Any,
    expected_consumer_spec_identity_binding: Any,
) -> bool:
    try:
        return (
            _hex_digest(expected_parent_record_digest)
            and expected_parent_record_digest == parent.record_digest
            and _hex_digest(expected_parent_certificate_digest)
            and expected_parent_certificate_digest == parent.certificate_digest
            and type(expected_parent_identity_binding) is dict
            and not identity_binding_issues(
                expected_parent_identity_binding,
                expected=_thaw_json(parent.identity_binding),
            )
            and type_exact_equal(
                expected_parent_identity_binding, _thaw_json(parent.identity_binding)
            )
            and _hex_digest(expected_consumer_spec_digest)
            and expected_consumer_spec_digest == spec.spec_digest
            and type(expected_consumer_spec_identity_binding) is dict
            and not identity_binding_issues(
                expected_consumer_spec_identity_binding,
                expected=_thaw_json(spec.identity_binding),
            )
            and type_exact_equal(
                expected_consumer_spec_identity_binding, _thaw_json(spec.identity_binding)
            )
        )
    except Exception:
        return False


def compile_policy_cycle_obstruction(
    parent: PolicySufficiencyParents,
    consumer_spec: PolicyCycleConsumerSpec,
    *,
    expected_parent_record_digest: str,
    expected_parent_certificate_digest: str,
    expected_parent_identity_binding: Mapping[str, Any],
    expected_consumer_spec_digest: str,
    expected_consumer_spec_identity_binding: Mapping[str, Any],
    identity_payloads: Mapping[str, Any],
    expected_identity_binding: Mapping[str, Any],
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
    expected_certificate_digest: str | None = None,
) -> PolicyCycleObstructionCertificate | PolicyRefusal:
    """Compile the exact P5-B relation without executing any parent policy program."""
    if type(parent) is not PolicySufficiencyParents or type(consumer_spec) is not PolicyCycleConsumerSpec:
        return _pre_refusal(
            "strict_wire_mismatch",
            "policy_cycle_obstruction.contract",
            {},
            parent=parent,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    try:
        parent_clone = _deep_recover_parent(parent)
        spec_clone = _spec_clone(consumer_spec)
    except Exception as exc:
        return _pre_refusal(
            "parent_recovery_mismatch",
            "policy_cycle_obstruction.parent_replay",
            {"error": type(exc).__name__},
            parent=parent,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    if not _pins_match(
        parent_clone,
        spec_clone,
        expected_parent_record_digest=expected_parent_record_digest,
        expected_parent_certificate_digest=expected_parent_certificate_digest,
        expected_parent_identity_binding=expected_parent_identity_binding,
        expected_consumer_spec_digest=expected_consumer_spec_digest,
        expected_consumer_spec_identity_binding=expected_consumer_spec_identity_binding,
    ):
        return _pre_refusal(
            "parent_digest_mismatch",
            "policy_cycle_obstruction.detached_pins",
            {},
            parent=parent_clone,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    if spec_clone.memory_width != parent_clone.increments.shape[0]:
        return _pre_refusal(
            "projection_contract_mismatch",
            "policy_cycle_obstruction.consumer_width",
            {
                "consumer_width": spec_clone.memory_width,
                "increment_width": int(parent_clone.increments.shape[0]),
            },
            parent=parent_clone,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    if type(identity_schema_version) is not str or identity_schema_version != IDENTITY_SCHEMA_VERSION:
        return _pre_refusal(
            "identity_schema_mismatch",
            "policy_cycle_obstruction.identity_schema",
            {"expected": IDENTITY_SCHEMA_VERSION},
            parent=parent_clone,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    try:
        projection = _obstruction_projection_unchecked(parent_clone, spec_clone)
        if type(identity_payloads) is not dict or type(expected_identity_binding) is not dict:
            raise ValueError("identity wires")
        payloads = strict_json_snapshot(
            identity_payloads, path="policy_cycle_obstruction.identity_payloads"
        )
        binding = strict_json_snapshot(
            expected_identity_binding,
            path="policy_cycle_obstruction.expected_identity_binding",
        )
        canonical = canonical_identity_binding(projection)
    except Exception as exc:
        return _pre_refusal(
            "invalid_identity_binding",
            "policy_cycle_obstruction.identity",
            {"error": type(exc).__name__},
            parent=parent_clone,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    if (
        tuple(payloads) != IDENTITY_MEMBERS
        or tuple(binding) != IDENTITY_MEMBERS
        or not type_exact_equal(payloads, projection)
        or identity_binding_issues(
            binding, expected=canonical, identity_schema_version=identity_schema_version
        )
        or not type_exact_equal(binding, canonical)
    ):
        return _pre_refusal(
            "identity_binding_mismatch",
            "policy_cycle_obstruction.identity",
            {},
            parent=parent_clone,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    try:
        result = cycle_residue(
            parent_clone.vertices,
            parent_clone.edges,
            parent_clone.increments,
            consumers=_consumer_bank(spec_clone),
            rank_tol=spec_clone.rank_tol,
            seed=spec_clone.seed,
        )
        cycle_wire = _cycle_residue_wire(result, spec_clone.consumer_ids)
        cycle_digest = _digest("policy_cycle_residue", cycle_wire)
        certificate = PolicyCycleObstructionCertificate(
            parent=parent_clone,
            parent_record_digest=parent_clone.record_digest,
            parent_certificate_digest=parent_clone.certificate_digest,
            parent_identity_binding_digest=parent_clone.identity_binding_digest,
            consumer_spec=spec_clone,
            consumer_spec_digest=spec_clone.spec_digest,
            cycle_residue=cycle_wire,
            cycle_residue_digest=cycle_digest,
            parent_recovery_residual=0.0,
            residuals=_certificate_residuals(cycle_wire),
            identity_payloads=payloads,
            identity_binding=binding,
            identity_schema_version=identity_schema_version,
        )
    except Exception as exc:
        return post_binding_refusal(
            "projection_contract_mismatch",
            "policy_cycle_obstruction.delegate",
            {"error": type(exc).__name__},
            program_digest=parent_clone.certificate.tape.program_digest,
            identity_binding=binding,
        )
    if expected_certificate_digest is not None and (
        not _hex_digest(expected_certificate_digest)
        or expected_certificate_digest != certificate.certificate_digest
    ):
        return post_binding_refusal(
            "record_digest_mismatch",
            "policy_cycle_obstruction.output",
            {
                "expected": _attempt_value(expected_certificate_digest),
                "actual": certificate.certificate_digest,
            },
            program_digest=parent_clone.certificate.tape.program_digest,
            identity_binding=binding,
        )
    return certificate


def validate_policy_cycle_obstruction(
    certificate: PolicyCycleObstructionCertificate,
    *,
    expected_parent_record_digest: str,
    expected_parent_certificate_digest: str,
    expected_parent_identity_binding: Mapping[str, Any],
    expected_consumer_spec_digest: str,
    expected_consumer_spec_identity_binding: Mapping[str, Any],
    expected_identity_binding: Mapping[str, Any],
    expected_certificate_digest: str | None = None,
) -> tuple[str, ...]:
    """Deeply replay a P5-B certificate against every detached parent and identity pin."""
    if type(certificate) is not PolicyCycleObstructionCertificate:
        return ("CERTIFICATE_TYPE",)
    try:
        wire = certificate.as_dict()
    except Exception:
        return ("CERTIFICATE_WIRE",)
    rebuilt = compile_policy_cycle_obstruction(
        certificate.parent,
        certificate.consumer_spec,
        expected_parent_record_digest=expected_parent_record_digest,
        expected_parent_certificate_digest=expected_parent_certificate_digest,
        expected_parent_identity_binding=expected_parent_identity_binding,
        expected_consumer_spec_digest=expected_consumer_spec_digest,
        expected_consumer_spec_identity_binding=expected_consumer_spec_identity_binding,
        identity_payloads=_thaw_json(certificate.identity_payloads),
        expected_identity_binding=expected_identity_binding,
        identity_schema_version=certificate.identity_schema_version,
        expected_certificate_digest=expected_certificate_digest,
    )
    if isinstance(rebuilt, PolicyRefusal):
        return (f"RECOMPILE_{rebuilt.reason.upper()}",)
    issues: list[str] = []
    if not type_exact_equal(rebuilt.as_dict(), wire):
        issues.append("CERTIFICATE_RECOMPOSITION")
    try:
        replay = policy_cycle_obstruction_certificate_from_mapping(deepcopy(wire))
        if not type_exact_equal(replay.as_dict(), wire):
            issues.append("STRICT_WIRE")
    except Exception:
        issues.append("STRICT_WIRE")
    return tuple(dict.fromkeys(issues))


def recover_policy_sufficiency_parent(
    certificate: PolicyCycleObstructionCertificate,
    *,
    expected_certificate_digest: str,
    expected_identity_binding: Mapping[str, Any],
) -> PolicySufficiencyParents | PolicyRefusal:
    """Recover the complete exact P2 sufficiency parent from one validated P5-B certificate."""
    if type(certificate) is not PolicyCycleObstructionCertificate:
        return pre_binding_refusal(
            "strict_wire_mismatch",
            "recover_policy_sufficiency_parent.contract",
            {},
            attempted_identity_binding=expected_identity_binding,
        )
    if (
        not _hex_digest(expected_certificate_digest)
        or expected_certificate_digest != certificate.certificate_digest
    ):
        return _pre_refusal(
            "parent_digest_mismatch",
            "recover_policy_sufficiency_parent.certificate_pin",
            {},
            parent=certificate.parent,
            identity_payloads=certificate.identity_payloads,
            identity_binding=expected_identity_binding,
        )
    try:
        expected = _thaw_json(certificate.identity_binding)
        identity_ok = (
            type(expected_identity_binding) is dict
            and not identity_binding_issues(expected_identity_binding, expected=expected)
            and type_exact_equal(expected_identity_binding, expected)
        )
    except Exception:
        identity_ok = False
    if not identity_ok:
        return _pre_refusal(
            "identity_binding_mismatch",
            "recover_policy_sufficiency_parent.identity",
            {},
            parent=certificate.parent,
            identity_payloads=certificate.identity_payloads,
            identity_binding=expected_identity_binding,
        )
    issues = validate_policy_cycle_obstruction(
        certificate,
        expected_parent_record_digest=certificate.parent_record_digest,
        expected_parent_certificate_digest=certificate.parent_certificate_digest,
        expected_parent_identity_binding=_thaw_json(certificate.parent.identity_binding),
        expected_consumer_spec_digest=certificate.consumer_spec_digest,
        expected_consumer_spec_identity_binding=_thaw_json(
            certificate.consumer_spec.identity_binding
        ),
        expected_identity_binding=expected_identity_binding,
        expected_certificate_digest=expected_certificate_digest,
    )
    if issues:
        return post_binding_refusal(
            "parent_recovery_mismatch",
            "recover_policy_sufficiency_parent.certificate_replay",
            {"issues": list(issues)},
            program_digest=certificate.parent.certificate.tape.program_digest,
            identity_binding=expected_identity_binding,
        )
    try:
        return _deep_recover_parent(certificate.parent)
    except Exception as exc:
        return post_binding_refusal(
            "parent_recovery_mismatch",
            "recover_policy_sufficiency_parent.recovery",
            {"error": type(exc).__name__},
            program_digest=certificate.parent.certificate.tape.program_digest,
            identity_binding=expected_identity_binding,
        )

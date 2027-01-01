"""Strict immutable wires for the finite constructed class atlas.

The records in this module are deliberately data-only.  They retain already-read
P1--P5 and terminal certificates, exact occurrence tables, detached parent pins,
and all nine FM.767 identity coordinates.  No record accepts a model, backend,
forward route, callback, or random source.
"""
from __future__ import annotations

from collections import Counter
from copy import deepcopy
from dataclasses import dataclass, field
from typing import Any, Callable, Mapping

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..policy.boundary import (
    FinitePolicyBoundarySpec,
    PhysicalReachabilityRecord,
    PolicyBoundaryCertificate,
    physical_reachability_from_mapping,
    policy_boundary_from_mapping,
    policy_boundary_spec_from_mapping,
)
from ..policy.cycle_obstruction import (
    PolicyCycleObstructionCertificate,
    policy_cycle_obstruction_certificate_from_mapping,
)
from ..policy.future_state import (
    ConstructedFutureQuotientCertificate,
    constructed_future_quotient_certificate_from_mapping,
)
from ..policy.schema import (
    _freeze_json,
    _thaw_json,
    strict_json_snapshot,
    type_exact_equal,
)
from ..policy.terminal_join import (
    TerminalPolicyJoinCertificate,
    terminal_policy_join_from_mapping,
)
from ..protocol.manifest import HASH_RE, manifest_digest
from ..terminal.schema import (
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)
from ..terminal.structural import FiniteTerminalCertificate


CONSTRUCTED_ATLAS_SCHEMA_VERSION = 1
ATLAS_FAMILY_ORDER = (
    "CERT-TERMINAL",
    "CERT-SOURCE",
    "CERT-SELECTOR",
    "CERT-STATE",
)
ATLAS_FAMILY_RANKS = (4, 4, 4, 4)
FULL_PROGRAM_EVENT_RULE = "FULL_PROGRAM_CANDIDATE_ORDER"
EXACT_FUTURE_RULE = "EXACT_SCORE_FUTURE_REFINEMENT"
SEPARATE_CYCLE_RULE = "SEPARATE_FM507_OBSTRUCTION"

_BOUNDARY_ENTRY_KEYS = (
    "row_id",
    "population_id",
    "local_row",
    "future_certificate_digest",
    "join_digest",
    "tape_digest",
    "boundary_certificate_digest",
    "physical_digest",
    "boundary_spec_digest",
    "step_digest",
    "event_order",
    "physical_mask",
    "eligible_mask",
    "policy_reachable_mask",
    "boundary_owner_event_ids",
    "boundary_selected_event_id",
    "realized_selected_event_id",
)
_TERMINAL_ENTRY_KEYS = (
    "occurrence_id",
    "occurrence_kind",
    "network_case_id",
    "population_id",
    "row_id",
    "terminal_digest",
    "join_digest",
    "step_digest",
)
_SOURCE_ENTRY_KEYS = (
    "row_id",
    "population_id",
    "local_row",
    "tape_digest",
    "source_digest",
    "source",
    "consumed_slice_digests",
    "schedule",
    "resolution_digest",
    "resolution_status",
    "resolution_tau_star",
    "resolution_owner_event_keys",
    "resolution_outcomes",
    "time_path",
    "cursor_path",
)
_RESOLUTION_OUTCOME_KEYS = ("event_key", "tau", "status")
_SELECTOR_ENTRY_KEYS = (
    "row_id",
    "population_id",
    "local_row",
    "boundary_certificate_digest",
    "realized_first_event_id",
    "boundary_owner_event_ids",
    "boundary_selected_event_id",
    "steps",
)
_SELECTOR_STEP_KEYS = (
    "step_index",
    "step_digest",
    "selected_event_id",
    "pre_time",
    "post_time",
    "tape_start",
    "tape_end",
    "transition_digest",
    "transition_pre_state_digest",
    "transition_post_state_digest",
    "guard_digest",
    "guard_disposition",
    "guard_evaluated_clause_ids",
    "guard_matching_clause_ids",
    "guard_owner_clause_ids",
    "guard_route",
    "disposition",
)
_STATE_ENTRY_KEYS = (
    "population_id",
    "row_order",
    "future_certificate_digest",
    "score_quotient_digest",
    "qualified_score_keys",
    "qualified_future_keys",
    "base_future_residual",
    "refined_future_residual",
)
_QUALIFIED_KEY_KEYS = ("population_id", "local_key")
_FIBER_RESIDUAL_SUMMARY_KEYS = (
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
_CYCLE_ENTRY_KEYS = (
    "cycle_case_id",
    "certificate_digest",
    "parent_record_digest",
    "parent_certificate_digest",
    "consumer_spec_digest",
    "cycle_residue",
    "residuals",
)
_FORWARD_INCIDENCE_KEYS = (
    "family_order",
    "family_ranks",
    "network_order",
    "population_order",
    "row_order",
    "rows",
)
_FORWARD_ROW_KEYS = (
    "row_id",
    "population_id",
    "local_row",
    "terminal_entry_index",
    "source_entry_index",
    "selector_entry_index",
    "state_entry_index",
    "terminal_digest",
    "join_digest",
    "tape_digest",
    "boundary_certificate_digest",
)
_REVERSE_INDEX_KEYS = (
    "family_occurrences",
    "population_rows",
    "score_fibers",
    "future_fibers",
    "terminal_digest_to_occurrences",
    "join_digest_to_occurrences",
    "tape_digest_to_rows",
    "boundary_digest_to_rows",
)
_FAMILY_OCCURRENCE_KEYS = ("family_id", "rank", "occurrence_ids")
_POPULATION_ROWS_KEYS = ("population_id", "row_ids")
_FIBER_KEYS = ("population_id", "local_key", "row_ids")
_TERMINAL_DIGEST_OCCURRENCE_KEYS = ("terminal_digest", "occurrence_ids")
_JOIN_DIGEST_OCCURRENCE_KEYS = ("join_digest", "occurrence_ids")
_TAPE_DIGEST_ROW_KEYS = ("tape_digest", "row_ids")
_BOUNDARY_DIGEST_ROW_KEYS = ("boundary_certificate_digest", "row_ids")

_PIN_TYPE_ORDER = (
    "FiniteTerminalCertificate",
    "FiniteTerminalCertificate",
    "TerminalPolicyJoinCertificate",
    "TerminalPolicyJoinCertificate",
    "ConstructedFutureQuotientCertificate",
    "ConstructedFutureQuotientCertificate",
    "ConstructedBoundaryInputPopulation",
    * (("PolicyBoundaryCertificate",) * 16),
    "PolicyCycleObstructionCertificate",
    "PolicyCycleObstructionCertificate",
    "PolicyCycleObstructionCertificate",
)

__all__ = [
    "CONSTRUCTED_ATLAS_SCHEMA_VERSION",
    "ATLAS_FAMILY_ORDER",
    "ATLAS_FAMILY_RANKS",
    "FULL_PROGRAM_EVENT_RULE",
    "EXACT_FUTURE_RULE",
    "SEPARATE_CYCLE_RULE",
    "AtlasParentPin",
    "ConstructedAtlasSpec",
    "ConstructedBoundaryInputPopulation",
    "ConstructedBoundaryCertificatePopulation",
    "ConstructedAtlasCore",
    "ConstructedAtlasCertificate",
    "ConstructedAtlasRefusal",
    "atlas_parent_pin_from_mapping",
    "constructed_atlas_spec_from_mapping",
    "constructed_boundary_input_population_from_mapping",
    "constructed_boundary_certificate_population_from_mapping",
    "constructed_atlas_core_from_mapping",
    "constructed_atlas_certificate_from_mapping",
    "constructed_atlas_refusal_from_mapping",
]


def _hex(value: Any) -> bool:
    return type(value) is str and HASH_RE.fullmatch(value) is not None


def _identifier(name: str, value: Any) -> str:
    if type(value) is not str or not value or value.strip() != value:
        raise ValueError(f"{name} requires a nonempty canonical built-in string")
    return value


def _string_tuple(name: str, value: Any, *, nonempty: bool = True) -> tuple[str, ...]:
    if (
        type(value) is not tuple
        or (nonempty and not value)
        or any(type(item) is not str or not item or item.strip() != item for item in value)
        or len(set(value)) != len(value)
    ):
        raise ValueError(f"{name} requires a duplicate-free exact string tuple")
    return tuple(value)


def _strict_dict(name: str, value: Any) -> dict[str, Any]:
    if type(value) is not dict or any(type(key) is not str for key in value):
        raise ValueError(f"{name} requires an exact string-keyed built-in dict")
    return strict_json_snapshot(value, path=name)


def _contains_numerical_leaf(value: Any) -> bool:
    """Return true for live int/float leaves; bool is a distinct allowed status type."""
    if type(value) in {int, float}:
        return True
    if type(value) is dict:
        return any(_contains_numerical_leaf(item) for item in value.values())
    if type(value) is list:
        return any(_contains_numerical_leaf(item) for item in value)
    return False


def _exact_ordered_keys(name: str, value: Any, keys: tuple[str, ...]) -> None:
    if type(value) is not dict or tuple(value) != keys:
        raise ValueError(f"{name} exact field/order mismatch")


def _exact_mapping_list(
    name: str,
    value: Any,
    keys: tuple[str, ...],
    *,
    count: int | None = None,
) -> None:
    if type(value) is not list or (count is not None and len(value) != count):
        raise ValueError(f"{name} requires an exact mapping list")
    for index, item in enumerate(value):
        _exact_ordered_keys(f"{name}[{index}]", item, keys)


def _source_entry_shape(name: str, value: dict[str, Any]) -> None:
    _exact_mapping_list(
        f"{name}.resolution_outcomes",
        value["resolution_outcomes"],
        _RESOLUTION_OUTCOME_KEYS,
    )


def _selector_entry_shape(name: str, value: dict[str, Any]) -> None:
    _exact_mapping_list(f"{name}.steps", value["steps"], _SELECTOR_STEP_KEYS)
    for index, step in enumerate(value["steps"]):
        route = step["guard_route"]
        route_name = f"{name}.steps[{index}].guard_route"
        if type(route) is not dict or tuple(route) not in (("NA",), ("BOUND",)):
            raise ValueError(f"{route_name} requires exact NA or BOUND shape")
        if tuple(route) == ("NA",):
            if route["NA"] != "continue_has_no_route_target":
                raise ValueError(f"{route_name} NA reason mismatch")
        elif type(route["BOUND"]) is not str or not route["BOUND"]:
            raise ValueError(f"{route_name} BOUND target mismatch")


def _state_entry_shape(name: str, value: dict[str, Any]) -> None:
    _exact_mapping_list(
        f"{name}.qualified_score_keys",
        value["qualified_score_keys"],
        _QUALIFIED_KEY_KEYS,
    )
    _exact_mapping_list(
        f"{name}.qualified_future_keys",
        value["qualified_future_keys"],
        _QUALIFIED_KEY_KEYS,
    )
    _exact_ordered_keys(
        f"{name}.base_future_residual",
        value["base_future_residual"],
        _FIBER_RESIDUAL_SUMMARY_KEYS,
    )
    _exact_ordered_keys(
        f"{name}.refined_future_residual",
        value["refined_future_residual"],
        _FIBER_RESIDUAL_SUMMARY_KEYS,
    )


def _forward_incidence_shape(value: dict[str, Any]) -> None:
    _exact_ordered_keys(
        "constructed_atlas_core.forward_incidence",
        value,
        _FORWARD_INCIDENCE_KEYS,
    )
    _exact_mapping_list(
        "constructed_atlas_core.forward_incidence.rows",
        value["rows"],
        _FORWARD_ROW_KEYS,
        count=16,
    )


def _reverse_indexes_shape(value: dict[str, Any]) -> None:
    name = "constructed_atlas_core.reverse_indexes"
    _exact_ordered_keys(name, value, _REVERSE_INDEX_KEYS)
    for field, keys, count in (
        ("family_occurrences", _FAMILY_OCCURRENCE_KEYS, 4),
        ("population_rows", _POPULATION_ROWS_KEYS, 2),
        ("score_fibers", _FIBER_KEYS, None),
        ("future_fibers", _FIBER_KEYS, None),
        ("terminal_digest_to_occurrences", _TERMINAL_DIGEST_OCCURRENCE_KEYS, 18),
        ("join_digest_to_occurrences", _JOIN_DIGEST_OCCURRENCE_KEYS, 18),
        ("tape_digest_to_rows", _TAPE_DIGEST_ROW_KEYS, 16),
        ("boundary_digest_to_rows", _BOUNDARY_DIGEST_ROW_KEYS, 16),
    ):
        _exact_mapping_list(f"{name}.{field}", value[field], keys, count=count)


def _strict_mapping_tuple(
    name: str,
    value: Any,
    *,
    count: int | None = None,
    keys: tuple[str, ...] | None = None,
    shape: Callable[[str, dict[str, Any]], None] | None = None,
) -> tuple[Mapping[str, Any], ...]:
    if type(value) is not tuple or (count is not None and len(value) != count):
        raise ValueError(f"{name} requires an exact tuple")
    result: list[Mapping[str, Any]] = []
    for index, item in enumerate(value):
        path = f"{name}[{index}]"
        wire = _strict_dict(path, item)
        if keys is not None:
            _exact_ordered_keys(path, wire, keys)
        if shape is not None:
            shape(path, wire)
        result.append(_freeze_json(wire))
    return tuple(result)


def _schema_version(name: str, value: Any) -> None:
    """Preflight one exact atlas schema scalar before retained-parent replay."""
    if type(value) is not int or value != CONSTRUCTED_ATLAS_SCHEMA_VERSION:
        raise ValueError(f"{name} schema mismatch")


def _identity_wire_shape(
    payloads: Any,
    binding: Any,
    *,
    path: str,
    identity_schema_version: Any,
) -> None:
    """Check strict identity wire shape; bind it only after parent replay."""
    if (
        type(identity_schema_version) is not str
        or identity_schema_version != IDENTITY_SCHEMA_VERSION
    ):
        raise ValueError(f"{path} identity schema mismatch")
    if type(payloads) is not dict or any(type(key) is not str for key in payloads):
        raise ValueError(
            f"{path}.identity_payloads requires an exact string-keyed built-in dict"
        )
    if type(binding) is not dict or any(type(key) is not str for key in binding):
        raise ValueError(
            f"{path}.identity_binding requires an exact string-keyed built-in dict"
        )
    if tuple(payloads) != IDENTITY_MEMBERS or tuple(binding) != IDENTITY_MEMBERS:
        raise ValueError(f"{path} identity member/order mismatch")
    # Strict JSON membership is a step-1 wire fact.  Canonical projection and
    # binding remain deliberately deferred to ``_identity`` after parent replay.
    strict_json_snapshot(payloads, path=f"{path}.identity_payloads")
    strict_json_snapshot(binding, path=f"{path}.identity_binding")


def _boundary_input_owned_shape(
    row_order: Any,
    physicals: Any,
    specs: Any,
) -> tuple[str, ...]:
    """Preflight the boundary-input row and parent-container cardinalities."""
    rows = _string_tuple("boundary input row_order", row_order)
    if len(rows) != 16:
        raise ValueError("boundary input population requires exactly sixteen rows")
    if (
        type(physicals) is not tuple
        or type(specs) is not tuple
        or len(physicals) != len(rows)
        or len(specs) != len(rows)
    ):
        raise ValueError("boundary input parent roster cardinality mismatch")
    return rows


def _boundary_population_owned_shape(
    row_order: Any,
    entries: Any,
) -> tuple[tuple[str, ...], tuple[Mapping[str, Any], ...]]:
    """Validate the boundary population's own row/entry wire before parents."""
    rows = _string_tuple("boundary population row_order", row_order)
    owned_entries = _strict_mapping_tuple(
        "boundary_population.entries",
        entries,
        count=len(rows),
        keys=_BOUNDARY_ENTRY_KEYS,
    )
    return rows, owned_entries


def _core_owned_shape(
    network_witnesses: Any,
    terminal_entries: Any,
    source_entries: Any,
    selector_entries: Any,
    state_entries: Any,
    forward_incidence: Any,
    reverse_indexes: Any,
) -> tuple[
    tuple[Mapping[str, Any], ...],
    tuple[Mapping[str, Any], ...],
    tuple[Mapping[str, Any], ...],
    tuple[Mapping[str, Any], ...],
    tuple[Mapping[str, Any], ...],
    dict[str, Any],
    dict[str, Any],
]:
    """Validate only P6-owned core containers and key order before parents."""
    witnesses = _strict_mapping_tuple(
        "constructed_atlas_core.network_witnesses",
        network_witnesses,
        count=2,
    )
    terminals = _strict_mapping_tuple(
        "constructed_atlas_core.terminal_entries",
        terminal_entries,
        count=18,
        keys=_TERMINAL_ENTRY_KEYS,
    )
    sources = _strict_mapping_tuple(
        "constructed_atlas_core.source_entries",
        source_entries,
        count=16,
        keys=_SOURCE_ENTRY_KEYS,
        shape=_source_entry_shape,
    )
    selectors = _strict_mapping_tuple(
        "constructed_atlas_core.selector_entries",
        selector_entries,
        count=16,
        keys=_SELECTOR_ENTRY_KEYS,
        shape=_selector_entry_shape,
    )
    states = _strict_mapping_tuple(
        "constructed_atlas_core.state_entries",
        state_entries,
        count=2,
        keys=_STATE_ENTRY_KEYS,
        shape=_state_entry_shape,
    )
    forward = _strict_dict(
        "constructed_atlas_core.forward_incidence", forward_incidence
    )
    reverse = _strict_dict(
        "constructed_atlas_core.reverse_indexes", reverse_indexes
    )
    _forward_incidence_shape(forward)
    _reverse_indexes_shape(reverse)
    return witnesses, terminals, sources, selectors, states, forward, reverse


def _cycle_section_owned_shape(
    cycle_entries: Any,
) -> tuple[Mapping[str, Any], ...]:
    """Validate the final certificate's own cycle-entry wire before parents."""
    return _strict_mapping_tuple(
        "constructed_atlas.cycle_entries",
        cycle_entries,
        count=3,
        keys=_CYCLE_ENTRY_KEYS,
    )


def _identity(
    payloads_value: Any,
    binding_value: Any,
    *,
    path: str,
    identity_schema_version: Any,
) -> tuple[Mapping[str, Any], Mapping[str, Any]]:
    if identity_schema_version != IDENTITY_SCHEMA_VERSION or type(identity_schema_version) is not str:
        raise ValueError(f"{path} identity schema mismatch")
    payloads = _strict_dict(f"{path}.identity_payloads", payloads_value)
    binding = _strict_dict(f"{path}.identity_binding", binding_value)
    if tuple(payloads) != IDENTITY_MEMBERS or tuple(binding) != IDENTITY_MEMBERS:
        raise ValueError(f"{path} identity member/order mismatch")
    canonical = canonical_identity_binding(payloads)
    if (
        identity_binding_issues(
            binding,
            expected=canonical,
            identity_schema_version=identity_schema_version,
        )
        or not type_exact_equal(binding, canonical)
    ):
        raise ValueError(f"{path} identity binding mismatch")
    return _freeze_json(payloads), _freeze_json(binding)


def _digest(tag: str, payload: Mapping[str, Any]) -> str:
    return manifest_digest({tag: payload, "schema_version": CONSTRUCTED_ATLAS_SCHEMA_VERSION})


def _exact_mapping(value: Any, keys: tuple[str, ...], *, name: str) -> dict[str, Any]:
    _exact_ordered_keys(name, value, keys)
    return deepcopy(value)


def _clone_terminal(value: Any) -> FiniteTerminalCertificate:
    if type(value) is not FiniteTerminalCertificate:
        raise ValueError("terminal parent type mismatch")
    return FiniteTerminalCertificate.from_mapping(value.as_dict())


def _clone_join(value: Any) -> TerminalPolicyJoinCertificate:
    if type(value) is not TerminalPolicyJoinCertificate:
        raise ValueError("terminal-policy join type mismatch")
    return terminal_policy_join_from_mapping(value.as_dict())


def _clone_future(value: Any) -> ConstructedFutureQuotientCertificate:
    if type(value) is not ConstructedFutureQuotientCertificate:
        raise ValueError("constructed-future parent type mismatch")
    return constructed_future_quotient_certificate_from_mapping(value.as_dict())


def _clone_physical(value: Any) -> PhysicalReachabilityRecord:
    if type(value) is not PhysicalReachabilityRecord:
        raise ValueError("physical parent type mismatch")
    return physical_reachability_from_mapping(value.as_dict())


def _clone_boundary_spec(value: Any) -> FinitePolicyBoundarySpec:
    if type(value) is not FinitePolicyBoundarySpec:
        raise ValueError("boundary spec type mismatch")
    return policy_boundary_spec_from_mapping(value.as_dict())


def _clone_boundary(value: Any) -> PolicyBoundaryCertificate:
    if type(value) is not PolicyBoundaryCertificate:
        raise ValueError("policy-boundary certificate type mismatch")
    return policy_boundary_from_mapping(value.as_dict())


def _clone_cycle(value: Any) -> PolicyCycleObstructionCertificate:
    if type(value) is not PolicyCycleObstructionCertificate:
        raise ValueError("cycle certificate type mismatch")
    return policy_cycle_obstruction_certificate_from_mapping(value.as_dict())


@dataclass(frozen=True)
class AtlasParentPin:
    parent_id: str
    record_type: str
    record_digest: str
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    pin_digest: str = field(init=False)

    def __post_init__(self) -> None:
        parent_id = _identifier("parent_id", self.parent_id)
        if type(self.record_type) is not str or self.record_type not in set(_PIN_TYPE_ORDER):
            raise ValueError("atlas parent record type mismatch")
        if not _hex(self.record_digest):
            raise ValueError("atlas parent record digest mismatch")
        if type(self.schema_version) is not int or self.schema_version != CONSTRUCTED_ATLAS_SCHEMA_VERSION:
            raise ValueError("atlas parent pin schema mismatch")
        # A pin binds identity, not its underlying payload.  Validate the exact member wire and
        # member digests without pretending that the absent payload is available here.
        if type(self.identity_binding) is not dict:
            raise ValueError("atlas parent identity binding requires an exact dict")
        binding = _strict_dict("atlas_parent_pin.identity_binding", self.identity_binding)
        if tuple(binding) != IDENTITY_MEMBERS or identity_binding_issues(
            binding, identity_schema_version=self.identity_schema_version
        ):
            raise ValueError("atlas parent identity binding mismatch")
        object.__setattr__(self, "parent_id", parent_id)
        object.__setattr__(self, "identity_binding", _freeze_json(binding))
        binding_digest = identity_binding_digest(binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        object.__setattr__(self, "pin_digest", _digest("atlas_parent_pin", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "parent_id": self.parent_id,
            "record_type": self.record_type,
            "record_digest": self.record_digest,
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
            "identity_binding_digest": self.identity_binding_digest,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "pin_digest": self.pin_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "AtlasParentPin":
        return atlas_parent_pin_from_mapping(value)


def atlas_parent_pin_from_mapping(value: Any) -> AtlasParentPin:
    keys = (
        "parent_id", "record_type", "record_digest", "identity_binding",
        "identity_schema_version", "schema_version", "identity_binding_digest", "pin_digest",
    )
    wire = _exact_mapping(value, keys, name="AtlasParentPin")
    record = AtlasParentPin(
        wire["parent_id"], wire["record_type"], wire["record_digest"],
        wire["identity_binding"], wire["identity_schema_version"], wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("AtlasParentPin digest/wire mismatch")
    return record


@dataclass(frozen=True)
class ConstructedAtlasSpec:
    atlas_id: str
    class_id: str
    family_order: tuple[str, ...]
    family_ranks: tuple[int, ...]
    terminal_exemplar_order: tuple[str, ...]
    population_order: tuple[str, ...]
    boundary_row_order: tuple[str, ...]
    cycle_case_order: tuple[str, ...]
    parent_pins: tuple[AtlasParentPin, ...]
    event_roster_rule: str = FULL_PROGRAM_EVENT_RULE
    future_rule: str = EXACT_FUTURE_RULE
    cycle_rule: str = SEPARATE_CYCLE_RULE
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_SCHEMA_VERSION
    spec_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _identifier("atlas_id", self.atlas_id)
        if self.class_id != "C0" or type(self.class_id) is not str:
            raise ValueError("constructed atlas class must be exactly C0")
        family_order = _string_tuple("family_order", self.family_order)
        if family_order != ATLAS_FAMILY_ORDER:
            raise ValueError("constructed atlas family order mismatch")
        if (
            type(self.family_ranks) is not tuple
            or any(type(rank) is not int for rank in self.family_ranks)
            or self.family_ranks != ATLAS_FAMILY_RANKS
        ):
            raise ValueError("constructed atlas family ranks mismatch")
        terminal_order = _string_tuple("terminal_exemplar_order", self.terminal_exemplar_order)
        population_order = _string_tuple("population_order", self.population_order)
        row_order = _string_tuple("boundary_row_order", self.boundary_row_order)
        cycle_order = _string_tuple("cycle_case_order", self.cycle_case_order)
        if len(terminal_order) != 2 or len(population_order) != 2 or len(row_order) != 16 or len(cycle_order) != 3:
            raise ValueError("constructed atlas frozen roster cardinality mismatch")
        if population_order != ("future.greedy.memory", "future.sampled.uniform"):
            raise ValueError("constructed atlas population order mismatch")
        if (
            self.event_roster_rule != FULL_PROGRAM_EVENT_RULE
            or self.future_rule != EXACT_FUTURE_RULE
            or self.cycle_rule != SEPARATE_CYCLE_RULE
        ):
            raise ValueError("constructed atlas rule mismatch")
        if (
            type(self.identity_schema_version) is not str
            or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
            or type(self.schema_version) is not int
            or self.schema_version != CONSTRUCTED_ATLAS_SCHEMA_VERSION
        ):
            raise ValueError("constructed atlas spec schema mismatch")
        if (
            type(self.parent_pins) is not tuple
            or len(self.parent_pins) != len(_PIN_TYPE_ORDER)
            or any(type(pin) is not AtlasParentPin for pin in self.parent_pins)
        ):
            raise ValueError("constructed atlas parent pin roster mismatch")
        pins = tuple(atlas_parent_pin_from_mapping(pin.as_dict()) for pin in self.parent_pins)
        if tuple(pin.record_type for pin in pins) != _PIN_TYPE_ORDER:
            raise ValueError("constructed atlas parent pin type/order mismatch")
        if len({pin.parent_id for pin in pins}) != len(pins) or len({pin.pin_digest for pin in pins}) != len(pins):
            raise ValueError("constructed atlas parent pins must be unique")
        object.__setattr__(self, "terminal_exemplar_order", terminal_order)
        object.__setattr__(self, "population_order", population_order)
        object.__setattr__(self, "boundary_row_order", row_order)
        object.__setattr__(self, "cycle_case_order", cycle_order)
        object.__setattr__(self, "parent_pins", pins)
        object.__setattr__(self, "spec_digest", _digest("constructed_atlas_spec", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "atlas_id": self.atlas_id,
            "class_id": self.class_id,
            "family_order": list(self.family_order),
            "family_ranks": list(self.family_ranks),
            "terminal_exemplar_order": list(self.terminal_exemplar_order),
            "population_order": list(self.population_order),
            "boundary_row_order": list(self.boundary_row_order),
            "cycle_case_order": list(self.cycle_case_order),
            "event_roster_rule": self.event_roster_rule,
            "future_rule": self.future_rule,
            "cycle_rule": self.cycle_rule,
            "parent_pins": [pin.as_dict() for pin in self.parent_pins],
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "spec_digest": self.spec_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasSpec":
        return constructed_atlas_spec_from_mapping(value)


def constructed_atlas_spec_from_mapping(value: Any) -> ConstructedAtlasSpec:
    keys = (
        "atlas_id", "class_id", "family_order", "family_ranks", "terminal_exemplar_order",
        "population_order", "boundary_row_order", "cycle_case_order", "event_roster_rule",
        "future_rule", "cycle_rule", "parent_pins", "identity_schema_version", "schema_version",
        "spec_digest",
    )
    wire = _exact_mapping(value, keys, name="ConstructedAtlasSpec")
    for name in (
        "family_order", "family_ranks", "terminal_exemplar_order", "population_order",
        "boundary_row_order", "cycle_case_order", "parent_pins",
    ):
        if type(wire[name]) is not list:
            raise ValueError(f"ConstructedAtlasSpec {name} wire mismatch")
    record = ConstructedAtlasSpec(
        wire["atlas_id"], wire["class_id"], tuple(wire["family_order"]),
        tuple(wire["family_ranks"]), tuple(wire["terminal_exemplar_order"]),
        tuple(wire["population_order"]), tuple(wire["boundary_row_order"]),
        tuple(wire["cycle_case_order"]),
        tuple(atlas_parent_pin_from_mapping(item) for item in wire["parent_pins"]),
        wire["event_roster_rule"], wire["future_rule"], wire["cycle_rule"],
        wire["identity_schema_version"], wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedAtlasSpec digest/wire mismatch")
    return record


@dataclass(frozen=True)
class ConstructedBoundaryInputPopulation:
    population_id: str
    row_order: tuple[str, ...]
    physicals: tuple[PhysicalReachabilityRecord, ...]
    specs: tuple[FinitePolicyBoundarySpec, ...]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    record_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _identifier("boundary input population_id", self.population_id)
        _schema_version("boundary input", self.schema_version)
        _identity_wire_shape(
            self.identity_payloads,
            self.identity_binding,
            path="constructed_boundary_inputs",
            identity_schema_version=self.identity_schema_version,
        )
        rows = _boundary_input_owned_shape(
            self.row_order, self.physicals, self.specs
        )
        physicals = tuple(_clone_physical(item) for item in self.physicals)
        specs = tuple(_clone_boundary_spec(item) for item in self.specs)
        for physical, spec in zip(physicals, specs):
            if (
                physical.event_order != spec.event_order
                or physical.record_digest != spec.physical_roster_digest
            ):
                raise ValueError("boundary input physical/spec alignment mismatch")
        payloads, binding = _identity(
            self.identity_payloads,
            self.identity_binding,
            path="constructed_boundary_inputs",
            identity_schema_version=self.identity_schema_version,
        )
        object.__setattr__(self, "row_order", rows)
        object.__setattr__(self, "physicals", physicals)
        object.__setattr__(self, "specs", specs)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(_thaw_json(binding)))
        object.__setattr__(self, "record_digest", _digest("constructed_boundary_inputs", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "population_id": self.population_id,
            "row_order": list(self.row_order),
            "physicals": [item.as_dict() for item in self.physicals],
            "specs": [item.as_dict() for item in self.specs],
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
            "identity_binding_digest": self.identity_binding_digest,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "record_digest": self.record_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedBoundaryInputPopulation":
        return constructed_boundary_input_population_from_mapping(value)


def constructed_boundary_input_population_from_mapping(value: Any) -> ConstructedBoundaryInputPopulation:
    keys = (
        "population_id", "row_order", "physicals", "specs", "identity_payloads",
        "identity_binding", "identity_schema_version", "schema_version",
        "identity_binding_digest", "record_digest",
    )
    _exact_ordered_keys("ConstructedBoundaryInputPopulation", value, keys)
    if any(type(value[name]) is not list for name in ("row_order", "physicals", "specs")):
        raise ValueError("ConstructedBoundaryInputPopulation tuple wire mismatch")
    _identifier("boundary input population_id", value["population_id"])
    _schema_version("boundary input", value["schema_version"])
    _identity_wire_shape(
        value["identity_payloads"],
        value["identity_binding"],
        path="constructed_boundary_inputs",
        identity_schema_version=value["identity_schema_version"],
    )
    _boundary_input_owned_shape(
        tuple(value["row_order"]),
        tuple(value["physicals"]),
        tuple(value["specs"]),
    )
    wire = _exact_mapping(value, keys, name="ConstructedBoundaryInputPopulation")
    record = ConstructedBoundaryInputPopulation(
        wire["population_id"], tuple(wire["row_order"]),
        tuple(physical_reachability_from_mapping(item) for item in wire["physicals"]),
        tuple(policy_boundary_spec_from_mapping(item) for item in wire["specs"]),
        wire["identity_payloads"], wire["identity_binding"], wire["identity_schema_version"],
        wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedBoundaryInputPopulation digest/wire mismatch")
    return record


def _boundary_parent_digests(
    spec: ConstructedAtlasSpec,
    futures: tuple[ConstructedFutureQuotientCertificate, ...],
    inputs: ConstructedBoundaryInputPopulation,
    certificates: tuple[PolicyBoundaryCertificate, ...],
) -> dict[str, Any]:
    return {
        "atlas_spec": spec.spec_digest,
        "future_certificates": [item.certificate_digest for item in futures],
        "boundary_inputs": inputs.record_digest,
        "boundary_certificates": [item.certificate_digest for item in certificates],
    }


def _boundary_residuals() -> dict[str, Any]:
    return {
        "r_alg": {"enumeration": 0.0, "row_alignment": 0.0},
        "r_parent": {"atlas_spec": 0.0, "p5_future": 0.0, "boundary_inputs": 0.0, "p3": 0.0},
        "r_identity": 0.0,
        "r_time": 0.0,
        "r_policy": 0.0,
        "r_native": {"NA": "pure_array_over_already_read_parents"},
        "r_endpoint": {"NA": "no_intervention"},
    }


@dataclass(frozen=True)
class ConstructedBoundaryCertificatePopulation:
    spec: ConstructedAtlasSpec
    future_parents: tuple[ConstructedFutureQuotientCertificate, ...]
    inputs: ConstructedBoundaryInputPopulation
    row_order: tuple[str, ...]
    certificates: tuple[PolicyBoundaryCertificate, ...]
    entries: tuple[Mapping[str, Any], ...]
    parent_digests: Mapping[str, Any]
    residuals: Mapping[str, Any]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    certificate_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.spec) is not ConstructedAtlasSpec or type(self.inputs) is not ConstructedBoundaryInputPopulation:
            raise ValueError("boundary population parent type mismatch")
        _schema_version("boundary population", self.schema_version)
        _identity_wire_shape(
            self.identity_payloads,
            self.identity_binding,
            path="constructed_boundary_population",
            identity_schema_version=self.identity_schema_version,
        )
        if type(self.future_parents) is not tuple or len(self.future_parents) != 2:
            raise ValueError("boundary population future roster mismatch")
        rows, entries = _boundary_population_owned_shape(
            self.row_order, self.entries
        )
        if type(self.certificates) is not tuple or len(self.certificates) != len(rows):
            raise ValueError("boundary population certificate roster mismatch")
        spec = constructed_atlas_spec_from_mapping(self.spec.as_dict())
        inputs = constructed_boundary_input_population_from_mapping(self.inputs.as_dict())
        futures = tuple(_clone_future(item) for item in self.future_parents)
        if rows != spec.boundary_row_order or rows != inputs.row_order:
            raise ValueError("boundary population row order mismatch")
        certificates = tuple(_clone_boundary(item) for item in self.certificates)
        for row_id, entry in zip(rows, entries):
            wire = _thaw_json(entry)
            if wire.get("row_id") != row_id:
                raise ValueError("boundary population entry row mismatch")
        parent_digests = _strict_dict("boundary_population.parent_digests", self.parent_digests)
        expected_parents = _boundary_parent_digests(spec, futures, inputs, certificates)
        if not type_exact_equal(parent_digests, expected_parents):
            raise ValueError("boundary population parent digest mismatch")
        residuals = _strict_dict("boundary_population.residuals", self.residuals)
        if not type_exact_equal(residuals, _boundary_residuals()):
            raise ValueError("boundary population residual tuple mismatch")
        payloads, binding = _identity(
            self.identity_payloads, self.identity_binding,
            path="constructed_boundary_population",
            identity_schema_version=self.identity_schema_version,
        )
        object.__setattr__(self, "spec", spec)
        object.__setattr__(self, "future_parents", futures)
        object.__setattr__(self, "inputs", inputs)
        object.__setattr__(self, "row_order", rows)
        object.__setattr__(self, "certificates", certificates)
        object.__setattr__(self, "entries", entries)
        object.__setattr__(self, "parent_digests", _freeze_json(parent_digests))
        object.__setattr__(self, "residuals", _freeze_json(residuals))
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(_thaw_json(binding)))
        object.__setattr__(self, "certificate_digest", _digest("constructed_boundary_population", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "spec": self.spec.as_dict(),
            "future_parents": [item.as_dict() for item in self.future_parents],
            "inputs": self.inputs.as_dict(),
            "row_order": list(self.row_order),
            "certificates": [item.as_dict() for item in self.certificates],
            "entries": [_thaw_json(item) for item in self.entries],
            "parent_digests": _thaw_json(self.parent_digests),
            "residuals": _thaw_json(self.residuals),
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
            "identity_binding_digest": self.identity_binding_digest,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "certificate_digest": self.certificate_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedBoundaryCertificatePopulation":
        return constructed_boundary_certificate_population_from_mapping(value)


def constructed_boundary_certificate_population_from_mapping(value: Any) -> ConstructedBoundaryCertificatePopulation:
    keys = (
        "spec", "future_parents", "inputs", "row_order", "certificates", "entries",
        "parent_digests", "residuals", "identity_payloads", "identity_binding",
        "identity_schema_version", "schema_version", "identity_binding_digest", "certificate_digest",
    )
    _exact_ordered_keys("ConstructedBoundaryCertificatePopulation", value, keys)
    for name in ("future_parents", "row_order", "certificates", "entries"):
        if type(value[name]) is not list:
            raise ValueError(f"ConstructedBoundaryCertificatePopulation {name} wire mismatch")
    _schema_version("boundary population", value["schema_version"])
    _identity_wire_shape(
        value["identity_payloads"],
        value["identity_binding"],
        path="constructed_boundary_population",
        identity_schema_version=value["identity_schema_version"],
    )
    _boundary_population_owned_shape(
        tuple(value["row_order"]), tuple(value["entries"])
    )
    wire = _exact_mapping(value, keys, name="ConstructedBoundaryCertificatePopulation")
    record = ConstructedBoundaryCertificatePopulation(
        constructed_atlas_spec_from_mapping(wire["spec"]),
        tuple(constructed_future_quotient_certificate_from_mapping(item) for item in wire["future_parents"]),
        constructed_boundary_input_population_from_mapping(wire["inputs"]),
        tuple(wire["row_order"]),
        tuple(policy_boundary_from_mapping(item) for item in wire["certificates"]),
        tuple(wire["entries"]), wire["parent_digests"], wire["residuals"],
        wire["identity_payloads"], wire["identity_binding"], wire["identity_schema_version"],
        wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedBoundaryCertificatePopulation digest/wire mismatch")
    return record


def _core_parent_digests(
    spec: ConstructedAtlasSpec,
    terminals: tuple[FiniteTerminalCertificate, ...],
    joins: tuple[TerminalPolicyJoinCertificate, ...],
    futures: tuple[ConstructedFutureQuotientCertificate, ...],
    boundary: ConstructedBoundaryCertificatePopulation,
) -> dict[str, Any]:
    return {
        "atlas_spec": spec.spec_digest,
        "native_terminals": [item.certificate_digest for item in terminals],
        "native_joins": [item.certificate_digest for item in joins],
        "future_certificates": [item.certificate_digest for item in futures],
        "boundary_population": boundary.certificate_digest,
    }


def _core_residuals() -> dict[str, Any]:
    return {
        "r_alg": {
            "terminal_enumeration": 0.0,
            "source_enumeration": 0.0,
            "selector_enumeration": 0.0,
            "state_enumeration": 0.0,
            "forward_incidence": 0.0,
            "reverse_index": 0.0,
        },
        "r_parent": {
            "atlas_spec": 0.0,
            "native_terminal": 0.0,
            "native_p4": 0.0,
            "p5_future": 0.0,
            "boundary_population": 0.0,
            "p3": 0.0,
            "row_p4": 0.0,
            "p2": 0.0,
            "score_quotient": 0.0,
            "finite_terminal": 0.0,
            "p1": 0.0,
        },
        "r_identity": 0.0,
        "r_time": 0.0,
        "r_policy": 0.0,
        "r_native": {"NA": "compiler_consumes_already_read_parent_certificates"},
        "r_endpoint": {"NA": "no_intervention"},
    }


@dataclass(frozen=True)
class ConstructedAtlasCore:
    spec: ConstructedAtlasSpec
    terminal_exemplars: tuple[FiniteTerminalCertificate, ...]
    witness_joins: tuple[TerminalPolicyJoinCertificate, ...]
    future_parents: tuple[ConstructedFutureQuotientCertificate, ...]
    boundary_population: ConstructedBoundaryCertificatePopulation
    network_witnesses: tuple[Mapping[str, Any], ...]
    terminal_entries: tuple[Mapping[str, Any], ...]
    source_entries: tuple[Mapping[str, Any], ...]
    selector_entries: tuple[Mapping[str, Any], ...]
    state_entries: tuple[Mapping[str, Any], ...]
    forward_incidence: Mapping[str, Any]
    reverse_indexes: Mapping[str, Any]
    parent_digests: Mapping[str, Any]
    section_digests: Mapping[str, Any]
    residuals: Mapping[str, Any]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    certificate_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.spec) is not ConstructedAtlasSpec or type(self.boundary_population) is not ConstructedBoundaryCertificatePopulation:
            raise ValueError("constructed atlas core parent type mismatch")
        _schema_version("constructed atlas core", self.schema_version)
        _identity_wire_shape(
            self.identity_payloads,
            self.identity_binding,
            path="constructed_atlas_core",
            identity_schema_version=self.identity_schema_version,
        )
        if type(self.terminal_exemplars) is not tuple or len(self.terminal_exemplars) != 2:
            raise ValueError("constructed atlas native terminal roster mismatch")
        if type(self.witness_joins) is not tuple or len(self.witness_joins) != 2:
            raise ValueError("constructed atlas native join roster mismatch")
        if type(self.future_parents) is not tuple or len(self.future_parents) != 2:
            raise ValueError("constructed atlas future roster mismatch")
        (
            witnesses,
            terminal_entries,
            source_entries,
            selector_entries,
            state_entries,
            forward,
            reverse,
        ) = _core_owned_shape(
            self.network_witnesses,
            self.terminal_entries,
            self.source_entries,
            self.selector_entries,
            self.state_entries,
            self.forward_incidence,
            self.reverse_indexes,
        )
        spec = constructed_atlas_spec_from_mapping(self.spec.as_dict())
        boundary = constructed_boundary_certificate_population_from_mapping(self.boundary_population.as_dict())
        if not type_exact_equal(spec.as_dict(), boundary.spec.as_dict()):
            raise ValueError("constructed atlas core spec/boundary mismatch")
        terminals = tuple(_clone_terminal(item) for item in self.terminal_exemplars)
        joins = tuple(_clone_join(item) for item in self.witness_joins)
        futures = tuple(_clone_future(item) for item in self.future_parents)
        for case_id, terminal, join, witness in zip(spec.terminal_exemplar_order, terminals, joins, witnesses):
            expected = {
                "network_case_id": case_id,
                "terminal_digest": terminal.certificate_digest,
                "join_digest": join.certificate_digest,
            }
            if not type_exact_equal(_thaw_json(witness), expected):
                raise ValueError("constructed atlas network witness mismatch")
        parent_digests = _strict_dict("constructed_atlas_core.parent_digests", self.parent_digests)
        if not type_exact_equal(parent_digests, _core_parent_digests(spec, terminals, joins, futures, boundary)):
            raise ValueError("constructed atlas core parent digest mismatch")
        sections = _strict_dict("constructed_atlas_core.section_digests", self.section_digests)
        expected_sections = {
            "network_witnesses": _digest("atlas_network_witnesses", {"entries": [_thaw_json(item) for item in witnesses]}),
            "terminal": _digest("atlas_terminal_entries", {"entries": [_thaw_json(item) for item in terminal_entries]}),
            "source": _digest("atlas_source_entries", {"entries": [_thaw_json(item) for item in source_entries]}),
            "selector": _digest("atlas_selector_entries", {"entries": [_thaw_json(item) for item in selector_entries]}),
            "state": _digest("atlas_state_entries", {"entries": [_thaw_json(item) for item in state_entries]}),
            "forward_incidence": _digest("atlas_forward_incidence", forward),
            "reverse_indexes": _digest("atlas_reverse_indexes", reverse),
        }
        if not type_exact_equal(sections, expected_sections):
            raise ValueError("constructed atlas core section digest mismatch")
        residuals = _strict_dict("constructed_atlas_core.residuals", self.residuals)
        if not type_exact_equal(residuals, _core_residuals()):
            raise ValueError("constructed atlas core residual mismatch")
        payloads, binding = _identity(
            self.identity_payloads, self.identity_binding,
            path="constructed_atlas_core", identity_schema_version=self.identity_schema_version,
        )
        for name, value in (
            ("spec", spec), ("boundary_population", boundary),
            ("terminal_exemplars", terminals), ("witness_joins", joins),
            ("future_parents", futures), ("network_witnesses", witnesses),
            ("terminal_entries", terminal_entries), ("source_entries", source_entries),
            ("selector_entries", selector_entries), ("state_entries", state_entries),
        ):
            object.__setattr__(self, name, value)
        object.__setattr__(self, "forward_incidence", _freeze_json(forward))
        object.__setattr__(self, "reverse_indexes", _freeze_json(reverse))
        object.__setattr__(self, "parent_digests", _freeze_json(parent_digests))
        object.__setattr__(self, "section_digests", _freeze_json(sections))
        object.__setattr__(self, "residuals", _freeze_json(residuals))
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(_thaw_json(binding)))
        object.__setattr__(self, "certificate_digest", _digest("constructed_atlas_core", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "spec": self.spec.as_dict(),
            "terminal_exemplars": [item.as_dict() for item in self.terminal_exemplars],
            "witness_joins": [item.as_dict() for item in self.witness_joins],
            "future_parents": [item.as_dict() for item in self.future_parents],
            "boundary_population": self.boundary_population.as_dict(),
            "network_witnesses": [_thaw_json(item) for item in self.network_witnesses],
            "terminal_entries": [_thaw_json(item) for item in self.terminal_entries],
            "source_entries": [_thaw_json(item) for item in self.source_entries],
            "selector_entries": [_thaw_json(item) for item in self.selector_entries],
            "state_entries": [_thaw_json(item) for item in self.state_entries],
            "forward_incidence": _thaw_json(self.forward_incidence),
            "reverse_indexes": _thaw_json(self.reverse_indexes),
            "parent_digests": _thaw_json(self.parent_digests),
            "section_digests": _thaw_json(self.section_digests),
            "residuals": _thaw_json(self.residuals),
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
            "identity_binding_digest": self.identity_binding_digest,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "certificate_digest": self.certificate_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasCore":
        return constructed_atlas_core_from_mapping(value)


def constructed_atlas_core_from_mapping(value: Any) -> ConstructedAtlasCore:
    keys = (
        "spec", "terminal_exemplars", "witness_joins", "future_parents", "boundary_population",
        "network_witnesses", "terminal_entries", "source_entries", "selector_entries", "state_entries",
        "forward_incidence", "reverse_indexes", "parent_digests", "section_digests", "residuals",
        "identity_payloads", "identity_binding", "identity_schema_version", "schema_version",
        "identity_binding_digest", "certificate_digest",
    )
    _exact_ordered_keys("ConstructedAtlasCore", value, keys)
    for name in (
        "terminal_exemplars", "witness_joins", "future_parents", "network_witnesses",
        "terminal_entries", "source_entries", "selector_entries", "state_entries",
    ):
        if type(value[name]) is not list:
            raise ValueError(f"ConstructedAtlasCore {name} wire mismatch")
    _schema_version("constructed atlas core", value["schema_version"])
    _identity_wire_shape(
        value["identity_payloads"],
        value["identity_binding"],
        path="constructed_atlas_core",
        identity_schema_version=value["identity_schema_version"],
    )
    _core_owned_shape(
        tuple(value["network_witnesses"]),
        tuple(value["terminal_entries"]),
        tuple(value["source_entries"]),
        tuple(value["selector_entries"]),
        tuple(value["state_entries"]),
        value["forward_incidence"],
        value["reverse_indexes"],
    )
    wire = _exact_mapping(value, keys, name="ConstructedAtlasCore")
    record = ConstructedAtlasCore(
        constructed_atlas_spec_from_mapping(wire["spec"]),
        tuple(FiniteTerminalCertificate.from_mapping(item) for item in wire["terminal_exemplars"]),
        tuple(terminal_policy_join_from_mapping(item) for item in wire["witness_joins"]),
        tuple(constructed_future_quotient_certificate_from_mapping(item) for item in wire["future_parents"]),
        constructed_boundary_certificate_population_from_mapping(wire["boundary_population"]),
        tuple(wire["network_witnesses"]), tuple(wire["terminal_entries"]),
        tuple(wire["source_entries"]), tuple(wire["selector_entries"]), tuple(wire["state_entries"]),
        wire["forward_incidence"], wire["reverse_indexes"], wire["parent_digests"],
        wire["section_digests"], wire["residuals"], wire["identity_payloads"],
        wire["identity_binding"], wire["identity_schema_version"], wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedAtlasCore digest/wire mismatch")
    return record


def _final_residuals(core: ConstructedAtlasCore) -> dict[str, Any]:
    core_residuals = _thaw_json(core.residuals)
    return {
        "r_alg": {**core_residuals["r_alg"], "cycle_enumeration": 0.0, "cycle_core_separation": 0.0},
        "r_parent": {**core_residuals["r_parent"], "atlas_core": 0.0, "p5_cycle": 0.0, "sufficiency_parent": 0.0},
        "r_identity": 0.0,
        "r_time": 0.0,
        "r_policy": 0.0,
        "r_native": {"NA": "compiler_consumes_already_read_parent_certificates"},
        "r_endpoint": {"NA": "no_intervention"},
    }


@dataclass(frozen=True)
class ConstructedAtlasCertificate:
    core: ConstructedAtlasCore
    cycle_parents: tuple[PolicyCycleObstructionCertificate, ...]
    cycle_entries: tuple[Mapping[str, Any], ...]
    parent_digests: Mapping[str, Any]
    section_digests: Mapping[str, Any]
    residuals: Mapping[str, Any]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    certificate_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.core) is not ConstructedAtlasCore:
            raise ValueError("constructed atlas certificate requires exact core")
        _schema_version("constructed atlas", self.schema_version)
        _identity_wire_shape(
            self.identity_payloads,
            self.identity_binding,
            path="constructed_atlas",
            identity_schema_version=self.identity_schema_version,
        )
        if type(self.cycle_parents) is not tuple or len(self.cycle_parents) != 3:
            raise ValueError("constructed atlas cycle parent roster mismatch")
        cycle_entries = _cycle_section_owned_shape(self.cycle_entries)
        core = constructed_atlas_core_from_mapping(self.core.as_dict())
        cycles = tuple(_clone_cycle(item) for item in self.cycle_parents)
        for case_id, cycle, entry in zip(core.spec.cycle_case_order, cycles, cycle_entries):
            wire = _thaw_json(entry)
            if wire.get("cycle_case_id") != case_id or wire.get("certificate_digest") != cycle.certificate_digest:
                raise ValueError("constructed atlas cycle entry mismatch")
        parent_digests = _strict_dict("constructed_atlas.parent_digests", self.parent_digests)
        expected_parents = {
            "atlas_core": core.certificate_digest,
            "cycle_certificates": [item.certificate_digest for item in cycles],
        }
        if not type_exact_equal(parent_digests, expected_parents):
            raise ValueError("constructed atlas parent digest mismatch")
        sections = _strict_dict("constructed_atlas.section_digests", self.section_digests)
        expected_sections = {
            **_thaw_json(core.section_digests),
            "cycle": _digest("atlas_cycle_entries", {"entries": [_thaw_json(item) for item in cycle_entries]}),
        }
        if not type_exact_equal(sections, expected_sections):
            raise ValueError("constructed atlas section digest mismatch")
        residuals = _strict_dict("constructed_atlas.residuals", self.residuals)
        if not type_exact_equal(residuals, _final_residuals(core)):
            raise ValueError("constructed atlas residual mismatch")
        payloads, binding = _identity(
            self.identity_payloads, self.identity_binding,
            path="constructed_atlas", identity_schema_version=self.identity_schema_version,
        )
        object.__setattr__(self, "core", core)
        object.__setattr__(self, "cycle_parents", cycles)
        object.__setattr__(self, "cycle_entries", cycle_entries)
        object.__setattr__(self, "parent_digests", _freeze_json(parent_digests))
        object.__setattr__(self, "section_digests", _freeze_json(sections))
        object.__setattr__(self, "residuals", _freeze_json(residuals))
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(_thaw_json(binding)))
        object.__setattr__(self, "certificate_digest", _digest("constructed_atlas_certificate", self.semantic_dict()))

    @property
    def spec(self) -> ConstructedAtlasSpec:
        return self.core.spec

    @property
    def terminal_entries(self) -> tuple[Mapping[str, Any], ...]:
        return self.core.terminal_entries

    @property
    def source_entries(self) -> tuple[Mapping[str, Any], ...]:
        return self.core.source_entries

    @property
    def selector_entries(self) -> tuple[Mapping[str, Any], ...]:
        return self.core.selector_entries

    @property
    def state_entries(self) -> tuple[Mapping[str, Any], ...]:
        return self.core.state_entries

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "core": self.core.as_dict(),
            "cycle_parents": [item.as_dict() for item in self.cycle_parents],
            "cycle_entries": [_thaw_json(item) for item in self.cycle_entries],
            "parent_digests": _thaw_json(self.parent_digests),
            "section_digests": _thaw_json(self.section_digests),
            "residuals": _thaw_json(self.residuals),
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
            "identity_binding_digest": self.identity_binding_digest,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "certificate_digest": self.certificate_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasCertificate":
        return constructed_atlas_certificate_from_mapping(value)


def constructed_atlas_certificate_from_mapping(value: Any) -> ConstructedAtlasCertificate:
    keys = (
        "core", "cycle_parents", "cycle_entries", "parent_digests", "section_digests",
        "residuals", "identity_payloads", "identity_binding", "identity_schema_version",
        "schema_version", "identity_binding_digest", "certificate_digest",
    )
    _exact_ordered_keys("ConstructedAtlasCertificate", value, keys)
    if type(value["cycle_parents"]) is not list or type(value["cycle_entries"]) is not list:
        raise ValueError("ConstructedAtlasCertificate cycle wire mismatch")
    _schema_version("constructed atlas", value["schema_version"])
    _identity_wire_shape(
        value["identity_payloads"],
        value["identity_binding"],
        path="constructed_atlas",
        identity_schema_version=value["identity_schema_version"],
    )
    _cycle_section_owned_shape(tuple(value["cycle_entries"]))
    wire = _exact_mapping(value, keys, name="ConstructedAtlasCertificate")
    record = ConstructedAtlasCertificate(
        constructed_atlas_core_from_mapping(wire["core"]),
        tuple(policy_cycle_obstruction_certificate_from_mapping(item) for item in wire["cycle_parents"]),
        tuple(wire["cycle_entries"]), wire["parent_digests"], wire["section_digests"],
        wire["residuals"], wire["identity_payloads"], wire["identity_binding"],
        wire["identity_schema_version"], wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedAtlasCertificate digest/wire mismatch")
    return record


@dataclass(frozen=True)
class ConstructedAtlasRefusal:
    reason: str
    stage: str
    detail: Mapping[str, Any]
    identity_status: str
    attempted_identity_binding: Mapping[str, Any] | None
    validated_identity_binding: Mapping[str, Any] | None
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_SCHEMA_VERSION
    refusal_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _identifier("atlas refusal reason", self.reason)
        _identifier("atlas refusal stage", self.stage)
        if self.identity_status not in {"UNBOUND", "BOUND"} or type(self.identity_status) is not str:
            raise ValueError("atlas refusal identity status mismatch")
        if (
            type(self.identity_schema_version) is not str
            or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
            or type(self.schema_version) is not int
            or self.schema_version != CONSTRUCTED_ATLAS_SCHEMA_VERSION
        ):
            raise ValueError("atlas refusal schema mismatch")
        detail = _strict_dict("constructed_atlas_refusal.detail", self.detail)
        if _contains_numerical_leaf(detail):
            raise ValueError("atlas refusal detail cannot carry a live numerical finding")
        attempted: Mapping[str, Any] | None = None
        validated: Mapping[str, Any] | None = None
        if self.identity_status == "UNBOUND":
            if self.validated_identity_binding is not None:
                raise ValueError("unbound atlas refusal cannot carry validated identity")
            if self.attempted_identity_binding is not None:
                attempted_wire = _strict_dict(
                    "constructed_atlas_refusal.attempted_identity_binding",
                    self.attempted_identity_binding,
                )
                if (
                    tuple(attempted_wire) != IDENTITY_MEMBERS
                    or _contains_numerical_leaf(attempted_wire)
                    or identity_binding_issues(
                        attempted_wire,
                        identity_schema_version=self.identity_schema_version,
                    )
                ):
                    raise ValueError("unbound atlas refusal attempted identity mismatch")
                attempted = _freeze_json(attempted_wire)
        else:
            if self.attempted_identity_binding is not None or type(self.validated_identity_binding) is not dict:
                raise ValueError("bound atlas refusal requires only validated identity")
            binding = _strict_dict(
                "constructed_atlas_refusal.validated_identity_binding",
                self.validated_identity_binding,
            )
            if tuple(binding) != IDENTITY_MEMBERS or identity_binding_issues(
                binding, identity_schema_version=self.identity_schema_version
            ):
                raise ValueError("bound atlas refusal identity mismatch")
            validated = _freeze_json(binding)
        object.__setattr__(self, "detail", _freeze_json(detail))
        object.__setattr__(self, "attempted_identity_binding", attempted)
        object.__setattr__(self, "validated_identity_binding", validated)
        object.__setattr__(self, "refusal_digest", _digest("constructed_atlas_refusal", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "reason": self.reason,
            "stage": self.stage,
            "detail": _thaw_json(self.detail),
            "identity_status": self.identity_status,
            "attempted_identity_binding": (
                None if self.attempted_identity_binding is None else _thaw_json(self.attempted_identity_binding)
            ),
            "validated_identity_binding": (
                None if self.validated_identity_binding is None else _thaw_json(self.validated_identity_binding)
            ),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "refusal_digest": self.refusal_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasRefusal":
        return constructed_atlas_refusal_from_mapping(value)


def constructed_atlas_refusal_from_mapping(value: Any) -> ConstructedAtlasRefusal:
    keys = (
        "reason", "stage", "detail", "identity_status", "attempted_identity_binding",
        "validated_identity_binding", "identity_schema_version", "schema_version", "refusal_digest",
    )
    wire = _exact_mapping(value, keys, name="ConstructedAtlasRefusal")
    record = ConstructedAtlasRefusal(
        wire["reason"], wire["stage"], wire["detail"], wire["identity_status"],
        wire["attempted_identity_binding"], wire["validated_identity_binding"],
        wire["identity_schema_version"], wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedAtlasRefusal digest/wire mismatch")
    return record

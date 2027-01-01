"""Strict finite physical-to-policy boundary records for FP-12 P3.

The compiler consumes an authenticated, already-read physical-event roster and
one exact P1 PolicyStepRecord.  It never calls a physical solver, terminal
reader, model, backend, forward route, callback, or RNG.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import math
import struct
from typing import Any, Mapping

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..protocol.manifest import manifest_digest
from ..terminal.schema import (
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)
from .program import validate_policy_step
from .schema import (
    POLICY_SCHEMA_VERSION,
    PolicyID,
    PolicyRefusal,
    SelectionResult,
    PolicyStepRecord,
    _freeze_json,
    _hex_digest,
    _thaw_json,
    post_binding_refusal,
    pre_binding_refusal,
    step_from_mapping,
    strict_json_snapshot,
    type_exact_equal,
)


BOUNDARY_SCHEMA_VERSION = 1
BOUNDARY_SELECTOR_RULE = "MIN_RESTRICTED_COST_FIRST_DECLARED"
PHYSICAL_DOMAIN_TAG = "PHYSICAL_REACHABLE"
POLICY_DOMAIN_TAG = "PHYSICAL_AND_ELIGIBLE"
PHYSICAL_DISPOSITIONS = frozenset({"REACHABLE", "VOID"})


def _boundary_residuals() -> dict[str, Any]:
    return {
        "r_alg": 0.0,
        "r_identity": 0.0,
        "r_policy": 0.0,
        "r_time": 0.0,
        "r_parent": {"NA": "forward_relation_not_lift"},
        "r_native": {"NA": "pure_array_declared_plant"},
        "r_endpoint": {"NA": "no_intervention"},
    }

__all__ = [
    "BOUNDARY_SCHEMA_VERSION",
    "BOUNDARY_SELECTOR_RULE",
    "PHYSICAL_DOMAIN_TAG",
    "POLICY_DOMAIN_TAG",
    "PhysicalBoundaryWitness",
    "PhysicalReachabilityRecord",
    "FinitePolicyBoundarySpec",
    "PolicyEligibilityRecord",
    "BoundaryCostRecord",
    "PolicyBoundarySelection",
    "PolicyBoundaryCertificate",
    "physical_reachability_issues",
    "boundary_spec_issues",
    "policy_boundary_identity_projection",
    "derive_policy_eligibility",
    "restrict_boundary_costs",
    "select_policy_boundary",
    "compile_policy_boundary",
    "validate_policy_boundary",
    "physical_boundary_witness_from_mapping",
    "physical_reachability_from_mapping",
    "policy_boundary_spec_from_mapping",
    "policy_eligibility_from_mapping",
    "boundary_cost_from_mapping",
    "policy_boundary_selection_from_mapping",
    "policy_boundary_from_mapping",
]


def _digest(tag: str, payload: Any) -> str:
    return manifest_digest({
        tag: payload,
        "policy_schema_version": POLICY_SCHEMA_VERSION,
        "boundary_schema_version": BOUNDARY_SCHEMA_VERSION,
    })


def _strict_id(name: str, value: Any) -> str:
    if type(value) is not str or not value:
        raise ValueError(f"{name} must be a non-empty built-in string")
    return value


def _strict_tuple(name: str, value: Any) -> tuple[Any, ...]:
    if type(value) is not tuple:
        raise ValueError(f"{name} must be an exact tuple")
    return value


def _strict_cost(name: str, value: Any) -> float:
    if type(value) is not float or not math.isfinite(value) or value < 0.0:
        raise ValueError(f"{name} must be a finite nonnegative built-in float")
    if value == 0.0 and math.copysign(1.0, value) < 0.0:
        raise ValueError(f"{name} cannot be negative zero")
    return value


def _positive_zero(name: str, value: Any) -> float:
    value = _strict_cost(name, value)
    if value != 0.0:
        raise ValueError(f"{name} must be exact positive zero")
    return value


def _same_float(left: float, right: float) -> bool:
    return struct.pack(">d", left) == struct.pack(">d", right)


def _id_wire(values: tuple[PolicyID, ...]) -> list[dict[str, Any]]:
    return [value.as_dict() for value in values]


def _bool_tuple(name: str, value: Any, *, length: int) -> tuple[bool, ...]:
    values = _strict_tuple(name, value)
    if len(values) != length or any(type(item) is not bool for item in values):
        raise ValueError(f"{name} must contain {length} built-in booleans")
    return values


def _exact_mapping(value: Any, keys: tuple[str, ...], *, name: str) -> dict[str, Any]:
    if type(value) is not dict or tuple(value) != keys:
        raise ValueError(f"{name} wire keys mismatch")
    return value


def _subsequence(
    master: tuple[PolicyID, ...],
    values: tuple[PolicyID, ...],
    *,
    name: str,
) -> tuple[int, ...]:
    positions = {value: index for index, value in enumerate(master)}
    if len(positions) != len(master) or any(value not in positions for value in values):
        raise ValueError(f"{name} must be a duplicate-free subset of the master order")
    indices = tuple(positions[value] for value in values)
    if indices != tuple(sorted(indices)) or len(set(indices)) != len(indices):
        raise ValueError(f"{name} must preserve the master order")
    return indices


@dataclass(frozen=True)
class PhysicalBoundaryWitness:
    boundary_id: str
    position: int
    event_id: PolicyID
    disposition: str
    cost: float | None
    witness: Mapping[str, Any] | None
    void_reason: str | None
    physical_parent_digest: str
    source_id: str
    controller_id: str
    chart_id: str
    frame_id: str
    metric_id: str
    consumer_id: str
    operating_point_id: str
    schema_version: int = BOUNDARY_SCHEMA_VERSION
    witness_digest: str = field(init=False)

    def __post_init__(self) -> None:
        for name in (
            "boundary_id", "source_id", "controller_id", "chart_id", "frame_id",
            "metric_id", "consumer_id", "operating_point_id",
        ):
            _strict_id(name, getattr(self, name))
        if type(self.position) is not int or self.position < 0:
            raise ValueError("physical witness position must be a nonnegative built-in integer")
        if type(self.event_id) is not PolicyID:
            raise ValueError("physical witness requires an exact PolicyID")
        if type(self.disposition) is not str or self.disposition not in PHYSICAL_DISPOSITIONS:
            raise ValueError("physical witness disposition mismatch")
        if not _hex_digest(self.physical_parent_digest):
            raise ValueError("physical parent digest mismatch")
        if type(self.schema_version) is not int or self.schema_version != BOUNDARY_SCHEMA_VERSION:
            raise ValueError("physical witness schema mismatch")

        if self.disposition == "REACHABLE":
            _strict_cost("physical witness cost", self.cost)
            if type(self.witness) is not dict or not self.witness:
                raise ValueError("reachable physical witness requires a non-empty exact mapping")
            if self.void_reason is not None:
                raise ValueError("reachable physical witness cannot carry a void reason")
            snapshot = strict_json_snapshot(dict(self.witness), path="physical.witness")
            object.__setattr__(self, "witness", _freeze_json(snapshot))
        else:
            if self.cost is not None or self.witness is not None:
                raise ValueError("void physical witness cannot carry cost or witness")
            _strict_id("physical void reason", self.void_reason)

        object.__setattr__(self, "witness_digest", _digest(
            "physical_boundary_witness", self.semantic_dict()
        ))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "boundary_id": self.boundary_id,
            "position": self.position,
            "event_id": self.event_id.as_dict(),
            "disposition": self.disposition,
            "cost": self.cost,
            "witness": _thaw_json(self.witness),
            "void_reason": self.void_reason,
            "physical_parent_digest": self.physical_parent_digest,
            "source_id": self.source_id,
            "controller_id": self.controller_id,
            "chart_id": self.chart_id,
            "frame_id": self.frame_id,
            "metric_id": self.metric_id,
            "consumer_id": self.consumer_id,
            "operating_point_id": self.operating_point_id,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "witness_digest": self.witness_digest}


@dataclass(frozen=True)
class PhysicalReachabilityRecord:
    roster_id: str
    event_order: tuple[PolicyID, ...]
    witnesses: tuple[PhysicalBoundaryWitness, ...]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = BOUNDARY_SCHEMA_VERSION
    record_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _strict_id("physical roster id", self.roster_id)
        event_order = _strict_tuple("physical event order", self.event_order)
        witnesses = _strict_tuple("physical witnesses", self.witnesses)
        if not event_order or any(type(value) is not PolicyID for value in event_order):
            raise ValueError("physical event order must contain exact PolicyIDs")
        if len(set(event_order)) != len(event_order):
            raise ValueError("physical event order must be unique")
        if len(witnesses) != len(event_order) or any(
            type(value) is not PhysicalBoundaryWitness for value in witnesses
        ):
            raise ValueError("physical witness roster cardinality/type mismatch")
        if tuple(value.position for value in witnesses) != tuple(range(len(witnesses))):
            raise ValueError("physical witness positions must be contiguous")
        if tuple(value.event_id for value in witnesses) != event_order:
            raise ValueError("physical witness/event order mismatch")
        if len({value.boundary_id for value in witnesses}) != len(witnesses):
            raise ValueError("physical boundary IDs must be unique")
        if (type(self.identity_schema_version) is not str
                or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
                or type(self.schema_version) is not int
                or self.schema_version != BOUNDARY_SCHEMA_VERSION):
            raise ValueError("physical roster schema mismatch")
        object.__setattr__(self, "record_digest", _digest(
            "physical_reachability_record", self.semantic_dict()
        ))

    @property
    def physical_mask(self) -> tuple[bool, ...]:
        return tuple(value.disposition == "REACHABLE" for value in self.witnesses)

    @property
    def reachable_event_ids(self) -> tuple[PolicyID, ...]:
        return tuple(
            value.event_id for value in self.witnesses
            if value.disposition == "REACHABLE"
        )

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "roster_id": self.roster_id,
            "event_order": _id_wire(self.event_order),
            "witnesses": [value.as_dict() for value in self.witnesses],
            "physical_mask": list(self.physical_mask),
            "reachable_event_ids": _id_wire(self.reachable_event_ids),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "record_digest": self.record_digest}


@dataclass(frozen=True)
class FinitePolicyBoundarySpec:
    spec_id: str
    event_order: tuple[PolicyID, ...]
    physical_roster_digest: str
    program_digest: str
    state_digest: str
    cost_metric_id: str
    selector_rule: str = BOUNDARY_SELECTOR_RULE
    physical_domain_tag: str = PHYSICAL_DOMAIN_TAG
    policy_domain_tag: str = POLICY_DOMAIN_TAG
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = BOUNDARY_SCHEMA_VERSION
    spec_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _strict_id("boundary spec id", self.spec_id)
        event_order = _strict_tuple("boundary spec event order", self.event_order)
        if not event_order or any(type(value) is not PolicyID for value in event_order):
            raise ValueError("boundary spec event order must contain exact PolicyIDs")
        if len(set(event_order)) != len(event_order):
            raise ValueError("boundary spec event order must be unique")
        for name in ("physical_roster_digest", "program_digest", "state_digest"):
            if not _hex_digest(getattr(self, name)):
                raise ValueError(f"boundary spec {name} mismatch")
        _strict_id("boundary cost metric id", self.cost_metric_id)
        if type(self.selector_rule) is not str or self.selector_rule != BOUNDARY_SELECTOR_RULE:
            raise ValueError("boundary selector rule mismatch")
        if type(self.physical_domain_tag) is not str or self.physical_domain_tag != PHYSICAL_DOMAIN_TAG:
            raise ValueError("physical boundary domain tag mismatch")
        if type(self.policy_domain_tag) is not str or self.policy_domain_tag != POLICY_DOMAIN_TAG:
            raise ValueError("policy boundary domain tag mismatch")
        if (type(self.identity_schema_version) is not str
                or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
                or type(self.schema_version) is not int
                or self.schema_version != BOUNDARY_SCHEMA_VERSION):
            raise ValueError("boundary spec schema mismatch")
        object.__setattr__(self, "spec_digest", _digest(
            "finite_policy_boundary_spec", self.semantic_dict()
        ))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "spec_id": self.spec_id,
            "event_order": _id_wire(self.event_order),
            "physical_roster_digest": self.physical_roster_digest,
            "program_digest": self.program_digest,
            "state_digest": self.state_digest,
            "cost_metric_id": self.cost_metric_id,
            "selector_rule": self.selector_rule,
            "physical_domain_tag": self.physical_domain_tag,
            "policy_domain_tag": self.policy_domain_tag,
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "spec_digest": self.spec_digest}


@dataclass(frozen=True)
class PolicyEligibilityRecord:
    event_order: tuple[PolicyID, ...]
    physical_mask: tuple[bool, ...]
    eligible_mask: tuple[bool, ...]
    policy_reachable_mask: tuple[bool, ...]
    physical_roster_digest: str
    spec_digest: str
    program_digest: str
    state_digest: str
    processor_digest: str
    step_digest: str
    schema_version: int = BOUNDARY_SCHEMA_VERSION
    result_digest: str = field(init=False)

    def __post_init__(self) -> None:
        event_order = _strict_tuple("eligibility event order", self.event_order)
        if not event_order or any(type(value) is not PolicyID for value in event_order):
            raise ValueError("eligibility event order mismatch")
        if len(set(event_order)) != len(event_order):
            raise ValueError("eligibility event order must be unique")
        physical = _bool_tuple("physical mask", self.physical_mask, length=len(event_order))
        eligible = _bool_tuple("eligible mask", self.eligible_mask, length=len(event_order))
        policy = _bool_tuple(
            "policy reachable mask", self.policy_reachable_mask, length=len(event_order)
        )
        if policy != tuple(left and right for left, right in zip(physical, eligible)):
            raise ValueError("policy reachable mask must be exact physical/eligible intersection")
        for name in (
            "physical_roster_digest", "spec_digest", "program_digest", "state_digest",
            "processor_digest", "step_digest",
        ):
            if not _hex_digest(getattr(self, name)):
                raise ValueError(f"eligibility {name} mismatch")
        if type(self.schema_version) is not int or self.schema_version != BOUNDARY_SCHEMA_VERSION:
            raise ValueError("eligibility schema mismatch")
        object.__setattr__(self, "result_digest", _digest(
            "policy_eligibility_record", self.semantic_dict()
        ))

    @property
    def eligible_event_ids(self) -> tuple[PolicyID, ...]:
        return tuple(
            value for value, keep in zip(self.event_order, self.eligible_mask) if keep
        )

    @property
    def policy_reachable_event_ids(self) -> tuple[PolicyID, ...]:
        return tuple(
            value for value, keep in zip(self.event_order, self.policy_reachable_mask) if keep
        )

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "event_order": _id_wire(self.event_order),
            "physical_mask": list(self.physical_mask),
            "eligible_mask": list(self.eligible_mask),
            "policy_reachable_mask": list(self.policy_reachable_mask),
            "eligible_event_ids": _id_wire(self.eligible_event_ids),
            "policy_reachable_event_ids": _id_wire(self.policy_reachable_event_ids),
            "physical_roster_digest": self.physical_roster_digest,
            "spec_digest": self.spec_digest,
            "program_digest": self.program_digest,
            "state_digest": self.state_digest,
            "processor_digest": self.processor_digest,
            "step_digest": self.step_digest,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "result_digest": self.result_digest}


@dataclass(frozen=True)
class BoundaryCostRecord:
    event_order: tuple[PolicyID, ...]
    physical_event_ids: tuple[PolicyID, ...]
    physical_costs: tuple[float, ...]
    policy_event_ids: tuple[PolicyID, ...]
    policy_costs: tuple[float, ...]
    metric_id: str
    physical_domain_tag: str
    policy_domain_tag: str
    physical_roster_digest: str
    eligibility_digest: str
    spec_digest: str
    restriction_residual: float
    schema_version: int = BOUNDARY_SCHEMA_VERSION
    result_digest: str = field(init=False)

    def __post_init__(self) -> None:
        event_order = _strict_tuple("cost event order", self.event_order)
        if not event_order or any(type(value) is not PolicyID for value in event_order):
            raise ValueError("cost event order mismatch")
        physical_ids = _strict_tuple("physical cost event IDs", self.physical_event_ids)
        policy_ids = _strict_tuple("policy cost event IDs", self.policy_event_ids)
        physical_costs = _strict_tuple("physical costs", self.physical_costs)
        policy_costs = _strict_tuple("policy costs", self.policy_costs)
        physical_indices = _subsequence(event_order, physical_ids, name="physical cost domain")
        policy_indices = _subsequence(event_order, policy_ids, name="policy cost domain")
        if not physical_ids or not policy_ids:
            raise ValueError("live boundary cost records require nonempty physical and policy domains")
        if len(physical_costs) != len(physical_ids) or len(policy_costs) != len(policy_ids):
            raise ValueError("boundary cost cardinality mismatch")
        for index, value in enumerate(physical_costs):
            _strict_cost(f"physical_costs[{index}]", value)
        for index, value in enumerate(policy_costs):
            _strict_cost(f"policy_costs[{index}]", value)
        physical_by_event = dict(zip(physical_ids, physical_costs))
        if any(value not in physical_by_event for value in policy_ids):
            raise ValueError("policy cost domain must be a subset of the physical domain")
        if any(not _same_float(cost, physical_by_event[value])
               for value, cost in zip(policy_ids, policy_costs)):
            raise ValueError("policy costs must exactly restrict the physical cost table")
        policy_index_set = set(policy_indices)
        if policy_indices != tuple(index for index in physical_indices if index in policy_index_set):
            raise ValueError("policy cost domain must preserve physical-domain order")
        _strict_id("boundary metric id", self.metric_id)
        if type(self.physical_domain_tag) is not str or self.physical_domain_tag != PHYSICAL_DOMAIN_TAG:
            raise ValueError("physical cost domain tag mismatch")
        if type(self.policy_domain_tag) is not str or self.policy_domain_tag != POLICY_DOMAIN_TAG:
            raise ValueError("policy cost domain tag mismatch")
        for name in ("physical_roster_digest", "eligibility_digest", "spec_digest"):
            if not _hex_digest(getattr(self, name)):
                raise ValueError(f"boundary cost {name} mismatch")
        _positive_zero("cost restriction residual", self.restriction_residual)
        if type(self.schema_version) is not int or self.schema_version != BOUNDARY_SCHEMA_VERSION:
            raise ValueError("boundary cost schema mismatch")
        object.__setattr__(self, "result_digest", _digest(
            "boundary_cost_record", self.semantic_dict()
        ))

    @property
    def physical_minimum(self) -> float:
        return min(self.physical_costs)

    @property
    def policy_minimum(self) -> float:
        return min(self.policy_costs)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "event_order": _id_wire(self.event_order),
            "physical_event_ids": _id_wire(self.physical_event_ids),
            "physical_costs": list(self.physical_costs),
            "physical_minimum": self.physical_minimum,
            "policy_event_ids": _id_wire(self.policy_event_ids),
            "policy_costs": list(self.policy_costs),
            "policy_minimum": self.policy_minimum,
            "metric_id": self.metric_id,
            "physical_domain_tag": self.physical_domain_tag,
            "policy_domain_tag": self.policy_domain_tag,
            "physical_roster_digest": self.physical_roster_digest,
            "eligibility_digest": self.eligibility_digest,
            "spec_digest": self.spec_digest,
            "restriction_residual": self.restriction_residual,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "result_digest": self.result_digest}


@dataclass(frozen=True)
class PolicyBoundarySelection:
    event_order: tuple[PolicyID, ...]
    candidate_event_ids: tuple[PolicyID, ...]
    owner_event_ids: tuple[PolicyID, ...]
    selected_event_id: PolicyID
    selected_cost: float
    selector_rule: str
    eligibility_digest: str
    cost_digest: str
    spec_digest: str
    schema_version: int = BOUNDARY_SCHEMA_VERSION
    result_digest: str = field(init=False)

    def __post_init__(self) -> None:
        event_order = _strict_tuple("boundary selection event order", self.event_order)
        candidates = _strict_tuple(
            "boundary selection candidates", self.candidate_event_ids
        )
        owners = _strict_tuple("boundary selection owners", self.owner_event_ids)
        if not event_order or any(type(value) is not PolicyID for value in event_order):
            raise ValueError("boundary selection event order mismatch")
        _subsequence(event_order, candidates, name="boundary selection candidates")
        _subsequence(candidates, owners, name="boundary selection owners")
        if not candidates or not owners or type(self.selected_event_id) is not PolicyID:
            raise ValueError("boundary selection requires candidates, owners, and selected event")
        if self.selected_event_id != owners[0]:
            raise ValueError("boundary selection must use first declared exact-minimum owner")
        _strict_cost("boundary selected cost", self.selected_cost)
        if type(self.selector_rule) is not str or self.selector_rule != BOUNDARY_SELECTOR_RULE:
            raise ValueError("boundary selection rule mismatch")
        for name in ("eligibility_digest", "cost_digest", "spec_digest"):
            if not _hex_digest(getattr(self, name)):
                raise ValueError(f"boundary selection {name} mismatch")
        if type(self.schema_version) is not int or self.schema_version != BOUNDARY_SCHEMA_VERSION:
            raise ValueError("boundary selection schema mismatch")
        object.__setattr__(self, "result_digest", _digest(
            "policy_boundary_selection", self.semantic_dict()
        ))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "event_order": _id_wire(self.event_order),
            "candidate_event_ids": _id_wire(self.candidate_event_ids),
            "owner_event_ids": _id_wire(self.owner_event_ids),
            "selected_event_id": self.selected_event_id.as_dict(),
            "selected_cost": self.selected_cost,
            "selector_rule": self.selector_rule,
            "eligibility_digest": self.eligibility_digest,
            "cost_digest": self.cost_digest,
            "spec_digest": self.spec_digest,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "result_digest": self.result_digest}


@dataclass(frozen=True)
class PolicyBoundaryCertificate:
    physical: PhysicalReachabilityRecord
    spec: FinitePolicyBoundarySpec
    step: PolicyStepRecord
    eligibility: PolicyEligibilityRecord
    costs: BoundaryCostRecord
    boundary_selection: PolicyBoundarySelection
    residuals: Mapping[str, Any]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = BOUNDARY_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    certificate_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if not all(type(value) is expected for value, expected in (
            (self.physical, PhysicalReachabilityRecord),
            (self.spec, FinitePolicyBoundarySpec),
            (self.step, PolicyStepRecord),
            (self.eligibility, PolicyEligibilityRecord),
            (self.costs, BoundaryCostRecord),
            (self.boundary_selection, PolicyBoundarySelection),
        )):
            raise ValueError("policy boundary certificate parent type mismatch")
        if (type(self.identity_schema_version) is not str
                or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
                or type(self.schema_version) is not int
                or self.schema_version != BOUNDARY_SCHEMA_VERSION):
            raise ValueError("policy boundary certificate schema mismatch")
        if (
            type(self.residuals) is not dict
            or type(self.identity_payloads) is not dict
            or type(self.identity_binding) is not dict
        ):
            raise ValueError("policy boundary certificate mappings must be exact built-in dicts")
        residuals = strict_json_snapshot(dict(self.residuals), path="boundary.residuals")
        if not type_exact_equal(residuals, _boundary_residuals()):
            raise ValueError("policy boundary residual tuple mismatch")
        payloads = strict_json_snapshot(
            dict(self.identity_payloads), path="boundary.identity_payloads"
        )
        binding = strict_json_snapshot(
            dict(self.identity_binding), path="boundary.identity_binding"
        )
        if tuple(payloads) != IDENTITY_MEMBERS or tuple(binding) != IDENTITY_MEMBERS:
            raise ValueError("policy boundary identity member order mismatch")
        if not type_exact_equal(canonical_identity_binding(payloads), binding):
            raise ValueError("policy boundary identity binding mismatch")
        object.__setattr__(self, "residuals", _freeze_json(residuals))
        object.__setattr__(self, "identity_payloads", _freeze_json(payloads))
        object.__setattr__(self, "identity_binding", _freeze_json(binding))
        binding_digest = identity_binding_digest(binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        object.__setattr__(self, "certificate_digest", _digest(
            "policy_boundary_certificate", self.semantic_dict()
        ))

    @property
    def realized_selection(self) -> SelectionResult:
        return self.step.selection

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "physical": self.physical.as_dict(),
            "spec": self.spec.as_dict(),
            "step": self.step.as_dict(),
            "eligibility": self.eligibility.as_dict(),
            "costs": self.costs.as_dict(),
            "realized_selection": self.step.selection.as_dict(),
            "boundary_selection": self.boundary_selection.as_dict(),
            "residuals": _thaw_json(self.residuals),
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {
            **self.semantic_dict(),
            "identity_binding_digest": self.identity_binding_digest,
            "certificate_digest": self.certificate_digest,
        }


def _id_tuple_from_wire(value: Any, *, name: str) -> tuple[PolicyID, ...]:
    if type(value) is not list:
        raise ValueError(f"{name} must be an exact list")
    return tuple(PolicyID.from_mapping(item) for item in value)


def _tuple_from_wire(value: Any, *, name: str) -> tuple[Any, ...]:
    if type(value) is not list:
        raise ValueError(f"{name} must be an exact list")
    return tuple(value)


def _roundtrip_issues(value: Any, expected_type: type, loader: Any, code: str) -> tuple[str, ...]:
    if type(value) is not expected_type:
        return (f"{code}_TYPE",)
    try:
        wire = value.as_dict()
        rebuilt = loader(wire)
        if not type_exact_equal(rebuilt.as_dict(), wire):
            return (f"{code}_WIRE",)
    except Exception:
        return (f"{code}_WIRE",)
    return ()


def physical_boundary_witness_from_mapping(value: Any) -> PhysicalBoundaryWitness:
    keys = (
        "boundary_id", "position", "event_id", "disposition", "cost", "witness",
        "void_reason", "physical_parent_digest", "source_id", "controller_id",
        "chart_id", "frame_id", "metric_id", "consumer_id", "operating_point_id",
        "schema_version", "witness_digest",
    )
    wire = _exact_mapping(value, keys, name="PhysicalBoundaryWitness")
    record = PhysicalBoundaryWitness(
        boundary_id=wire["boundary_id"],
        position=wire["position"],
        event_id=PolicyID.from_mapping(wire["event_id"]),
        disposition=wire["disposition"],
        cost=wire["cost"],
        witness=wire["witness"],
        void_reason=wire["void_reason"],
        physical_parent_digest=wire["physical_parent_digest"],
        source_id=wire["source_id"],
        controller_id=wire["controller_id"],
        chart_id=wire["chart_id"],
        frame_id=wire["frame_id"],
        metric_id=wire["metric_id"],
        consumer_id=wire["consumer_id"],
        operating_point_id=wire["operating_point_id"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("PhysicalBoundaryWitness digest/wire mismatch")
    return record


def physical_reachability_from_mapping(value: Any) -> PhysicalReachabilityRecord:
    keys = (
        "roster_id", "event_order", "witnesses", "physical_mask", "reachable_event_ids",
        "identity_schema_version", "schema_version", "record_digest",
    )
    wire = _exact_mapping(value, keys, name="PhysicalReachabilityRecord")
    if type(wire["witnesses"]) is not list or type(wire["physical_mask"]) is not list:
        raise ValueError("PhysicalReachabilityRecord list wire mismatch")
    record = PhysicalReachabilityRecord(
        roster_id=wire["roster_id"],
        event_order=_id_tuple_from_wire(wire["event_order"], name="physical.event_order"),
        witnesses=tuple(
            physical_boundary_witness_from_mapping(item) for item in wire["witnesses"]
        ),
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    # These are derived fields and therefore must survive exact replay too.
    _id_tuple_from_wire(wire["reachable_event_ids"], name="physical.reachable_event_ids")
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("PhysicalReachabilityRecord digest/wire mismatch")
    return record


def policy_boundary_spec_from_mapping(value: Any) -> FinitePolicyBoundarySpec:
    keys = (
        "spec_id", "event_order", "physical_roster_digest", "program_digest",
        "state_digest", "cost_metric_id", "selector_rule", "physical_domain_tag",
        "policy_domain_tag", "identity_schema_version", "schema_version", "spec_digest",
    )
    wire = _exact_mapping(value, keys, name="FinitePolicyBoundarySpec")
    record = FinitePolicyBoundarySpec(
        spec_id=wire["spec_id"],
        event_order=_id_tuple_from_wire(wire["event_order"], name="boundary_spec.event_order"),
        physical_roster_digest=wire["physical_roster_digest"],
        program_digest=wire["program_digest"],
        state_digest=wire["state_digest"],
        cost_metric_id=wire["cost_metric_id"],
        selector_rule=wire["selector_rule"],
        physical_domain_tag=wire["physical_domain_tag"],
        policy_domain_tag=wire["policy_domain_tag"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("FinitePolicyBoundarySpec digest/wire mismatch")
    return record


def policy_eligibility_from_mapping(value: Any) -> PolicyEligibilityRecord:
    keys = (
        "event_order", "physical_mask", "eligible_mask", "policy_reachable_mask",
        "eligible_event_ids", "policy_reachable_event_ids", "physical_roster_digest",
        "spec_digest", "program_digest", "state_digest", "processor_digest", "step_digest",
        "schema_version", "result_digest",
    )
    wire = _exact_mapping(value, keys, name="PolicyEligibilityRecord")
    record = PolicyEligibilityRecord(
        event_order=_id_tuple_from_wire(wire["event_order"], name="eligibility.event_order"),
        physical_mask=_tuple_from_wire(wire["physical_mask"], name="eligibility.physical_mask"),
        eligible_mask=_tuple_from_wire(wire["eligible_mask"], name="eligibility.eligible_mask"),
        policy_reachable_mask=_tuple_from_wire(
            wire["policy_reachable_mask"], name="eligibility.policy_reachable_mask"
        ),
        physical_roster_digest=wire["physical_roster_digest"],
        spec_digest=wire["spec_digest"],
        program_digest=wire["program_digest"],
        state_digest=wire["state_digest"],
        processor_digest=wire["processor_digest"],
        step_digest=wire["step_digest"],
        schema_version=wire["schema_version"],
    )
    _id_tuple_from_wire(wire["eligible_event_ids"], name="eligibility.eligible_event_ids")
    _id_tuple_from_wire(
        wire["policy_reachable_event_ids"], name="eligibility.policy_reachable_event_ids"
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("PolicyEligibilityRecord digest/wire mismatch")
    return record


def boundary_cost_from_mapping(value: Any) -> BoundaryCostRecord:
    keys = (
        "event_order", "physical_event_ids", "physical_costs", "physical_minimum",
        "policy_event_ids", "policy_costs", "policy_minimum", "metric_id",
        "physical_domain_tag", "policy_domain_tag", "physical_roster_digest",
        "eligibility_digest", "spec_digest", "restriction_residual", "schema_version",
        "result_digest",
    )
    wire = _exact_mapping(value, keys, name="BoundaryCostRecord")
    record = BoundaryCostRecord(
        event_order=_id_tuple_from_wire(wire["event_order"], name="cost.event_order"),
        physical_event_ids=_id_tuple_from_wire(
            wire["physical_event_ids"], name="cost.physical_event_ids"
        ),
        physical_costs=_tuple_from_wire(wire["physical_costs"], name="cost.physical_costs"),
        policy_event_ids=_id_tuple_from_wire(
            wire["policy_event_ids"], name="cost.policy_event_ids"
        ),
        policy_costs=_tuple_from_wire(wire["policy_costs"], name="cost.policy_costs"),
        metric_id=wire["metric_id"],
        physical_domain_tag=wire["physical_domain_tag"],
        policy_domain_tag=wire["policy_domain_tag"],
        physical_roster_digest=wire["physical_roster_digest"],
        eligibility_digest=wire["eligibility_digest"],
        spec_digest=wire["spec_digest"],
        restriction_residual=wire["restriction_residual"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("BoundaryCostRecord digest/wire mismatch")
    return record


def policy_boundary_selection_from_mapping(value: Any) -> PolicyBoundarySelection:
    keys = (
        "event_order", "candidate_event_ids", "owner_event_ids", "selected_event_id",
        "selected_cost", "selector_rule", "eligibility_digest", "cost_digest",
        "spec_digest", "schema_version", "result_digest",
    )
    wire = _exact_mapping(value, keys, name="PolicyBoundarySelection")
    record = PolicyBoundarySelection(
        event_order=_id_tuple_from_wire(wire["event_order"], name="selection.event_order"),
        candidate_event_ids=_id_tuple_from_wire(
            wire["candidate_event_ids"], name="selection.candidate_event_ids"
        ),
        owner_event_ids=_id_tuple_from_wire(
            wire["owner_event_ids"], name="selection.owner_event_ids"
        ),
        selected_event_id=PolicyID.from_mapping(wire["selected_event_id"]),
        selected_cost=wire["selected_cost"],
        selector_rule=wire["selector_rule"],
        eligibility_digest=wire["eligibility_digest"],
        cost_digest=wire["cost_digest"],
        spec_digest=wire["spec_digest"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("PolicyBoundarySelection digest/wire mismatch")
    return record


def policy_boundary_from_mapping(value: Any) -> PolicyBoundaryCertificate:
    keys = (
        "physical", "spec", "step", "eligibility", "costs", "realized_selection",
        "boundary_selection", "residuals", "identity_payloads", "identity_binding",
        "identity_schema_version", "schema_version", "identity_binding_digest",
        "certificate_digest",
    )
    wire = _exact_mapping(value, keys, name="PolicyBoundaryCertificate")
    record = PolicyBoundaryCertificate(
        physical=physical_reachability_from_mapping(wire["physical"]),
        spec=policy_boundary_spec_from_mapping(wire["spec"]),
        step=step_from_mapping(wire["step"]),
        eligibility=policy_eligibility_from_mapping(wire["eligibility"]),
        costs=boundary_cost_from_mapping(wire["costs"]),
        boundary_selection=policy_boundary_selection_from_mapping(wire["boundary_selection"]),
        residuals=wire["residuals"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("PolicyBoundaryCertificate digest/wire mismatch")
    issues = validate_policy_boundary(
        record,
        expected_physical_digest=record.physical.record_digest,
        expected_spec_digest=record.spec.spec_digest,
        expected_program_digest=record.step.program.program_record_digest,
        expected_step_digest=record.step.record_digest,
        expected_step_identity_binding=wire["step"]["identity_binding"],
        expected_identity_binding=wire["identity_binding"],
        expected_certificate_digest=record.certificate_digest,
    )
    if issues:
        raise ValueError(f"PolicyBoundaryCertificate semantic mismatch: {issues}")
    return record


def physical_reachability_issues(record: Any) -> tuple[str, ...]:
    if type(record) is not PhysicalReachabilityRecord:
        return ("PHYSICAL_TYPE",)
    try:
        witnesses = record.witnesses
        if type(witnesses) is tuple:
            for witness in witnesses:
                if type(witness) is PhysicalBoundaryWitness and witness.disposition == "REACHABLE":
                    try:
                        _strict_cost("physical witness cost", witness.cost)
                    except Exception:
                        return ("PHYSICAL_COST",)
    except Exception:
        return ("PHYSICAL_WIRE",)
    return _roundtrip_issues(
        record, PhysicalReachabilityRecord, physical_reachability_from_mapping, "PHYSICAL"
    )


def boundary_spec_issues(record: Any) -> tuple[str, ...]:
    return _roundtrip_issues(
        record, FinitePolicyBoundarySpec, policy_boundary_spec_from_mapping, "BOUNDARY_SPEC"
    )


def _eligibility_issues(record: Any) -> tuple[str, ...]:
    return _roundtrip_issues(
        record, PolicyEligibilityRecord, policy_eligibility_from_mapping, "ELIGIBILITY"
    )


def _cost_issues(record: Any) -> tuple[str, ...]:
    return _roundtrip_issues(record, BoundaryCostRecord, boundary_cost_from_mapping, "COST")


def _selection_issues(record: Any) -> tuple[str, ...]:
    return _roundtrip_issues(
        record, PolicyBoundarySelection, policy_boundary_selection_from_mapping, "BOUNDARY_SELECTION"
    )


def _boundary_parent_issues(
    physical: PhysicalReachabilityRecord,
    spec: FinitePolicyBoundarySpec,
    step: PolicyStepRecord,
) -> tuple[str, ...]:
    issues: list[str] = []
    if spec.physical_roster_digest != physical.record_digest:
        issues.append("PHYSICAL_PARENT")
    if spec.program_digest != step.program.program_record_digest:
        issues.append("PROGRAM_PARENT")
    if spec.state_digest != step.pre_state.state_digest:
        issues.append("STATE_PARENT")
    if physical.event_order != spec.event_order:
        issues.append("EVENT_ORDER")
    try:
        _subsequence(step.program.candidate_order, spec.event_order, name="boundary event incidence")
    except Exception:
        issues.append("EVENT_INCIDENCE")
    if any(witness.metric_id != spec.cost_metric_id for witness in physical.witnesses):
        issues.append("COST_METRIC")
    return tuple(dict.fromkeys(issues))


def _validated_step_issues(step: PolicyStepRecord) -> tuple[str, ...]:
    try:
        wire = step.as_dict()
        return validate_policy_step(
            step,
            expected_program_digest=step.program.program_record_digest,
            expected_identity_binding=wire["identity_binding"],
            expected_record_digest=step.record_digest,
        )
    except Exception:
        return ("STEP_WIRE",)


def derive_policy_eligibility(
    physical: PhysicalReachabilityRecord,
    spec: FinitePolicyBoundarySpec,
    step: PolicyStepRecord,
) -> PolicyEligibilityRecord:
    """Restrict one physical roster by the exact P1 processor-eligible support."""
    if physical_reachability_issues(physical):
        raise ValueError("physical roster mismatch")
    if boundary_spec_issues(spec):
        raise ValueError("boundary spec mismatch")
    if type(step) is not PolicyStepRecord or _validated_step_issues(step):
        raise ValueError("policy step mismatch")
    parent_issues = _boundary_parent_issues(physical, spec, step)
    if parent_issues:
        raise ValueError(f"boundary parent mismatch: {parent_issues}")
    eligible_set = set(step.processor.eligible_support)
    physical_mask = physical.physical_mask
    eligible_mask = tuple(event in eligible_set for event in spec.event_order)
    policy_mask = tuple(
        physical_value and eligible_value
        for physical_value, eligible_value in zip(physical_mask, eligible_mask)
    )
    return PolicyEligibilityRecord(
        event_order=spec.event_order,
        physical_mask=physical_mask,
        eligible_mask=eligible_mask,
        policy_reachable_mask=policy_mask,
        physical_roster_digest=physical.record_digest,
        spec_digest=spec.spec_digest,
        program_digest=step.program.program_record_digest,
        state_digest=step.pre_state.state_digest,
        processor_digest=step.processor.result_digest,
        step_digest=step.record_digest,
    )


def restrict_boundary_costs(
    physical: PhysicalReachabilityRecord,
    eligibility: PolicyEligibilityRecord,
    spec: FinitePolicyBoundarySpec,
) -> BoundaryCostRecord:
    """Apply exact order-preserving restriction to the one declared physical cost law."""
    if physical_reachability_issues(physical) or boundary_spec_issues(spec):
        raise ValueError("boundary parent mismatch")
    if _eligibility_issues(eligibility):
        raise ValueError("eligibility record mismatch")
    if (
        eligibility.event_order != physical.event_order
        or spec.event_order != physical.event_order
        or eligibility.physical_mask != physical.physical_mask
        or eligibility.physical_roster_digest != physical.record_digest
        or eligibility.spec_digest != spec.spec_digest
        or any(witness.metric_id != spec.cost_metric_id for witness in physical.witnesses)
    ):
        raise ValueError("boundary cost parent mismatch")
    physical_ids: list[PolicyID] = []
    physical_costs: list[float] = []
    policy_ids: list[PolicyID] = []
    policy_costs: list[float] = []
    for witness, policy_live in zip(physical.witnesses, eligibility.policy_reachable_mask):
        if witness.disposition != "REACHABLE":
            continue
        if type(witness.cost) is not float:
            raise ValueError("reachable witness cost mismatch")
        physical_ids.append(witness.event_id)
        physical_costs.append(witness.cost)
        if policy_live:
            policy_ids.append(witness.event_id)
            policy_costs.append(witness.cost)
    if not physical_ids or not policy_ids:
        raise ValueError("live boundary cost domains must be nonempty")
    return BoundaryCostRecord(
        event_order=physical.event_order,
        physical_event_ids=tuple(physical_ids),
        physical_costs=tuple(physical_costs),
        policy_event_ids=tuple(policy_ids),
        policy_costs=tuple(policy_costs),
        metric_id=spec.cost_metric_id,
        physical_domain_tag=spec.physical_domain_tag,
        policy_domain_tag=spec.policy_domain_tag,
        physical_roster_digest=physical.record_digest,
        eligibility_digest=eligibility.result_digest,
        spec_digest=spec.spec_digest,
        restriction_residual=0.0,
    )


def select_policy_boundary(
    eligibility: PolicyEligibilityRecord,
    costs: BoundaryCostRecord,
    spec: FinitePolicyBoundarySpec,
) -> PolicyBoundarySelection:
    """Select the exact restricted-cost minimum and retain every exact tie owner."""
    if _eligibility_issues(eligibility) or _cost_issues(costs) or boundary_spec_issues(spec):
        raise ValueError("boundary selection parent mismatch")
    if (
        costs.event_order != eligibility.event_order
        or spec.event_order != eligibility.event_order
        or costs.policy_event_ids != eligibility.policy_reachable_event_ids
        or costs.eligibility_digest != eligibility.result_digest
        or costs.spec_digest != spec.spec_digest
        or costs.metric_id != spec.cost_metric_id
    ):
        raise ValueError("boundary selection parent mismatch")
    minimum = min(costs.policy_costs)
    owners = tuple(
        event for event, cost in zip(costs.policy_event_ids, costs.policy_costs)
        if _same_float(cost, minimum)
    )
    return PolicyBoundarySelection(
        event_order=spec.event_order,
        candidate_event_ids=costs.policy_event_ids,
        owner_event_ids=owners,
        selected_event_id=owners[0],
        selected_cost=minimum,
        selector_rule=spec.selector_rule,
        eligibility_digest=eligibility.result_digest,
        cost_digest=costs.result_digest,
        spec_digest=spec.spec_digest,
    )


def policy_boundary_identity_projection(
    physical: PhysicalReachabilityRecord,
    spec: FinitePolicyBoundarySpec,
    step: PolicyStepRecord,
    eligibility: PolicyEligibilityRecord,
    costs: BoundaryCostRecord,
    boundary_selection: PolicyBoundarySelection,
) -> dict[str, Any]:
    """Project the all-nine FM.767 payloads fixed by the complete P3 parent chain."""
    if (
        physical_reachability_issues(physical)
        or boundary_spec_issues(spec)
        or _validated_step_issues(step)
        or _eligibility_issues(eligibility)
        or _cost_issues(costs)
        or _selection_issues(boundary_selection)
    ):
        raise ValueError("policy boundary identity parent mismatch")
    try:
        expected_eligibility = derive_policy_eligibility(physical, spec, step)
        expected_costs = restrict_boundary_costs(physical, expected_eligibility, spec)
        expected_selection = select_policy_boundary(expected_eligibility, expected_costs, spec)
    except Exception as exc:
        raise ValueError("policy boundary identity parent mismatch") from exc
    if (
        not type_exact_equal(eligibility.as_dict(), expected_eligibility.as_dict())
        or not type_exact_equal(costs.as_dict(), expected_costs.as_dict())
        or not type_exact_equal(boundary_selection.as_dict(), expected_selection.as_dict())
    ):
        raise ValueError("policy boundary identity parent mismatch")
    pre_state = step.pre_state.semantic_dict()
    post_state = step.post_state.semantic_dict()
    values: dict[str, Any] = {
        "source": {
            "roster_id": physical.roster_id,
            "physical_roster_digest": physical.record_digest,
            "source_ids": [witness.source_id for witness in physical.witnesses],
            "physical_parent_digests": [
                witness.physical_parent_digest for witness in physical.witnesses
            ],
            "witness_digests": [witness.witness_digest for witness in physical.witnesses],
        },
        "frame": {
            "chart_ids": [witness.chart_id for witness in physical.witnesses],
            "frame_ids": [witness.frame_id for witness in physical.witnesses],
        },
        "consumer": {
            "boundary_spec_id": spec.spec_id,
            "boundary_ids": [witness.boundary_id for witness in physical.witnesses],
            "event_ids": _id_wire(spec.event_order),
            "consumer_ids": [witness.consumer_id for witness in physical.witnesses],
        },
        "committee": {"pre": pre_state["committee"], "post": post_state["committee"]},
        "branch": {"pre": pre_state["branch"], "post": post_state["branch"]},
        "metric": {
            "cost_metric_id": spec.cost_metric_id,
            "physical_domain_tag": spec.physical_domain_tag,
            "policy_domain_tag": spec.policy_domain_tag,
        },
        "artifact": {
            "physical_roster_digest": physical.record_digest,
            "boundary_spec_digest": spec.spec_digest,
            "program_digest": step.program.program_record_digest,
            "step_digest": step.record_digest,
            "score_digest": step.score_digest,
            "pre_state_digest": step.pre_state.state_digest,
            "post_state_digest": step.post_state.state_digest,
            "processor_digest": step.processor.result_digest,
            "realized_selection_digest": step.selection.result_digest,
            "eligibility_digest": eligibility.result_digest,
            "cost_digest": costs.result_digest,
            "boundary_selection_digest": boundary_selection.result_digest,
        },
        "reference": {
            "operating_point_ids": [
                witness.operating_point_id for witness in physical.witnesses
            ],
        },
        "policy": {
            "program_digest": step.program.program_record_digest,
            "processor_digest": step.processor.result_digest,
            "eligible_support": _id_wire(step.processor.eligible_support),
            "realized_event_id": step.selection.selected_event_id.as_dict(),
            "realized_selection_digest": step.selection.result_digest,
            "boundary_spec_digest": spec.spec_digest,
            "selector_rule": spec.selector_rule,
            "policy_reachable_event_ids": _id_wire(eligibility.policy_reachable_event_ids),
            "boundary_owner_event_ids": _id_wire(boundary_selection.owner_event_ids),
            "boundary_event_id": boundary_selection.selected_event_id.as_dict(),
            "boundary_selection_digest": boundary_selection.result_digest,
        },
    }
    ordered = {member: values[member] for member in IDENTITY_MEMBERS}
    return strict_json_snapshot(ordered, path="policy_boundary.identity_projection")


def _identity_precheck(
    identity_payloads: Any,
    expected_identity_binding: Any,
    identity_schema_version: Any,
) -> tuple[tuple[dict[str, Any], dict[str, Any]] | None, str | None]:
    if type(identity_schema_version) is not str or identity_schema_version != IDENTITY_SCHEMA_VERSION:
        return None, "identity_schema_mismatch"
    if type(identity_payloads) is not dict or tuple(identity_payloads) != IDENTITY_MEMBERS:
        return None, "identity_member_set_mismatch"
    if type(expected_identity_binding) is not dict or tuple(expected_identity_binding) != IDENTITY_MEMBERS:
        return None, "invalid_identity_binding"
    try:
        payloads = strict_json_snapshot(identity_payloads, path="policy_boundary.identity_payloads")
        binding = strict_json_snapshot(
            expected_identity_binding, path="policy_boundary.expected_identity_binding"
        )
        canonical = canonical_identity_binding(payloads)
    except Exception:
        return None, "invalid_identity_binding"
    if (
        identity_binding_issues(
            binding, expected=canonical, identity_schema_version=identity_schema_version
        )
        or not type_exact_equal(binding, canonical)
    ):
        return None, "identity_binding_mismatch"
    return (payloads, binding), None


def _pre_refusal(
    reason: str,
    detail: Mapping[str, Any],
    *,
    program_digest: Any,
    identity_payloads: Any,
    identity_binding: Any,
) -> PolicyRefusal:
    return pre_binding_refusal(
        reason,
        "policy_boundary",
        detail,
        attempted_identity_payloads=identity_payloads,
        attempted_identity_binding=identity_binding,
        program_digest=program_digest if _hex_digest(program_digest) else None,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
    )


def _bound_refusal(
    reason: str,
    detail: Mapping[str, Any],
    *,
    program_digest: str,
    identity_binding: Mapping[str, Any],
) -> PolicyRefusal:
    return post_binding_refusal(
        reason,
        "policy_boundary",
        detail,
        program_digest=program_digest,
        identity_binding=identity_binding,
    )


def compile_policy_boundary(
    physical: PhysicalReachabilityRecord,
    spec: FinitePolicyBoundarySpec,
    step: PolicyStepRecord,
    *,
    expected_physical_digest: str,
    expected_spec_digest: str,
    expected_program_digest: str,
    expected_step_digest: str,
    expected_step_identity_binding: Mapping[str, Any],
    identity_payloads: Mapping[str, Any],
    expected_identity_binding: Mapping[str, Any],
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
    expected_certificate_digest: str | None = None,
) -> PolicyBoundaryCertificate | PolicyRefusal:
    """Compile the exact finite P3 boundary from already-read, externally pinned parents."""
    program_digest = (
        step.program.program_record_digest
        if type(step) is PolicyStepRecord and hasattr(step, "program")
        and hasattr(step.program, "program_record_digest")
        else expected_program_digest
    )
    physical_issues = physical_reachability_issues(physical)
    if physical_issues:
        reason = "boundary_cost_mismatch" if "PHYSICAL_COST" in physical_issues else "physical_roster_mismatch"
        return _pre_refusal(
            reason, {"issues": list(physical_issues)}, program_digest=program_digest,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
        )
    spec_issues = boundary_spec_issues(spec)
    if spec_issues:
        return _pre_refusal(
            "boundary_spec_mismatch", {"issues": list(spec_issues)},
            program_digest=program_digest, identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    try:
        step_wire = step.as_dict() if type(step) is PolicyStepRecord else None
        step_schema_ok = (
            type(step) is PolicyStepRecord
            and type(step.schema_version) is int
            and step.schema_version == POLICY_SCHEMA_VERSION
            and type(step.identity_schema_version) is str
            and step.identity_schema_version == IDENTITY_SCHEMA_VERSION
            and type(step_wire) is dict
        )
    except Exception:
        step_schema_ok = False
        step_wire = None
    if not step_schema_ok:
        return _pre_refusal(
            "strict_wire_mismatch", {}, program_digest=program_digest,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
        )
    pins_ok = (
        _hex_digest(expected_physical_digest)
        and _hex_digest(expected_spec_digest)
        and _hex_digest(expected_program_digest)
        and _hex_digest(expected_step_digest)
        and physical.record_digest == expected_physical_digest
        and spec.spec_digest == expected_spec_digest
        and step.program.program_record_digest == expected_program_digest
        and step.record_digest == expected_step_digest
        and type(expected_step_identity_binding) is dict
        and type_exact_equal(step_wire["identity_binding"], expected_step_identity_binding)
    )
    if not pins_ok:
        return _pre_refusal(
            "parent_digest_mismatch", {}, program_digest=program_digest,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
        )
    identity, identity_reason = _identity_precheck(
        identity_payloads, expected_identity_binding, identity_schema_version
    )
    if identity is None:
        detail = (
            {
                "expected": IDENTITY_SCHEMA_VERSION,
                "attempted_type": type(identity_schema_version).__name__,
                "attempted_value": str(identity_schema_version),
            }
            if identity_reason == "identity_schema_mismatch" else {}
        )
        return _pre_refusal(
            identity_reason or "invalid_identity_binding", detail,
            program_digest=program_digest, identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    payloads, binding = identity
    step_issues = validate_policy_step(
        step,
        expected_program_digest=expected_program_digest,
        expected_identity_binding=expected_step_identity_binding,
        expected_record_digest=expected_step_digest,
    )
    if step_issues:
        return _bound_refusal(
            "parent_digest_mismatch", {"issues": list(step_issues)},
            program_digest=expected_program_digest, identity_binding=binding,
        )
    parent_issues = _boundary_parent_issues(physical, spec, step)
    if parent_issues:
        if any(issue in {"EVENT_ORDER", "EVENT_INCIDENCE"} for issue in parent_issues):
            reason = "boundary_event_mismatch"
        elif "COST_METRIC" in parent_issues:
            reason = "boundary_cost_mismatch"
        else:
            reason = "parent_digest_mismatch"
        return _bound_refusal(
            reason, {"issues": list(parent_issues)}, program_digest=expected_program_digest,
            identity_binding=binding,
        )
    try:
        eligibility = derive_policy_eligibility(physical, spec, step)
    except Exception as exc:
        return _bound_refusal(
            "boundary_event_mismatch", {"error": type(exc).__name__},
            program_digest=expected_program_digest, identity_binding=binding,
        )
    if not any(eligibility.physical_mask):
        return _bound_refusal(
            "no_physical_boundary", {}, program_digest=expected_program_digest,
            identity_binding=binding,
        )
    if not any(eligibility.eligible_mask):
        return _bound_refusal(
            "no_eligible_boundary", {}, program_digest=expected_program_digest,
            identity_binding=binding,
        )
    if not any(eligibility.policy_reachable_mask):
        return _bound_refusal(
            "no_policy_boundary", {}, program_digest=expected_program_digest,
            identity_binding=binding,
        )
    try:
        costs = restrict_boundary_costs(physical, eligibility, spec)
    except Exception as exc:
        return _bound_refusal(
            "boundary_cost_mismatch", {"error": type(exc).__name__},
            program_digest=expected_program_digest, identity_binding=binding,
        )
    try:
        boundary_selection = select_policy_boundary(eligibility, costs, spec)
    except Exception as exc:
        return _bound_refusal(
            "boundary_selection_mismatch", {"error": type(exc).__name__},
            program_digest=expected_program_digest, identity_binding=binding,
        )
    try:
        projection = policy_boundary_identity_projection(
            physical, spec, step, eligibility, costs, boundary_selection
        )
    except Exception as exc:
        return _bound_refusal(
            "identity_binding_mismatch", {"error": type(exc).__name__},
            program_digest=expected_program_digest, identity_binding=binding,
        )
    if any(
        member not in payloads or not type_exact_equal(payloads[member], projection[member])
        for member in IDENTITY_MEMBERS
    ):
        return _bound_refusal(
            "identity_binding_mismatch", {"issue": "FIXED_PROJECTION"},
            program_digest=expected_program_digest, identity_binding=binding,
        )
    try:
        certificate = PolicyBoundaryCertificate(
            physical=physical,
            spec=spec,
            step=step,
            eligibility=eligibility,
            costs=costs,
            boundary_selection=boundary_selection,
            residuals=_boundary_residuals(),
            identity_payloads=payloads,
            identity_binding=binding,
            identity_schema_version=identity_schema_version,
        )
    except Exception as exc:
        return _bound_refusal(
            "boundary_selection_mismatch", {"error": type(exc).__name__},
            program_digest=expected_program_digest, identity_binding=binding,
        )
    if expected_certificate_digest is not None and (
        not _hex_digest(expected_certificate_digest)
        or certificate.certificate_digest != expected_certificate_digest
    ):
        return _bound_refusal(
            "record_digest_mismatch", {}, program_digest=expected_program_digest,
            identity_binding=binding,
        )
    return certificate


def validate_policy_boundary(
    certificate: PolicyBoundaryCertificate,
    *,
    expected_physical_digest: str,
    expected_spec_digest: str,
    expected_program_digest: str,
    expected_step_digest: str,
    expected_step_identity_binding: Mapping[str, Any],
    expected_identity_binding: Mapping[str, Any],
    expected_certificate_digest: str | None = None,
) -> tuple[str, ...]:
    """Deeply rebuild the complete P3 relation against detached external pins."""
    if type(certificate) is not PolicyBoundaryCertificate:
        return ("CERTIFICATE_TYPE",)
    try:
        wire = certificate.as_dict()
    except Exception:
        return ("CERTIFICATE_WIRE",)
    issues: list[str] = []
    issues.extend(physical_reachability_issues(certificate.physical))
    issues.extend(boundary_spec_issues(certificate.spec))
    issues.extend(_eligibility_issues(certificate.eligibility))
    issues.extend(_cost_issues(certificate.costs))
    issues.extend(_selection_issues(certificate.boundary_selection))
    if issues:
        return tuple(dict.fromkeys(issues))
    rebuilt = compile_policy_boundary(
        certificate.physical,
        certificate.spec,
        certificate.step,
        expected_physical_digest=expected_physical_digest,
        expected_spec_digest=expected_spec_digest,
        expected_program_digest=expected_program_digest,
        expected_step_digest=expected_step_digest,
        expected_step_identity_binding=expected_step_identity_binding,
        identity_payloads=wire["identity_payloads"],
        expected_identity_binding=expected_identity_binding,
        identity_schema_version=certificate.identity_schema_version,
        expected_certificate_digest=expected_certificate_digest,
    )
    if isinstance(rebuilt, PolicyRefusal):
        return (f"RECOMPILE_{rebuilt.reason.upper()}",)
    if not type_exact_equal(rebuilt.as_dict(), wire):
        issues.append("CERTIFICATE_RECOMPOSITION")
    return tuple(dict.fromkeys(issues))

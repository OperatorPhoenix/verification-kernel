"""Strict ordered finite-policy tape records for Run Queue FP-13 P2.

This drawer is pure-data.  It composes already-compiled P1 ``PolicyStepRecord``
parents, precomputed event-value rows, and realized ``PolicyTapeSlice`` parents.
It never accepts or invokes a model, backend, forward route, event callback, or
projection callback.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Mapping

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..protocol.manifest import manifest_digest
from ..terminal.schema import (
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)
from ..telescope.tape import EVENT_STATUS, earliest_event
from .program import validate_policy_step
from .schema import (
    POLICY_SCHEMA_VERSION,
    CompletePolicyState,
    PolicyID,
    PolicyRefusal,
    PolicyStepRecord,
    PolicyTapeSlice,
    _freeze_json,
    _hex_digest,
    _snapshot_array,
    _thaw_json,
    array_from_wire,
    array_wire,
    post_binding_refusal,
    pre_binding_refusal,
    step_from_mapping,
    strict_json_snapshot,
    type_exact_equal,
)

__all__ = [
    "PolicyTapeSource",
    "PolicyEventSpec",
    "PolicyEventSchedule",
    "PolicyEventResolution",
    "PolicyTape",
    "policy_tape_source_issues",
    "policy_event_schedule_issues",
    "policy_event_resolution_issues",
    "policy_tape_issues",
    "policy_tape_identity_projection",
    "read_policy_tape_slice",
    "resolve_policy_event_schedule",
    "compile_policy_tape",
    "validate_policy_tape",
]


_STAGES = frozenset({"SUPPORT", "SELECTION", "GUARD", "EXTERNAL"})
_TRAJECTORY_DISPOSITIONS = frozenset({"RESTART", "STOP", "ROUTE", "RIGHT_CENSORED"})


def _digest(tag: str, payload: Any) -> str:
    return manifest_digest({tag: payload, "schema_version": POLICY_SCHEMA_VERSION})


def _strict_hex(value: Any) -> bool:
    return type(value) is str and _hex_digest(value)


def _strict_tuple(value: Any, *, name: str) -> tuple[Any, ...]:
    if type(value) is not tuple:
        raise ValueError(f"{name} must be an exact tuple")
    return value


def _snapshot_binding(value: Any, *, path: str) -> Any:
    return _freeze_json(strict_json_snapshot(_thaw_json(value), path=path))


def _wire_equal(left: Any, right: Any) -> bool:
    return type_exact_equal(_thaw_json(left), _thaw_json(right))


@dataclass(frozen=True)
class PolicyTapeSource:
    """The complete containing realized-input source for a finite policy chamber."""

    program_digest: str
    slices: tuple[PolicyTapeSlice, ...]
    start_cursor: int
    schema_version: int = POLICY_SCHEMA_VERSION
    end_cursor: int = field(init=False)
    slice_count: int = field(init=False)
    slice_digests: tuple[str, ...] = field(init=False)
    source_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if not _strict_hex(self.program_digest):
            raise ValueError("PolicyTapeSource program digest mismatch")
        if type(self.schema_version) is not int or self.schema_version != POLICY_SCHEMA_VERSION:
            raise ValueError("PolicyTapeSource schema mismatch")
        if type(self.start_cursor) is not int or self.start_cursor < 0:
            raise ValueError("PolicyTapeSource start cursor must be a nonnegative built-in int")
        source_slices = _strict_tuple(self.slices, name="PolicyTapeSource.slices")
        if any(type(item) is not PolicyTapeSlice for item in source_slices):
            raise ValueError("PolicyTapeSource slices require PolicyTapeSlice parents")
        snapshots = tuple(PolicyTapeSlice.from_mapping(item.as_dict()) for item in source_slices)
        if snapshots:
            if snapshots[0].start != self.start_cursor:
                raise ValueError("PolicyTapeSource start cursor mismatch")
            for left, right in zip(snapshots, snapshots[1:]):
                if left.end != right.start:
                    raise ValueError("PolicyTapeSource slices are not contiguous")
            end_cursor = snapshots[-1].end
        else:
            end_cursor = self.start_cursor
        object.__setattr__(self, "slices", snapshots)
        object.__setattr__(self, "end_cursor", end_cursor)
        object.__setattr__(self, "slice_count", len(snapshots))
        object.__setattr__(self, "slice_digests", tuple(item.tape_digest for item in snapshots))
        object.__setattr__(self, "source_digest", _digest("policy_tape_source", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "program_digest": self.program_digest,
            "slices": [item.as_dict() for item in self.slices],
            "start_cursor": self.start_cursor,
            "end_cursor": self.end_cursor,
            "slice_count": self.slice_count,
            "slice_digests": list(self.slice_digests),
        }

    def as_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            **self.semantic_dict(),
            "source_digest": self.source_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "PolicyTapeSource":
        required = {
            "schema_version", "program_digest", "slices", "start_cursor", "end_cursor",
            "slice_count", "slice_digests", "source_digest",
        }
        if type(value) is not dict or set(value) != required:
            raise ValueError("PolicyTapeSource wire mismatch")
        if type(value["slices"]) is not list or type(value["slice_digests"]) is not list:
            raise ValueError("PolicyTapeSource tuple wire mismatch")
        record = cls(
            value["program_digest"],
            tuple(PolicyTapeSlice.from_mapping(item) for item in value["slices"]),
            value["start_cursor"],
            value["schema_version"],
        )
        if not type_exact_equal(record.as_dict(), value):
            raise ValueError("PolicyTapeSource digest/wire mismatch")
        return record


@dataclass(frozen=True)
class PolicyEventSpec:
    """One predeclared FM.184 wall in the policy-stage namespace."""

    event_key: str
    stage: str
    policy_id: PolicyID

    def __post_init__(self) -> None:
        if type(self.event_key) is not str or not self.event_key:
            raise ValueError("PolicyEventSpec event_key must be a nonempty built-in string")
        if type(self.stage) is not str or self.stage not in _STAGES:
            raise ValueError("PolicyEventSpec stage mismatch")
        if type(self.policy_id) is not PolicyID:
            raise ValueError("PolicyEventSpec policy_id mismatch")
        if self.stage == "GUARD" and self.policy_id.kind != "string":
            raise ValueError("GUARD PolicyEventSpec requires a string clause_id")

    def as_dict(self) -> dict[str, Any]:
        return {"event_key": self.event_key, "stage": self.stage, "policy_id": self.policy_id.as_dict()}

    @classmethod
    def from_mapping(cls, value: Any) -> "PolicyEventSpec":
        if type(value) is not dict or set(value) != {"event_key", "stage", "policy_id"}:
            raise ValueError("PolicyEventSpec wire mismatch")
        record = cls(value["event_key"], value["stage"], PolicyID.from_mapping(value["policy_id"]))
        if not type_exact_equal(record.as_dict(), value):
            raise ValueError("PolicyEventSpec strict wire mismatch")
        return record


@dataclass(frozen=True)
class PolicyEventSchedule:
    """Authenticated precomputed FM.184 value rows on executed policy states."""

    specs: tuple[PolicyEventSpec, ...]
    state_digests: tuple[str, ...]
    event_values: np.ndarray
    start_index: int = 0
    schema_version: int = POLICY_SCHEMA_VERSION
    schedule_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.schema_version) is not int or self.schema_version != POLICY_SCHEMA_VERSION:
            raise ValueError("PolicyEventSchedule schema mismatch")
        specs = _strict_tuple(self.specs, name="PolicyEventSchedule.specs")
        if not specs or any(type(item) is not PolicyEventSpec for item in specs):
            raise ValueError("PolicyEventSchedule requires PolicyEventSpec entries")
        if len({item.event_key for item in specs}) != len(specs):
            raise ValueError("PolicyEventSchedule event keys must be unique")
        state_digests = _strict_tuple(self.state_digests, name="PolicyEventSchedule.state_digests")
        if len(state_digests) < 2 or any(not _strict_hex(item) for item in state_digests):
            raise ValueError("PolicyEventSchedule requires at least two state digests")
        if type(self.start_index) is not int or self.start_index != 0:
            raise ValueError("PolicyEventSchedule start_index is frozen to built-in int 0")
        values = _snapshot_array(self.event_values, dtype=np.float64, ndim=2)
        if values.shape != (len(specs), len(state_digests)):
            raise ValueError("PolicyEventSchedule matrix shape mismatch")
        if bool(np.any(values[:, 0] == 0.0)):
            raise ValueError("PolicyEventSchedule initial state must be interior")
        snapshots = tuple(PolicyEventSpec.from_mapping(item.as_dict()) for item in specs)
        object.__setattr__(self, "specs", snapshots)
        object.__setattr__(self, "state_digests", tuple(state_digests))
        object.__setattr__(self, "event_values", values)
        object.__setattr__(self, "schedule_digest", _digest("policy_event_schedule", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "specs": [item.as_dict() for item in self.specs],
            "state_digests": list(self.state_digests),
            "event_values": array_wire(self.event_values),
            "start_index": self.start_index,
        }

    def as_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            **self.semantic_dict(),
            "schedule_digest": self.schedule_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "PolicyEventSchedule":
        required = {
            "schema_version", "specs", "state_digests", "event_values", "start_index",
            "schedule_digest",
        }
        if type(value) is not dict or set(value) != required:
            raise ValueError("PolicyEventSchedule wire mismatch")
        if type(value["specs"]) is not list or type(value["state_digests"]) is not list:
            raise ValueError("PolicyEventSchedule tuple wire mismatch")
        record = cls(
            tuple(PolicyEventSpec.from_mapping(item) for item in value["specs"]),
            tuple(value["state_digests"]),
            array_from_wire(value["event_values"], dtype=np.float64, ndim=2),
            value["start_index"],
            value["schema_version"],
        )
        if not type_exact_equal(record.as_dict(), value):
            raise ValueError("PolicyEventSchedule digest/wire mismatch")
        return record


def _normalize_outcome(value: Any) -> tuple[Any, ...]:
    if type(value) is not tuple or len(value) != 5:
        raise ValueError("PolicyEventResolution outcomes require exact five-tuples")
    event_key, tau, status, bracket_indices, bracket_state_digests = value
    if type(event_key) is not str or not event_key:
        raise ValueError("PolicyEventResolution outcome event key mismatch")
    if type(status) is not str or status not in EVENT_STATUS:
        raise ValueError("PolicyEventResolution outcome status mismatch")
    if status == "RIGHT_CENSORED":
        if tau is not None or bracket_indices is not None or bracket_state_digests is not None:
            raise ValueError("right-censored outcome cannot carry event or bracket")
    else:
        if type(tau) is not int or tau < 1:
            raise ValueError("event outcome tau must be a positive built-in int")
        if status == "BRACKETED":
            if (type(bracket_indices) is not tuple or bracket_indices != (tau - 1, tau)
                    or any(type(item) is not int for item in bracket_indices)
                    or type(bracket_state_digests) is not tuple or len(bracket_state_digests) != 2
                    or any(not _strict_hex(item) for item in bracket_state_digests)):
                raise ValueError("bracketed outcome parent mismatch")
        elif bracket_indices is not None or bracket_state_digests is not None:
            raise ValueError("realized outcome cannot carry a bracket")
    return (event_key, tau, status, bracket_indices, bracket_state_digests)


def _outcome_wire(value: tuple[Any, ...]) -> dict[str, Any]:
    event_key, tau, status, bracket_indices, bracket_state_digests = value
    return {
        "event_key": event_key,
        "tau": tau,
        "status": status,
        "bracket_indices": None if bracket_indices is None else list(bracket_indices),
        "bracket_state_digests": (
            None if bracket_state_digests is None else list(bracket_state_digests)
        ),
    }


def _outcome_from_wire(value: Any) -> tuple[Any, ...]:
    required = {"event_key", "tau", "status", "bracket_indices", "bracket_state_digests"}
    if type(value) is not dict or set(value) != required:
        raise ValueError("PolicyEventResolution outcome wire mismatch")
    indices = value["bracket_indices"]
    digests = value["bracket_state_digests"]
    if indices is not None and type(indices) is not list:
        raise ValueError("PolicyEventResolution bracket index wire mismatch")
    if digests is not None and type(digests) is not list:
        raise ValueError("PolicyEventResolution bracket digest wire mismatch")
    return _normalize_outcome((
        value["event_key"], value["tau"], value["status"],
        None if indices is None else tuple(indices),
        None if digests is None else tuple(digests),
    ))


@dataclass(frozen=True)
class PolicyEventResolution:
    """Lossless FM.184 result over one authenticated precomputed schedule."""

    schedule_digest: str
    outcomes: tuple[tuple[Any, ...], ...]
    tau_star: int | None
    owner_event_keys: tuple[str, ...]
    status: str
    overall_bracket_indices: tuple[int, int] | None = None
    overall_bracket_state_digests: tuple[str, str] | None = None
    schema_version: int = POLICY_SCHEMA_VERSION
    resolution_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if not _strict_hex(self.schedule_digest):
            raise ValueError("PolicyEventResolution schedule digest mismatch")
        if type(self.status) is not str or self.status not in EVENT_STATUS:
            raise ValueError("PolicyEventResolution status mismatch")
        if type(self.schema_version) is not int or self.schema_version != POLICY_SCHEMA_VERSION:
            raise ValueError("PolicyEventResolution schema mismatch")
        outcomes_in = _strict_tuple(self.outcomes, name="PolicyEventResolution.outcomes")
        if not outcomes_in:
            raise ValueError("PolicyEventResolution requires per-event outcomes")
        outcomes = tuple(_normalize_outcome(item) for item in outcomes_in)
        keys = tuple(item[0] for item in outcomes)
        if len(set(keys)) != len(keys):
            raise ValueError("PolicyEventResolution outcome keys must be unique")
        owners = _strict_tuple(self.owner_event_keys, name="PolicyEventResolution.owner_event_keys")
        if (any(type(item) is not str or not item for item in owners)
                or owners != tuple(sorted(set(owners)))):
            raise ValueError("PolicyEventResolution owners must be canonical")
        finite = {item[0]: item for item in outcomes if item[1] is not None}
        if not finite:
            if (self.tau_star is not None or owners or self.status != "RIGHT_CENSORED"
                    or self.overall_bracket_indices is not None
                    or self.overall_bracket_state_digests is not None):
                raise ValueError("PolicyEventResolution censored aggregate mismatch")
        else:
            tau_star = min(item[1] for item in finite.values())
            expected_owners = tuple(sorted(key for key, item in finite.items() if item[1] == tau_star))
            expected_status = (
                "REALIZED" if any(finite[key][2] == "REALIZED" for key in expected_owners)
                else "BRACKETED"
            )
            if type(self.tau_star) is not int or self.tau_star != tau_star:
                raise ValueError("PolicyEventResolution tau_star mismatch")
            if owners != expected_owners or self.status != expected_status:
                raise ValueError("PolicyEventResolution aggregate ownership mismatch")
            if expected_status == "BRACKETED":
                expected_indices = (tau_star - 1, tau_star)
                brackets = {finite[key][4] for key in expected_owners}
                if (type(self.overall_bracket_indices) is not tuple
                        or any(type(item) is not int for item in self.overall_bracket_indices)
                        or self.overall_bracket_indices != expected_indices or len(brackets) != 1
                        or type(self.overall_bracket_state_digests) is not tuple
                        or len(self.overall_bracket_state_digests) != 2
                        or any(not _strict_hex(item)
                               for item in self.overall_bracket_state_digests)
                        or self.overall_bracket_state_digests != next(iter(brackets))):
                    raise ValueError("PolicyEventResolution common bracket mismatch")
            elif (self.overall_bracket_indices is not None
                  or self.overall_bracket_state_digests is not None):
                raise ValueError("realized aggregate cannot carry an overall bracket")
        object.__setattr__(self, "outcomes", outcomes)
        object.__setattr__(self, "owner_event_keys", owners)
        object.__setattr__(self, "resolution_digest", _digest("policy_event_resolution", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schedule_digest": self.schedule_digest,
            "outcomes": [_outcome_wire(item) for item in self.outcomes],
            "tau_star": self.tau_star,
            "owner_event_keys": list(self.owner_event_keys),
            "status": self.status,
            "overall_bracket_indices": (
                None if self.overall_bracket_indices is None else list(self.overall_bracket_indices)
            ),
            "overall_bracket_state_digests": (
                None if self.overall_bracket_state_digests is None
                else list(self.overall_bracket_state_digests)
            ),
        }

    def as_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            **self.semantic_dict(),
            "resolution_digest": self.resolution_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "PolicyEventResolution":
        required = {
            "schema_version", "schedule_digest", "outcomes", "tau_star", "owner_event_keys",
            "status", "overall_bracket_indices", "overall_bracket_state_digests",
            "resolution_digest",
        }
        if type(value) is not dict or set(value) != required:
            raise ValueError("PolicyEventResolution wire mismatch")
        if type(value["outcomes"]) is not list or type(value["owner_event_keys"]) is not list:
            raise ValueError("PolicyEventResolution tuple wire mismatch")
        oi = value["overall_bracket_indices"]
        od = value["overall_bracket_state_digests"]
        if oi is not None and type(oi) is not list:
            raise ValueError("PolicyEventResolution overall bracket wire mismatch")
        if od is not None and type(od) is not list:
            raise ValueError("PolicyEventResolution overall bracket wire mismatch")
        record = cls(
            value["schedule_digest"],
            tuple(_outcome_from_wire(item) for item in value["outcomes"]),
            value["tau_star"],
            tuple(value["owner_event_keys"]),
            value["status"],
            None if oi is None else tuple(oi),
            None if od is None else tuple(od),
            value["schema_version"],
        )
        if not type_exact_equal(record.as_dict(), value):
            raise ValueError("PolicyEventResolution digest/wire mismatch")
        return record


def _resolution_from_schedule(schedule: PolicyEventSchedule) -> PolicyEventResolution:
    functions = {
        spec.event_key: schedule.event_values[index]
        for index, spec in enumerate(schedule.specs)
    }
    located = earliest_event(
        functions,
        gamma=tuple(range(len(schedule.state_digests))),
        t0=schedule.start_index,
    )
    outcomes: list[tuple[Any, ...]] = []
    for spec in schedule.specs:
        tau, status = located.per_fn[spec.event_key]
        if status == "BRACKETED":
            indices = (int(tau) - 1, int(tau))
            digests = (schedule.state_digests[indices[0]], schedule.state_digests[indices[1]])
        else:
            indices = None
            digests = None
        outcomes.append((spec.event_key, None if tau is None else int(tau), status, indices, digests))
    if located.status == "BRACKETED":
        overall_indices = (int(located.tau_star) - 1, int(located.tau_star))
        overall_digests = (
            schedule.state_digests[overall_indices[0]],
            schedule.state_digests[overall_indices[1]],
        )
    else:
        overall_indices = None
        overall_digests = None
    return PolicyEventResolution(
        schedule.schedule_digest,
        tuple(outcomes),
        None if located.tau_star is None else int(located.tau_star),
        tuple(located.owners),
        located.status,
        overall_indices,
        overall_digests,
    )


def policy_tape_source_issues(value: Any) -> tuple[str, ...]:
    if type(value) is not PolicyTapeSource:
        return ("SOURCE_TYPE",)
    try:
        wire = value.as_dict()
        if not type_exact_equal(PolicyTapeSource.from_mapping(wire).as_dict(), wire):
            return ("SOURCE_ROUNDTRIP",)
    except Exception:
        return ("SOURCE_WIRE",)
    return ()


def policy_event_schedule_issues(value: Any) -> tuple[str, ...]:
    if type(value) is not PolicyEventSchedule:
        return ("SCHEDULE_TYPE",)
    try:
        wire = value.as_dict()
        if not type_exact_equal(PolicyEventSchedule.from_mapping(wire).as_dict(), wire):
            return ("SCHEDULE_ROUNDTRIP",)
    except Exception:
        return ("SCHEDULE_WIRE",)
    return ()


def policy_event_resolution_issues(value: Any) -> tuple[str, ...]:
    if type(value) is not PolicyEventResolution:
        return ("RESOLUTION_TYPE",)
    try:
        wire = value.as_dict()
        if not type_exact_equal(PolicyEventResolution.from_mapping(wire).as_dict(), wire):
            return ("RESOLUTION_ROUNDTRIP",)
    except Exception:
        return ("RESOLUTION_WIRE",)
    return ()


def read_policy_tape_slice(
    source: PolicyTapeSource,
    index: int,
    *,
    expected_program_digest: str,
    expected_source_digest: str,
) -> PolicyTapeSlice | PolicyRefusal:
    source_issues = policy_tape_source_issues(source)
    if source_issues:
        return pre_binding_refusal(
            "tape_source_mismatch", "tape_source", {"issues": list(source_issues)},
            program_digest=expected_program_digest if _strict_hex(expected_program_digest) else None,
        )
    if (not _strict_hex(expected_program_digest) or not _strict_hex(expected_source_digest)
            or source.program_digest != expected_program_digest
            or source.source_digest != expected_source_digest):
        return pre_binding_refusal(
            "tape_source_mismatch", "tape_source", {},
            program_digest=source.program_digest,
        )
    if type(index) is not int or index < 0:
        return pre_binding_refusal(
            "tape_contract_mismatch", "tape_source", {"index_type": type(index).__name__},
            program_digest=source.program_digest,
        )
    if index >= source.slice_count:
        return pre_binding_refusal(
            "tape_exhausted", "tape_source",
            {"source_digest": source.source_digest, "index": index, "slice_count": source.slice_count},
            program_digest=source.program_digest,
        )
    return source.slices[index]


def resolve_policy_event_schedule(
    schedule: PolicyEventSchedule,
    *,
    expected_schedule_digest: str,
) -> PolicyEventResolution | PolicyRefusal:
    issues = policy_event_schedule_issues(schedule)
    if (issues or not _strict_hex(expected_schedule_digest)
            or (type(schedule) is PolicyEventSchedule
                and schedule.schedule_digest != expected_schedule_digest)):
        program_digest = None
        return pre_binding_refusal(
            "event_schedule_mismatch", "event_schedule",
            {"issues": list(issues)}, program_digest=program_digest,
        )
    try:
        return _resolution_from_schedule(schedule)
    except Exception as exc:
        return pre_binding_refusal(
            "event_schedule_mismatch", "event_schedule", {"error": type(exc).__name__}
        )


def _route_wire(value: PolicyID | None) -> dict[str, Any] | None:
    return None if value is None else value.as_dict()


def _identity_route_wire(value: PolicyID | None) -> dict[str, Any]:
    return {"NA": "not_applicable"} if value is None else value.as_dict()


def _identity_json_wire(value: Any) -> Any:
    """Losslessly place a fixed-schema record in policy's strict identity JSON subset.

    Program records legitimately use ``None`` for undeclared optional fields, while policy identity
    uses explicit typed NA.  Field positions are fixed by the nested program schema, so this image is
    canonical and reversible without inventing a serializer or a second hash.
    """
    if value is None:
        return {"NA": "not_declared"}
    if type(value) is dict:
        return {key: _identity_json_wire(item) for key, item in value.items()}
    if type(value) is list:
        return [_identity_json_wire(item) for item in value]
    return value


def _derive_tape_materials(
    source: PolicyTapeSource,
    steps: tuple[PolicyStepRecord, ...],
    schedule: PolicyEventSchedule,
    resolution: PolicyEventResolution,
) -> dict[str, Any]:
    """Validate raw parents and derive the complete non-identity tape payload."""
    if policy_tape_source_issues(source):
        raise ValueError("SOURCE")
    if type(steps) is not tuple:
        raise ValueError("STEPS_TYPE")
    if not steps:
        raise ValueError("EMPTY")
    if any(type(item) is not PolicyStepRecord for item in steps):
        raise ValueError("STEP_TYPE")
    if policy_event_schedule_issues(schedule):
        raise ValueError("SCHEDULE")
    if policy_event_resolution_issues(resolution):
        raise ValueError("RESOLUTION")

    step_snapshots = tuple(step_from_mapping(item.as_dict()) for item in steps)
    source_snapshot = PolicyTapeSource.from_mapping(source.as_dict())
    schedule_snapshot = PolicyEventSchedule.from_mapping(schedule.as_dict())
    resolution_snapshot = PolicyEventResolution.from_mapping(resolution.as_dict())
    program_digest = step_snapshots[0].program_digest
    if source_snapshot.program_digest != program_digest:
        raise ValueError("SOURCE_PROGRAM")
    first_program_wire = step_snapshots[0].program.as_dict()
    for index, step in enumerate(step_snapshots):
        if not type_exact_equal(step.program.as_dict(), first_program_wire):
            raise ValueError(f"PROGRAM_WIRE_{index}")
        validation = validate_policy_step(
            step,
            expected_program_digest=program_digest,
            expected_identity_binding=_thaw_json(step.identity_binding),
            expected_record_digest=step.record_digest,
        )
        if validation:
            raise ValueError(f"STEP_REPLAY_{index}:{','.join(validation)}")

    if len(step_snapshots) > source_snapshot.slice_count:
        raise ValueError("SOURCE_PREFIX")
    for index, step in enumerate(step_snapshots):
        if not type_exact_equal(source_snapshot.slices[index].as_dict(), step.tape_slice.as_dict()):
            raise ValueError(f"SOURCE_SLICE_{index}")
        if index and not type_exact_equal(
            step_snapshots[index - 1].post_state.as_dict(), step.pre_state.as_dict()
        ):
            raise ValueError(f"STATE_CONTINUITY_{index}")
        if index < len(step_snapshots) - 1 and step.disposition != "CONTINUE":
            raise ValueError(f"TERMINAL_SUCCESSOR_{index}")

    states = (step_snapshots[0].pre_state,) + tuple(step.post_state for step in step_snapshots)
    state_digests = tuple(state.state_digest for state in states)
    time_path = tuple(state.time for state in states)
    cursor_path = tuple(state.tape_cursor for state in states)
    if schedule_snapshot.state_digests != state_digests:
        raise ValueError("SCHEDULE_STATE_PATH")
    if len(schedule_snapshot.state_digests) != len(step_snapshots) + 1:
        raise ValueError("SCHEDULE_LENGTH")
    expected_resolution = _resolution_from_schedule(schedule_snapshot)
    if not type_exact_equal(expected_resolution.as_dict(), resolution_snapshot.as_dict()):
        raise ValueError("RESOLUTION_REPLAY")
    if resolution_snapshot.status != "RIGHT_CENSORED" and (
        resolution_snapshot.tau_star != len(step_snapshots)
        or resolution_snapshot.tau_star != len(schedule_snapshot.state_digests) - 1
    ):
        raise ValueError("EARLY_EVENT")

    spec_by_key = {spec.event_key: spec for spec in schedule_snapshot.specs}
    final_step = step_snapshots[-1]
    for owner_key in resolution_snapshot.owner_event_keys:
        spec = spec_by_key.get(owner_key)
        if spec is None:
            raise ValueError("OWNER_SPEC")
        if spec.stage == "SUPPORT" and spec.policy_id not in final_step.processor.eligible_support:
            raise ValueError("OWNER_SUPPORT")
        if spec.stage == "SELECTION" and spec.policy_id != final_step.selection.selected_event_id:
            raise ValueError("OWNER_SELECTION")
        if spec.stage == "GUARD" and spec.policy_id.value not in final_step.guard.owner_clause_ids:
            raise ValueError("OWNER_GUARD")

    final_guard = final_step.guard.disposition
    final_route = final_step.guard.route_target
    if final_guard == "STOP":
        trajectory_disposition = "STOP"
        trajectory_route = None
    elif final_guard == "ROUTE":
        trajectory_disposition = "ROUTE"
        trajectory_route = final_route
    elif resolution_snapshot.status == "RIGHT_CENSORED":
        trajectory_disposition = "RIGHT_CENSORED"
        trajectory_route = None
    else:
        trajectory_disposition = "RESTART"
        trajectory_route = None
    if trajectory_disposition not in _TRAJECTORY_DISPOSITIONS:
        raise ValueError("TRAJECTORY_DISPOSITION")

    consumed_slice_digests = tuple(item.tape_slice.tape_digest for item in step_snapshots)
    consumed_start_cursor = step_snapshots[0].pre_state.tape_cursor
    consumed_end_cursor = step_snapshots[-1].post_state.tape_cursor
    path_payload = {
        "program_digest": program_digest,
        "step_digests": [item.record_digest for item in step_snapshots],
        "consumed_slice_digests": list(consumed_slice_digests),
        "state_digests": list(state_digests),
        "time_path": list(time_path),
        "cursor_path": list(cursor_path),
        "schedule_digest": schedule_snapshot.schedule_digest,
        "resolution_digest": resolution_snapshot.resolution_digest,
        "final_guard_disposition": final_guard,
        "final_route_target": _route_wire(final_route),
        "trajectory_disposition": trajectory_disposition,
        "trajectory_route_target": _route_wire(trajectory_route),
    }
    path_digest = _digest("policy_tape_path", path_payload)
    return {
        "source": source_snapshot,
        "steps": step_snapshots,
        "program_digest": program_digest,
        "initial_state": states[0],
        "final_state": states[-1],
        "states": states,
        "state_digests": state_digests,
        "time_path": time_path,
        "cursor_path": cursor_path,
        "consumed_slice_digests": consumed_slice_digests,
        "consumed_start_cursor": consumed_start_cursor,
        "consumed_end_cursor": consumed_end_cursor,
        "schedule": schedule_snapshot,
        "resolution": resolution_snapshot,
        "final_guard_disposition": final_guard,
        "final_route_target": final_route,
        "trajectory_disposition": trajectory_disposition,
        "trajectory_route_target": trajectory_route,
        "path_digest": path_digest,
    }


def _identity_projection_from_materials(materials: Mapping[str, Any]) -> dict[str, Any]:
    states = materials["states"]
    source = materials["source"]
    steps = materials["steps"]
    return {
        "branch": {"state_path": [state.semantic_dict()["branch"] for state in states]},
        "committee": {"state_path": [state.semantic_dict()["committee"] for state in states]},
        "policy": {
            "program_record_digest": materials["program_digest"],
            "program_record": _identity_json_wire(steps[0].program.as_dict()),
            "schedule_digest": materials["schedule"].schedule_digest,
            "schedule_record": _identity_json_wire(materials["schedule"].as_dict()),
            "resolution_digest": materials["resolution"].resolution_digest,
            "resolution_record": _identity_json_wire(materials["resolution"].as_dict()),
            "final_guard_disposition": materials["final_guard_disposition"],
            "final_route_target": _identity_route_wire(materials["final_route_target"]),
            "trajectory_disposition": materials["trajectory_disposition"],
            "trajectory_route_target": _identity_route_wire(materials["trajectory_route_target"]),
        },
        "artifact": {
            "source_digest": source.source_digest,
            "source_slice_digests": list(source.slice_digests),
            "consumed_slice_digests": list(materials["consumed_slice_digests"]),
            "ordered_step_digests": [step.record_digest for step in steps],
            "initial_state_digest": materials["initial_state"].state_digest,
            "initial_state": materials["initial_state"].as_dict(),
            "final_state_digest": materials["final_state"].state_digest,
            "final_state": materials["final_state"].as_dict(),
            "path_digest": materials["path_digest"],
        },
    }


def policy_tape_identity_projection(
    source: PolicyTapeSource,
    steps: tuple[PolicyStepRecord, ...],
    schedule: PolicyEventSchedule,
    resolution: PolicyEventResolution,
) -> dict[str, Any]:
    """Fixed, pre-construction tape identity projection over validated raw parents."""
    return strict_json_snapshot(_identity_projection_from_materials(
        _derive_tape_materials(source, steps, schedule, resolution)
    ), path="policy_tape.identity_projection")


def _tape_residuals() -> dict[str, Any]:
    return {
        "r_alg": 0.0,
        "r_parent": 0.0,
        "r_identity": 0.0,
        "r_time": 0.0,
        "r_policy": 0.0,
        "r_native": {"NA": "pure_array_over_read_records"},
        "r_endpoint": {"NA": "no_edit"},
    }


@dataclass(frozen=True)
class PolicyTape:
    """One immutable ordered finite policy chamber over full P1 step parents."""

    source: PolicyTapeSource
    steps: tuple[PolicyStepRecord, ...]
    expected_step_digests: tuple[str, ...]
    expected_step_identity_bindings: tuple[Mapping[str, Any], ...]
    schedule: PolicyEventSchedule
    resolution: PolicyEventResolution
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = POLICY_SCHEMA_VERSION
    program_digest: str = field(init=False)
    initial_state: CompletePolicyState = field(init=False)
    final_state: CompletePolicyState = field(init=False)
    state_digests: tuple[str, ...] = field(init=False)
    time_path: tuple[int, ...] = field(init=False)
    cursor_path: tuple[int, ...] = field(init=False)
    consumed_slice_digests: tuple[str, ...] = field(init=False)
    consumed_start_cursor: int = field(init=False)
    consumed_end_cursor: int = field(init=False)
    final_guard_disposition: str = field(init=False)
    final_route_target: PolicyID | None = field(init=False)
    trajectory_disposition: str = field(init=False)
    trajectory_route_target: PolicyID | None = field(init=False)
    residuals: Mapping[str, Any] = field(init=False)
    identity_binding_digest: str = field(init=False)
    path_digest: str = field(init=False)
    record_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if (type(self.schema_version) is not int or self.schema_version != POLICY_SCHEMA_VERSION
                or type(self.identity_schema_version) is not str
                or self.identity_schema_version != IDENTITY_SCHEMA_VERSION):
            raise ValueError("PolicyTape schema mismatch")
        step_digests = _strict_tuple(self.expected_step_digests, name="PolicyTape.expected_step_digests")
        step_bindings = _strict_tuple(
            self.expected_step_identity_bindings,
            name="PolicyTape.expected_step_identity_bindings",
        )
        materials = _derive_tape_materials(self.source, self.steps, self.schedule, self.resolution)
        steps = materials["steps"]
        if (len(step_digests) != len(steps) or any(not _strict_hex(item) for item in step_digests)
                or step_digests != tuple(step.record_digest for step in steps)):
            raise ValueError("PolicyTape external step digest mismatch")
        if len(step_bindings) != len(steps):
            raise ValueError("PolicyTape external step identity count mismatch")
        binding_snapshots = tuple(
            _snapshot_binding(item, path=f"policy_tape.expected_step_identity_bindings[{index}]")
            for index, item in enumerate(step_bindings)
        )
        if any(not _wire_equal(binding, step.identity_binding)
               for binding, step in zip(binding_snapshots, steps)):
            raise ValueError("PolicyTape external step identity mismatch")
        payloads = _snapshot_binding(self.identity_payloads, path="policy_tape.identity_payloads")
        binding = _snapshot_binding(self.identity_binding, path="policy_tape.identity_binding")
        if (type(_thaw_json(payloads)) is not dict
                or list(_thaw_json(payloads)) != list(IDENTITY_MEMBERS)
                or type(_thaw_json(binding)) is not dict):
            raise ValueError("PolicyTape identity member mismatch")
        canonical = canonical_identity_binding(_thaw_json(payloads))
        if (identity_binding_issues(_thaw_json(binding), expected=canonical,
                                    identity_schema_version=self.identity_schema_version)
                or not type_exact_equal(_thaw_json(binding), canonical)):
            raise ValueError("PolicyTape canonical identity mismatch")
        projection = _identity_projection_from_materials(materials)
        payload_wire = _thaw_json(payloads)
        for member, expected in projection.items():
            if member not in payload_wire or not type_exact_equal(payload_wire[member], expected):
                raise ValueError(f"PolicyTape identity {member} cross-bind mismatch")

        object.__setattr__(self, "source", materials["source"])
        object.__setattr__(self, "steps", steps)
        object.__setattr__(self, "expected_step_digests", tuple(step_digests))
        object.__setattr__(self, "expected_step_identity_bindings", binding_snapshots)
        object.__setattr__(self, "schedule", materials["schedule"])
        object.__setattr__(self, "resolution", materials["resolution"])
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        for name in (
            "program_digest", "initial_state", "final_state", "state_digests", "time_path",
            "cursor_path", "consumed_slice_digests", "consumed_start_cursor", "consumed_end_cursor",
            "final_guard_disposition", "final_route_target", "trajectory_disposition",
            "trajectory_route_target", "path_digest",
        ):
            object.__setattr__(self, name, materials[name])
        object.__setattr__(self, "residuals", _freeze_json(_tape_residuals()))
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(_thaw_json(binding)))
        object.__setattr__(self, "record_digest", _digest("policy_tape_record", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "source": self.source.as_dict(),
            "source_digest": self.source.source_digest,
            "steps": [step.as_dict() for step in self.steps],
            "expected_step_digests": list(self.expected_step_digests),
            "expected_step_identity_bindings": [
                _thaw_json(item) for item in self.expected_step_identity_bindings
            ],
            "program_digest": self.program_digest,
            "initial_state": self.initial_state.as_dict(),
            "final_state": self.final_state.as_dict(),
            "state_digests": list(self.state_digests),
            "time_path": list(self.time_path),
            "cursor_path": list(self.cursor_path),
            "consumed_slice_digests": list(self.consumed_slice_digests),
            "consumed_start_cursor": self.consumed_start_cursor,
            "consumed_end_cursor": self.consumed_end_cursor,
            "schedule": self.schedule.as_dict(),
            "schedule_digest": self.schedule.schedule_digest,
            "resolution": self.resolution.as_dict(),
            "resolution_digest": self.resolution.resolution_digest,
            "final_guard_disposition": self.final_guard_disposition,
            "final_route_target": _route_wire(self.final_route_target),
            "trajectory_disposition": self.trajectory_disposition,
            "trajectory_route_target": _route_wire(self.trajectory_route_target),
            "residuals": _thaw_json(self.residuals),
            "path_digest": self.path_digest,
            "identity_schema_version": self.identity_schema_version,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
        }

    def as_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            **self.semantic_dict(),
            "record_digest": self.record_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "PolicyTape":
        required = {
            "schema_version", "source", "source_digest", "steps", "expected_step_digests",
            "expected_step_identity_bindings", "program_digest", "initial_state", "final_state",
            "state_digests", "time_path", "cursor_path", "consumed_slice_digests",
            "consumed_start_cursor", "consumed_end_cursor", "schedule", "schedule_digest",
            "resolution", "resolution_digest", "final_guard_disposition", "final_route_target",
            "trajectory_disposition", "trajectory_route_target", "residuals", "path_digest",
            "identity_schema_version", "identity_payloads", "identity_binding",
            "identity_binding_digest", "record_digest",
        }
        if type(value) is not dict or set(value) != required:
            raise ValueError("PolicyTape wire mismatch")
        for name in (
            "steps", "expected_step_digests", "expected_step_identity_bindings", "state_digests",
            "time_path", "cursor_path", "consumed_slice_digests",
        ):
            if type(value[name]) is not list:
                raise ValueError(f"PolicyTape {name} tuple wire mismatch")
        record = cls(
            PolicyTapeSource.from_mapping(value["source"]),
            tuple(step_from_mapping(item) for item in value["steps"]),
            tuple(value["expected_step_digests"]),
            tuple(value["expected_step_identity_bindings"]),
            PolicyEventSchedule.from_mapping(value["schedule"]),
            PolicyEventResolution.from_mapping(value["resolution"]),
            value["identity_payloads"],
            value["identity_binding"],
            value["identity_schema_version"],
            value["schema_version"],
        )
        if not type_exact_equal(record.as_dict(), value):
            raise ValueError("PolicyTape digest/wire mismatch")
        return record


def policy_tape_issues(value: Any) -> tuple[str, ...]:
    if type(value) is not PolicyTape:
        return ("TAPE_TYPE",)
    try:
        wire = value.as_dict()
        if not type_exact_equal(PolicyTape.from_mapping(wire).as_dict(), wire):
            return ("TAPE_ROUNDTRIP",)
    except Exception:
        return ("TAPE_WIRE",)
    return ()


def _identity_precheck(
    identity_payloads: Any,
    expected_identity_binding: Any,
    identity_schema_version: Any,
) -> tuple[tuple[Any, Any] | None, str | None]:
    if type(identity_schema_version) is not str or identity_schema_version != IDENTITY_SCHEMA_VERSION:
        return None, "identity_schema_mismatch"
    try:
        payloads = strict_json_snapshot(_thaw_json(identity_payloads), path="policy_tape.identity_payloads")
        binding = strict_json_snapshot(
            _thaw_json(expected_identity_binding), path="policy_tape.expected_identity_binding"
        )
    except Exception:
        return None, "invalid_identity_binding"
    if type(payloads) is not dict or list(payloads) != list(IDENTITY_MEMBERS):
        return None, "identity_member_set_mismatch"
    if type(binding) is not dict:
        return None, "invalid_identity_binding"
    try:
        canonical = canonical_identity_binding(payloads)
    except Exception:
        return None, "invalid_identity_binding"
    if (identity_binding_issues(binding, expected=canonical,
                                identity_schema_version=identity_schema_version)
            or not type_exact_equal(binding, canonical)):
        return None, "identity_binding_mismatch"
    return (payloads, binding), None


def _compile_refusal(
    reason: str,
    stage: str,
    detail: Mapping[str, Any],
    *,
    program_digest: str | None,
    identity_payloads: Any,
    identity_binding: Any,
    identity_schema_version: Any,
) -> PolicyRefusal:
    return pre_binding_refusal(
        reason, stage, detail,
        attempted_identity_payloads=identity_payloads,
        attempted_identity_binding=identity_binding,
        program_digest=program_digest if _strict_hex(program_digest) else None,
        # PolicyRefusal itself always remains on the current identity schema.  A foreign attempted
        # schema is evidence in ``detail``; it must never make refusal construction fail.
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
    )


def compile_policy_tape(
    source: PolicyTapeSource,
    steps: tuple[PolicyStepRecord, ...],
    schedule: PolicyEventSchedule,
    resolution: PolicyEventResolution,
    *,
    expected_program_digest: str,
    expected_source_digest: str,
    expected_schedule_digest: str,
    expected_resolution_digest: str,
    expected_step_identity_bindings: tuple[Mapping[str, Any], ...],
    expected_step_digests: tuple[str, ...],
    identity_payloads: Mapping[str, Any],
    expected_identity_binding: Mapping[str, Any],
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
    expected_record_digest: str | None = None,
) -> PolicyTape | PolicyRefusal:
    """Compile one finite ordered policy chamber from already-compiled P1 parents."""
    program_for_refusal = (
        source.program_digest if type(source) is PolicyTapeSource else expected_program_digest
    )
    if (type(source) is not PolicyTapeSource or type(schedule) is not PolicyEventSchedule
            or type(resolution) is not PolicyEventResolution or type(steps) is not tuple
            or type(expected_step_identity_bindings) is not tuple
            or type(expected_step_digests) is not tuple):
        return _compile_refusal(
            "strict_wire_mismatch", "policy_tape", {}, program_digest=program_for_refusal,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if (policy_tape_source_issues(source) or not _strict_hex(expected_source_digest)
            or not _strict_hex(expected_program_digest) or source.source_digest != expected_source_digest
            or source.program_digest != expected_program_digest):
        return _compile_refusal(
            "tape_source_mismatch", "policy_tape", {}, program_digest=program_for_refusal,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if (policy_event_schedule_issues(schedule) or not _strict_hex(expected_schedule_digest)
            or schedule.schedule_digest != expected_schedule_digest):
        return _compile_refusal(
            "event_schedule_mismatch", "policy_tape", {}, program_digest=program_for_refusal,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if (policy_event_resolution_issues(resolution) or not _strict_hex(expected_resolution_digest)
            or resolution.resolution_digest != expected_resolution_digest):
        return _compile_refusal(
            "event_resolution_mismatch", "policy_tape", {}, program_digest=program_for_refusal,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
            identity_schema_version=identity_schema_version,
        )
    step_digests = tuple(expected_step_digests)
    step_bindings = tuple(expected_step_identity_bindings)
    if (len(step_digests) != len(steps) or any(not _strict_hex(item) for item in step_digests)
            or any(type(step) is not PolicyStepRecord for step in steps)
            or step_digests != tuple(step.record_digest for step in steps)
            or len(step_bindings) != len(steps)
            or any(not _wire_equal(binding, step.identity_binding)
                   for binding, step in zip(step_bindings, steps))):
        return _compile_refusal(
            "parent_digest_mismatch", "policy_tape", {}, program_digest=program_for_refusal,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
            identity_schema_version=identity_schema_version,
        )
    identity, identity_reason = _identity_precheck(
        identity_payloads, expected_identity_binding, identity_schema_version
    )
    if identity is None:
        reason = identity_reason or "invalid_identity_binding"
        detail = (
            {"expected": IDENTITY_SCHEMA_VERSION,
             "attempted_type": type(identity_schema_version).__name__,
             "attempted_value": str(identity_schema_version)}
            if reason == "identity_schema_mismatch" else {}
        )
        return _compile_refusal(
            reason, "policy_tape", detail, program_digest=program_for_refusal,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
            identity_schema_version=identity_schema_version,
        )
    payloads, binding = identity
    if not steps:
        return _compile_refusal(
            "empty_policy_tape", "policy_tape", {}, program_digest=program_for_refusal,
            identity_payloads=payloads, identity_binding=binding,
            identity_schema_version=identity_schema_version,
        )
    try:
        materials = _derive_tape_materials(source, steps, schedule, resolution)
    except Exception as exc:
        code = str(exc).split(":", 1)[0]
        if code.startswith("SCHEDULE"):
            reason = "event_schedule_mismatch"
        elif code.startswith("RESOLUTION") or code == "EARLY_EVENT":
            reason = "event_resolution_mismatch"
        elif code.startswith("SOURCE"):
            reason = "tape_source_mismatch"
        elif code.startswith("STEP") or code.startswith("PROGRAM"):
            reason = "parent_digest_mismatch"
        else:
            reason = "trajectory_discontinuity"
        return _compile_refusal(
            reason, "policy_tape", {"issue": code}, program_digest=program_for_refusal,
            identity_payloads=payloads, identity_binding=binding,
            identity_schema_version=identity_schema_version,
        )
    projection = _identity_projection_from_materials(materials)
    if any(member not in payloads or not type_exact_equal(payloads[member], expected)
           for member, expected in projection.items()):
        return _compile_refusal(
            "identity_binding_mismatch", "policy_tape", {"issue": "FIXED_PROJECTION"},
            program_digest=program_for_refusal, identity_payloads=payloads,
            identity_binding=binding, identity_schema_version=identity_schema_version,
        )
    try:
        record = PolicyTape(
            source, tuple(steps), step_digests, step_bindings, schedule, resolution,
            payloads, binding, identity_schema_version,
        )
    except Exception as exc:
        return _compile_refusal(
            "trajectory_discontinuity", "policy_tape", {"error": type(exc).__name__},
            program_digest=program_for_refusal, identity_payloads=payloads,
            identity_binding=binding, identity_schema_version=identity_schema_version,
        )
    if expected_record_digest is not None and (
        not _strict_hex(expected_record_digest) or record.record_digest != expected_record_digest
    ):
        return post_binding_refusal(
            "record_digest_mismatch", "policy_tape", {},
            program_digest=record.program_digest,
            identity_binding=_thaw_json(record.identity_binding),
        )
    return record


def validate_policy_tape(
    tape: PolicyTape,
    *,
    expected_program_digest: str,
    expected_source_digest: str,
    expected_schedule_digest: str,
    expected_resolution_digest: str,
    expected_step_identity_bindings: tuple[Mapping[str, Any], ...],
    expected_step_digests: tuple[str, ...],
    expected_identity_binding: Mapping[str, Any],
    expected_record_digest: str | None = None,
) -> tuple[str, ...]:
    """Strictly replay a PolicyTape against all external parent pins."""
    if type(tape) is not PolicyTape:
        return ("TAPE_TYPE",)
    issues: list[str] = []
    try:
        wire = tape.as_dict()
        if not type_exact_equal(PolicyTape.from_mapping(wire).as_dict(), wire):
            issues.append("STRICT_WIRE")
    except Exception:
        return ("STRICT_WIRE",)
    if expected_program_digest != tape.program_digest or not _strict_hex(expected_program_digest):
        issues.append("EXPECTED_PROGRAM_DIGEST")
    if expected_source_digest != tape.source.source_digest or not _strict_hex(expected_source_digest):
        issues.append("EXPECTED_SOURCE_DIGEST")
    if expected_schedule_digest != tape.schedule.schedule_digest or not _strict_hex(expected_schedule_digest):
        issues.append("EXPECTED_SCHEDULE_DIGEST")
    if (expected_resolution_digest != tape.resolution.resolution_digest
            or not _strict_hex(expected_resolution_digest)):
        issues.append("EXPECTED_RESOLUTION_DIGEST")
    if type(expected_step_digests) is not tuple:
        issues.append("EXPECTED_STEP_DIGESTS_TYPE")
    else:
        expected_digests = tuple(expected_step_digests)
        if (any(not _strict_hex(item) for item in expected_digests)
                or expected_digests != tape.expected_step_digests):
            issues.append("EXPECTED_STEP_DIGESTS")
    if type(expected_step_identity_bindings) is not tuple:
        issues.append("EXPECTED_STEP_IDENTITIES_TYPE")
    else:
        expected_bindings = tuple(expected_step_identity_bindings)
        if (len(expected_bindings) != len(tape.expected_step_identity_bindings)
                or any(not _wire_equal(left, right) for left, right in zip(
                    expected_bindings, tape.expected_step_identity_bindings
                ))):
            issues.append("EXPECTED_STEP_IDENTITIES")
    if not _wire_equal(expected_identity_binding, tape.identity_binding):
        issues.append("EXPECTED_IDENTITY_BINDING")
    if expected_record_digest is not None and (
        not _strict_hex(expected_record_digest) or expected_record_digest != tape.record_digest
    ):
        issues.append("EXPECTED_RECORD_DIGEST")
    try:
        materials = _derive_tape_materials(tape.source, tape.steps, tape.schedule, tape.resolution)
        projection = _identity_projection_from_materials(materials)
        payloads = _thaw_json(tape.identity_payloads)
        if any(member not in payloads or not type_exact_equal(payloads[member], expected)
               for member, expected in projection.items()):
            issues.append("IDENTITY_PROJECTION")
    except Exception:
        issues.append("PARENT_REPLAY")
    if not type_exact_equal(_thaw_json(tape.residuals), _tape_residuals()):
        issues.append("RESIDUALS")
    return tuple(dict.fromkeys(issues))

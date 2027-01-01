"""Strict FP-12 policy-to-telescope and sufficiency parent adapters.

The adapter consumes already-read policy records and declared numerical projection
rows.  It never accepts a backend, model, forward route, or caller projection.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Mapping, Sequence

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..protocol.manifest import manifest_digest
from ..telescope.tape import Tape, build_tape
from ..terminal.schema import (
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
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
from .tape import PolicyTape, validate_policy_tape


__all__ = [
    "ProjectedPolicyEvent",
    "PolicyTelescopeProjection",
    "PolicyTelescopeCertificate",
    "PolicySufficiencyParents",
    "policy_telescope_identity_projection",
    "compile_policy_telescope",
    "recover_policy_telescope_parent",
    "recover_policy_sufficiency_parents",
    "projected_policy_event_from_mapping",
    "policy_telescope_projection_from_mapping",
    "policy_telescope_certificate_from_mapping",
    "policy_sufficiency_parents_from_mapping",
]


_NA_NATIVE = {"NA": "pure_array_over_read_records"}
_NA_ENDPOINT = {"NA": "no_edit"}


def _digest(tag: str, payload: Any) -> str:
    return manifest_digest({tag: payload, "schema_version": POLICY_SCHEMA_VERSION})


def _exact_str(value: Any, *, allow_empty: bool = False) -> bool:
    return type(value) is str and (allow_empty or bool(value))


def _exact_str_tuple(
    value: Any,
    *,
    allow_empty: bool,
    ascii_only: bool = False,
) -> bool:
    if type(value) is not tuple or (not allow_empty and not value):
        return False
    if any(not _exact_str(item) for item in value) or len(set(value)) != len(value):
        return False
    return not ascii_only or all(item.isascii() for item in value)


def _array_exact(left: Any, right: Any) -> bool:
    try:
        return type_exact_equal(array_wire(left), array_wire(right))
    except Exception:
        return False


def _strict_snapshot(value: Any, *, path: str) -> Any:
    return _freeze_json(strict_json_snapshot(_thaw_json(value), path=path))


def _attempt_value(value: Any) -> Any:
    if type(value) in {str, int, float, bool} or value is None:
        return value
    return {"type": type(value).__name__}


@dataclass(frozen=True)
class ProjectedPolicyEvent:
    """One declared native telescope event with exact policy parents."""

    native_event_id: str
    parent_step_index: int
    parent_step_digest: str
    parent_pre_state_digest: str
    parent_post_state_digest: str
    event_type: str
    start_state: np.ndarray
    end_state: np.ndarray
    chart_id: str | None
    from_chart: str | None
    to_chart: str | None
    interface_id: str | None
    memory_delta: np.ndarray
    sufficiency_start_vertex: str
    sufficiency_end_vertex: str
    resolution_owner_keys: tuple[str, ...]

    def __post_init__(self) -> None:
        if not _exact_str(self.native_event_id):
            raise ValueError("projected event requires a nonempty built-in native_event_id")
        if type(self.parent_step_index) is not int or self.parent_step_index < 0:
            raise ValueError("projected event parent_step_index must be a nonnegative built-in int")
        if any(not _hex_digest(value) for value in (
            self.parent_step_digest,
            self.parent_pre_state_digest,
            self.parent_post_state_digest,
        )):
            raise ValueError("projected event parent digests must be canonical hex digests")
        if type(self.event_type) is not str or self.event_type not in {"segment", "transition"}:
            raise ValueError("projected event type must be segment or transition")
        start = _snapshot_array(self.start_state, dtype=np.float64, ndim=1)
        end = _snapshot_array(self.end_state, dtype=np.float64, ndim=1)
        memory = _snapshot_array(self.memory_delta, dtype=np.float64, ndim=1)
        if self.event_type == "segment":
            if not _exact_str(self.chart_id) or any(value is not None for value in (
                self.from_chart, self.to_chart, self.interface_id,
            )):
                raise ValueError("segment chart fields are not exclusive")
        else:
            if self.chart_id is not None or any(not _exact_str(value) for value in (
                self.from_chart, self.to_chart, self.interface_id,
            )):
                raise ValueError("transition chart/interface fields are not exclusive")
            if not _array_exact(start, end):
                raise ValueError("transition projected state must be byte-exact stationary")
        if not _exact_str(self.sufficiency_start_vertex) or not _exact_str(
            self.sufficiency_end_vertex
        ):
            raise ValueError("projected sufficiency vertices must be nonempty built-in strings")
        if not _exact_str_tuple(self.resolution_owner_keys, allow_empty=True):
            raise ValueError("projected resolution owners must be an exact unique string tuple")
        object.__setattr__(self, "start_state", start)
        object.__setattr__(self, "end_state", end)
        object.__setattr__(self, "memory_delta", memory)

    def as_dict(self) -> dict[str, Any]:
        return {
            "native_event_id": self.native_event_id,
            "parent_step_index": self.parent_step_index,
            "parent_step_digest": self.parent_step_digest,
            "parent_pre_state_digest": self.parent_pre_state_digest,
            "parent_post_state_digest": self.parent_post_state_digest,
            "event_type": self.event_type,
            "start_state": array_wire(self.start_state),
            "end_state": array_wire(self.end_state),
            "chart_id": self.chart_id,
            "from_chart": self.from_chart,
            "to_chart": self.to_chart,
            "interface_id": self.interface_id,
            "memory_delta": array_wire(self.memory_delta),
            "sufficiency_start_vertex": self.sufficiency_start_vertex,
            "sufficiency_end_vertex": self.sufficiency_end_vertex,
            "resolution_owner_keys": list(self.resolution_owner_keys),
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "ProjectedPolicyEvent":
        return projected_policy_event_from_mapping(value)


@dataclass(frozen=True)
class PolicyTelescopeProjection:
    """Exact declared numerical projection from policy tape rows to telescope rows."""

    path_id: str
    state_coordinate_ids: tuple[str, ...]
    memory_coordinate_ids: tuple[str, ...]
    events: tuple[ProjectedPolicyEvent, ...]
    projection_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if not _exact_str(self.path_id):
            raise ValueError("policy telescope projection requires a nonempty path_id")
        if not _exact_str_tuple(self.state_coordinate_ids, allow_empty=False):
            raise ValueError("state coordinate IDs must be a nonempty unique built-in string tuple")
        if not _exact_str_tuple(
            self.memory_coordinate_ids, allow_empty=True, ascii_only=True
        ):
            raise ValueError("memory coordinate IDs must be a unique ASCII built-in string tuple")
        if type(self.events) is not tuple or not self.events or any(
            type(event) is not ProjectedPolicyEvent for event in self.events
        ):
            raise ValueError("projection events must be a nonempty exact ProjectedPolicyEvent tuple")
        event_ids = tuple(event.native_event_id for event in self.events)
        if len(set(event_ids)) != len(event_ids):
            raise ValueError("projected native_event_id values must be unique")
        state_width = len(self.state_coordinate_ids)
        memory_width = len(self.memory_coordinate_ids)
        if any(event.start_state.shape != (state_width,)
               or event.end_state.shape != (state_width,)
               or event.memory_delta.shape != (memory_width,)
               for event in self.events):
            raise ValueError("projected state or memory width does not match coordinate order")
        if (memory_width > 0) != any(event.memory_delta.size > 0 for event in self.events):
            raise ValueError("declared memory coordinates and event deltas disagree")
        indices = tuple(event.parent_step_index for event in self.events)
        if tuple(sorted(indices)) != indices or set(indices) != set(range(max(indices) + 1)):
            raise ValueError("projected parent-step indices must be nondecreasing and contiguous")
        for left, right in zip(self.events, self.events[1:]):
            if not _array_exact(left.end_state, right.start_state):
                raise ValueError("projected event states are not byte-exact continuous")
            if left.sufficiency_end_vertex != right.sufficiency_start_vertex:
                raise ValueError("projected sufficiency vertices are not continuous")
            left_end_chart = left.chart_id if left.event_type == "segment" else left.to_chart
            right_start_chart = right.chart_id if right.event_type == "segment" else right.from_chart
            if left_end_chart != right_start_chart:
                raise ValueError("projected chart path is not continuous")
        payload = {
            "path_id": self.path_id,
            "state_coordinate_ids": list(self.state_coordinate_ids),
            "memory_coordinate_ids": list(self.memory_coordinate_ids),
            "events": [event.as_dict() for event in self.events],
        }
        object.__setattr__(self, "projection_digest", _digest("policy_telescope_projection", payload))

    def as_dict(self) -> dict[str, Any]:
        return {
            "path_id": self.path_id,
            "state_coordinate_ids": list(self.state_coordinate_ids),
            "memory_coordinate_ids": list(self.memory_coordinate_ids),
            "events": [event.as_dict() for event in self.events],
            "projection_digest": self.projection_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "PolicyTelescopeProjection":
        return policy_telescope_projection_from_mapping(value)


_PROJECTED_EVENT_FIELDS = {
    "native_event_id", "parent_step_index", "parent_step_digest",
    "parent_pre_state_digest", "parent_post_state_digest", "event_type",
    "start_state", "end_state", "chart_id", "from_chart", "to_chart",
    "interface_id", "memory_delta", "sufficiency_start_vertex",
    "sufficiency_end_vertex", "resolution_owner_keys",
}


def projected_policy_event_from_mapping(value: Any) -> ProjectedPolicyEvent:
    if type(value) is not dict or set(value) != _PROJECTED_EVENT_FIELDS:
        raise ValueError("ProjectedPolicyEvent wire mismatch")
    if type(value["resolution_owner_keys"]) is not list:
        raise ValueError("ProjectedPolicyEvent owner wire mismatch")
    record = ProjectedPolicyEvent(
        native_event_id=value["native_event_id"],
        parent_step_index=value["parent_step_index"],
        parent_step_digest=value["parent_step_digest"],
        parent_pre_state_digest=value["parent_pre_state_digest"],
        parent_post_state_digest=value["parent_post_state_digest"],
        event_type=value["event_type"],
        start_state=array_from_wire(value["start_state"], dtype=np.float64, ndim=1),
        end_state=array_from_wire(value["end_state"], dtype=np.float64, ndim=1),
        chart_id=value["chart_id"],
        from_chart=value["from_chart"],
        to_chart=value["to_chart"],
        interface_id=value["interface_id"],
        memory_delta=array_from_wire(value["memory_delta"], dtype=np.float64, ndim=1),
        sufficiency_start_vertex=value["sufficiency_start_vertex"],
        sufficiency_end_vertex=value["sufficiency_end_vertex"],
        resolution_owner_keys=tuple(value["resolution_owner_keys"]),
    )
    if not type_exact_equal(record.as_dict(), value):
        raise ValueError("ProjectedPolicyEvent strict wire mismatch")
    return record


def policy_telescope_projection_from_mapping(value: Any) -> PolicyTelescopeProjection:
    fields = {
        "path_id", "state_coordinate_ids", "memory_coordinate_ids", "events",
        "projection_digest",
    }
    if type(value) is not dict or set(value) != fields:
        raise ValueError("PolicyTelescopeProjection wire mismatch")
    if any(type(value[name]) is not list for name in (
        "state_coordinate_ids", "memory_coordinate_ids", "events",
    )):
        raise ValueError("PolicyTelescopeProjection tuple wire mismatch")
    record = PolicyTelescopeProjection(
        path_id=value["path_id"],
        state_coordinate_ids=tuple(value["state_coordinate_ids"]),
        memory_coordinate_ids=tuple(value["memory_coordinate_ids"]),
        events=tuple(projected_policy_event_from_mapping(item) for item in value["events"]),
    )
    if record.projection_digest != value["projection_digest"] or not type_exact_equal(
        record.as_dict(), value
    ):
        raise ValueError("PolicyTelescopeProjection digest mismatch")
    return record


def _encoded_trajectory_wire(projection: PolicyTelescopeProjection) -> tuple[Any, ...]:
    """Return the strict JSON wire handed, after decoding, to legacy ``build_tape``."""
    rows: list[Any] = []
    carry_memory = bool(projection.memory_coordinate_ids)
    for event in projection.events:
        if event.event_type == "segment":
            row: dict[str, Any] = {
                "event_id": event.native_event_id,
                "event_type": "segment",
                "chart_id": event.chart_id,
                "start_state": array_wire(event.start_state),
                "end_state": array_wire(event.end_state),
            }
        else:
            row = {
                "event_id": event.native_event_id,
                "event_type": "transition",
                "interface_id": event.interface_id,
                "from_chart_id": event.from_chart,
                "to_chart_id": event.to_chart,
                "state": array_wire(event.start_state),
            }
        if carry_memory:
            row["memory_delta"] = array_wire(event.memory_delta)
        rows.append(_strict_snapshot(row, path="projection.legacy_event"))
    return tuple(rows)


def _decode_trajectory_wire(wire: Sequence[Mapping[str, Any]]) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for raw in wire:
        row = _thaw_json(raw)
        event_type = row.get("event_type") if type(row) is dict else None
        if type(row) is not dict or type(event_type) is not str \
                or event_type not in {"segment", "transition"}:
            raise ValueError("legacy event wire mismatch")
        for name in ("start_state", "end_state", "state", "memory_delta"):
            if name in row:
                row[name] = array_from_wire(row[name], dtype=np.float64, ndim=1)
        rows.append(row)
    return rows


def _build_legacy_parent(
    projection: PolicyTelescopeProjection,
    wire: Sequence[Mapping[str, Any]],
) -> Tape:
    return build_tape(
        None,
        _decode_trajectory_wire(wire),
        chart_of=None,
        event_functions=None,
        memory_delta=None,
        memory_maps=None,
        memory_coordinate_ids=projection.memory_coordinate_ids,
        schedule=None,
        step_fn=None,
        path_id=projection.path_id,
    )


def _legacy_tape_wire(tape: Tape) -> dict[str, Any]:
    if type(tape) is not Tape:
        raise ValueError("legacy parent must be an exact telescope.Tape")
    if tape.memory_maps is not None or tape.void is not None:
        raise ValueError("adapted legacy parent must be live and carry no caller memory maps")
    events: list[dict[str, Any]] = []
    for event in tape.events:
        if event.step_linop is not None or event.branch_term is not None:
            raise ValueError("adapted legacy parent cannot carry execution or attribution objects")
        events.append({
            "event_id": event.event_id,
            "event_type": event.event_type,
            "start_state": array_wire(event.start_state),
            "end_state": array_wire(event.end_state),
            "start_chart": event.start_chart,
            "end_chart": event.end_chart,
            "memory_delta": array_wire(event.memory_delta),
            "event_status": event.event_status,
            "simultaneous_owners": list(event.simultaneous_owners),
            "chart_id": event.chart_id,
            "from_chart": event.from_chart,
            "to_chart": event.to_chart,
            "interface_id": event.interface_id,
            "state": None if event.state is None else array_wire(event.state),
            "step_linop": None,
            "branch_term": None,
        })
    return {
        "events": events,
        "path_id": tape.path_id,
        "path_digest": tape.path_digest,
        "memory_maps": None,
        "memory_coordinate_ids": list(tape.memory_coordinate_ids),
        "void": None,
    }


def _sufficiency_components(
    projection: PolicyTelescopeProjection,
) -> tuple[tuple[str, ...], tuple[tuple[str, str], ...], np.ndarray]:
    vertices: list[str] = []
    seen: set[str] = set()
    edges: list[tuple[str, str]] = []
    increments: list[np.ndarray] = []
    for event in projection.events:
        for vertex in (event.sufficiency_start_vertex, event.sufficiency_end_vertex):
            if vertex not in seen:
                seen.add(vertex)
                vertices.append(vertex)
        edges.append((event.sufficiency_start_vertex, event.sufficiency_end_vertex))
        increments.append(event.memory_delta)
    matrix = np.column_stack(increments)
    matrix = _snapshot_array(matrix, dtype=np.float64, ndim=2)
    return tuple(vertices), tuple(edges), matrix


def _sufficiency_wire(
    vertices: tuple[str, ...],
    edges: tuple[tuple[str, str], ...],
    increments: np.ndarray,
) -> dict[str, Any]:
    return {
        "vertices": list(vertices),
        "edges": [[tail, head] for tail, head in edges],
        "increments": array_wire(increments),
    }


def _raw_sufficiency_parent_wire_digest(projection: PolicyTelescopeProjection) -> str:
    vertices, edges, increments = _sufficiency_components(projection)
    return _digest("policy_sufficiency_parent_wire", _sufficiency_wire(vertices, edges, increments))


def policy_telescope_identity_projection(
    tape: PolicyTape,
    projection: PolicyTelescopeProjection,
) -> dict[str, Any]:
    """Fixed all-parent identity projection, computable before certificate construction."""
    if type(tape) is not PolicyTape or type(projection) is not PolicyTelescopeProjection:
        raise ValueError("telescope identity projection requires exact tape/projection parents")
    legacy_parent_path_digest = _build_legacy_parent(
        projection, _encoded_trajectory_wire(projection)
    ).path_digest
    raw_sufficiency_parent_wire_digest = _raw_sufficiency_parent_wire_digest(projection)
    tape_payloads = _thaw_json(tape.identity_payloads)
    if type(tape_payloads) is not dict or set(tape_payloads) != set(IDENTITY_MEMBERS):
        raise ValueError("telescope identity projection requires a bound tape identity")
    event_mapping = [{
        "native_event_id": event.native_event_id,
        "parent_step_index": event.parent_step_index,
        "parent_step_digest": event.parent_step_digest,
        "parent_pre_state_digest": event.parent_pre_state_digest,
        "parent_post_state_digest": event.parent_post_state_digest,
        "event_type": event.event_type,
        "chart_id": {"NA": "transition"} if event.chart_id is None else event.chart_id,
        "from_chart": {"NA": "segment"} if event.from_chart is None else event.from_chart,
        "to_chart": {"NA": "segment"} if event.to_chart is None else event.to_chart,
        "interface_id": {"NA": "segment"} if event.interface_id is None else event.interface_id,
        "sufficiency_start_vertex": event.sufficiency_start_vertex,
        "sufficiency_end_vertex": event.sufficiency_end_vertex,
        "resolution_owner_keys": list(event.resolution_owner_keys),
    } for event in projection.events]
    common = {
        "tape_record_digest": tape.record_digest,
        "projection_digest": projection.projection_digest,
    }
    return {
        "branch": {
            "tape_parent": tape_payloads["branch"],
            "state_path": [step.pre_state.semantic_dict()["branch"] for step in tape.steps]
            + [tape.final_state.semantic_dict()["branch"]],
            **common,
        },
        "committee": {
            "tape_parent": tape_payloads["committee"],
            "state_path": [step.pre_state.semantic_dict()["committee"] for step in tape.steps]
            + [tape.final_state.semantic_dict()["committee"]],
            **common,
        },
        "policy": {
            "tape_parent": tape_payloads["policy"],
            "path_id": projection.path_id,
            "state_coordinate_ids": list(projection.state_coordinate_ids),
            "memory_coordinate_ids": list(projection.memory_coordinate_ids),
            "typed_event_mapping": event_mapping,
            **common,
        },
        "artifact": {
            "tape_parent": tape_payloads["artifact"],
            "legacy_parent_path_digest": legacy_parent_path_digest,
            "raw_sufficiency_parent_wire_digest": raw_sufficiency_parent_wire_digest,
            **common,
        },
    }


def _certificate_residuals(
    projection_closure_residual: float,
    tape_parent_recovery_residual: float,
    telescope_parent_recovery_residual: float,
) -> dict[str, Any]:
    return {
        "r_alg": projection_closure_residual,
        "r_identity": 0.0,
        "r_policy": 0.0,
        "r_time": 0.0,
        "r_parent": float(tape_parent_recovery_residual + telescope_parent_recovery_residual),
        "r_native": _NA_NATIVE,
        "r_endpoint": _NA_ENDPOINT,
    }


@dataclass(frozen=True)
class PolicyTelescopeCertificate:
    tape: PolicyTape
    projection: PolicyTelescopeProjection
    emitted_legacy_event_wires: tuple[Mapping[str, Any], ...]
    path_id: str
    legacy_parent_path_digest: str
    projection_closure_residual: float
    tape_parent_recovery_residual: float
    telescope_parent_recovery_residual: float
    raw_sufficiency_parent_wire_digest: str
    residuals: Mapping[str, Any]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = POLICY_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    certificate_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.tape) is not PolicyTape or type(self.projection) is not PolicyTelescopeProjection:
            raise ValueError("PolicyTelescopeCertificate parent type mismatch")
        if type(self.emitted_legacy_event_wires) is not tuple or not self.emitted_legacy_event_wires:
            raise ValueError("certificate legacy events must be a nonempty exact tuple")
        wires = tuple(
            _strict_snapshot(item, path=f"certificate.legacy_events[{index}]")
            for index, item in enumerate(self.emitted_legacy_event_wires)
        )
        if not _exact_str(self.path_id) or self.path_id != self.projection.path_id:
            raise ValueError("certificate path ID mismatch")
        if not _hex_digest(self.legacy_parent_path_digest) or not _hex_digest(
            self.raw_sufficiency_parent_wire_digest
        ):
            raise ValueError("certificate parent digest mismatch")
        canonical_wires = _encoded_trajectory_wire(self.projection)
        if not type_exact_equal(
            [_thaw_json(item) for item in wires],
            [_thaw_json(item) for item in canonical_wires],
        ):
            raise ValueError("certificate projection closure mismatch")
        legacy_parent = _build_legacy_parent(self.projection, wires)
        if legacy_parent.path_digest != self.legacy_parent_path_digest:
            raise ValueError("certificate legacy parent recovery mismatch")
        if (_raw_sufficiency_parent_wire_digest(self.projection)
                != self.raw_sufficiency_parent_wire_digest):
            raise ValueError("certificate raw sufficiency parent mismatch")
        for name in (
            "projection_closure_residual", "tape_parent_recovery_residual",
            "telescope_parent_recovery_residual",
        ):
            value = getattr(self, name)
            if type(value) is not float or value != 0.0:
                raise ValueError(f"certificate {name} must be live exact zero")
        if (type(self.identity_schema_version) is not str
                or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
                or type(self.schema_version) is not int
                or self.schema_version != POLICY_SCHEMA_VERSION):
            raise ValueError("certificate schema mismatch")
        payloads = _strict_snapshot(self.identity_payloads, path="certificate.identity_payloads")
        binding = _strict_snapshot(self.identity_binding, path="certificate.identity_binding")
        payload_wire = _thaw_json(payloads)
        binding_wire = _thaw_json(binding)
        if type(payload_wire) is not dict or list(payload_wire) != list(IDENTITY_MEMBERS):
            raise ValueError("certificate identity member order mismatch")
        canonical = canonical_identity_binding(payload_wire)
        if (identity_binding_issues(binding_wire, expected=canonical)
                or not type_exact_equal(binding_wire, canonical)):
            raise ValueError("certificate canonical identity mismatch")
        expected_projection = policy_telescope_identity_projection(
            self.tape,
            self.projection,
        )
        for member, expected in expected_projection.items():
            if not type_exact_equal(payload_wire[member], expected):
                raise ValueError(f"certificate {member} identity cross-binding mismatch")
        residuals = _strict_snapshot(self.residuals, path="certificate.residuals")
        expected_residuals = _certificate_residuals(
            self.projection_closure_residual,
            self.tape_parent_recovery_residual,
            self.telescope_parent_recovery_residual,
        )
        if not type_exact_equal(_thaw_json(residuals), expected_residuals):
            raise ValueError("certificate residual ownership mismatch")
        object.__setattr__(self, "emitted_legacy_event_wires", wires)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "residuals", residuals)
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(binding_wire))
        object.__setattr__(self, "certificate_digest", _digest(
            "policy_telescope_certificate", self.semantic_dict()
        ))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "tape": self.tape.as_dict(),
            "projection": self.projection.as_dict(),
            "emitted_legacy_event_wires": [
                _thaw_json(item) for item in self.emitted_legacy_event_wires
            ],
            "path_id": self.path_id,
            "legacy_parent_path_digest": self.legacy_parent_path_digest,
            "projection_closure_residual": self.projection_closure_residual,
            "tape_parent_recovery_residual": self.tape_parent_recovery_residual,
            "telescope_parent_recovery_residual": self.telescope_parent_recovery_residual,
            "raw_sufficiency_parent_wire_digest": self.raw_sufficiency_parent_wire_digest,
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
    def from_mapping(cls, value: Any) -> "PolicyTelescopeCertificate":
        return policy_telescope_certificate_from_mapping(value)


def _sufficiency_residuals(value: float) -> dict[str, Any]:
    return {
        "r_alg": value,
        "r_identity": 0.0,
        "r_policy": 0.0,
        "r_time": 0.0,
        "r_parent": value,
        "r_native": _NA_NATIVE,
        "r_endpoint": _NA_ENDPOINT,
    }


@dataclass(frozen=True)
class PolicySufficiencyParents:
    certificate: PolicyTelescopeCertificate
    certificate_digest: str
    vertices: tuple[str, ...]
    edges: tuple[tuple[str, str], ...]
    increments: np.ndarray
    raw_sufficiency_parent_wire_digest: str
    sufficiency_parent_recovery_residual: float
    residuals: Mapping[str, Any]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = POLICY_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    record_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.certificate) is not PolicyTelescopeCertificate:
            raise ValueError("PolicySufficiencyParents requires exact certificate")
        if (not _hex_digest(self.certificate_digest)
                or self.certificate_digest != self.certificate.certificate_digest):
            raise ValueError("sufficiency certificate parent digest mismatch")
        if not _exact_str_tuple(self.vertices, allow_empty=False):
            raise ValueError("sufficiency vertices must be a nonempty unique exact string tuple")
        if type(self.edges) is not tuple or len(self.edges) != len(self.certificate.projection.events):
            raise ValueError("sufficiency edges must be an exact event-aligned tuple")
        if any(type(edge) is not tuple or len(edge) != 2
               or any(not _exact_str(vertex) for vertex in edge) for edge in self.edges):
            raise ValueError("sufficiency edges require exact string pairs")
        increments = _snapshot_array(self.increments, dtype=np.float64, ndim=2)
        if increments.shape != (
            len(self.certificate.projection.memory_coordinate_ids), len(self.edges)
        ):
            raise ValueError("sufficiency increment matrix shape mismatch")
        if (not _hex_digest(self.raw_sufficiency_parent_wire_digest)
                or self.raw_sufficiency_parent_wire_digest
                != self.certificate.raw_sufficiency_parent_wire_digest):
            raise ValueError("sufficiency raw parent digest mismatch")
        expected_vertices, expected_edges, expected_increments = _sufficiency_components(
            self.certificate.projection
        )
        if (self.vertices != expected_vertices or self.edges != expected_edges
                or not _array_exact(increments, expected_increments)):
            raise ValueError("sufficiency deterministic parent recomposition mismatch")
        if (_digest(
            "policy_sufficiency_parent_wire",
            _sufficiency_wire(self.vertices, self.edges, increments),
        ) != self.raw_sufficiency_parent_wire_digest):
            raise ValueError("sufficiency raw parent wire mismatch")
        if type(self.sufficiency_parent_recovery_residual) is not float \
                or self.sufficiency_parent_recovery_residual != 0.0:
            raise ValueError("sufficiency parent recovery residual must be live exact zero")
        if (type(self.identity_schema_version) is not str
                or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
                or type(self.schema_version) is not int
                or self.schema_version != POLICY_SCHEMA_VERSION):
            raise ValueError("sufficiency schema mismatch")
        payloads = _strict_snapshot(self.identity_payloads, path="sufficiency.identity_payloads")
        binding = _strict_snapshot(self.identity_binding, path="sufficiency.identity_binding")
        if not type_exact_equal(
            _thaw_json(payloads), _thaw_json(self.certificate.identity_payloads)
        ) or not type_exact_equal(
            _thaw_json(binding), _thaw_json(self.certificate.identity_binding)
        ):
            raise ValueError("sufficiency identity parent mismatch")
        residuals = _strict_snapshot(self.residuals, path="sufficiency.residuals")
        if not type_exact_equal(
            _thaw_json(residuals), _sufficiency_residuals(self.sufficiency_parent_recovery_residual)
        ):
            raise ValueError("sufficiency residual ownership mismatch")
        object.__setattr__(self, "increments", increments)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "residuals", residuals)
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(
            _thaw_json(binding)
        ))
        object.__setattr__(self, "record_digest", _digest(
            "policy_sufficiency_parents", self.semantic_dict()
        ))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "certificate": self.certificate.as_dict(),
            "certificate_digest": self.certificate_digest,
            "vertices": list(self.vertices),
            "edges": [[tail, head] for tail, head in self.edges],
            "increments": array_wire(self.increments),
            "raw_sufficiency_parent_wire_digest": self.raw_sufficiency_parent_wire_digest,
            "sufficiency_parent_recovery_residual": self.sufficiency_parent_recovery_residual,
            "residuals": _thaw_json(self.residuals),
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "record_digest": self.record_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "PolicySufficiencyParents":
        return policy_sufficiency_parents_from_mapping(value)


def policy_telescope_certificate_from_mapping(value: Any) -> PolicyTelescopeCertificate:
    fields = {
        "tape", "projection", "emitted_legacy_event_wires", "path_id",
        "legacy_parent_path_digest", "projection_closure_residual",
        "tape_parent_recovery_residual", "telescope_parent_recovery_residual",
        "raw_sufficiency_parent_wire_digest", "residuals", "identity_payloads",
        "identity_binding", "identity_binding_digest", "identity_schema_version",
        "schema_version", "certificate_digest",
    }
    if type(value) is not dict or set(value) != fields:
        raise ValueError("PolicyTelescopeCertificate wire mismatch")
    if type(value["emitted_legacy_event_wires"]) is not list:
        raise ValueError("PolicyTelescopeCertificate legacy event wire mismatch")
    record = PolicyTelescopeCertificate(
        tape=PolicyTape.from_mapping(value["tape"]),
        projection=policy_telescope_projection_from_mapping(value["projection"]),
        emitted_legacy_event_wires=tuple(value["emitted_legacy_event_wires"]),
        path_id=value["path_id"],
        legacy_parent_path_digest=value["legacy_parent_path_digest"],
        projection_closure_residual=value["projection_closure_residual"],
        tape_parent_recovery_residual=value["tape_parent_recovery_residual"],
        telescope_parent_recovery_residual=value["telescope_parent_recovery_residual"],
        raw_sufficiency_parent_wire_digest=value["raw_sufficiency_parent_wire_digest"],
        residuals=value["residuals"],
        identity_payloads=value["identity_payloads"],
        identity_binding=value["identity_binding"],
        identity_schema_version=value["identity_schema_version"],
        schema_version=value["schema_version"],
    )
    if (record.identity_binding_digest != value["identity_binding_digest"]
            or record.certificate_digest != value["certificate_digest"]
            or not type_exact_equal(record.as_dict(), value)):
        raise ValueError("PolicyTelescopeCertificate digest mismatch")
    return record


def policy_sufficiency_parents_from_mapping(value: Any) -> PolicySufficiencyParents:
    fields = {
        "certificate", "certificate_digest", "vertices", "edges", "increments",
        "raw_sufficiency_parent_wire_digest", "sufficiency_parent_recovery_residual",
        "residuals", "identity_payloads", "identity_binding", "identity_binding_digest",
        "identity_schema_version", "schema_version", "record_digest",
    }
    if type(value) is not dict or set(value) != fields:
        raise ValueError("PolicySufficiencyParents wire mismatch")
    if type(value["vertices"]) is not list or type(value["edges"]) is not list:
        raise ValueError("PolicySufficiencyParents tuple wire mismatch")
    edges: list[tuple[str, str]] = []
    for edge in value["edges"]:
        if type(edge) is not list or len(edge) != 2:
            raise ValueError("PolicySufficiencyParents edge wire mismatch")
        edges.append((edge[0], edge[1]))
    record = PolicySufficiencyParents(
        certificate=policy_telescope_certificate_from_mapping(value["certificate"]),
        certificate_digest=value["certificate_digest"],
        vertices=tuple(value["vertices"]),
        edges=tuple(edges),
        increments=array_from_wire(value["increments"], dtype=np.float64, ndim=2),
        raw_sufficiency_parent_wire_digest=value["raw_sufficiency_parent_wire_digest"],
        sufficiency_parent_recovery_residual=value["sufficiency_parent_recovery_residual"],
        residuals=value["residuals"],
        identity_payloads=value["identity_payloads"],
        identity_binding=value["identity_binding"],
        identity_schema_version=value["identity_schema_version"],
        schema_version=value["schema_version"],
    )
    if (record.identity_binding_digest != value["identity_binding_digest"]
            or record.record_digest != value["record_digest"]
            or not type_exact_equal(record.as_dict(), value)):
        raise ValueError("PolicySufficiencyParents digest mismatch")
    return record


def _pre_refusal(
    reason: str,
    stage: str,
    detail: Mapping[str, Any],
    *,
    tape: Any,
    payloads: Any,
    binding: Any,
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
) -> PolicyRefusal:
    program_digest = getattr(tape, "program_digest", None)
    if not _hex_digest(program_digest):
        program_digest = None
    return pre_binding_refusal(
        reason,
        stage,
        detail,
        attempted_identity_payloads=payloads,
        attempted_identity_binding=binding,
        program_digest=program_digest,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
    )


def _strict_tape_issues(tape: Any) -> tuple[str, ...]:
    if type(tape) is not PolicyTape:
        return ("TAPE_TYPE",)
    try:
        if (type(tape.schema_version) is not int
                or tape.schema_version != POLICY_SCHEMA_VERSION
                or not _hex_digest(tape.record_digest)):
            return ("TAPE_FIELDS",)
        if type(tape.as_dict()) is not dict:
            return ("TAPE_WIRE",)
    except Exception:
        return ("TAPE_WIRE",)
    return ()


def _tape_parent_issues(tape: PolicyTape) -> tuple[str, ...]:
    try:
        return tuple(validate_policy_tape(
            tape,
            expected_program_digest=tape.program_digest,
            expected_source_digest=tape.source.source_digest,
            expected_schedule_digest=tape.schedule.schedule_digest,
            expected_resolution_digest=tape.resolution.resolution_digest,
            expected_step_identity_bindings=tape.expected_step_identity_bindings,
            expected_step_digests=tape.expected_step_digests,
            expected_identity_binding=tape.identity_binding,
            expected_record_digest=tape.record_digest,
        ))
    except Exception:
        return ("TAPE_VALIDATION",)


def _tape_parent_refusal_reason(issues: Sequence[str]) -> str:
    upper = tuple(str(issue).upper() for issue in issues)
    if any("SCHEDULE" in issue for issue in upper):
        return "event_schedule_mismatch"
    if any("RESOLUTION" in issue or "OWNER" in issue or "BRACKET" in issue for issue in upper):
        return "event_resolution_mismatch"
    if any(
        token in issue
        for issue in upper
        for token in ("TRAJECTORY", "STATE_PATH", "TIME_PATH", "CURSOR_PATH", "DISPOSITION")
    ):
        return "trajectory_discontinuity"
    if any("IDENTITY" in issue for issue in upper):
        return "identity_binding_mismatch"
    return "tape_source_mismatch"


def _projection_schema_issues(projection: Any) -> tuple[str, ...]:
    if type(projection) is not PolicyTelescopeProjection:
        return ("PROJECTION_TYPE",)
    try:
        if (not _exact_str(projection.path_id)
                or type(projection.state_coordinate_ids) is not tuple
                or type(projection.memory_coordinate_ids) is not tuple
                or any(not _exact_str(item) for item in projection.state_coordinate_ids)
                or any(not _exact_str(item) or not item.isascii()
                       for item in projection.memory_coordinate_ids)
                or type(projection.events) is not tuple
                or not projection.events
                or any(type(event) is not ProjectedPolicyEvent for event in projection.events)
                or not _hex_digest(projection.projection_digest)):
            return ("PROJECTION_FIELDS",)
        # Phase 1 checks only exact stored field and array-wire types.  Optional event fields use
        # literal ``None`` by frozen schema and therefore are not policy-state strict JSON.
        for event in projection.events:
            if (not _exact_str(event.native_event_id)
                    or type(event.parent_step_index) is not int
                    or event.parent_step_index < 0
                    or any(not _hex_digest(value) for value in (
                        event.parent_step_digest,
                        event.parent_pre_state_digest,
                        event.parent_post_state_digest,
                    ))
                    or type(event.event_type) is not str
                    or event.event_type not in {"segment", "transition"}
                    or any(value is not None and type(value) is not str for value in (
                        event.chart_id, event.from_chart, event.to_chart, event.interface_id,
                    ))
                    or not _exact_str(event.sufficiency_start_vertex)
                    or not _exact_str(event.sufficiency_end_vertex)
                    or type(event.resolution_owner_keys) is not tuple
                    or any(not _exact_str(owner) for owner in event.resolution_owner_keys)):
                return ("PROJECTION_EVENT_FIELDS",)
            _snapshot_array(event.start_state, dtype=np.float64, ndim=1)
            _snapshot_array(event.end_state, dtype=np.float64, ndim=1)
            _snapshot_array(event.memory_delta, dtype=np.float64, ndim=1)
        projection.as_dict()
    except Exception:
        return ("PROJECTION_WIRE",)
    return ()


def _projection_semantic_issues(projection: PolicyTelescopeProjection) -> tuple[str, ...]:
    try:
        wire = projection.as_dict()
        rebuilt = policy_telescope_projection_from_mapping(wire)
        if not type_exact_equal(rebuilt.as_dict(), wire):
            return ("PROJECTION_ROUNDTRIP",)
    except Exception:
        return ("PROJECTION_SEMANTICS",)
    return ()


def _projection_parent_issues(
    tape: PolicyTape,
    projection: PolicyTelescopeProjection,
) -> tuple[str, ...]:
    issues: list[str] = []
    steps = tape.steps
    if type(steps) is not tuple or not steps:
        return ("EMPTY_POLICY_TAPE",)
    indices = tuple(event.parent_step_index for event in projection.events)
    if set(indices) != set(range(len(steps))):
        issues.append("STEP_COVERAGE")
    for event_index, event in enumerate(projection.events):
        if event.parent_step_index >= len(steps):
            issues.append(f"EVENT_{event_index}_STEP_INDEX")
            continue
        step = steps[event.parent_step_index]
        if event.parent_step_digest != step.record_digest:
            issues.append(f"EVENT_{event_index}_STEP_DIGEST")
        if event.parent_pre_state_digest != step.pre_state.state_digest:
            issues.append(f"EVENT_{event_index}_PRE_STATE")
        if event.parent_post_state_digest != step.post_state.state_digest:
            issues.append(f"EVENT_{event_index}_POST_STATE")
    owners = tuple(tape.resolution.owner_event_keys)
    if tape.resolution.status == "RIGHT_CENSORED":
        if any(event.resolution_owner_keys for event in projection.events):
            issues.append("RIGHT_CENSORED_CARRIER")
    else:
        if projection.events[-1].parent_step_index != len(steps) - 1:
            issues.append("FINAL_CARRIER_STEP")
        if projection.events[-1].resolution_owner_keys != owners:
            issues.append("FINAL_CARRIER_OWNERS")
        if any(event.resolution_owner_keys for event in projection.events[:-1]):
            issues.append("NONFINAL_CARRIER")
    return tuple(dict.fromkeys(issues))


def _canonical_identity_inputs(
    identity_payloads: Any,
    expected_identity_binding: Any,
    *,
    identity_schema_version: Any,
) -> tuple[Any, Any, str | None]:
    if type(identity_schema_version) is not str or identity_schema_version != IDENTITY_SCHEMA_VERSION:
        return None, None, "identity_schema_mismatch"
    if type(identity_payloads) is not dict or set(identity_payloads) != set(IDENTITY_MEMBERS):
        return None, None, "identity_member_set_mismatch"
    try:
        raw = strict_json_snapshot(identity_payloads, path="telescope.identity_payloads")
        payloads = {member: raw[member] for member in IDENTITY_MEMBERS}
        canonical = canonical_identity_binding(payloads)
    except Exception:
        return None, None, "invalid_identity_binding"
    if (type(expected_identity_binding) is not dict
            or identity_binding_issues(expected_identity_binding, expected=canonical)
            or not type_exact_equal(expected_identity_binding, canonical)):
        return payloads, canonical, "identity_binding_mismatch"
    return payloads, canonical, None


def compile_policy_telescope(
    tape: PolicyTape,
    projection: PolicyTelescopeProjection,
    *,
    expected_tape_digest: str,
    expected_projection_digest: str,
    identity_payloads: Mapping[str, Any],
    expected_identity_binding: Mapping[str, Any],
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
    expected_certificate_digest: str | None = None,
) -> PolicyTelescopeCertificate | PolicyRefusal:
    """Compile the exact parent adapter certificate; no state coordinate is inferred."""
    tape_issues = _strict_tape_issues(tape)
    if tape_issues:
        return _pre_refusal(
            "tape_contract_mismatch", "compile_policy_telescope.contract",
            {"issues": list(tape_issues)}, tape=tape, payloads=identity_payloads,
            binding=expected_identity_binding, identity_schema_version=identity_schema_version,
        )
    projection_issues = _projection_schema_issues(projection)
    if projection_issues:
        return _pre_refusal(
            "projection_contract_mismatch", "compile_policy_telescope.contract",
            {"issues": list(projection_issues)}, tape=tape, payloads=identity_payloads,
            binding=expected_identity_binding, identity_schema_version=identity_schema_version,
        )
    if (not _hex_digest(expected_tape_digest)
            or expected_tape_digest != tape.record_digest):
        return _pre_refusal(
            "parent_digest_mismatch", "compile_policy_telescope.tape_parent",
            {"parent": "tape", "expected": _attempt_value(expected_tape_digest),
             "actual": tape.record_digest}, tape=tape, payloads=identity_payloads,
            binding=expected_identity_binding, identity_schema_version=identity_schema_version,
        )
    if (not _hex_digest(expected_projection_digest)
            or expected_projection_digest != projection.projection_digest):
        return _pre_refusal(
            "parent_digest_mismatch", "compile_policy_telescope.projection_parent",
            {"parent": "projection", "expected": _attempt_value(expected_projection_digest),
             "actual": projection.projection_digest}, tape=tape, payloads=identity_payloads,
            binding=expected_identity_binding, identity_schema_version=identity_schema_version,
        )
    payloads, binding, identity_reason = _canonical_identity_inputs(
        identity_payloads,
        expected_identity_binding,
        identity_schema_version=identity_schema_version,
    )
    if identity_reason is not None:
        detail: dict[str, Any] = {}
        if identity_reason == "identity_schema_mismatch":
            detail = {"expected": IDENTITY_SCHEMA_VERSION,
                      "actual_type": type(identity_schema_version).__name__}
        return _pre_refusal(
            identity_reason, "compile_policy_telescope.identity", detail,
            tape=tape, payloads=identity_payloads, binding=expected_identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if not (payloads is not None and binding is not None):
        raise AssertionError('payloads is not None and binding is not None')
    if not tape.steps:
        return _pre_refusal(
            "empty_policy_tape", "compile_policy_telescope.availability", {},
            tape=tape, payloads=payloads, binding=binding,
        )
    tape_parent_issues = _tape_parent_issues(tape)
    if tape_parent_issues:
        return post_binding_refusal(
            _tape_parent_refusal_reason(tape_parent_issues),
            "compile_policy_telescope.tape_replay",
            {"issues": list(tape_parent_issues)}, program_digest=tape.program_digest,
            identity_binding=binding,
        )
    projection_semantic_issues = _projection_semantic_issues(projection)
    if projection_semantic_issues:
        return post_binding_refusal(
            "projection_contract_mismatch", "compile_policy_telescope.projection_structure",
            {"issues": list(projection_semantic_issues)}, program_digest=tape.program_digest,
            identity_binding=binding,
        )
    parent_issues = _projection_parent_issues(tape, projection)
    if parent_issues:
        return post_binding_refusal(
            "projection_parent_mismatch", "compile_policy_telescope.projection_parent",
            {"issues": list(parent_issues)}, program_digest=tape.program_digest,
            identity_binding=binding,
        )
    try:
        emitted_wire = _encoded_trajectory_wire(projection)
        independent_wire = _encoded_trajectory_wire(
            policy_telescope_projection_from_mapping(projection.as_dict())
        )
        if not type_exact_equal(
            [_thaw_json(item) for item in emitted_wire],
            [_thaw_json(item) for item in independent_wire],
        ):
            raise ValueError("independent projection closure mismatch")
        recovered = _build_legacy_parent(projection, emitted_wire)
        independent_parent = _build_legacy_parent(projection, independent_wire)
        if not type_exact_equal(_legacy_tape_wire(recovered), _legacy_tape_wire(independent_parent)):
            raise ValueError("legacy parent recovery mismatch")
        vertices, edges, increments = _sufficiency_components(projection)
        raw_sufficiency_digest = _digest(
            "policy_sufficiency_parent_wire", _sufficiency_wire(vertices, edges, increments)
        )
    except Exception as exc:
        return post_binding_refusal(
            "projection_contract_mismatch", "compile_policy_telescope.derivation",
            {"error": type(exc).__name__}, program_digest=tape.program_digest,
            identity_binding=binding,
        )
    identity_projection = policy_telescope_identity_projection(
        tape,
        projection,
    )
    for member, expected in identity_projection.items():
        if not type_exact_equal(payloads[member], expected):
            return post_binding_refusal(
                "identity_binding_mismatch", "compile_policy_telescope.identity_projection",
                {"member": member}, program_digest=tape.program_digest,
                identity_binding=binding,
            )
    residuals = _certificate_residuals(0.0, 0.0, 0.0)
    try:
        certificate = PolicyTelescopeCertificate(
            tape=tape,
            projection=projection,
            emitted_legacy_event_wires=emitted_wire,
            path_id=projection.path_id,
            legacy_parent_path_digest=recovered.path_digest,
            projection_closure_residual=0.0,
            tape_parent_recovery_residual=0.0,
            telescope_parent_recovery_residual=0.0,
            raw_sufficiency_parent_wire_digest=raw_sufficiency_digest,
            residuals=residuals,
            identity_payloads=payloads,
            identity_binding=binding,
            identity_schema_version=identity_schema_version,
        )
    except Exception as exc:
        return post_binding_refusal(
            "projection_contract_mismatch", "compile_policy_telescope.certificate",
            {"error": type(exc).__name__}, program_digest=tape.program_digest,
            identity_binding=binding,
        )
    if expected_certificate_digest is not None and (
        not _hex_digest(expected_certificate_digest)
        or expected_certificate_digest != certificate.certificate_digest
    ):
        return post_binding_refusal(
            "record_digest_mismatch", "compile_policy_telescope.output",
            {"expected": _attempt_value(expected_certificate_digest),
             "actual": certificate.certificate_digest},
            program_digest=tape.program_digest, identity_binding=binding,
        )
    return certificate


def _validated_recovery_certificate(
    certificate: Any,
    *,
    expected_certificate_digest: Any,
    expected_identity_binding: Any,
    stage: str,
) -> PolicyTelescopeCertificate | PolicyRefusal:
    if type(certificate) is not PolicyTelescopeCertificate:
        return pre_binding_refusal(
            "strict_wire_mismatch", f"{stage}.contract", {"record": "certificate"},
            attempted_identity_binding=expected_identity_binding,
        )
    try:
        if (type(certificate.schema_version) is not int
                or certificate.schema_version != POLICY_SCHEMA_VERSION
                or type(certificate.identity_schema_version) is not str
                or certificate.identity_schema_version != IDENTITY_SCHEMA_VERSION
                or type(certificate.tape) is not PolicyTape
                or type(certificate.projection) is not PolicyTelescopeProjection
                or type(certificate.emitted_legacy_event_wires) is not tuple
                or not certificate.emitted_legacy_event_wires
                or not _exact_str(certificate.path_id)
                or not _hex_digest(certificate.legacy_parent_path_digest)
                or not _hex_digest(certificate.raw_sufficiency_parent_wire_digest)
                or not _hex_digest(certificate.certificate_digest)
                or type(certificate.as_dict()) is not dict):
            raise ValueError("certificate fields")
    except Exception as exc:
        return _pre_refusal(
            "strict_wire_mismatch", f"{stage}.contract", {"error": type(exc).__name__},
            tape=certificate.tape,
            payloads=getattr(certificate, "identity_payloads", {}),
            binding=expected_identity_binding,
        )
    if (not _hex_digest(expected_certificate_digest)
            or expected_certificate_digest != certificate.certificate_digest):
        return _pre_refusal(
            "parent_digest_mismatch", f"{stage}.certificate_parent",
            {"expected": _attempt_value(expected_certificate_digest),
             "actual": certificate.certificate_digest}, tape=certificate.tape,
            payloads=certificate.identity_payloads, binding=expected_identity_binding,
        )
    try:
        certificate_binding = _thaw_json(certificate.identity_binding)
        identity_mismatch = (
            type(expected_identity_binding) is not dict
            or identity_binding_issues(
                certificate_binding, expected=expected_identity_binding
            )
            or not type_exact_equal(certificate_binding, expected_identity_binding)
        )
    except Exception:
        identity_mismatch = True
    if identity_mismatch:
        return _pre_refusal(
            "identity_binding_mismatch", f"{stage}.identity", {},
            tape=certificate.tape,
            payloads=getattr(certificate, "identity_payloads", {}),
            binding=expected_identity_binding,
        )
    try:
        wire = certificate.as_dict()
        rebuilt = policy_telescope_certificate_from_mapping(wire)
        if not type_exact_equal(rebuilt.as_dict(), wire):
            raise ValueError("roundtrip")
    except Exception as exc:
        return post_binding_refusal(
            "projection_parent_mismatch", f"{stage}.certificate_replay",
            {"error": type(exc).__name__}, program_digest=certificate.tape.program_digest,
            identity_binding=certificate_binding,
        )
    return certificate


def recover_policy_telescope_parent(
    certificate: PolicyTelescopeCertificate,
    *,
    expected_certificate_digest: str,
    expected_identity_binding: Mapping[str, Any],
) -> Tape | PolicyRefusal:
    checked = _validated_recovery_certificate(
        certificate,
        expected_certificate_digest=expected_certificate_digest,
        expected_identity_binding=expected_identity_binding,
        stage="recover_policy_telescope_parent",
    )
    if isinstance(checked, PolicyRefusal):
        return checked
    try:
        recovered = _build_legacy_parent(
            checked.projection, checked.emitted_legacy_event_wires
        )
        independent = _build_legacy_parent(
            checked.projection, _encoded_trajectory_wire(checked.projection)
        )
        if (recovered.path_id != checked.path_id
                or recovered.path_digest != checked.legacy_parent_path_digest
                or not type_exact_equal(_legacy_tape_wire(recovered), _legacy_tape_wire(independent))):
            raise ValueError("legacy parent mismatch")
    except Exception as exc:
        return post_binding_refusal(
            "projection_parent_mismatch", "recover_policy_telescope_parent.recovery",
            {"error": type(exc).__name__}, program_digest=checked.tape.program_digest,
            identity_binding=checked.identity_binding,
        )
    return recovered


def recover_policy_sufficiency_parents(
    certificate: PolicyTelescopeCertificate,
    *,
    expected_certificate_digest: str,
    expected_identity_binding: Mapping[str, Any],
) -> PolicySufficiencyParents | PolicyRefusal:
    checked = _validated_recovery_certificate(
        certificate,
        expected_certificate_digest=expected_certificate_digest,
        expected_identity_binding=expected_identity_binding,
        stage="recover_policy_sufficiency_parents",
    )
    if isinstance(checked, PolicyRefusal):
        return checked
    try:
        vertices, edges, increments = _sufficiency_components(checked.projection)
        raw_digest = _digest(
            "policy_sufficiency_parent_wire", _sufficiency_wire(vertices, edges, increments)
        )
        if raw_digest != checked.raw_sufficiency_parent_wire_digest:
            raise ValueError("raw sufficiency parent digest mismatch")
        record = PolicySufficiencyParents(
            certificate=checked,
            certificate_digest=checked.certificate_digest,
            vertices=vertices,
            edges=edges,
            increments=increments,
            raw_sufficiency_parent_wire_digest=raw_digest,
            sufficiency_parent_recovery_residual=0.0,
            residuals=_sufficiency_residuals(0.0),
            identity_payloads=checked.identity_payloads,
            identity_binding=checked.identity_binding,
        )
    except Exception as exc:
        return post_binding_refusal(
            "projection_parent_mismatch", "recover_policy_sufficiency_parents.recovery",
            {"error": type(exc).__name__}, program_digest=checked.tape.program_digest,
            identity_binding=checked.identity_binding,
        )
    return record

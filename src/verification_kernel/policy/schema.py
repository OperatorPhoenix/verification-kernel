"""Strict records for the FP-12 finite policy program.

The policy drawer is pure-array and tape-only.  This module owns immutable record shapes,
strict JSON/array wires, and canonical manifest digests; it does not execute Pi/Sel/T/G.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, field
import math
import os
import platform as _platform
import struct
import sys
from typing import Any, Mapping, Sequence

import numpy as np

from ..identity.record import (
    IDENTITY_MEMBERS,
    IDENTITY_SCHEMA_VERSION,
    NumericalEnvironment,
    PrecisionContext,
)
from ..protocol.manifest import manifest_digest
from ..terminal.schema import (
    array_descriptor,
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)

POLICY_SCHEMA_VERSION = 1

__all__ = [
    "POLICY_SCHEMA_VERSION",
    "PolicyID",
    "policy_id",
    "CompletePolicyState",
    "PolicyTapeSlice",
    "SupportRow",
    "ProcessorSpec",
    "TransitionRow",
    "GuardClause",
    "FinitePolicyProgram",
    "ProcessorResult",
    "SelectionResult",
    "TransitionResult",
    "GuardResult",
    "PolicyStepRecord",
    "PolicyRefusal",
    "array_wire",
    "array_from_wire",
    "strict_json_snapshot",
    "type_exact_equal",
    "state_digest",
    "score_row_digest",
    "external_items_digest",
    "runtime_numerical_environment",
    "program_identity_projection",
    "program_issues",
    "state_issues",
    "tape_issues",
    "processor_result_issues",
    "selection_result_issues",
    "transition_result_issues",
    "guard_result_issues",
    "pre_binding_refusal",
    "post_binding_refusal",
    "program_from_mapping",
    "step_from_mapping",
    "refusal_from_mapping",
]


_REFUSAL_REASONS = frozenset({
    "schema_version_mismatch",
    "identity_schema_mismatch",
    "identity_member_set_mismatch",
    "invalid_identity_binding",
    "identity_binding_mismatch",
    "program_identity_mismatch",
    "numerical_environment_mismatch",
    "program_contract_mismatch",
    "state_contract_mismatch",
    "state_support_mismatch",
    "score_contract_mismatch",
    "non_finite_score",
    "empty_support",
    "duplicate_support",
    "processor_contract_mismatch",
    "ambiguous_truncation_tie",
    "normalization_failure",
    "tape_contract_mismatch",
    "tape_cursor_mismatch",
    "uniform_cardinality_mismatch",
    "invalid_uniform",
    "external_items_mismatch",
    "selector_undefined",
    "transition_undefined",
    "transition_ambiguous",
    "transition_state_mismatch",
    "guard_undefined",
    "guard_conflict",
    "parent_digest_mismatch",
    "record_digest_mismatch",
    "strict_wire_mismatch",
    "tape_exhausted",
    "tape_source_mismatch",
    "event_schedule_mismatch",
    "event_resolution_mismatch",
    "trajectory_discontinuity",
    "projection_contract_mismatch",
    "projection_parent_mismatch",
    "empty_policy_tape",
    "physical_roster_mismatch",
    "boundary_spec_mismatch",
    "boundary_cost_mismatch",
    "boundary_event_mismatch",
    "no_physical_boundary",
    "no_eligible_boundary",
    "no_policy_boundary",
    "boundary_selection_mismatch",
    "terminal_parent_mismatch",
    "policy_parent_mismatch",
    "rollout_schema_mismatch",
    "terminal_policy_binding_mismatch",
    "output_order_admission_mismatch",
    "support_admission_mismatch",
    "state_admission_mismatch",
    "raw_score_admission_mismatch",
    "centered_score_admission_mismatch",
    "selection_admission_mismatch",
    "rollout_value_mismatch",
    "parent_recovery_mismatch",
})


def _digest(tag: str, payload: Any) -> str:
    return manifest_digest({tag: payload, "schema_version": POLICY_SCHEMA_VERSION})


class _FrozenDict(dict):
    """A JSON mapping snapshot whose public mutation routes are disabled."""

    def _immutable(self, *_args: Any, **_kwargs: Any) -> None:
        raise TypeError("policy JSON snapshots are immutable")

    __setitem__ = __delitem__ = clear = pop = popitem = setdefault = update = _immutable

    def __copy__(self) -> "_FrozenDict":
        return self

    def __deepcopy__(self, _memo: dict[int, Any]) -> "_FrozenDict":
        return self


def _freeze_json(value: Any) -> Any:
    if type(value) is dict:
        frozen = _FrozenDict()
        for key, item in value.items():
            dict.__setitem__(frozen, key, _freeze_json(item))
        return frozen
    if type(value) is list:
        return tuple(_freeze_json(item) for item in value)
    return value


def _thaw_json(value: Any) -> Any:
    if isinstance(value, Mapping):
        return {key: _thaw_json(item) for key, item in value.items()}
    if type(value) is tuple:
        return [_thaw_json(item) for item in value]
    return value


def type_exact_equal(left: Any, right: Any) -> bool:
    """Recursive equality that never aliases scalar, container, or mapping-key wire types."""
    if type(left) is not type(right):
        return False
    if type(left) is dict:
        if len(left) != len(right):
            return False
        return all(
            type_exact_equal(left_key, right_key)
            and type_exact_equal(left_value, right_value)
            for (left_key, left_value), (right_key, right_value)
            in zip(left.items(), right.items())
        )
    if type(left) is list or type(left) is tuple:
        return len(left) == len(right) and all(type_exact_equal(a, b) for a, b in zip(left, right))
    if type(left) is float:
        return struct.pack("!d", left) == struct.pack("!d", right)
    return bool(left == right)


def _hex_digest(value: Any) -> bool:
    return type(value) is str and len(value) == 64 and all(c in "0123456789abcdef" for c in value)


def strict_json_snapshot(value: Any, *, path: str = "$") -> Any:
    """Validate and copy the strict JSON subset used by policy state and tape values."""
    if type(value) is dict:
        if any(type(key) is not str for key in value):
            raise ValueError(f"{path}: mapping keys must be built-in strings")
        if set(value) == {"NA"}:
            reason = value["NA"]
            if type(reason) is not str or not reason.strip():
                raise ValueError(f"{path}: typed NA requires a nonempty built-in string")
            return {"NA": reason}
        return {key: strict_json_snapshot(item, path=f"{path}.{key}") for key, item in value.items()}
    if type(value) is list:
        return [strict_json_snapshot(item, path=f"{path}[{index}]") for index, item in enumerate(value)]
    if type(value) is str or type(value) is bool:
        return value
    if type(value) is int:
        return value
    if type(value) is float:
        if not math.isfinite(value):
            raise ValueError(f"{path}: nonfinite floats are not policy JSON")
        return value
    raise ValueError(f"{path}: unsupported strict JSON type {type(value).__name__}")


def _strict_json_issues(value: Any) -> tuple[str, ...]:
    try:
        strict_json_snapshot(value)
    except (TypeError, ValueError):
        return ("STRICT_JSON",)
    return ()


def _attempt_snapshot(value: Any) -> Any:
    """Keep attempted identity evidence JSON-safe without normalizing an invalid object."""
    try:
        return strict_json_snapshot(value, path="attempted")
    except Exception:
        descriptor = _attempt_descriptor(value)
        return {
            "REFUSED_VALUE": descriptor,
            "attempt_digest": _digest("policy_refused_attempt", descriptor),
        }


def _attempt_descriptor(value: Any, *, depth: int = 0) -> dict[str, Any]:
    """Describe a malformed attempted value without calling its repr or normalizing its type."""
    cls = type(value)
    result: dict[str, Any] = {"type": f"{cls.__module__}.{cls.__qualname__}"}
    if depth >= 8:
        result["truncated"] = True
        return result
    if isinstance(value, np.ndarray):
        result.update({
            "dtype": str(value.dtype),
            "shape": [int(size) for size in value.shape],
            "c_contiguous": bool(value.flags.c_contiguous),
            "writeable": bool(value.flags.writeable),
            "bytes_hex": value.tobytes(order="C").hex() if value.flags.c_contiguous else None,
        })
        return result
    if isinstance(value, Mapping):
        entries: list[dict[str, Any]] = []
        try:
            iterator = value.items()
        except Exception:
            result["unreadable"] = True
            return result
        for index, (key, item) in enumerate(iterator):
            if index >= 64:
                entries.append({"truncated": True})
                break
            entries.append({
                "key": _attempt_descriptor(key, depth=depth + 1),
                "value": _attempt_descriptor(item, depth=depth + 1),
            })
        result["entries"] = entries
        return result
    if isinstance(value, (list, tuple)):
        result["items"] = [_attempt_descriptor(item, depth=depth + 1) for item in value[:64]]
        result["length"] = len(value)
        return result
    if type(value) in {str, int, float, bool}:
        if type(value) is float and not math.isfinite(value):
            result["value"] = "NaN" if math.isnan(value) else ("+Inf" if value > 0 else "-Inf")
        else:
            result["value"] = value
    return result


@dataclass(frozen=True, order=True)
class PolicyID:
    kind: str
    value: str | int

    def __post_init__(self) -> None:
        if self.kind == "string":
            if type(self.value) is not str or not self.value:
                raise ValueError("string PolicyID requires a nonempty built-in string")
        elif self.kind == "integer":
            if type(self.value) is not int or self.value < 0:
                raise ValueError("integer PolicyID requires a nonnegative built-in integer")
        else:
            raise ValueError("PolicyID kind must be 'string' or 'integer'")

    def as_dict(self) -> dict[str, Any]:
        return {"kind": self.kind, "value": self.value}

    @classmethod
    def from_mapping(cls, value: Any) -> "PolicyID":
        if type(value) is not dict or set(value) != {"kind", "value"}:
            raise ValueError("PolicyID wire requires exactly kind/value")
        return cls(value["kind"], value["value"])


def policy_id(value: Any) -> PolicyID:
    if type(value) is str:
        return PolicyID("string", value)
    if type(value) is int:
        return PolicyID("integer", value)
    raise ValueError("policy IDs require a built-in string or nonnegative built-in integer")


def _snapshot_array(value: Any, *, dtype: np.dtype | type | None = None, ndim: int | None = None) -> np.ndarray:
    if type(value) is not np.ndarray:
        raise ValueError("policy arrays require exact built-in numpy.ndarray")
    if dtype is not None and value.dtype != np.dtype(dtype):
        raise ValueError(f"policy array dtype must be {np.dtype(dtype)}")
    if ndim is not None and value.ndim != ndim:
        raise ValueError(f"policy array rank must be {ndim}")
    if not value.flags.c_contiguous:
        raise ValueError("policy arrays require C-contiguous storage")
    if value.dtype.kind in "fc" and not bool(np.all(np.isfinite(value))):
        raise ValueError("policy arrays must be finite")
    copied = value.copy(order="C")
    # A bytes-backed ndarray cannot be made writeable again with setflags(write=True).
    frozen = np.frombuffer(copied.tobytes(order="C"), dtype=copied.dtype).reshape(copied.shape, order="C")
    return frozen


def array_wire(value: np.ndarray) -> dict[str, Any]:
    array = _snapshot_array(value)
    return {"descriptor": array_descriptor(array), "values": array.tolist()}


def array_from_wire(value: Any, *, dtype: np.dtype | type | None = None, ndim: int | None = None) -> np.ndarray:
    if type(value) is not dict or set(value) != {"descriptor", "values"}:
        raise ValueError("array wire requires exactly descriptor/values")
    descriptor = value["descriptor"]
    if type(descriptor) is not dict or set(descriptor) != {"dtype", "shape", "order", "bytes_hex"}:
        raise ValueError("array descriptor shape mismatch")
    if type(descriptor["dtype"]) is not str or type(descriptor["shape"]) is not list:
        raise ValueError("array descriptor types mismatch")
    if type(descriptor["order"]) is not str or descriptor["order"] != "C" or type(descriptor["bytes_hex"]) is not str:
        raise ValueError("array descriptor order/bytes mismatch")
    if any(type(size) is not int or size < 0 for size in descriptor["shape"]):
        raise ValueError("array descriptor shape must contain nonnegative built-in ints")
    try:
        raw = bytes.fromhex(descriptor["bytes_hex"])
        dt = np.dtype(descriptor["dtype"])
        array = np.frombuffer(raw, dtype=dt).copy().reshape(tuple(descriptor["shape"]), order="C")
    except (TypeError, ValueError) as exc:
        raise ValueError("array descriptor cannot be reconstructed") from exc
    if not type_exact_equal(array.tolist(), value["values"]):
        raise ValueError("array values disagree with exact bytes")
    frozen = _snapshot_array(array, dtype=dtype, ndim=ndim)
    if not type_exact_equal(array_descriptor(frozen), descriptor):
        raise ValueError("array descriptor is not canonical")
    return frozen


@dataclass(frozen=True)
class CompletePolicyState:
    context: Any
    cache: Any
    controller: Any
    memory: Any
    committee: Any
    branch: Any
    external: Any
    world: Any
    selector: Any
    time: int
    tape_cursor: int
    state_digest: str = field(init=False)

    def __post_init__(self) -> None:
        for name in ("context", "cache", "controller", "memory", "committee", "branch", "external", "world", "selector"):
            snapshot = strict_json_snapshot(getattr(self, name), path=f"state.{name}")
            object.__setattr__(self, name, _freeze_json(snapshot))
        if type(self.time) is not int or self.time < 0:
            raise ValueError("state time must be a nonnegative built-in int")
        if type(self.tape_cursor) is not int or self.tape_cursor < 0:
            raise ValueError("state tape_cursor must be a nonnegative built-in int")
        object.__setattr__(self, "state_digest", state_digest(self))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            name: (_thaw_json(getattr(self, name)) if name not in {"time", "tape_cursor"} else getattr(self, name))
            for name in (
                "context", "cache", "controller", "memory", "committee", "branch", "external", "world",
                "selector", "time", "tape_cursor",
            )
        }

    def as_dict(self) -> dict[str, Any]:
        return {"schema_version": POLICY_SCHEMA_VERSION, **self.semantic_dict(), "state_digest": self.state_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "CompletePolicyState":
        required = {"schema_version", "context", "cache", "controller", "memory", "committee", "branch",
                    "external", "world", "selector", "time", "tape_cursor", "state_digest"}
        if (type(value) is not dict or set(value) != required
                or type(value["schema_version"]) is not int
                or value["schema_version"] != POLICY_SCHEMA_VERSION):
            raise ValueError("CompletePolicyState wire mismatch")
        record = cls(**{name: value[name] for name in required - {"schema_version", "state_digest"}})
        if not type_exact_equal(record.as_dict(), value):
            raise ValueError("CompletePolicyState digest/wire mismatch")
        return record


def state_digest(state: CompletePolicyState) -> str:
    if type(state) is not CompletePolicyState:
        raise ValueError("state digest requires CompletePolicyState")
    return _digest("complete_policy_state", state.semantic_dict())


def external_items_digest(items: Any) -> str:
    if type(items) is list:
        wire = strict_json_snapshot(items, path="external_items")
    elif type(items) is tuple:
        wire = [strict_json_snapshot(_thaw_json(item), path=f"external_items[{index}]")
                for index, item in enumerate(items)]
    else:
        raise ValueError("external items require an exact built-in list")
    return _digest("policy_external_items", wire)


@dataclass(frozen=True)
class PolicyTapeSlice:
    start: int
    uniforms: np.ndarray
    external_items: Any
    end: int = field(init=False)
    external_items_digest: str = field(init=False)
    tape_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.start) is not int or self.start < 0:
            raise ValueError("tape start must be a nonnegative built-in int")
        uniforms = _snapshot_array(self.uniforms, dtype=np.float64, ndim=1)
        if type(self.external_items) is not list:
            raise ValueError("external_items construction requires an exact built-in list")
        external = tuple(
            _freeze_json(strict_json_snapshot(item, path=f"external_items[{i}]"))
            for i, item in enumerate(self.external_items)
        )
        object.__setattr__(self, "uniforms", uniforms)
        object.__setattr__(self, "external_items", external)
        object.__setattr__(self, "end", self.start + len(uniforms) + len(external))
        external_digest = external_items_digest(external)
        object.__setattr__(self, "external_items_digest", external_digest)
        object.__setattr__(self, "tape_digest", _digest("policy_tape_slice", self.digest_dict()))

    def digest_dict(self) -> dict[str, Any]:
        return {"start": self.start, "uniforms": array_wire(self.uniforms),
                "external_items": [_thaw_json(item) for item in self.external_items]}

    def semantic_dict(self) -> dict[str, Any]:
        return {"start": self.start, "uniforms": array_wire(self.uniforms),
                "external_items": [_thaw_json(item) for item in self.external_items], "end": self.end}

    def as_dict(self) -> dict[str, Any]:
        return {"schema_version": POLICY_SCHEMA_VERSION, **self.semantic_dict(),
                "external_items_digest": self.external_items_digest, "tape_digest": self.tape_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "PolicyTapeSlice":
        required = {"schema_version", "start", "uniforms", "external_items", "end",
                    "external_items_digest", "tape_digest"}
        if (type(value) is not dict or set(value) != required
                or type(value["schema_version"]) is not int
                or value["schema_version"] != POLICY_SCHEMA_VERSION
                or type(value["end"]) is not int):
            raise ValueError("PolicyTapeSlice wire mismatch")
        record = cls(value["start"], array_from_wire(value["uniforms"], dtype=np.float64, ndim=1), value["external_items"])
        if not type_exact_equal(record.as_dict(), value):
            raise ValueError("PolicyTapeSlice digest/span mismatch")
        return record


@dataclass(frozen=True)
class SupportRow:
    state_digest: str
    support: tuple[PolicyID, ...]
    row_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if not _hex_digest(self.state_digest):
            raise ValueError("support row requires a state digest")
        if type(self.support) is not tuple or not self.support or any(type(item) is not PolicyID for item in self.support):
            raise ValueError("support row requires a nonempty tuple of PolicyID")
        if len(set(self.support)) != len(self.support):
            raise ValueError("support row contains duplicate IDs")
        object.__setattr__(self, "row_digest", _digest("policy_support_row", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {"state_digest": self.state_digest, "support": [item.as_dict() for item in self.support]}

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "row_digest": self.row_digest}


@dataclass(frozen=True)
class ProcessorSpec:
    mode: str
    temperature: float | None = None
    top_k: int | None = None
    top_p: float | None = None

    def __post_init__(self) -> None:
        if self.mode not in {"greedy", "sampled"}:
            raise ValueError("processor mode must be greedy or sampled")
        if self.mode == "greedy":
            if self.temperature is not None or self.top_k is not None or self.top_p is not None:
                raise ValueError("greedy processor cannot declare temperature/top-k/top-p")
        else:
            if type(self.temperature) is not float or not math.isfinite(self.temperature) or self.temperature <= 0:
                raise ValueError("sampled temperature must be a positive finite built-in float")
            if self.top_k is not None and (type(self.top_k) is not int or self.top_k < 1):
                raise ValueError("top_k must be a positive built-in int")
            if self.top_p is not None and (type(self.top_p) is not float or not math.isfinite(self.top_p)
                                           or not (0 < self.top_p <= 1)):
                raise ValueError("top_p must be a built-in float in (0,1]")

    @property
    def selector(self) -> str:
        return "greedy_first_declared" if self.mode == "greedy" else "inverse_cdf_right"

    def as_dict(self) -> dict[str, Any]:
        return {"mode": self.mode, "selector": self.selector, "temperature": self.temperature,
                "top_k": self.top_k, "top_p": self.top_p}


@dataclass(frozen=True)
class TransitionRow:
    state_digest: str
    event_id: PolicyID
    external_items_digest: str
    next_state: CompletePolicyState
    row_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if not _hex_digest(self.state_digest) or not _hex_digest(self.external_items_digest):
            raise ValueError("transition row requires state/external digests")
        if type(self.event_id) is not PolicyID or type(self.next_state) is not CompletePolicyState:
            raise ValueError("transition row event/state type mismatch")
        object.__setattr__(self, "row_digest", _digest("policy_transition_row", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {"state_digest": self.state_digest, "event_id": self.event_id.as_dict(),
                "external_items_digest": self.external_items_digest, "next_state": self.next_state.as_dict()}

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "row_digest": self.row_digest}


@dataclass(frozen=True)
class GuardClause:
    clause_id: str
    priority: int
    match_kind: str
    state_digest: str | None
    event_id: PolicyID | None
    disposition: str
    route_target: PolicyID | None = None
    clause_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.clause_id) is not str or not self.clause_id:
            raise ValueError("guard clause_id must be a nonempty built-in string")
        if type(self.priority) is not int or self.priority < 0:
            raise ValueError("guard priority must be a nonnegative built-in int")
        if self.match_kind not in {"always", "state_digest", "event", "state_event"}:
            raise ValueError("unknown guard match_kind")
        needs_state = self.match_kind in {"state_digest", "state_event"}
        needs_event = self.match_kind in {"event", "state_event"}
        if needs_state != (self.state_digest is not None) or (self.state_digest is not None and not _hex_digest(self.state_digest)):
            raise ValueError("guard state match payload mismatch")
        if needs_event != (self.event_id is not None) or (self.event_id is not None and type(self.event_id) is not PolicyID):
            raise ValueError("guard event match payload mismatch")
        if self.disposition not in {"CONTINUE", "STOP", "ROUTE"}:
            raise ValueError("unknown guard disposition")
        if (self.disposition == "ROUTE") != (self.route_target is not None):
            raise ValueError("ROUTE requires exactly one target")
        object.__setattr__(self, "clause_digest", _digest("policy_guard_clause", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {"clause_id": self.clause_id, "priority": self.priority, "match_kind": self.match_kind,
                "state_digest": self.state_digest, "event_id": None if self.event_id is None else self.event_id.as_dict(),
                "disposition": self.disposition,
                "route_target": None if self.route_target is None else self.route_target.as_dict()}

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "clause_digest": self.clause_digest}


def runtime_numerical_environment() -> NumericalEnvironment:
    return NumericalEnvironment(
        python=".".join(str(value) for value in sys.version_info[:3]),
        torch=None,
        numpy=np.__version__,
        transformers=None,
        platform=_platform.platform(),
        device="cpu",
        omp_num_threads=int(os.environ["OMP_NUM_THREADS"]) if os.environ.get("OMP_NUM_THREADS", "").isdigit() else None,
        mkl_num_threads=int(os.environ["MKL_NUM_THREADS"]) if os.environ.get("MKL_NUM_THREADS", "").isdigit() else None,
    )


@dataclass(frozen=True)
class FinitePolicyProgram:
    program_id: str
    candidate_order: tuple[PolicyID, ...]
    support_rows: tuple[SupportRow, ...]
    processor: ProcessorSpec
    transition_rows: tuple[TransitionRow, ...]
    guard_clauses: tuple[GuardClause, ...]
    numerical_environment: NumericalEnvironment
    precision_context: PrecisionContext
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = POLICY_SCHEMA_VERSION
    program_semantic_digest: str = field(init=False)
    identity_binding_digest: str = field(init=False)
    program_record_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.program_id) is not str or not self.program_id:
            raise ValueError("program_id must be a nonempty built-in string")
        for name in ("candidate_order", "support_rows", "transition_rows", "guard_clauses"):
            if type(getattr(self, name)) is not tuple:
                raise ValueError(f"{name} must be an exact tuple")
        if not self.candidate_order or any(type(item) is not PolicyID for item in self.candidate_order):
            raise ValueError("candidate_order requires PolicyID entries")
        if len(set(self.candidate_order)) != len(self.candidate_order):
            raise ValueError("candidate_order contains duplicates")
        if not self.support_rows or any(type(item) is not SupportRow for item in self.support_rows):
            raise ValueError("program requires support rows")
        if type(self.processor) is not ProcessorSpec:
            raise ValueError("program processor type mismatch")
        if not self.transition_rows or any(type(item) is not TransitionRow for item in self.transition_rows):
            raise ValueError("program requires transition rows")
        if not self.guard_clauses or any(type(item) is not GuardClause for item in self.guard_clauses):
            raise ValueError("program requires guard clauses")
        if type(self.numerical_environment) is not NumericalEnvironment or type(self.precision_context) is not PrecisionContext:
            raise ValueError("program numerical environment/precision type mismatch")
        if (type(self.identity_schema_version) is not str
                or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
                or type(self.schema_version) is not int
                or self.schema_version != POLICY_SCHEMA_VERSION):
            raise ValueError("program schema mismatch")
        payloads = strict_json_snapshot(_thaw_json(self.identity_payloads), path="program.identity_payloads")
        binding = strict_json_snapshot(_thaw_json(self.identity_binding), path="program.identity_binding")
        canonical = canonical_identity_binding(payloads)
        if not type_exact_equal(canonical, binding):
            raise ValueError("program identity binding does not match payloads")
        object.__setattr__(self, "identity_payloads", _freeze_json(payloads))
        object.__setattr__(self, "identity_binding", _freeze_json(binding))
        semantic_digest = _digest("finite_policy_program_semantics", self.semantic_dict())
        binding_digest = identity_binding_digest(binding)
        object.__setattr__(self, "program_semantic_digest", semantic_digest)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        object.__setattr__(self, "program_record_digest", _digest("finite_policy_program_record", {
            "program_semantic_digest": semantic_digest,
            "identity_schema_version": self.identity_schema_version,
            "identity_payloads": payloads,
            "identity_binding": binding,
            "identity_binding_digest": binding_digest,
        }))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "program_id": self.program_id,
            "candidate_order": [item.as_dict() for item in self.candidate_order],
            "support_rows": [row.as_dict() for row in self.support_rows],
            "processor": self.processor.as_dict(),
            "transition_rows": [row.as_dict() for row in self.transition_rows],
            "guard_clauses": [clause.as_dict() for clause in self.guard_clauses],
            "numerical_environment": asdict(self.numerical_environment),
            "precision_context": asdict(self.precision_context),
        }

    def as_dict(self) -> dict[str, Any]:
        return {"schema_version": self.schema_version, **self.semantic_dict(),
                "identity_schema_version": self.identity_schema_version,
                "identity_payloads": _thaw_json(self.identity_payloads),
                "identity_binding": _thaw_json(self.identity_binding),
                "program_semantic_digest": self.program_semantic_digest,
                "identity_binding_digest": self.identity_binding_digest,
                "program_record_digest": self.program_record_digest}


def score_row_digest(score: np.ndarray, candidate_order: Sequence[PolicyID]) -> str:
    score = _snapshot_array(score, dtype=np.float64, ndim=1)
    if type(candidate_order) not in {tuple, list} or any(type(item) is not PolicyID for item in candidate_order):
        raise ValueError("candidate order type mismatch")
    if score.size != len(candidate_order):
        raise ValueError("score length must equal candidate order length")
    return _digest("policy_score_row", {"score": array_wire(score),
                                        "candidate_order": [item.as_dict() for item in candidate_order]})


def _bytes_backed_array(value: Any) -> bool:
    if type(value) is not np.ndarray or value.flags.writeable or value.flags.owndata:
        return False
    base: Any = value
    seen: set[int] = set()
    while type(base) is np.ndarray and base.base is not None and id(base) not in seen:
        seen.add(id(base))
        base = base.base
    if type(base) is bytes:
        return True
    return isinstance(base, memoryview) and base.readonly


def _array_issues(value: Any, *, dtype: np.dtype | type, ndim: int) -> tuple[str, ...]:
    if type(value) is not np.ndarray:
        return ("TYPE",)
    issues: list[str] = []
    if value.dtype != np.dtype(dtype):
        issues.append("DTYPE")
    if value.ndim != ndim:
        issues.append("RANK")
    if not value.flags.c_contiguous:
        issues.append("ORDER")
    if value.dtype.kind in "fc" and not bool(np.all(np.isfinite(value))):
        issues.append("NONFINITE")
    if not _bytes_backed_array(value):
        issues.append("MUTABLE_BACKING")
    return tuple(issues)


def _frozen_json_issues(value: Any) -> tuple[str, ...]:
    if type(value) is _FrozenDict:
        if any(type(key) is not str for key in value):
            return ("KEY",)
        issues = [issue for item in value.values() for issue in _frozen_json_issues(item)]
        return tuple(issues)
    if type(value) is tuple:
        return tuple(issue for item in value for issue in _frozen_json_issues(item))
    if type(value) in {str, int, float, bool}:
        return () if type(value) is not float or math.isfinite(value) else ("NONFINITE",)
    return ("MUTABLE_OR_UNSUPPORTED",)


def _policy_id_issues(value: Any) -> tuple[str, ...]:
    if type(value) is not PolicyID:
        return ("TYPE",)
    if value.kind == "string":
        return () if type(value.value) is str and bool(value.value) else ("VALUE",)
    if value.kind == "integer":
        return () if type(value.value) is int and value.value >= 0 else ("VALUE",)
    return ("KIND",)


def _support_row_issues(row: Any) -> tuple[str, ...]:
    if type(row) is not SupportRow:
        return ("TYPE",)
    issues: list[str] = []
    if not _hex_digest(row.state_digest):
        issues.append("STATE_DIGEST")
    if type(row.support) is not tuple or not row.support:
        issues.append("SUPPORT_TYPE")
    else:
        if any(_policy_id_issues(item) for item in row.support):
            issues.append("SUPPORT_ID")
        if len(set(row.support)) != len(row.support):
            issues.append("SUPPORT_DUPLICATE")
    try:
        if not _hex_digest(row.row_digest) or row.row_digest != _digest("policy_support_row", row.semantic_dict()):
            issues.append("ROW_DIGEST")
    except Exception:
        issues.append("ROW_WIRE")
    return tuple(dict.fromkeys(issues))


def _processor_spec_issues(spec: Any) -> tuple[str, ...]:
    if type(spec) is not ProcessorSpec:
        return ("TYPE",)
    issues: list[str] = []
    if type(spec.mode) is not str or spec.mode not in {"greedy", "sampled"}:
        return ("MODE",)
    if spec.mode == "greedy":
        if spec.temperature is not None or spec.top_k is not None or spec.top_p is not None:
            issues.append("GREEDY_PARAMETERS")
    else:
        if type(spec.temperature) is not float or not math.isfinite(spec.temperature) or spec.temperature <= 0:
            issues.append("TEMPERATURE")
        if spec.top_k is not None and (type(spec.top_k) is not int or spec.top_k < 1):
            issues.append("TOP_K")
        if spec.top_p is not None and (
            type(spec.top_p) is not float or not math.isfinite(spec.top_p) or not (0 < spec.top_p <= 1)
        ):
            issues.append("TOP_P")
    expected_selector = "greedy_first_declared" if spec.mode == "greedy" else "inverse_cdf_right"
    try:
        if type(spec.selector) is not str or spec.selector != expected_selector:
            issues.append("SELECTOR")
    except Exception:
        issues.append("SELECTOR")
    return tuple(dict.fromkeys(issues))


def _transition_row_issues(row: Any) -> tuple[str, ...]:
    if type(row) is not TransitionRow:
        return ("TYPE",)
    issues: list[str] = []
    if not _hex_digest(row.state_digest):
        issues.append("STATE_DIGEST")
    if _policy_id_issues(row.event_id):
        issues.append("EVENT_ID")
    if not _hex_digest(row.external_items_digest):
        issues.append("EXTERNAL_DIGEST")
    issues.extend(f"NEXT_STATE_{issue}" for issue in state_issues(row.next_state))
    try:
        if not _hex_digest(row.row_digest) or row.row_digest != _digest("policy_transition_row", row.semantic_dict()):
            issues.append("ROW_DIGEST")
    except Exception:
        issues.append("ROW_WIRE")
    return tuple(dict.fromkeys(issues))


def _guard_clause_issues(clause: Any) -> tuple[str, ...]:
    if type(clause) is not GuardClause:
        return ("TYPE",)
    issues: list[str] = []
    if type(clause.clause_id) is not str or not clause.clause_id:
        issues.append("CLAUSE_ID")
    if type(clause.priority) is not int or clause.priority < 0:
        issues.append("PRIORITY")
    kinds = {"always", "state_digest", "event", "state_event"}
    if type(clause.match_kind) is not str or clause.match_kind not in kinds:
        issues.append("MATCH_KIND")
    else:
        needs_state = clause.match_kind in {"state_digest", "state_event"}
        needs_event = clause.match_kind in {"event", "state_event"}
        if needs_state != (clause.state_digest is not None) or (
            clause.state_digest is not None and not _hex_digest(clause.state_digest)
        ):
            issues.append("STATE_MATCH")
        if needs_event != (clause.event_id is not None) or (
            clause.event_id is not None and _policy_id_issues(clause.event_id)
        ):
            issues.append("EVENT_MATCH")
    if type(clause.disposition) is not str or clause.disposition not in {"CONTINUE", "STOP", "ROUTE"}:
        issues.append("DISPOSITION")
    if (clause.disposition == "ROUTE") != (clause.route_target is not None):
        issues.append("ROUTE_TARGET")
    elif clause.route_target is not None and _policy_id_issues(clause.route_target):
        issues.append("ROUTE_TARGET")
    try:
        if not _hex_digest(clause.clause_digest) or clause.clause_digest != _digest(
            "policy_guard_clause", clause.semantic_dict()
        ):
            issues.append("CLAUSE_DIGEST")
    except Exception:
        issues.append("CLAUSE_WIRE")
    return tuple(dict.fromkeys(issues))


def _ordered_unique_json(values: Sequence[Any]) -> list[Any]:
    unique: list[Any] = []
    for value in values:
        wire = _thaw_json(value)
        if not any(type_exact_equal(wire, prior) for prior in unique):
            unique.append(wire)
    return unique


def _identity_dataclass_wire(value: Any) -> dict[str, Any]:
    return {
        key: ({"NA": "not_declared"} if item is None else item)
        for key, item in asdict(value).items()
    }


def program_identity_projection(
    program: FinitePolicyProgram,
    *,
    semantic_digest: str | None = None,
) -> dict[str, Any]:
    """Project the non-circular program facts owned by four FM.767 coordinates."""
    if type(program) is not FinitePolicyProgram:
        raise ValueError("program identity projection requires FinitePolicyProgram")
    semantic = program.program_semantic_digest if semantic_digest is None else semantic_digest
    processor = {
        key: ({"NA": "not_declared"} if value is None else value)
        for key, value in program.processor.as_dict().items()
    }
    transition_parents = [{
        "state_digest": row.state_digest,
        "event_id": row.event_id.as_dict(),
        "external_items_digest": row.external_items_digest,
        "next_state_digest": row.next_state.state_digest,
    } for row in program.transition_rows]
    guard_parents = [{
        "clause_digest": clause.clause_digest,
        "state_digest": {"NA": "not_declared"} if clause.state_digest is None else clause.state_digest,
        "event_id": {"NA": "not_declared"} if clause.event_id is None else clause.event_id.as_dict(),
    } for clause in program.guard_clauses]
    return {
        "branch": {"declared_next_roster": _ordered_unique_json(
            [row.next_state.branch for row in program.transition_rows]
        )},
        "committee": {"declared_next_roster": _ordered_unique_json(
            [row.next_state.committee for row in program.transition_rows]
        )},
        "policy": {
            "program_id": program.program_id,
            "program_semantic_digest": semantic,
            "candidate_order": [item.as_dict() for item in program.candidate_order],
            "processor_order": ["support", "center_diagnostic", "temperature", "top_k", "top_p"],
            "processor": processor,
            "selector": program.processor.selector,
            "support_row_digests": [row.row_digest for row in program.support_rows],
            "transition_row_digests": [row.row_digest for row in program.transition_rows],
            "guard_clause_digests": [clause.clause_digest for clause in program.guard_clauses],
        },
        "artifact": {
            "program_semantic_digest": semantic,
            "numerical_environment": _identity_dataclass_wire(program.numerical_environment),
            "precision_context": _identity_dataclass_wire(program.precision_context),
            "support_table_parents": [row.state_digest for row in program.support_rows],
            "transition_table_parents": transition_parents,
            "guard_table_parents": guard_parents,
        },
    }


def state_issues(state: Any) -> tuple[str, ...]:
    if type(state) is not CompletePolicyState:
        return ("STATE_TYPE",)
    issues: list[str] = []
    for name in ("context", "cache", "controller", "memory", "committee", "branch", "external", "world", "selector"):
        value = getattr(state, name, None)
        if _frozen_json_issues(value):
            issues.append(f"STATE_{name.upper()}_STORAGE")
        try:
            wire = _thaw_json(value)
            if not type_exact_equal(strict_json_snapshot(wire, path=f"state.{name}"), wire):
                issues.append(f"STATE_{name.upper()}_WIRE")
        except Exception:
            issues.append(f"STATE_{name.upper()}_WIRE")
    if type(state.time) is not int or state.time < 0:
        issues.append("STATE_TIME")
    if type(state.tape_cursor) is not int or state.tape_cursor < 0:
        issues.append("STATE_TAPE_CURSOR")
    try:
        if not _hex_digest(state.state_digest) or state.state_digest != state_digest(state):
            issues.append("STATE_DIGEST")
        wire = state.as_dict()
        if not type_exact_equal(CompletePolicyState.from_mapping(wire).as_dict(), wire):
            issues.append("STATE_ROUNDTRIP")
    except Exception:
        issues.append("STATE_WIRE")
    return tuple(dict.fromkeys(issues))


def tape_issues(tape: Any) -> tuple[str, ...]:
    if type(tape) is not PolicyTapeSlice:
        return ("TAPE_TYPE",)
    issues: list[str] = []
    if type(tape.start) is not int or tape.start < 0:
        issues.append("TAPE_START")
    issues.extend(f"TAPE_UNIFORMS_{issue}" for issue in _array_issues(
        tape.uniforms, dtype=np.float64, ndim=1
    ))
    if type(tape.external_items) is not tuple:
        issues.append("EXTERNAL_ITEMS_STORAGE")
    else:
        for index, item in enumerate(tape.external_items):
            if _frozen_json_issues(item):
                issues.append(f"EXTERNAL_ITEM_{index}_STORAGE")
            try:
                wire_item = _thaw_json(item)
                if not type_exact_equal(strict_json_snapshot(wire_item), wire_item):
                    issues.append(f"EXTERNAL_ITEM_{index}_WIRE")
            except Exception:
                issues.append(f"EXTERNAL_ITEM_{index}_WIRE")
    try:
        expected_external = external_items_digest(tape.external_items)
        expected_tape = _digest("policy_tape_slice", tape.digest_dict())
        if type(tape.end) is not int or tape.end != tape.start + len(tape.uniforms) + len(tape.external_items):
            issues.append("TAPE_SPAN")
        if not _hex_digest(tape.external_items_digest) or tape.external_items_digest != expected_external:
            issues.append("EXTERNAL_ITEMS_DIGEST")
        if not _hex_digest(tape.tape_digest) or tape.tape_digest != expected_tape:
            issues.append("TAPE_DIGEST")
        wire = tape.as_dict()
        if not type_exact_equal(PolicyTapeSlice.from_mapping(wire).as_dict(), wire):
            issues.append("TAPE_ROUNDTRIP")
    except Exception:
        issues.append("TAPE_WIRE")
    return tuple(dict.fromkeys(issues))


def program_issues(
    program: Any,
    *,
    check_runtime: bool = True,
    check_roundtrip: bool = True,
) -> tuple[str, ...]:
    if type(program) is not FinitePolicyProgram:
        return ("PROGRAM_TYPE",)
    issues: list[str] = []
    if type(program.schema_version) is not int or program.schema_version != POLICY_SCHEMA_VERSION:
        issues.append("PROGRAM_SCHEMA")
    if type(program.identity_schema_version) is not str or program.identity_schema_version != IDENTITY_SCHEMA_VERSION:
        issues.append("IDENTITY_SCHEMA")
    if type(program.program_id) is not str or not program.program_id:
        issues.append("PROGRAM_ID")
    if type(program.candidate_order) is not tuple or not program.candidate_order:
        issues.append("CANDIDATE_ORDER_TYPE")
        candidate_set: set[PolicyID] = set()
        candidate_index: dict[PolicyID, int] = {}
    else:
        if any(_policy_id_issues(item) for item in program.candidate_order):
            issues.append("CANDIDATE_ID")
        if len(set(program.candidate_order)) != len(program.candidate_order):
            issues.append("CANDIDATE_DUPLICATE")
        candidate_set = set(program.candidate_order)
        candidate_index = {item: index for index, item in enumerate(program.candidate_order)}

    if type(program.support_rows) is not tuple or not program.support_rows:
        issues.append("SUPPORT_ROWS_TYPE")
    else:
        for index, row in enumerate(program.support_rows):
            issues.extend(f"SUPPORT_ROW_{index}_{issue}" for issue in _support_row_issues(row))
            if type(row) is SupportRow and not _support_row_issues(row):
                if not set(row.support).issubset(candidate_set):
                    issues.append(f"SUPPORT_ROW_{index}_CANDIDATE")
                elif tuple(candidate_index[item] for item in row.support) != tuple(sorted(
                    candidate_index[item] for item in row.support
                )):
                    issues.append(f"SUPPORT_ROW_{index}_ORDER")
        valid_support_rows = [row for row in program.support_rows if type(row) is SupportRow]
        if len({row.state_digest for row in valid_support_rows}) != len(valid_support_rows):
            issues.append("SUPPORT_ROW_DUPLICATE")

    issues.extend(f"PROCESSOR_{issue}" for issue in _processor_spec_issues(program.processor))

    if type(program.transition_rows) is not tuple or not program.transition_rows:
        issues.append("TRANSITION_ROWS_TYPE")
    else:
        for index, row in enumerate(program.transition_rows):
            issues.extend(f"TRANSITION_ROW_{index}_{issue}" for issue in _transition_row_issues(row))
            if type(row) is TransitionRow and not _policy_id_issues(row.event_id) and row.event_id not in candidate_set:
                issues.append(f"TRANSITION_ROW_{index}_EVENT_CANDIDATE")
        valid_transition_rows = [row for row in program.transition_rows if type(row) is TransitionRow]
        transition_keys = [
            (row.state_digest, row.event_id, row.external_items_digest) for row in valid_transition_rows
        ]
        if len(set(transition_keys)) != len(transition_keys):
            issues.append("TRANSITION_KEY_DUPLICATE")

    if type(program.guard_clauses) is not tuple or not program.guard_clauses:
        issues.append("GUARD_CLAUSES_TYPE")
    else:
        for index, clause in enumerate(program.guard_clauses):
            issues.extend(f"GUARD_CLAUSE_{index}_{issue}" for issue in _guard_clause_issues(clause))
            if (type(clause) is GuardClause and clause.event_id is not None
                    and not _policy_id_issues(clause.event_id) and clause.event_id not in candidate_set):
                issues.append(f"GUARD_CLAUSE_{index}_EVENT_CANDIDATE")
        valid_clauses = [clause for clause in program.guard_clauses if type(clause) is GuardClause]
        if len({clause.clause_id for clause in valid_clauses}) != len(valid_clauses):
            issues.append("GUARD_ID_DUPLICATE")

    if type(program.numerical_environment) is not NumericalEnvironment:
        issues.append("NUMERICAL_ENVIRONMENT_TYPE")
    else:
        environment = program.numerical_environment
        for name in ("python", "platform", "device"):
            if type(getattr(environment, name)) is not str or not getattr(environment, name):
                issues.append(f"NUMERICAL_ENVIRONMENT_{name.upper()}")
        for name in ("torch", "numpy", "transformers"):
            value = getattr(environment, name)
            if value is not None and type(value) is not str:
                issues.append(f"NUMERICAL_ENVIRONMENT_{name.upper()}")
        for name in ("omp_num_threads", "mkl_num_threads"):
            value = getattr(environment, name)
            if value is not None and (type(value) is not int or value < 1):
                issues.append(f"NUMERICAL_ENVIRONMENT_{name.upper()}")
    if type(program.precision_context) is not PrecisionContext:
        issues.append("PRECISION_CONTEXT_TYPE")
    else:
        precision = program.precision_context
        if type(precision.stored_dtype) is not str or not precision.stored_dtype:
            issues.append("PRECISION_STORED_DTYPE")
        if type(precision.read_dtype) is not str or precision.read_dtype != "fp64":
            issues.append("PRECISION_CONTEXT")
        if precision.deployed_dtype is not None and type(precision.deployed_dtype) is not str:
            issues.append("PRECISION_DEPLOYED_DTYPE")
        if type(precision.attn_impl) is not str or not precision.attn_impl:
            issues.append("PRECISION_ATTN_IMPL")

    leaf_failures = tuple(issues)
    try:
        semantic = _digest("finite_policy_program_semantics", program.semantic_dict())
        payloads = _thaw_json(program.identity_payloads)
        binding = _thaw_json(program.identity_binding)
        if _frozen_json_issues(program.identity_payloads) or type(payloads) is not dict:
            issues.append("PROGRAM_IDENTITY_PAYLOAD_STORAGE")
        if _frozen_json_issues(program.identity_binding) or type(binding) is not dict:
            issues.append("PROGRAM_IDENTITY_BINDING_STORAGE")
        if type(payloads) is dict and list(payloads) != list(IDENTITY_MEMBERS):
            issues.append("PROGRAM_IDENTITY_MEMBERS")
        if type(binding) is dict and list(binding) != list(IDENTITY_MEMBERS):
            issues.append("PROGRAM_IDENTITY_BINDING_MEMBERS")
        payload_snapshot = strict_json_snapshot(payloads, path="program.identity_payloads")
        binding_snapshot = strict_json_snapshot(binding, path="program.identity_binding")
        canonical = canonical_identity_binding(payload_snapshot)
        if not type_exact_equal(canonical, binding_snapshot) or identity_binding_issues(
            binding_snapshot, expected=canonical, identity_schema_version=program.identity_schema_version
        ):
            issues.append("PROGRAM_IDENTITY")
        if not leaf_failures:
            projection = program_identity_projection(program, semantic_digest=semantic)
            for member, expected in projection.items():
                if member not in payload_snapshot or not type_exact_equal(payload_snapshot[member], expected):
                    issues.append(f"PROGRAM_IDENTITY_{member.upper()}_CROSSBIND")
        binding_digest = identity_binding_digest(binding_snapshot)
        record = _digest("finite_policy_program_record", {
            "program_semantic_digest": semantic,
            "identity_schema_version": program.identity_schema_version,
            "identity_payloads": payload_snapshot,
            "identity_binding": binding_snapshot,
            "identity_binding_digest": binding_digest,
        })
        if not _hex_digest(program.program_semantic_digest) or semantic != program.program_semantic_digest:
            issues.append("PROGRAM_SEMANTIC_DIGEST")
        if not _hex_digest(program.identity_binding_digest) or binding_digest != program.identity_binding_digest:
            issues.append("PROGRAM_IDENTITY_DIGEST")
        if not _hex_digest(program.program_record_digest) or record != program.program_record_digest:
            issues.append("PROGRAM_RECORD_DIGEST")
        if not leaf_failures and check_roundtrip:
            wire = program.as_dict()
            if not type_exact_equal(program_from_mapping(wire).as_dict(), wire):
                issues.append("PROGRAM_ROUNDTRIP")
        if check_runtime and type(program.numerical_environment) is NumericalEnvironment and (
            asdict(program.numerical_environment) != asdict(runtime_numerical_environment())
        ):
            issues.append("NUMERICAL_ENVIRONMENT")
    except Exception:
        issues.append("PROGRAM_WIRE")
    return tuple(dict.fromkeys(issues))


def _id_list(values: Sequence[PolicyID]) -> list[dict[str, Any]]:
    return [value.as_dict() for value in values]


def _trace_snapshot(trace: Any) -> tuple[Any, ...]:
    if type(trace) is not tuple:
        raise ValueError("policy trace must be an exact tuple")
    return tuple(
        _freeze_json(strict_json_snapshot(item, path=f"trace[{index}]"))
        for index, item in enumerate(trace)
    )


@dataclass(frozen=True)
class ProcessorResult:
    program_digest: str
    score_parent: np.ndarray
    candidate_order: tuple[PolicyID, ...]
    state_digest: str
    support_row_digest: str
    mode: str
    support: tuple[PolicyID, ...]
    raw_scores: np.ndarray
    centered_scores: np.ndarray
    probabilities: np.ndarray | None
    eligible_support: tuple[PolicyID, ...]
    eligible_probabilities: np.ndarray | None
    rank_groups: tuple[tuple[PolicyID, ...], ...]
    rank_order: tuple[PolicyID, ...]
    trace: tuple[Any, ...]
    score_digest: str = field(init=False)
    result_digest: str = field(init=False)

    def __post_init__(self) -> None:
        for value in (self.program_digest, self.state_digest, self.support_row_digest):
            if not _hex_digest(value):
                raise ValueError("ProcessorResult parent digest mismatch")
        if (type(self.candidate_order) is not tuple or not self.candidate_order
                or any(type(item) is not PolicyID for item in self.candidate_order)
                or len(set(self.candidate_order)) != len(self.candidate_order)):
            raise ValueError("ProcessorResult candidate order mismatch")
        if type(self.mode) is not str or self.mode not in {"greedy", "sampled"}:
            raise ValueError("ProcessorResult mode mismatch")
        for name in ("support", "eligible_support", "rank_groups", "rank_order", "trace"):
            if type(getattr(self, name)) is not tuple:
                raise ValueError(f"ProcessorResult {name} must be a tuple")
        if any(type(item) is not PolicyID for item in (*self.support, *self.eligible_support, *self.rank_order)):
            raise ValueError("ProcessorResult support IDs mismatch")
        if any(type(group) is not tuple or any(type(item) is not PolicyID for item in group) for group in self.rank_groups):
            raise ValueError("ProcessorResult rank groups mismatch")
        score_parent = _snapshot_array(self.score_parent, dtype=np.float64, ndim=1)
        if score_parent.size != len(self.candidate_order):
            raise ValueError("ProcessorResult score parent/candidate order mismatch")
        raw = _snapshot_array(self.raw_scores, dtype=np.float64, ndim=1)
        centered = _snapshot_array(self.centered_scores, dtype=np.float64, ndim=1)
        if raw.shape != centered.shape or raw.size != len(self.support):
            raise ValueError("ProcessorResult score/support shape mismatch")
        probabilities = None if self.probabilities is None else _snapshot_array(self.probabilities, dtype=np.float64, ndim=1)
        eligible_probabilities = None if self.eligible_probabilities is None else _snapshot_array(
            self.eligible_probabilities, dtype=np.float64, ndim=1
        )
        if self.mode == "greedy":
            if probabilities is not None or eligible_probabilities is not None or self.eligible_support != self.support:
                raise ValueError("greedy ProcessorResult cannot carry probabilities/truncation")
        else:
            if probabilities is None or eligible_probabilities is None:
                raise ValueError("sampled ProcessorResult requires probabilities")
            if probabilities.size != len(self.support) or eligible_probabilities.size != len(self.eligible_support):
                raise ValueError("sampled probability/support shape mismatch")
        object.__setattr__(self, "score_parent", score_parent)
        object.__setattr__(self, "raw_scores", raw)
        object.__setattr__(self, "centered_scores", centered)
        object.__setattr__(self, "probabilities", probabilities)
        object.__setattr__(self, "eligible_probabilities", eligible_probabilities)
        object.__setattr__(self, "trace", _trace_snapshot(self.trace))
        object.__setattr__(self, "score_digest", score_row_digest(score_parent, self.candidate_order))
        object.__setattr__(self, "result_digest", _digest("policy_processor_result", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "program_digest": self.program_digest,
            "score_parent": array_wire(self.score_parent),
            "candidate_order": _id_list(self.candidate_order),
            "score_digest": self.score_digest,
            "state_digest": self.state_digest,
            "support_row_digest": self.support_row_digest,
            "mode": self.mode,
            "support": _id_list(self.support),
            "raw_scores": array_wire(self.raw_scores),
            "centered_scores": array_wire(self.centered_scores),
            "probabilities": None if self.probabilities is None else array_wire(self.probabilities),
            "eligible_support": _id_list(self.eligible_support),
            "eligible_probabilities": None if self.eligible_probabilities is None else array_wire(self.eligible_probabilities),
            "rank_groups": [_id_list(group) for group in self.rank_groups],
            "rank_order": _id_list(self.rank_order),
            "trace": [_thaw_json(item) for item in self.trace],
        }

    def as_dict(self) -> dict[str, Any]:
        return {"schema_version": POLICY_SCHEMA_VERSION, **self.semantic_dict(), "result_digest": self.result_digest}


@dataclass(frozen=True)
class SelectionResult:
    program_digest: str
    processor_parent: ProcessorResult
    tape_slice: PolicyTapeSlice
    selector: str
    selected_event_id: PolicyID
    selected_support_index: int
    tie_owners: tuple[PolicyID, ...]
    consumed_uniforms: int
    cdf: np.ndarray | None
    trace: tuple[Any, ...]
    processor_digest: str = field(init=False)
    tape_digest: str = field(init=False)
    result_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if not _hex_digest(self.program_digest):
            raise ValueError("SelectionResult parent digest mismatch")
        if type(self.processor_parent) is not ProcessorResult or type(self.tape_slice) is not PolicyTapeSlice:
            raise ValueError("SelectionResult parent type mismatch")
        if type(self.selector) is not str or self.selector not in {"greedy_first_declared", "inverse_cdf_right"}:
            raise ValueError("SelectionResult selector mismatch")
        if type(self.selected_event_id) is not PolicyID:
            raise ValueError("SelectionResult event type mismatch")
        if type(self.selected_support_index) is not int or self.selected_support_index < 0:
            raise ValueError("SelectionResult index mismatch")
        if type(self.tie_owners) is not tuple or not self.tie_owners or any(type(item) is not PolicyID for item in self.tie_owners):
            raise ValueError("SelectionResult tie owners mismatch")
        if type(self.consumed_uniforms) is not int or self.consumed_uniforms not in {0, 1}:
            raise ValueError("SelectionResult consumed uniform count mismatch")
        cdf = None if self.cdf is None else _snapshot_array(self.cdf, dtype=np.float64, ndim=1)
        if (self.selector == "greedy_first_declared") != (cdf is None and self.consumed_uniforms == 0):
            raise ValueError("SelectionResult selector/CDF mismatch")
        if self.selector == "inverse_cdf_right" and (cdf is None or self.consumed_uniforms != 1):
            raise ValueError("sampled SelectionResult requires CDF and one draw")
        object.__setattr__(self, "cdf", cdf)
        object.__setattr__(self, "trace", _trace_snapshot(self.trace))
        object.__setattr__(self, "processor_digest", self.processor_parent.result_digest)
        object.__setattr__(self, "tape_digest", self.tape_slice.tape_digest)
        object.__setattr__(self, "result_digest", _digest("policy_selection_result", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {"program_digest": self.program_digest,
                "processor_parent": self.processor_parent.as_dict(),
                "processor_digest": self.processor_digest,
                "tape_slice": self.tape_slice.as_dict(), "tape_digest": self.tape_digest,
                "selector": self.selector,
                "selected_event_id": self.selected_event_id.as_dict(),
                "selected_support_index": self.selected_support_index,
                "tie_owners": _id_list(self.tie_owners), "consumed_uniforms": self.consumed_uniforms,
                "cdf": None if self.cdf is None else array_wire(self.cdf),
                "trace": [_thaw_json(item) for item in self.trace]}

    def as_dict(self) -> dict[str, Any]:
        return {"schema_version": POLICY_SCHEMA_VERSION, **self.semantic_dict(), "result_digest": self.result_digest}


@dataclass(frozen=True)
class TransitionResult:
    program_digest: str
    pre_state_digest: str
    selection_digest: str
    tape_digest: str
    external_items_digest: str
    transition_row_digest: str
    selected_event_id: PolicyID
    next_state: CompletePolicyState
    next_state_digest: str = field(init=False)
    result_digest: str = field(init=False)

    def __post_init__(self) -> None:
        parents = (self.program_digest, self.pre_state_digest, self.selection_digest, self.tape_digest,
                   self.external_items_digest, self.transition_row_digest)
        if not all(_hex_digest(value) for value in parents):
            raise ValueError("TransitionResult parent digest mismatch")
        if type(self.selected_event_id) is not PolicyID or type(self.next_state) is not CompletePolicyState:
            raise ValueError("TransitionResult event/state type mismatch")
        object.__setattr__(self, "next_state_digest", self.next_state.state_digest)
        object.__setattr__(self, "result_digest", _digest("policy_transition_result", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {"program_digest": self.program_digest, "pre_state_digest": self.pre_state_digest,
                "selection_digest": self.selection_digest, "tape_digest": self.tape_digest,
                "external_items_digest": self.external_items_digest,
                "transition_row_digest": self.transition_row_digest,
                "selected_event_id": self.selected_event_id.as_dict(),
                "next_state": self.next_state.as_dict(), "next_state_digest": self.next_state.state_digest}

    def as_dict(self) -> dict[str, Any]:
        return {"schema_version": POLICY_SCHEMA_VERSION, **self.semantic_dict(), "result_digest": self.result_digest}


@dataclass(frozen=True)
class GuardResult:
    program_digest: str
    transition_digest: str
    selection_digest: str
    post_state_digest: str
    selected_event_id: PolicyID
    evaluated_clause_ids: tuple[str, ...]
    matching_clause_ids: tuple[str, ...]
    owner_clause_ids: tuple[str, ...]
    owner_priority: int
    disposition: str
    route_target: PolicyID | None
    result_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if not all(_hex_digest(value) for value in (
            self.program_digest, self.transition_digest, self.selection_digest, self.post_state_digest
        )):
            raise ValueError("GuardResult parent digest mismatch")
        if type(self.selected_event_id) is not PolicyID:
            raise ValueError("GuardResult event type mismatch")
        for name in ("evaluated_clause_ids", "matching_clause_ids", "owner_clause_ids"):
            value = getattr(self, name)
            if type(value) is not tuple or any(type(item) is not str or not item for item in value):
                raise ValueError(f"GuardResult {name} mismatch")
        if not self.owner_clause_ids or type(self.owner_priority) is not int or self.owner_priority < 0:
            raise ValueError("GuardResult owner mismatch")
        if self.disposition not in {"CONTINUE", "STOP", "ROUTE"}:
            raise ValueError("GuardResult disposition mismatch")
        if (self.disposition == "ROUTE") != (self.route_target is not None):
            raise ValueError("GuardResult route target mismatch")
        object.__setattr__(self, "result_digest", _digest("policy_guard_result", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {"program_digest": self.program_digest, "transition_digest": self.transition_digest,
                "selection_digest": self.selection_digest, "post_state_digest": self.post_state_digest,
                "selected_event_id": self.selected_event_id.as_dict(),
                "evaluated_clause_ids": list(self.evaluated_clause_ids),
                "matching_clause_ids": list(self.matching_clause_ids),
                "owner_clause_ids": list(self.owner_clause_ids), "owner_priority": self.owner_priority,
                "disposition": self.disposition,
                "route_target": None if self.route_target is None else self.route_target.as_dict()}

    def as_dict(self) -> dict[str, Any]:
        return {"schema_version": POLICY_SCHEMA_VERSION, **self.semantic_dict(), "result_digest": self.result_digest}


def _processor_result_issues_unchecked(result: Any, *, check_roundtrip: bool = True) -> tuple[str, ...]:
    if type(result) is not ProcessorResult:
        return ("PROCESSOR_RESULT_TYPE",)
    issues: list[str] = []
    for name in ("program_digest", "score_digest", "state_digest", "support_row_digest"):
        if not _hex_digest(getattr(result, name, None)):
            issues.append(f"PROCESSOR_{name.upper()}")
    issues.extend(f"PROCESSOR_SCORE_PARENT_{issue}" for issue in _array_issues(
        result.score_parent, dtype=np.float64, ndim=1
    ))
    if (type(result.candidate_order) is not tuple or not result.candidate_order
            or any(_policy_id_issues(item) for item in result.candidate_order)
            or len(set(result.candidate_order)) != len(result.candidate_order)):
        issues.append("PROCESSOR_CANDIDATE_ORDER")
    elif type(result.score_parent) is np.ndarray and result.score_parent.size != len(result.candidate_order):
        issues.append("PROCESSOR_SCORE_PARENT_SHAPE")
    try:
        if result.score_digest != score_row_digest(result.score_parent, result.candidate_order):
            issues.append("PROCESSOR_SCORE_DIGEST")
    except Exception:
        issues.append("PROCESSOR_SCORE_PARENT_WIRE")
    if type(result.mode) is not str or result.mode not in {"greedy", "sampled"}:
        issues.append("PROCESSOR_MODE")
    for name in ("support", "eligible_support", "rank_groups", "rank_order", "trace"):
        if type(getattr(result, name, None)) is not tuple:
            issues.append(f"PROCESSOR_{name.upper()}_TYPE")
    if type(result.support) is tuple:
        if not result.support or any(_policy_id_issues(item) for item in result.support):
            issues.append("PROCESSOR_SUPPORT")
        if len(set(result.support)) != len(result.support):
            issues.append("PROCESSOR_SUPPORT_DUPLICATE")
        try:
            if SupportRow(result.state_digest, result.support).row_digest != result.support_row_digest:
                issues.append("PROCESSOR_SUPPORT_ROW_DIGEST")
        except Exception:
            issues.append("PROCESSOR_SUPPORT_ROW_WIRE")
    if type(result.eligible_support) is tuple:
        if not result.eligible_support or any(_policy_id_issues(item) for item in result.eligible_support):
            issues.append("PROCESSOR_ELIGIBLE_SUPPORT")
        if len(set(result.eligible_support)) != len(result.eligible_support):
            issues.append("PROCESSOR_ELIGIBLE_DUPLICATE")
        if type(result.support) is tuple:
            positions = {item: index for index, item in enumerate(result.support)}
            if any(item not in positions for item in result.eligible_support):
                issues.append("PROCESSOR_ELIGIBLE_SUBSET")
            elif tuple(positions[item] for item in result.eligible_support) != tuple(sorted(
                positions[item] for item in result.eligible_support
            )):
                issues.append("PROCESSOR_ELIGIBLE_ORDER")
    issues.extend(f"PROCESSOR_RAW_{issue}" for issue in _array_issues(
        result.raw_scores, dtype=np.float64, ndim=1
    ))
    issues.extend(f"PROCESSOR_CENTERED_{issue}" for issue in _array_issues(
        result.centered_scores, dtype=np.float64, ndim=1
    ))
    if type(result.raw_scores) is np.ndarray and type(result.centered_scores) is np.ndarray:
        if result.raw_scores.shape != result.centered_scores.shape or result.raw_scores.size != len(result.support):
            issues.append("PROCESSOR_SCORE_SHAPE")
        if (type(result.score_parent) is np.ndarray and type(result.candidate_order) is tuple
                and type(result.support) is tuple):
            try:
                positions = {candidate: index for index, candidate in enumerate(result.candidate_order)}
                expected_raw = np.ascontiguousarray(np.asarray([
                    result.score_parent[positions[candidate]] for candidate in result.support
                ], dtype=np.float64))
                total = np.float64(0.0)
                for value in expected_raw:
                    total = np.float64(total + np.float64(value))
                mean = np.float64(total / np.float64(len(expected_raw)))
                expected_centered = np.ascontiguousarray(np.asarray([
                    np.float64(np.float64(value) - mean) for value in expected_raw
                ], dtype=np.float64))
                if not type_exact_equal(array_wire(result.raw_scores), array_wire(expected_raw)):
                    issues.append("PROCESSOR_RAW_PARENT")
                if not type_exact_equal(array_wire(result.centered_scores), array_wire(expected_centered)):
                    issues.append("PROCESSOR_CENTERED_PARENT")
            except Exception:
                issues.append("PROCESSOR_SCORE_PARENT_EXTRACTION")
    for name, value in (
        ("PROBABILITIES", result.probabilities),
        ("ELIGIBLE_PROBABILITIES", result.eligible_probabilities),
    ):
        if value is not None:
            issues.extend(f"PROCESSOR_{name}_{issue}" for issue in _array_issues(
                value, dtype=np.float64, ndim=1
            ))
            if type(value) is np.ndarray and (not value.size or bool(np.any(value < 0))):
                issues.append(f"PROCESSOR_{name}_MASS")
    if result.mode == "greedy":
        if result.probabilities is not None or result.eligible_probabilities is not None:
            issues.append("PROCESSOR_GREEDY_PROBABILITIES")
        if result.eligible_support != result.support:
            issues.append("PROCESSOR_GREEDY_SUPPORT")
    elif result.mode == "sampled":
        if type(result.probabilities) is not np.ndarray or type(result.eligible_probabilities) is not np.ndarray:
            issues.append("PROCESSOR_SAMPLED_PROBABILITIES")
        else:
            if result.probabilities.size != len(result.support):
                issues.append("PROCESSOR_PROBABILITY_SHAPE")
            if result.eligible_probabilities.size != len(result.eligible_support):
                issues.append("PROCESSOR_ELIGIBLE_PROBABILITY_SHAPE")
    if type(result.rank_groups) is tuple:
        if any(type(group) is not tuple or any(_policy_id_issues(item) for item in group) for group in result.rank_groups):
            issues.append("PROCESSOR_RANK_GROUPS")
        elif type(result.rank_order) is tuple and tuple(item for group in result.rank_groups for item in group) != result.rank_order:
            issues.append("PROCESSOR_RANK_FLATTEN")
    if type(result.rank_order) is tuple and (
        any(_policy_id_issues(item) for item in result.rank_order) or len(set(result.rank_order)) != len(result.rank_order)
    ):
        issues.append("PROCESSOR_RANK_ORDER")
    if type(result.trace) is tuple and any(_frozen_json_issues(item) for item in result.trace):
        issues.append("PROCESSOR_TRACE_STORAGE")
    try:
        if not _hex_digest(result.result_digest) or result.result_digest != _digest(
            "policy_processor_result", result.semantic_dict()
        ):
            issues.append("PROCESSOR_RESULT_DIGEST")
        if check_roundtrip:
            wire = result.as_dict()
            if not type_exact_equal(_processor_result_from_mapping(wire).as_dict(), wire):
                issues.append("PROCESSOR_ROUNDTRIP")
    except Exception:
        issues.append("PROCESSOR_WIRE")
    return tuple(dict.fromkeys(issues))


def _selection_result_issues_unchecked(result: Any, *, check_roundtrip: bool = True) -> tuple[str, ...]:
    if type(result) is not SelectionResult:
        return ("SELECTION_RESULT_TYPE",)
    issues: list[str] = []
    for name in ("program_digest", "processor_digest", "tape_digest"):
        if not _hex_digest(getattr(result, name, None)):
            issues.append(f"SELECTION_{name.upper()}")
    parent_issues = _processor_result_issues_unchecked(result.processor_parent, check_roundtrip=check_roundtrip)
    issues.extend(f"SELECTION_PROCESSOR_PARENT_{issue}" for issue in parent_issues)
    tape_failures = tape_issues(result.tape_slice)
    issues.extend(f"SELECTION_TAPE_PARENT_{issue}" for issue in tape_failures)
    if type(result.processor_parent) is ProcessorResult and result.processor_digest != result.processor_parent.result_digest:
        issues.append("SELECTION_PROCESSOR_DIGEST")
    if type(result.tape_slice) is PolicyTapeSlice and result.tape_digest != result.tape_slice.tape_digest:
        issues.append("SELECTION_TAPE_DIGEST")
    if type(result.selector) is not str or result.selector not in {"greedy_first_declared", "inverse_cdf_right"}:
        issues.append("SELECTION_SELECTOR")
    if _policy_id_issues(result.selected_event_id):
        issues.append("SELECTION_EVENT")
    if type(result.selected_support_index) is not int or result.selected_support_index < 0:
        issues.append("SELECTION_INDEX")
    if type(result.tie_owners) is not tuple or not result.tie_owners or any(
        _policy_id_issues(item) for item in result.tie_owners
    ):
        issues.append("SELECTION_OWNERS")
    if type(result.consumed_uniforms) is not int or result.consumed_uniforms not in {0, 1}:
        issues.append("SELECTION_UNIFORM_COUNT")
    if result.cdf is not None:
        issues.extend(f"SELECTION_CDF_{issue}" for issue in _array_issues(
            result.cdf, dtype=np.float64, ndim=1
        ))
        if type(result.cdf) is np.ndarray and (
            not result.cdf.size
            or type(result.selected_support_index) is not int
            or result.selected_support_index >= result.cdf.size
        ):
            issues.append("SELECTION_CDF_SHAPE")
    if result.selector == "greedy_first_declared" and (result.cdf is not None or result.consumed_uniforms != 0):
        issues.append("SELECTION_GREEDY_CONTRACT")
    if result.selector == "inverse_cdf_right" and (
        type(result.cdf) is not np.ndarray or result.consumed_uniforms != 1
    ):
        issues.append("SELECTION_SAMPLED_CONTRACT")
    if type(result.trace) is not tuple or any(_frozen_json_issues(item) for item in result.trace):
        issues.append("SELECTION_TRACE_STORAGE")
    if type(result.processor_parent) is ProcessorResult and type(result.tape_slice) is PolicyTapeSlice:
        processor = result.processor_parent
        tape = result.tape_slice
        expected_selector = "greedy_first_declared" if processor.mode == "greedy" else "inverse_cdf_right"
        if result.program_digest != processor.program_digest:
            issues.append("SELECTION_PROGRAM_PARENT")
        if result.selector != expected_selector:
            issues.append("SELECTION_PROCESSOR_MODE")
        if result.tie_owners != (result.selected_event_id,):
            issues.append("SELECTION_OWNER")
        if expected_selector == "greedy_first_declared":
            if len(tape.uniforms) != 0 or result.consumed_uniforms != 0 or result.cdf is not None:
                issues.append("SELECTION_GREEDY_TAPE")
            try:
                maximum = np.float64(processor.raw_scores.max())
                contenders = tuple(index for index, value in enumerate(processor.raw_scores)
                                   if bool(value == maximum))
                selected_index = contenders[0]
                if (result.selected_support_index != selected_index
                        or result.selected_event_id != processor.support[selected_index]):
                    issues.append("SELECTION_GREEDY_OWNER")
            except Exception:
                issues.append("SELECTION_GREEDY_WIRE")
        else:
            if (len(tape.uniforms) != 1 or result.consumed_uniforms != 1
                    or type(processor.eligible_probabilities) is not np.ndarray
                    or type(result.cdf) is not np.ndarray):
                issues.append("SELECTION_SAMPLED_TAPE")
            else:
                try:
                    expected_cdf = np.cumsum(processor.eligible_probabilities, dtype=np.float64)
                    expected_cdf[-1] = np.float64(1.0)
                    selected_index = int(np.searchsorted(
                        expected_cdf, np.float64(tape.uniforms[0]), side="right"
                    ))
                    if not type_exact_equal(array_wire(result.cdf), array_wire(expected_cdf)):
                        issues.append("SELECTION_CDF_PARENT")
                    if (result.selected_support_index != selected_index
                            or result.selected_event_id != processor.eligible_support[selected_index]):
                        issues.append("SELECTION_CDF_OWNER")
                except Exception:
                    issues.append("SELECTION_CDF_WIRE")
    try:
        if not _hex_digest(result.result_digest) or result.result_digest != _digest(
            "policy_selection_result", result.semantic_dict()
        ):
            issues.append("SELECTION_RESULT_DIGEST")
        if check_roundtrip:
            wire = result.as_dict()
            if not type_exact_equal(_selection_result_from_mapping(wire).as_dict(), wire):
                issues.append("SELECTION_ROUNDTRIP")
    except Exception:
        issues.append("SELECTION_WIRE")
    return tuple(dict.fromkeys(issues))


def _transition_result_issues_unchecked(result: Any, *, check_roundtrip: bool = True) -> tuple[str, ...]:
    if type(result) is not TransitionResult:
        return ("TRANSITION_RESULT_TYPE",)
    issues: list[str] = []
    for name in (
        "program_digest", "pre_state_digest", "selection_digest", "tape_digest",
        "external_items_digest", "transition_row_digest", "next_state_digest",
    ):
        if not _hex_digest(getattr(result, name, None)):
            issues.append(f"TRANSITION_{name.upper()}")
    if _policy_id_issues(result.selected_event_id):
        issues.append("TRANSITION_EVENT")
    state_failures = state_issues(result.next_state)
    issues.extend(f"TRANSITION_NEXT_{issue}" for issue in state_failures)
    if type(result.next_state) is CompletePolicyState and result.next_state_digest != result.next_state.state_digest:
        issues.append("TRANSITION_NEXT_STATE_DIGEST")
    try:
        if not _hex_digest(result.result_digest) or result.result_digest != _digest(
            "policy_transition_result", result.semantic_dict()
        ):
            issues.append("TRANSITION_RESULT_DIGEST")
        if check_roundtrip:
            wire = result.as_dict()
            if not type_exact_equal(_transition_result_from_mapping(wire).as_dict(), wire):
                issues.append("TRANSITION_ROUNDTRIP")
    except Exception:
        issues.append("TRANSITION_WIRE")
    return tuple(dict.fromkeys(issues))


def _guard_result_issues_unchecked(result: Any, *, check_roundtrip: bool = True) -> tuple[str, ...]:
    if type(result) is not GuardResult:
        return ("GUARD_RESULT_TYPE",)
    issues: list[str] = []
    for name in ("program_digest", "transition_digest", "selection_digest", "post_state_digest"):
        if not _hex_digest(getattr(result, name, None)):
            issues.append(f"GUARD_{name.upper()}")
    if _policy_id_issues(result.selected_event_id):
        issues.append("GUARD_EVENT")
    for name in ("evaluated_clause_ids", "matching_clause_ids", "owner_clause_ids"):
        value = getattr(result, name, None)
        if type(value) is not tuple or any(type(item) is not str or not item for item in value):
            issues.append(f"GUARD_{name.upper()}")
        elif len(set(value)) != len(value):
            issues.append(f"GUARD_{name.upper()}_DUPLICATE")
    if type(result.owner_clause_ids) is tuple and not result.owner_clause_ids:
        issues.append("GUARD_OWNER_EMPTY")
    if type(result.owner_priority) is not int or result.owner_priority < 0:
        issues.append("GUARD_OWNER_PRIORITY")
    if type(result.disposition) is not str or result.disposition not in {"CONTINUE", "STOP", "ROUTE"}:
        issues.append("GUARD_DISPOSITION")
    if (result.disposition == "ROUTE") != (result.route_target is not None) or (
        result.route_target is not None and _policy_id_issues(result.route_target)
    ):
        issues.append("GUARD_ROUTE_TARGET")
    try:
        if not _hex_digest(result.result_digest) or result.result_digest != _digest(
            "policy_guard_result", result.semantic_dict()
        ):
            issues.append("GUARD_RESULT_DIGEST")
        if check_roundtrip:
            wire = result.as_dict()
            if not type_exact_equal(_guard_result_from_mapping(wire).as_dict(), wire):
                issues.append("GUARD_ROUNDTRIP")
    except Exception:
        issues.append("GUARD_WIRE")
    return tuple(dict.fromkeys(issues))


def processor_result_issues(result: Any, *, check_roundtrip: bool = True) -> tuple[str, ...]:
    try:
        return _processor_result_issues_unchecked(result, check_roundtrip=check_roundtrip)
    except Exception:
        return ("PROCESSOR_WIRE",)


def selection_result_issues(result: Any, *, check_roundtrip: bool = True) -> tuple[str, ...]:
    try:
        return _selection_result_issues_unchecked(result, check_roundtrip=check_roundtrip)
    except Exception:
        return ("SELECTION_WIRE",)


def transition_result_issues(result: Any, *, check_roundtrip: bool = True) -> tuple[str, ...]:
    try:
        return _transition_result_issues_unchecked(result, check_roundtrip=check_roundtrip)
    except Exception:
        return ("TRANSITION_WIRE",)


def guard_result_issues(result: Any, *, check_roundtrip: bool = True) -> tuple[str, ...]:
    try:
        return _guard_result_issues_unchecked(result, check_roundtrip=check_roundtrip)
    except Exception:
        return ("GUARD_WIRE",)


@dataclass(frozen=True)
class PolicyRefusal:
    reason: str
    stage: str
    detail: Mapping[str, Any]
    binding_status: str
    attempted_identity_payloads: Any = field(default_factory=dict)
    attempted_identity_binding: Any = field(default_factory=dict)
    program_digest: str | None = None
    validated_identity_binding: Any = None
    validated_identity_binding_digest: str | None = None
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = POLICY_SCHEMA_VERSION

    def __post_init__(self) -> None:
        if type(self.reason) is not str or self.reason not in _REFUSAL_REASONS:
            raise ValueError(f"unknown policy refusal reason {self.reason!r}")
        if type(self.stage) is not str or not self.stage:
            raise ValueError("policy refusal requires a stage")
        if type(self.binding_status) is not str or self.binding_status not in {"UNBOUND", "BOUND"}:
            raise ValueError("policy refusal binding status mismatch")
        if (type(self.identity_schema_version) is not str
                or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
                or type(self.schema_version) is not int
                or self.schema_version != POLICY_SCHEMA_VERSION):
            raise ValueError("policy refusal schema mismatch")
        if self.program_digest is not None and not _hex_digest(self.program_digest):
            raise ValueError("policy refusal program digest mismatch")
        detail = strict_json_snapshot(_thaw_json(self.detail), path="refusal.detail")
        object.__setattr__(self, "detail", _freeze_json(detail))
        object.__setattr__(self, "attempted_identity_payloads", _freeze_json(
            _attempt_snapshot(self.attempted_identity_payloads)
        ))
        object.__setattr__(self, "attempted_identity_binding", _freeze_json(
            _attempt_snapshot(self.attempted_identity_binding)
        ))
        if self.binding_status == "UNBOUND":
            if self.validated_identity_binding is not None or self.validated_identity_binding_digest is not None:
                raise ValueError("unbound refusal cannot carry validated identity")
        else:
            binding = strict_json_snapshot(dict(self.validated_identity_binding), path="refusal.binding")
            if identity_binding_issues(binding) or identity_binding_digest(binding) != self.validated_identity_binding_digest:
                raise ValueError("bound refusal identity mismatch")
            object.__setattr__(self, "validated_identity_binding", _freeze_json(binding))

    def __bool__(self) -> bool:
        return False

    def as_dict(self) -> dict[str, Any]:
        return {"__policy_refusal__": self.reason, "stage": self.stage,
                "detail": _thaw_json(self.detail), "binding_status": self.binding_status,
                "attempted_identity_payloads": _thaw_json(self.attempted_identity_payloads),
                "attempted_identity_binding": _thaw_json(self.attempted_identity_binding),
                "program_digest": self.program_digest,
                "validated_identity_binding": _thaw_json(self.validated_identity_binding),
                "validated_identity_binding_digest": self.validated_identity_binding_digest,
                "identity_schema_version": self.identity_schema_version,
                "schema_version": self.schema_version}

    def _no_arith(self, *_args: Any, **_kwargs: Any) -> None:
        raise TypeError("policy refusals carry no numerical value")

    __add__ = __radd__ = __sub__ = __rsub__ = _no_arith
    __mul__ = __rmul__ = __truediv__ = __rtruediv__ = __float__ = _no_arith


def pre_binding_refusal(
    reason: str,
    stage: str,
    detail: Mapping[str, Any],
    *,
    attempted_identity_payloads: Any = None,
    attempted_identity_binding: Any = None,
    program_digest: str | None = None,
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
) -> PolicyRefusal:
    return PolicyRefusal(
        reason, stage, detail, "UNBOUND",
        attempted_identity_payloads={} if attempted_identity_payloads is None else attempted_identity_payloads,
        attempted_identity_binding={} if attempted_identity_binding is None else attempted_identity_binding,
        program_digest=program_digest,
        identity_schema_version=identity_schema_version,
    )


def post_binding_refusal(
    reason: str,
    stage: str,
    detail: Mapping[str, Any],
    *,
    program_digest: str,
    identity_binding: Mapping[str, Any],
) -> PolicyRefusal:
    binding = strict_json_snapshot(_thaw_json(identity_binding))
    return PolicyRefusal(
        reason, stage, detail, "BOUND", program_digest=program_digest,
        validated_identity_binding=binding,
        validated_identity_binding_digest=identity_binding_digest(binding),
    )


@dataclass(frozen=True)
class PolicyStepRecord:
    program: FinitePolicyProgram
    score: np.ndarray
    score_digest: str
    pre_state: CompletePolicyState
    tape_slice: PolicyTapeSlice
    processor: ProcessorResult
    selection: SelectionResult
    transition: TransitionResult
    guard: GuardResult
    post_state: CompletePolicyState
    disposition: str
    route_target: PolicyID | None
    residuals: Mapping[str, Any]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = POLICY_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    record_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.program) is not FinitePolicyProgram:
            raise ValueError("PolicyStepRecord requires FinitePolicyProgram")
        score = _snapshot_array(self.score, dtype=np.float64, ndim=1)
        if score_row_digest(score, self.program.candidate_order) != self.score_digest:
            raise ValueError("PolicyStepRecord score digest mismatch")
        if type(self.pre_state) is not CompletePolicyState or type(self.tape_slice) is not PolicyTapeSlice:
            raise ValueError("PolicyStepRecord parent type mismatch")
        if not all(type(value) is expected for value, expected in (
            (self.processor, ProcessorResult), (self.selection, SelectionResult),
            (self.transition, TransitionResult), (self.guard, GuardResult),
            (self.post_state, CompletePolicyState),
        )):
            raise ValueError("PolicyStepRecord nested result type mismatch")
        if self.disposition not in {"CONTINUE", "STOP", "ROUTE"} or (
            (self.disposition == "ROUTE") != (self.route_target is not None)
        ):
            raise ValueError("PolicyStepRecord disposition mismatch")
        residuals = strict_json_snapshot(_thaw_json(self.residuals), path="step.residuals")
        payloads = strict_json_snapshot(_thaw_json(self.identity_payloads), path="step.identity_payloads")
        binding = strict_json_snapshot(_thaw_json(self.identity_binding), path="step.identity_binding")
        if (type(self.identity_schema_version) is not str
                or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
                or type(self.schema_version) is not int
                or self.schema_version != POLICY_SCHEMA_VERSION):
            raise ValueError("PolicyStepRecord schema mismatch")
        if not type_exact_equal(canonical_identity_binding(payloads), binding):
            raise ValueError("PolicyStepRecord identity mismatch")
        object.__setattr__(self, "score", score)
        object.__setattr__(self, "residuals", _freeze_json(residuals))
        object.__setattr__(self, "identity_payloads", _freeze_json(payloads))
        object.__setattr__(self, "identity_binding", _freeze_json(binding))
        binding_digest = identity_binding_digest(binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        object.__setattr__(self, "record_digest", _digest("policy_step_record", self.semantic_dict()))

    @property
    def program_digest(self) -> str:
        return self.program.program_record_digest

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "program": self.program.as_dict(), "program_digest": self.program.program_record_digest,
            "score": array_wire(self.score), "score_digest": self.score_digest,
            "pre_state": self.pre_state.as_dict(), "pre_state_digest": self.pre_state.state_digest,
            "tape_slice": self.tape_slice.as_dict(), "tape_digest": self.tape_slice.tape_digest,
            "processor": self.processor.as_dict(), "selection": self.selection.as_dict(),
            "transition": self.transition.as_dict(), "guard": self.guard.as_dict(),
            "post_state": self.post_state.as_dict(), "post_state_digest": self.post_state.state_digest,
            "disposition": self.disposition,
            "route_target": None if self.route_target is None else self.route_target.as_dict(),
            "tape_span": [self.tape_slice.start, self.tape_slice.end],
            "residuals": _thaw_json(self.residuals),
            "identity_schema_version": self.identity_schema_version,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": identity_binding_digest(self.identity_binding),
        }

    def as_dict(self) -> dict[str, Any]:
        return {"schema_version": self.schema_version, **self.semantic_dict(), "record_digest": self.record_digest}


def _step_parent_issues(record: PolicyStepRecord) -> tuple[str, ...]:
    """Check the complete nested parent chain without calling the public validator."""
    issues: list[str] = []
    program = record.program
    processor = record.processor
    selection = record.selection
    transition = record.transition
    guard = record.guard
    checks = (
        (processor.program_digest, program.program_record_digest, "PROCESSOR_PROGRAM_PARENT"),
        (processor.state_digest, record.pre_state.state_digest, "PROCESSOR_STATE_PARENT"),
        (processor.score_digest, record.score_digest, "PROCESSOR_SCORE_PARENT"),
        (selection.program_digest, program.program_record_digest, "SELECTION_PROGRAM_PARENT"),
        (selection.processor_digest, processor.result_digest, "SELECTION_PROCESSOR_PARENT"),
        (selection.tape_digest, record.tape_slice.tape_digest, "SELECTION_TAPE_PARENT"),
        (transition.program_digest, program.program_record_digest, "TRANSITION_PROGRAM_PARENT"),
        (transition.pre_state_digest, record.pre_state.state_digest, "TRANSITION_STATE_PARENT"),
        (transition.selection_digest, selection.result_digest, "TRANSITION_SELECTION_PARENT"),
        (transition.tape_digest, record.tape_slice.tape_digest, "TRANSITION_TAPE_PARENT"),
        (transition.external_items_digest, record.tape_slice.external_items_digest,
         "TRANSITION_EXTERNAL_PARENT"),
        (transition.selected_event_id, selection.selected_event_id, "TRANSITION_EVENT_PARENT"),
        (guard.program_digest, program.program_record_digest, "GUARD_PROGRAM_PARENT"),
        (guard.transition_digest, transition.result_digest, "GUARD_TRANSITION_PARENT"),
        (guard.selection_digest, selection.result_digest, "GUARD_SELECTION_PARENT"),
        (guard.post_state_digest, transition.next_state_digest, "GUARD_STATE_PARENT"),
        (guard.selected_event_id, selection.selected_event_id, "GUARD_EVENT_PARENT"),
    )
    for actual, expected, code in checks:
        if actual != expected:
            issues.append(code)
    try:
        if (processor.candidate_order != program.candidate_order
                or not type_exact_equal(array_wire(processor.score_parent), array_wire(record.score))):
            issues.append("PROCESSOR_SCORE_SNAPSHOT_PARENT")
        if not type_exact_equal(selection.processor_parent.as_dict(), processor.as_dict()):
            issues.append("SELECTION_PROCESSOR_SNAPSHOT_PARENT")
        if not type_exact_equal(selection.tape_slice.as_dict(), record.tape_slice.as_dict()):
            issues.append("SELECTION_TAPE_SNAPSHOT_PARENT")
        if not type_exact_equal(record.post_state.as_dict(), transition.next_state.as_dict()):
            issues.append("POST_STATE_PARENT")
    except Exception:
        issues.append("PARENT_WIRE")
    if record.disposition != guard.disposition or record.route_target != guard.route_target:
        issues.append("DISPOSITION_PARENT")
    expected_residuals = {
        "r_alg": 0.0,
        "r_identity": 0.0,
        "r_policy": 0.0,
        "r_time": 0.0,
        "r_parent": {"NA": "forward_relation"},
        "r_native": {"NA": "pure_array_plant"},
        "r_endpoint": {"NA": "no_edit"},
    }
    if not type_exact_equal(_thaw_json(record.residuals), expected_residuals):
        issues.append("RESIDUALS")
    return tuple(dict.fromkeys(issues))


def _policy_id_from_optional(value: Any) -> PolicyID | None:
    return None if value is None else PolicyID.from_mapping(value)


def _support_row_from_mapping(value: Any) -> SupportRow:
    if type(value) is not dict or set(value) != {"state_digest", "support", "row_digest"}:
        raise ValueError("SupportRow wire mismatch")
    if type(value["support"]) is not list:
        raise ValueError("SupportRow support wire mismatch")
    record = SupportRow(value["state_digest"], tuple(PolicyID.from_mapping(item) for item in value["support"]))
    if not type_exact_equal(record.as_dict(), value):
        raise ValueError("SupportRow digest mismatch")
    return record


def _processor_spec_from_mapping(value: Any) -> ProcessorSpec:
    if type(value) is not dict or set(value) != {"mode", "selector", "temperature", "top_k", "top_p"}:
        raise ValueError("ProcessorSpec wire mismatch")
    record = ProcessorSpec(value["mode"], value["temperature"], value["top_k"], value["top_p"])
    if not type_exact_equal(record.as_dict(), value):
        raise ValueError("ProcessorSpec selector mismatch")
    return record


def _transition_row_from_mapping(value: Any) -> TransitionRow:
    required = {"state_digest", "event_id", "external_items_digest", "next_state", "row_digest"}
    if type(value) is not dict or set(value) != required:
        raise ValueError("TransitionRow wire mismatch")
    record = TransitionRow(
        value["state_digest"], PolicyID.from_mapping(value["event_id"]), value["external_items_digest"],
        CompletePolicyState.from_mapping(value["next_state"]),
    )
    if not type_exact_equal(record.as_dict(), value):
        raise ValueError("TransitionRow digest mismatch")
    return record


def _guard_clause_from_mapping(value: Any) -> GuardClause:
    required = {"clause_id", "priority", "match_kind", "state_digest", "event_id", "disposition",
                "route_target", "clause_digest"}
    if type(value) is not dict or set(value) != required:
        raise ValueError("GuardClause wire mismatch")
    record = GuardClause(
        value["clause_id"], value["priority"], value["match_kind"], value["state_digest"],
        _policy_id_from_optional(value["event_id"]), value["disposition"],
        _policy_id_from_optional(value["route_target"]),
    )
    if not type_exact_equal(record.as_dict(), value):
        raise ValueError("GuardClause digest mismatch")
    return record


def program_from_mapping(value: Any) -> FinitePolicyProgram:
    required = {
        "schema_version", "program_id", "candidate_order", "support_rows", "processor",
        "transition_rows", "guard_clauses", "numerical_environment", "precision_context",
        "identity_schema_version", "identity_payloads", "identity_binding", "program_semantic_digest",
        "identity_binding_digest", "program_record_digest",
    }
    if (type(value) is not dict or set(value) != required
            or type(value["schema_version"]) is not int
            or value["schema_version"] != POLICY_SCHEMA_VERSION
            or type(value["identity_schema_version"]) is not str
            or value["identity_schema_version"] != IDENTITY_SCHEMA_VERSION):
        raise ValueError("FinitePolicyProgram wire mismatch")
    for sequence_name in ("candidate_order", "support_rows", "transition_rows", "guard_clauses"):
        if type(value[sequence_name]) is not list:
            raise ValueError(f"FinitePolicyProgram {sequence_name} wire mismatch")
    if type(value["numerical_environment"]) is not dict or type(value["precision_context"]) is not dict:
        raise ValueError("FinitePolicyProgram numerical wire mismatch")
    record = FinitePolicyProgram(
        program_id=value["program_id"],
        candidate_order=tuple(PolicyID.from_mapping(item) for item in value["candidate_order"]),
        support_rows=tuple(_support_row_from_mapping(item) for item in value["support_rows"]),
        processor=_processor_spec_from_mapping(value["processor"]),
        transition_rows=tuple(_transition_row_from_mapping(item) for item in value["transition_rows"]),
        guard_clauses=tuple(_guard_clause_from_mapping(item) for item in value["guard_clauses"]),
        numerical_environment=NumericalEnvironment(**value["numerical_environment"]),
        precision_context=PrecisionContext(**value["precision_context"]),
        identity_payloads=value["identity_payloads"],
        identity_binding=value["identity_binding"],
        identity_schema_version=value["identity_schema_version"],
        schema_version=value["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), value):
        raise ValueError("FinitePolicyProgram digest/wire mismatch")
    semantic_issues = program_issues(record, check_runtime=False, check_roundtrip=False)
    if semantic_issues:
        raise ValueError(f"FinitePolicyProgram semantic mismatch: {semantic_issues}")
    return record


def _processor_result_from_mapping(value: Any) -> ProcessorResult:
    required = {"schema_version", "program_digest", "score_parent", "candidate_order", "score_digest",
                "state_digest", "support_row_digest", "mode", "support", "raw_scores", "centered_scores",
                "probabilities", "eligible_support", "eligible_probabilities", "rank_groups", "rank_order",
                "trace", "result_digest"}
    if type(value) is not dict or set(value) != required:
        raise ValueError("ProcessorResult wire mismatch")
    for name in ("candidate_order", "support", "eligible_support", "rank_groups", "rank_order", "trace"):
        if type(value[name]) is not list:
            raise ValueError(f"ProcessorResult {name} wire mismatch")
    record = ProcessorResult(
        value["program_digest"], array_from_wire(value["score_parent"], dtype=np.float64, ndim=1),
        tuple(PolicyID.from_mapping(item) for item in value["candidate_order"]),
        value["state_digest"], value["support_row_digest"], value["mode"],
        tuple(PolicyID.from_mapping(item) for item in value["support"]),
        array_from_wire(value["raw_scores"], dtype=np.float64, ndim=1),
        array_from_wire(value["centered_scores"], dtype=np.float64, ndim=1),
        None if value["probabilities"] is None else array_from_wire(value["probabilities"], dtype=np.float64, ndim=1),
        tuple(PolicyID.from_mapping(item) for item in value["eligible_support"]),
        None if value["eligible_probabilities"] is None else array_from_wire(
            value["eligible_probabilities"], dtype=np.float64, ndim=1
        ),
        tuple(tuple(PolicyID.from_mapping(item) for item in group) for group in value["rank_groups"]),
        tuple(PolicyID.from_mapping(item) for item in value["rank_order"]), tuple(value["trace"]),
    )
    if not type_exact_equal(record.as_dict(), value):
        raise ValueError("ProcessorResult digest/wire mismatch")
    semantic_issues = processor_result_issues(record, check_roundtrip=False)
    if semantic_issues:
        raise ValueError(f"ProcessorResult semantic mismatch: {semantic_issues}")
    return record


def _selection_result_from_mapping(value: Any) -> SelectionResult:
    required = {"schema_version", "program_digest", "processor_parent", "processor_digest", "tape_slice",
                "tape_digest", "selector", "selected_event_id", "selected_support_index", "tie_owners",
                "consumed_uniforms", "cdf", "trace", "result_digest"}
    if type(value) is not dict or set(value) != required or type(value["tie_owners"]) is not list or type(value["trace"]) is not list:
        raise ValueError("SelectionResult wire mismatch")
    record = SelectionResult(
        value["program_digest"], _processor_result_from_mapping(value["processor_parent"]),
        PolicyTapeSlice.from_mapping(value["tape_slice"]), value["selector"],
        PolicyID.from_mapping(value["selected_event_id"]), value["selected_support_index"],
        tuple(PolicyID.from_mapping(item) for item in value["tie_owners"]), value["consumed_uniforms"],
        None if value["cdf"] is None else array_from_wire(value["cdf"], dtype=np.float64, ndim=1),
        tuple(value["trace"]),
    )
    if not type_exact_equal(record.as_dict(), value):
        raise ValueError("SelectionResult digest/wire mismatch")
    semantic_issues = selection_result_issues(record, check_roundtrip=False)
    if semantic_issues:
        raise ValueError(f"SelectionResult semantic mismatch: {semantic_issues}")
    return record


def _transition_result_from_mapping(value: Any) -> TransitionResult:
    required = {"schema_version", "program_digest", "pre_state_digest", "selection_digest", "tape_digest",
                "external_items_digest", "transition_row_digest", "selected_event_id", "next_state",
                "next_state_digest", "result_digest"}
    if type(value) is not dict or set(value) != required:
        raise ValueError("TransitionResult wire mismatch")
    record = TransitionResult(
        value["program_digest"], value["pre_state_digest"], value["selection_digest"], value["tape_digest"],
        value["external_items_digest"], value["transition_row_digest"],
        PolicyID.from_mapping(value["selected_event_id"]), CompletePolicyState.from_mapping(value["next_state"]),
    )
    if not type_exact_equal(record.as_dict(), value):
        raise ValueError("TransitionResult digest/wire mismatch")
    semantic_issues = transition_result_issues(record, check_roundtrip=False)
    if semantic_issues:
        raise ValueError(f"TransitionResult semantic mismatch: {semantic_issues}")
    return record


def _guard_result_from_mapping(value: Any) -> GuardResult:
    required = {"schema_version", "program_digest", "transition_digest", "selection_digest", "post_state_digest",
                "selected_event_id", "evaluated_clause_ids", "matching_clause_ids", "owner_clause_ids",
                "owner_priority", "disposition", "route_target", "result_digest"}
    if type(value) is not dict or set(value) != required:
        raise ValueError("GuardResult wire mismatch")
    for name in ("evaluated_clause_ids", "matching_clause_ids", "owner_clause_ids"):
        if type(value[name]) is not list:
            raise ValueError(f"GuardResult {name} wire mismatch")
    record = GuardResult(
        value["program_digest"], value["transition_digest"], value["selection_digest"],
        value["post_state_digest"], PolicyID.from_mapping(value["selected_event_id"]),
        tuple(value["evaluated_clause_ids"]), tuple(value["matching_clause_ids"]),
        tuple(value["owner_clause_ids"]), value["owner_priority"], value["disposition"],
        _policy_id_from_optional(value["route_target"]),
    )
    if not type_exact_equal(record.as_dict(), value):
        raise ValueError("GuardResult digest/wire mismatch")
    semantic_issues = guard_result_issues(record, check_roundtrip=False)
    if semantic_issues:
        raise ValueError(f"GuardResult semantic mismatch: {semantic_issues}")
    return record


def step_from_mapping(value: Any) -> PolicyStepRecord:
    required = {"schema_version", "program", "program_digest", "score", "score_digest", "pre_state",
                "pre_state_digest", "tape_slice", "tape_digest", "processor", "selection", "transition",
                "guard", "post_state", "post_state_digest", "disposition", "route_target", "tape_span",
                "residuals", "identity_schema_version", "identity_payloads", "identity_binding",
                "identity_binding_digest", "record_digest"}
    if (type(value) is not dict or set(value) != required
            or type(value["schema_version"]) is not int
            or value["schema_version"] != POLICY_SCHEMA_VERSION
            or type(value["identity_schema_version"]) is not str
            or value["identity_schema_version"] != IDENTITY_SCHEMA_VERSION):
        raise ValueError("PolicyStepRecord wire mismatch")
    record = PolicyStepRecord(
        program=program_from_mapping(value["program"]),
        score=array_from_wire(value["score"], dtype=np.float64, ndim=1),
        score_digest=value["score_digest"],
        pre_state=CompletePolicyState.from_mapping(value["pre_state"]),
        tape_slice=PolicyTapeSlice.from_mapping(value["tape_slice"]),
        processor=_processor_result_from_mapping(value["processor"]),
        selection=_selection_result_from_mapping(value["selection"]),
        transition=_transition_result_from_mapping(value["transition"]),
        guard=_guard_result_from_mapping(value["guard"]),
        post_state=CompletePolicyState.from_mapping(value["post_state"]),
        disposition=value["disposition"],
        route_target=_policy_id_from_optional(value["route_target"]),
        residuals=value["residuals"],
        identity_payloads=value["identity_payloads"],
        identity_binding=value["identity_binding"],
        identity_schema_version=value["identity_schema_version"],
        schema_version=value["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), value):
        raise ValueError("PolicyStepRecord digest/wire mismatch")
    semantic_issues = list(_step_parent_issues(record))
    try:
        from .program import _execution_identity_issues, execution_identity_projection

        projection = execution_identity_projection(
            record.program, record.score_digest, record.pre_state, record.tape_slice,
            record.processor, record.selection, record.transition, record.guard,
        )
        semantic_issues.extend(_execution_identity_issues(
            value["identity_payloads"], value["identity_binding"], projection,
            identity_schema_version=record.identity_schema_version,
        ))
    except Exception:
        semantic_issues.append("IDENTITY_WIRE")
    if semantic_issues:
        raise ValueError(f"PolicyStepRecord semantic mismatch: {tuple(dict.fromkeys(semantic_issues))}")
    return record


def refusal_from_mapping(value: Any) -> PolicyRefusal:
    required = {"__policy_refusal__", "stage", "detail", "binding_status", "attempted_identity_payloads",
                "attempted_identity_binding", "program_digest", "validated_identity_binding",
                "validated_identity_binding_digest", "identity_schema_version", "schema_version"}
    if (type(value) is not dict or set(value) != required
            or type(value["schema_version"]) is not int
            or value["schema_version"] != POLICY_SCHEMA_VERSION
            or type(value["identity_schema_version"]) is not str
            or value["identity_schema_version"] != IDENTITY_SCHEMA_VERSION):
        raise ValueError("PolicyRefusal wire mismatch")
    record = PolicyRefusal(
        value["__policy_refusal__"], value["stage"], value["detail"], value["binding_status"],
        value["attempted_identity_payloads"], value["attempted_identity_binding"], value["program_digest"],
        value["validated_identity_binding"], value["validated_identity_binding_digest"],
        value["identity_schema_version"], value["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), value):
        raise ValueError("PolicyRefusal wire mismatch")
    return record

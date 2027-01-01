"""Constructed finite future-state quotients over already-read policy records.

This module closes only the deterministic P5-A plant described by
``FORWARD_MECHANICS_RUN_QUEUE.md`` section 22.  It does not execute a policy, run a model, infer a
transition law, or claim natural/Markov sufficiency.  Its inputs are an ordered roster of exact P4
terminal-policy joins and row-aligned full P2 tapes.  The adapter:

* replays every parent under detached pins;
* forms the exact P4 centered-score quotient;
* extracts declared pre-future coordinates through strict tagged paths;
* extracts canonical finite built-in-float future leaves from full tape final states;
* constructs the unique score/future refinement on that declared population; and
* delegates both variance decompositions to :func:`sufficiency.fiber.fiber_residual`.

No tolerance, callback, backend, forward pass, RNG, arbitrary weight, or sufficiency Boolean is
part of this surface.  Controller and memory may be selected as state coordinates; neither is an
FM.767 identity member.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, field
import math
import struct
from typing import Any, Mapping, Sequence

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..protocol.manifest import manifest_digest
from ..sufficiency.fiber import FiberResidual, fiber_residual
from ..sufficiency.state_fiber import (
    SCORE_FIBER_QUOTIENT_SCHEMA_VERSION,
    ScoreFiberQuotient,
    exact_score_quotient,
    validate_score_fiber_quotient,
)
from ..sufficiency.void import Void
from ..terminal.schema import (
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)
from .schema import (
    CompletePolicyState,
    PolicyID,
    PolicyRefusal,
    PolicyTapeSlice,
    array_from_wire,
    array_wire,
    post_binding_refusal,
    pre_binding_refusal,
    type_exact_equal,
)
from .tape import PolicyTape, validate_policy_tape
from .terminal_join import (
    TerminalPolicyJoinCertificate,
    terminal_policy_join_from_mapping,
    validate_terminal_policy_join,
)

__all__ = [
    "CONSTRUCTED_FUTURE_SCHEMA_VERSION",
    "StateInputCoordinateSpec",
    "FutureChallengeSpec",
    "PolicyStateProjectionSpec",
    "ConstructedFutureQuotientCertificate",
    "state_input_coordinate_spec_from_mapping",
    "future_challenge_spec_from_mapping",
    "policy_state_projection_spec_from_mapping",
    "constructed_future_quotient_certificate_from_mapping",
    "constructed_future_identity_projection",
    "compile_constructed_future_quotient",
    "validate_constructed_future_quotient",
    "recover_terminal_policy_join_roster",
    "recover_policy_tape_roster",
    "recover_score_fiber_parent",
]


CONSTRUCTED_FUTURE_SCHEMA_VERSION = 1
_STAGE = "constructed_future_quotient"
_STATE_ROOTS = frozenset({"pre_state", "first_step.tape_slice"})
_FUTURE_ROOT = "final_state"
_STATE_FIELDS = frozenset({
    "context", "cache", "controller", "memory", "committee", "branch", "external",
    "world", "selector", "time", "tape_cursor",
})
_TAPE_SLICE_FIELDS = frozenset({"start", "uniforms", "external_items", "end"})


class _FrozenDict(dict):
    def _immutable(self, *_args: Any, **_kwargs: Any) -> None:
        raise TypeError("constructed-future JSON snapshots are immutable")

    __setitem__ = __delitem__ = clear = pop = popitem = setdefault = update = _immutable

    def __copy__(self) -> "_FrozenDict":
        return self

    def __deepcopy__(self, _memo: dict[int, Any]) -> "_FrozenDict":
        return self


def _freeze(value: Any) -> Any:
    if type(value) is dict:
        result = _FrozenDict()
        for key, item in value.items():
            dict.__setitem__(result, key, _freeze(item))
        return result
    if type(value) is list:
        return tuple(_freeze(item) for item in value)
    return value


def _thaw(value: Any) -> Any:
    if isinstance(value, Mapping):
        return {key: _thaw(item) for key, item in value.items()}
    if type(value) is tuple:
        return [_thaw(item) for item in value]
    return value


def _strict_json(value: Any, *, path: str) -> Any:
    """Snapshot exact canonical-JSON data without accepting Python aliases."""
    if type(value) is dict:
        if any(type(key) is not str for key in value):
            raise ValueError(f"{path}: keys require built-in strings")
        return {key: _strict_json(item, path=f"{path}.{key}") for key, item in value.items()}
    if type(value) is list:
        return [_strict_json(item, path=f"{path}[{index}]") for index, item in enumerate(value)]
    if value is None or type(value) in {str, bool, int}:
        return value
    if type(value) is float:
        if not math.isfinite(value):
            raise ValueError(f"{path}: nonfinite float")
        return value
    raise ValueError(f"{path}: unsupported exact type {type(value).__name__}")


def _snapshot(value: Any, *, path: str) -> Any:
    # Public record inputs must already be exact built-in JSON.  Thawing here would silently
    # normalize mapping subclasses and tuple aliases before the strict type check could see them.
    return _freeze(_strict_json(value, path=path))


def _wire_equal(left: Any, right: Any) -> bool:
    return type_exact_equal(_thaw(left), _thaw(right))


def _hex_digest(value: Any) -> bool:
    return (
        type(value) is str
        and len(value) == 64
        and all(character in "0123456789abcdef" for character in value)
    )


def _digest(tag: str, payload: Any) -> str:
    return manifest_digest({tag: _thaw(payload), "schema_version": CONSTRUCTED_FUTURE_SCHEMA_VERSION})


def _exact_mapping(value: Any, keys: Sequence[str], *, name: str) -> dict[str, Any]:
    if type(value) is not dict or set(value) != set(keys):
        raise ValueError(f"{name} wire mismatch")
    return deepcopy(value)


def _validate_path(path: Any, *, name: str) -> tuple[Mapping[str, Any], ...]:
    if type(path) is not tuple or not path:
        raise ValueError(f"{name} path requires a nonempty exact tuple")
    result: list[Mapping[str, Any]] = []
    for index, segment in enumerate(path):
        if type(segment) is not dict or len(segment) != 1:
            raise ValueError(f"{name} path segment {index} must be one exact tagged dict")
        tag, value = next(iter(segment.items()))
        if tag not in {"field", "key", "index"}:
            raise ValueError(f"{name} path segment {index} has unknown tag")
        if tag in {"field", "key"}:
            if type(value) is not str or not value:
                raise ValueError(f"{name} {tag} segment requires a nonempty built-in string")
        elif type(value) is not int or value < 0:
            raise ValueError(f"{name} index segment requires a nonnegative built-in int")
        result.append(_freeze({tag: value}))
    return tuple(result)


@dataclass(frozen=True)
class StateInputCoordinateSpec:
    coordinate_id: str
    root: str
    path: tuple[Mapping[str, Any], ...]
    schema_version: int = CONSTRUCTED_FUTURE_SCHEMA_VERSION
    coordinate_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.coordinate_id) is not str or not self.coordinate_id:
            raise ValueError("coordinate_id requires a nonempty built-in string")
        if type(self.root) is not str or self.root not in _STATE_ROOTS:
            raise ValueError("state coordinate root mismatch")
        if type(self.schema_version) is not int or self.schema_version != CONSTRUCTED_FUTURE_SCHEMA_VERSION:
            raise ValueError("state coordinate schema mismatch")
        path = _validate_path(self.path, name="state coordinate")
        if next(iter(path[0])) != "field":
            raise ValueError("state coordinate path must begin with a field segment")
        object.__setattr__(self, "path", path)
        object.__setattr__(self, "coordinate_digest", _digest(
            "state_input_coordinate_spec", self.semantic_dict()
        ))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "coordinate_id": self.coordinate_id,
            "root": self.root,
            "path": [_thaw(segment) for segment in self.path],
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "coordinate_digest": self.coordinate_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "StateInputCoordinateSpec":
        return state_input_coordinate_spec_from_mapping(value)


def state_input_coordinate_spec_from_mapping(value: Any) -> StateInputCoordinateSpec:
    keys = ("coordinate_id", "root", "path", "schema_version", "coordinate_digest")
    wire = _exact_mapping(value, keys, name="StateInputCoordinateSpec")
    if type(wire["path"]) is not list or any(type(item) is not dict for item in wire["path"]):
        raise ValueError("StateInputCoordinateSpec path wire mismatch")
    record = StateInputCoordinateSpec(
        coordinate_id=wire["coordinate_id"],
        root=wire["root"],
        path=tuple(wire["path"]),
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("StateInputCoordinateSpec digest/wire mismatch")
    return record


@dataclass(frozen=True)
class FutureChallengeSpec:
    challenge_id: str
    root: str
    path: tuple[Mapping[str, Any], ...]
    horizon: int
    schema_version: int = CONSTRUCTED_FUTURE_SCHEMA_VERSION
    challenge_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.challenge_id) is not str or not self.challenge_id:
            raise ValueError("challenge_id requires a nonempty built-in string")
        if type(self.root) is not str or self.root != _FUTURE_ROOT:
            raise ValueError("future challenge root mismatch")
        if type(self.horizon) is not int or self.horizon < 1:
            raise ValueError("future challenge horizon requires a positive built-in int")
        if type(self.schema_version) is not int or self.schema_version != CONSTRUCTED_FUTURE_SCHEMA_VERSION:
            raise ValueError("future challenge schema mismatch")
        path = _validate_path(self.path, name="future challenge")
        if next(iter(path[0])) != "field":
            raise ValueError("future challenge path must begin with a field segment")
        object.__setattr__(self, "path", path)
        object.__setattr__(self, "challenge_digest", _digest(
            "future_challenge_spec", self.semantic_dict()
        ))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "challenge_id": self.challenge_id,
            "root": self.root,
            "path": [_thaw(segment) for segment in self.path],
            "horizon": self.horizon,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "challenge_digest": self.challenge_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "FutureChallengeSpec":
        return future_challenge_spec_from_mapping(value)


def future_challenge_spec_from_mapping(value: Any) -> FutureChallengeSpec:
    keys = ("challenge_id", "root", "path", "horizon", "schema_version", "challenge_digest")
    wire = _exact_mapping(value, keys, name="FutureChallengeSpec")
    if type(wire["path"]) is not list or any(type(item) is not dict for item in wire["path"]):
        raise ValueError("FutureChallengeSpec path wire mismatch")
    record = FutureChallengeSpec(
        challenge_id=wire["challenge_id"],
        root=wire["root"],
        path=tuple(wire["path"]),
        horizon=wire["horizon"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("FutureChallengeSpec digest/wire mismatch")
    return record


def _policy_id_wires(values: Any, *, name: str) -> tuple[Mapping[str, Any], ...]:
    if type(values) is not tuple or not values:
        raise ValueError(f"{name} requires a nonempty exact tuple")
    result: list[Mapping[str, Any]] = []
    for index, value in enumerate(values):
        if type(value) is not dict:
            raise ValueError(f"{name}[{index}] requires an exact PolicyID wire")
        policy_id = PolicyID.from_mapping(deepcopy(value))
        if not type_exact_equal(policy_id.as_dict(), value):
            raise ValueError(f"{name}[{index}] PolicyID wire mismatch")
        result.append(_freeze(deepcopy(value)))
    if len({manifest_digest({"policy_id": _thaw(item)}) for item in result}) != len(result):
        raise ValueError(f"{name} contains duplicate PolicyIDs")
    return tuple(result)


def _binding_tuple(values: Any, *, name: str, count: int) -> tuple[Mapping[str, Any], ...]:
    if type(values) is not tuple or len(values) != count:
        raise ValueError(f"{name} count/type mismatch")
    result: list[Mapping[str, Any]] = []
    for index, value in enumerate(values):
        if type(value) is not dict:
            raise ValueError(f"{name}[{index}] requires an exact dict")
        snapshot = _strict_json(value, path=f"{name}[{index}]")
        if identity_binding_issues(snapshot, identity_schema_version=IDENTITY_SCHEMA_VERSION):
            raise ValueError(f"{name}[{index}] identity mismatch")
        result.append(_freeze(snapshot))
    return tuple(result)


@dataclass(frozen=True)
class PolicyStateProjectionSpec:
    spec_id: str
    population_order: tuple[str, ...]
    state_coordinates: tuple[StateInputCoordinateSpec, ...]
    future_challenges: tuple[FutureChallengeSpec, ...]
    horizon: int
    program_digest: str
    candidate_order: tuple[Mapping[str, Any], ...]
    support_order: tuple[Mapping[str, Any], ...]
    processor_contract: Mapping[str, Any]
    selector: str
    terminal_mapping: Mapping[str, Any]
    rollout_contract: Mapping[str, Any]
    branch_family: Any
    numerical_environment: Mapping[str, Any]
    expected_join_digests: tuple[str, ...]
    expected_join_identity_bindings: tuple[Mapping[str, Any], ...]
    expected_tape_digests: tuple[str, ...]
    expected_tape_identity_bindings: tuple[Mapping[str, Any], ...]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_FUTURE_SCHEMA_VERSION
    spec_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.spec_id) is not str or not self.spec_id:
            raise ValueError("projection spec_id requires a nonempty built-in string")
        if (
            type(self.identity_schema_version) is not str
            or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
            or type(self.schema_version) is not int
            or self.schema_version != CONSTRUCTED_FUTURE_SCHEMA_VERSION
        ):
            raise ValueError("projection spec schema mismatch")
        if (
            type(self.population_order) is not tuple
            or not self.population_order
            or any(type(item) is not str or not item for item in self.population_order)
            or len(set(self.population_order)) != len(self.population_order)
        ):
            raise ValueError("population_order requires unique nonempty built-in strings")
        count = len(self.population_order)
        if (
            type(self.state_coordinates) is not tuple
            or any(type(item) is not StateInputCoordinateSpec for item in self.state_coordinates)
            or len({item.coordinate_id for item in self.state_coordinates}) != len(self.state_coordinates)
        ):
            raise ValueError("state coordinate roster mismatch")
        if (
            type(self.future_challenges) is not tuple
            or not self.future_challenges
            or any(type(item) is not FutureChallengeSpec for item in self.future_challenges)
            or len({item.challenge_id for item in self.future_challenges}) != len(self.future_challenges)
        ):
            raise ValueError("future challenge roster mismatch")
        if type(self.horizon) is not int or self.horizon < 1:
            raise ValueError("projection horizon requires a positive built-in int")
        if any(challenge.horizon != self.horizon for challenge in self.future_challenges):
            raise ValueError("future challenge horizon mismatch")
        if not _hex_digest(self.program_digest):
            raise ValueError("projection program digest mismatch")
        candidate_order = _policy_id_wires(self.candidate_order, name="candidate_order")
        support_order = _policy_id_wires(self.support_order, name="support_order")
        if type(self.selector) is not str or self.selector not in {
            "greedy_first_declared", "inverse_cdf_right",
        }:
            raise ValueError("projection selector mismatch")
        processor = _snapshot(self.processor_contract, path="projection.processor_contract")
        terminal_mapping = _snapshot(self.terminal_mapping, path="projection.terminal_mapping")
        rollout = _snapshot(self.rollout_contract, path="projection.rollout_contract")
        branch = _snapshot(self.branch_family, path="projection.branch_family")
        numerical = _snapshot(self.numerical_environment, path="projection.numerical_environment")
        if type(_thaw(processor)) is not dict or not _thaw(processor):
            raise ValueError("processor_contract requires a nonempty exact dict")
        if type(_thaw(terminal_mapping)) is not dict or not _thaw(terminal_mapping):
            raise ValueError("terminal_mapping requires a nonempty exact dict")
        if type(_thaw(rollout)) is not dict or not _thaw(rollout):
            raise ValueError("rollout_contract requires a nonempty exact dict")
        if type(_thaw(numerical)) is not dict or not _thaw(numerical):
            raise ValueError("numerical_environment requires a nonempty exact dict")
        for name in ("expected_join_digests", "expected_tape_digests"):
            values = getattr(self, name)
            if type(values) is not tuple or len(values) != count or any(not _hex_digest(item) for item in values):
                raise ValueError(f"{name} count/digest mismatch")
        join_bindings = _binding_tuple(
            self.expected_join_identity_bindings,
            name="expected_join_identity_bindings",
            count=count,
        )
        tape_bindings = _binding_tuple(
            self.expected_tape_identity_bindings,
            name="expected_tape_identity_bindings",
            count=count,
        )
        object.__setattr__(self, "candidate_order", candidate_order)
        object.__setattr__(self, "support_order", support_order)
        object.__setattr__(self, "processor_contract", processor)
        object.__setattr__(self, "terminal_mapping", terminal_mapping)
        object.__setattr__(self, "rollout_contract", rollout)
        object.__setattr__(self, "branch_family", branch)
        object.__setattr__(self, "numerical_environment", numerical)
        object.__setattr__(self, "expected_join_identity_bindings", join_bindings)
        object.__setattr__(self, "expected_tape_identity_bindings", tape_bindings)
        object.__setattr__(self, "spec_digest", _digest(
            "policy_state_projection_spec", self.semantic_dict()
        ))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "spec_id": self.spec_id,
            "population_order": list(self.population_order),
            "state_coordinates": [item.as_dict() for item in self.state_coordinates],
            "future_challenges": [item.as_dict() for item in self.future_challenges],
            "horizon": self.horizon,
            "program_digest": self.program_digest,
            "candidate_order": [_thaw(item) for item in self.candidate_order],
            "support_order": [_thaw(item) for item in self.support_order],
            "processor_contract": _thaw(self.processor_contract),
            "selector": self.selector,
            "terminal_mapping": _thaw(self.terminal_mapping),
            "rollout_contract": _thaw(self.rollout_contract),
            "branch_family": _thaw(self.branch_family),
            "numerical_environment": _thaw(self.numerical_environment),
            "expected_join_digests": list(self.expected_join_digests),
            "expected_join_identity_bindings": [
                _thaw(item) for item in self.expected_join_identity_bindings
            ],
            "expected_tape_digests": list(self.expected_tape_digests),
            "expected_tape_identity_bindings": [
                _thaw(item) for item in self.expected_tape_identity_bindings
            ],
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "spec_digest": self.spec_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "PolicyStateProjectionSpec":
        return policy_state_projection_spec_from_mapping(value)


def policy_state_projection_spec_from_mapping(value: Any) -> PolicyStateProjectionSpec:
    keys = (
        "spec_id", "population_order", "state_coordinates", "future_challenges", "horizon",
        "program_digest", "candidate_order", "support_order", "processor_contract", "selector",
        "terminal_mapping", "rollout_contract", "branch_family", "numerical_environment",
        "expected_join_digests", "expected_join_identity_bindings", "expected_tape_digests",
        "expected_tape_identity_bindings", "identity_schema_version", "schema_version", "spec_digest",
    )
    wire = _exact_mapping(value, keys, name="PolicyStateProjectionSpec")
    tuple_fields = (
        "population_order", "state_coordinates", "future_challenges", "candidate_order",
        "support_order", "expected_join_digests", "expected_join_identity_bindings",
        "expected_tape_digests", "expected_tape_identity_bindings",
    )
    if any(type(wire[name]) is not list for name in tuple_fields):
        raise ValueError("PolicyStateProjectionSpec tuple wire mismatch")
    record = PolicyStateProjectionSpec(
        spec_id=wire["spec_id"],
        population_order=tuple(wire["population_order"]),
        state_coordinates=tuple(
            state_input_coordinate_spec_from_mapping(item) for item in wire["state_coordinates"]
        ),
        future_challenges=tuple(
            future_challenge_spec_from_mapping(item) for item in wire["future_challenges"]
        ),
        horizon=wire["horizon"],
        program_digest=wire["program_digest"],
        candidate_order=tuple(wire["candidate_order"]),
        support_order=tuple(wire["support_order"]),
        processor_contract=wire["processor_contract"],
        selector=wire["selector"],
        terminal_mapping=wire["terminal_mapping"],
        rollout_contract=wire["rollout_contract"],
        branch_family=wire["branch_family"],
        numerical_environment=wire["numerical_environment"],
        expected_join_digests=tuple(wire["expected_join_digests"]),
        expected_join_identity_bindings=tuple(wire["expected_join_identity_bindings"]),
        expected_tape_digests=tuple(wire["expected_tape_digests"]),
        expected_tape_identity_bindings=tuple(wire["expected_tape_identity_bindings"]),
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("PolicyStateProjectionSpec digest/wire mismatch")
    return record


def _terminal_mapping(join: TerminalPolicyJoinCertificate) -> dict[str, Any]:
    spec = join.spec
    return {
        "terminal_labels": list(spec.terminal_labels),
        "policy_ids": [item.as_dict() for item in spec.policy_ids],
        "token_ids": list(spec.token_ids),
        "support_rule": spec.support_rule,
        "state_rule": spec.state_rule,
    }


def _rollout_contract(join: TerminalPolicyJoinCertificate) -> dict[str, Any]:
    spec = join.spec
    return {
        "rollout_api": spec.rollout_api,
        "rollout_schema_tag": spec.rollout_schema_tag,
        "mode": spec.mode,
        "input_ids": list(spec.input_ids),
        "n": spec.n,
        "temperature": spec.temperature,
        "seed": spec.seed,
        "top_k": spec.top_k,
        "top_p": spec.top_p,
        "record": spec.record,
        "margin_grain": spec.margin_grain,
    }


def _branch_family(join: TerminalPolicyJoinCertificate) -> dict[str, Any]:
    return {
        "terminal_pre": deepcopy(join.terminal.source_record["state_payload"]["branch"]),
        "policy_pre": join.step.pre_state.semantic_dict()["branch"],
        "rollout_arm": join.spec.mode,
    }


def _processor_contract(join: TerminalPolicyJoinCertificate) -> dict[str, Any]:
    return {
        "program_processor": join.step.program.processor.as_dict(),
        "result_mode": join.step.processor.mode,
    }


def _policy_wires(values: Sequence[PolicyID]) -> list[dict[str, Any]]:
    return [item.as_dict() for item in values]


def constructed_future_identity_projection(
    joins: tuple[TerminalPolicyJoinCertificate, ...],
    tapes: tuple[PolicyTape, ...],
    spec: PolicyStateProjectionSpec,
) -> dict[str, Any]:
    """Fixed all-nine population identity, sealed before any quotient exists."""
    if (
        type(joins) is not tuple
        or type(tapes) is not tuple
        or type(spec) is not PolicyStateProjectionSpec
        or len(joins) != len(tapes)
        or len(joins) != len(spec.population_order)
        or any(type(item) is not TerminalPolicyJoinCertificate for item in joins)
        or any(type(item) is not PolicyTape for item in tapes)
    ):
        raise ValueError("constructed-future identity parent roster mismatch")
    ordered_child_roster = [
        {
            "population_id": population_id,
            "join_digest": join.certificate_digest,
            "join_identity": _thaw(join.identity_binding),
            "tape_digest": tape.record_digest,
            "tape_identity": _thaw(tape.identity_binding),
        }
        for population_id, join, tape in zip(spec.population_order, joins, tapes)
    ]
    values = {
        "source": {
            "ordered_terminal_sources": [
                _thaw(join.identity_binding)["source"] for join in joins
            ],
            "ordered_tape_sources": [tape.source.source_digest for tape in tapes],
        },
        "frame": {
            "ordered_child_frames": [
                {"join": _thaw(join.identity_binding)["frame"],
                 "tape": _thaw(tape.identity_binding)["frame"]}
                for join, tape in zip(joins, tapes)
            ],
            "population_order": list(spec.population_order),
        },
        "consumer": {
            "future_challenges": [item.challenge_id for item in spec.future_challenges],
            "state_coordinates": [item.coordinate_id for item in spec.state_coordinates],
        },
        "committee": {
            "ordered_child_committees": [
                {"join": _thaw(join.identity_binding)["committee"],
                 "tape": _thaw(tape.identity_binding)["committee"]}
                for join, tape in zip(joins, tapes)
            ],
        },
        "branch": {
            "family": _thaw(spec.branch_family),
            "ordered_child_branches": [
                {"join": _thaw(join.identity_binding)["branch"],
                 "tape": _thaw(tape.identity_binding)["branch"]}
                for join, tape in zip(joins, tapes)
            ],
        },
        "metric": {
            "score_equality": "byte_dtype_shape_order_exact",
            "coordinate_equality": "tagged_descriptor_exact",
            "future_equality": "challenge_id_and_builtin_float64_bytes_exact",
            "weights": {"kind": "unit_empirical", "weights": None},
        },
        "artifact": {
            "spec_digest": spec.spec_digest,
            "ordered_child_roster": ordered_child_roster,
            "certificate_domain": "constructed_future_quotient",
            "schema_version": CONSTRUCTED_FUTURE_SCHEMA_VERSION,
        },
        "reference": {"NA": "no_external_reference_object"},
        "policy": {
            "program_digest": spec.program_digest,
            "candidate_order": [_thaw(item) for item in spec.candidate_order],
            "support_order": [_thaw(item) for item in spec.support_order],
            "processor": _thaw(spec.processor_contract),
            "selector": spec.selector,
            "terminal_mapping": _thaw(spec.terminal_mapping),
            "rollout": _thaw(spec.rollout_contract),
            "horizon": spec.horizon,
        },
    }
    ordered = {member: values[member] for member in IDENTITY_MEMBERS}
    return _strict_json(ordered, path="constructed_future.identity_projection")


def _array_snapshot(value: Any, *, dtype: np.dtype, ndim: int) -> np.ndarray:
    if type(value) is not np.ndarray or value.dtype != dtype or value.ndim != ndim:
        raise ValueError("constructed-future array contract mismatch")
    if not value.flags.c_contiguous or not bool(np.all(np.isfinite(value))):
        raise ValueError("constructed-future arrays require finite C-contiguous storage")
    return array_from_wire(array_wire(value), dtype=dtype, ndim=ndim)


def _void_wire(value: Void) -> dict[str, Any]:
    return {"__void__": value.reason, "detail": _strict_json(value.detail, path="void.detail")}


def _value_wire(value: Any) -> Any:
    if isinstance(value, Void):
        return _void_wire(value)
    if type(value) is np.ndarray:
        return {"__array__": array_wire(value)}
    if isinstance(value, np.generic):
        raise ValueError("NumPy scalar alias is not a certificate scalar")
    if type(value) is float:
        if not math.isfinite(value):
            raise ValueError("nonfinite certificate scalar")
        return value
    if type(value) in {int, str, bool} or value is None:
        return value
    if type(value) is dict:
        return {key: _value_wire(item) for key, item in value.items()}
    if type(value) in {tuple, list}:
        return [_value_wire(item) for item in value]
    raise ValueError(f"unsupported certificate value {type(value).__name__}")


def _decode_value(value: Any) -> Any:
    if type(value) is dict and "__void__" in value:
        if set(value) != {"__void__", "detail"} or type(value["__void__"]) is not str or type(value["detail"]) is not dict:
            raise ValueError("Void wire mismatch")
        return Void(value["__void__"], deepcopy(value["detail"]))
    if type(value) is dict and "__array__" in value:
        if set(value) != {"__array__"}:
            raise ValueError("array tag wire mismatch")
        return array_from_wire(value["__array__"])
    if type(value) is dict:
        return {key: _decode_value(item) for key, item in value.items()}
    if type(value) is list:
        return [_decode_value(item) for item in value]
    return value


def _fiber_residual_wire(record: FiberResidual) -> dict[str, Any]:
    singleton: Any = record.singleton_share
    if type(singleton) is float and not math.isfinite(singleton):
        if not isinstance(record.void, Void):
            raise ValueError("live FiberResidual has nonfinite singleton_share")
        singleton = record.void
    return {
        "within": _value_wire(record.within),
        "between": _value_wire(record.between),
        "total": _value_wire(record.total),
        "residual_share": _value_wire(record.residual_share),
        "n_fibers": record.n_fibers,
        "fiber_sizes": _value_wire(record.fiber_sizes),
        "singleton_share": _value_wire(singleton),
        "max_within_fiber_spread": _value_wire(record.max_within_fiber_spread),
        "r_alg": _value_wire(record.r_alg),
        "binning_spec": record.binning_spec,
        "n": record.n,
        "n_outputs": record.n_outputs,
        "void": _value_wire(record.void),
    }


def _fiber_residual_from_mapping(value: Any) -> FiberResidual:
    keys = (
        "within", "between", "total", "residual_share", "n_fibers", "fiber_sizes",
        "singleton_share", "max_within_fiber_spread", "r_alg", "binning_spec", "n",
        "n_outputs", "void",
    )
    wire = _exact_mapping(value, keys, name="FiberResidual")
    decoded = {key: _decode_value(item) for key, item in wire.items()}
    if not all(type(decoded[name]) is int for name in ("n_fibers", "n", "n_outputs")):
        raise ValueError("FiberResidual integer wire mismatch")
    if type(decoded["fiber_sizes"]) is not np.ndarray or decoded["fiber_sizes"].dtype != np.dtype(np.int64):
        raise ValueError("FiberResidual fiber_sizes wire mismatch")
    if type(decoded["binning_spec"]) is not str:
        raise ValueError("FiberResidual binning wire mismatch")
    if isinstance(decoded["singleton_share"], Void):
        singleton_share = float("nan")
    elif type(decoded["singleton_share"]) is float and math.isfinite(decoded["singleton_share"]):
        singleton_share = decoded["singleton_share"]
    else:
        raise ValueError("FiberResidual singleton_share wire mismatch")
    record = FiberResidual(
        within=decoded["within"],
        between=decoded["between"],
        total=decoded["total"],
        residual_share=decoded["residual_share"],
        n_fibers=decoded["n_fibers"],
        fiber_sizes=decoded["fiber_sizes"],
        singleton_share=singleton_share,
        max_within_fiber_spread=decoded["max_within_fiber_spread"],
        r_alg=decoded["r_alg"],
        binning_spec=decoded["binning_spec"],
        n=decoded["n"],
        n_outputs=decoded["n_outputs"],
        void=decoded["void"],
    )
    if not type_exact_equal(_fiber_residual_wire(record), wire):
        raise ValueError("FiberResidual round-trip mismatch")
    return record


def _score_quotient_from_mapping(value: Any) -> ScoreFiberQuotient:
    keys = (
        "schema_version", "state_digests", "support_order", "processor_identity", "score_dtype",
        "score_shape", "score_rows", "support_score_ordering_digest", "fiber_keys",
        "exact_fiber_membership", "score_closure_residual", "identity_schema_version",
        "identity_binding", "identity_binding_digest", "void", "quotient_digest",
    )
    wire = _exact_mapping(value, keys, name="ScoreFiberQuotient")
    if wire["void"] is not None or validate_score_fiber_quotient(wire):
        raise ValueError("P5-A requires one live exact score quotient")
    for name in ("state_digests", "support_order", "score_shape", "score_rows", "fiber_keys", "exact_fiber_membership"):
        if type(wire[name]) is not list:
            raise ValueError(f"ScoreFiberQuotient {name} wire mismatch")
    record = ScoreFiberQuotient(
        schema_version=wire["schema_version"],
        state_digests=tuple(wire["state_digests"]),
        support_order=tuple(wire["support_order"]),
        processor_identity=deepcopy(wire["processor_identity"]),
        score_dtype=wire["score_dtype"],
        score_shape=tuple(wire["score_shape"]),
        score_rows=tuple(deepcopy(wire["score_rows"])),
        support_score_ordering_digest=wire["support_score_ordering_digest"],
        fiber_keys=tuple(wire["fiber_keys"]),
        exact_fiber_membership=tuple(tuple(item) for item in wire["exact_fiber_membership"]),
        score_closure_residual=wire["score_closure_residual"],
        identity_schema_version=wire["identity_schema_version"],
        identity_binding=deepcopy(wire["identity_binding"]),
        identity_binding_digest=wire["identity_binding_digest"],
        quotient_digest=wire["quotient_digest"],
        void=None,
    )
    if not type_exact_equal(record.as_dict(), wire) or validate_score_fiber_quotient(record):
        raise ValueError("ScoreFiberQuotient round-trip mismatch")
    return record


def _first_seen_keys(signatures: Sequence[Any]) -> tuple[int, ...]:
    positions: dict[Any, int] = {}
    result: list[int] = []
    for signature in signatures:
        if signature not in positions:
            positions[signature] = len(positions)
        result.append(positions[signature])
    return tuple(result)


def _membership(keys: Sequence[int], population_order: Sequence[str]) -> tuple[tuple[str, ...], ...]:
    groups: dict[int, list[str]] = {}
    for key, population_id in zip(keys, population_order):
        groups.setdefault(key, []).append(population_id)
    return tuple(tuple(group) for group in groups.values())


def _float_bytes(value: float) -> str:
    return struct.pack("!d", value).hex()


def _float_from_bytes(value: str) -> float:
    if type(value) is not str or len(value) != 16:
        raise ValueError("float byte descriptor mismatch")
    try:
        result = struct.unpack("!d", bytes.fromhex(value))[0]
    except (ValueError, struct.error) as exc:
        raise ValueError("float byte descriptor mismatch") from exc
    if not math.isfinite(result):
        raise ValueError("future descriptor is nonfinite")
    if result == 0.0 and math.copysign(1.0, result) < 0.0:
        raise ValueError("future descriptor requires canonical positive zero")
    return result


def _coordinate_descriptor(value: Any) -> dict[str, Any]:
    if type(value) is np.float64:
        return {
            "kind": "ndarray_scalar",
            "dtype": value.dtype.str,
            "bytes_hex": value.tobytes().hex(),
        }
    if isinstance(value, np.generic):
        return {
            "kind": "ndarray_scalar",
            "dtype": value.dtype.str,
            "bytes_hex": value.tobytes().hex(),
        }
    if value is None:
        return {"kind": "null"}
    if type(value) is bool:
        return {"kind": "bool", "value": value}
    if type(value) is int:
        return {"kind": "int", "value": value}
    if type(value) is float:
        if not math.isfinite(value):
            raise ValueError("state coordinate contains nonfinite float")
        return {"kind": "built_in_float64", "bytes_hex": _float_bytes(value)}
    if type(value) is str:
        return {"kind": "string", "value": value}
    if type(value) is list:
        return {"kind": "list", "items": [_coordinate_descriptor(item) for item in value]}
    if type(value) is dict:
        if any(type(key) is not str for key in value):
            raise ValueError("state coordinate dict keys require built-in strings")
        return {
            "kind": "dict",
            "entries": [
                {"key": key, "value": _coordinate_descriptor(item)}
                for key, item in value.items()
            ],
        }
    if type(value) is np.ndarray:
        raise ValueError("state coordinate ndarray must be selected by an exact index")
    raise ValueError(f"state coordinate leaf type {type(value).__name__} is not admitted")


def _canonical_hex_bytes(value: Any, *, nbytes: int, path: str) -> bytes:
    if (
        type(value) is not str
        or len(value) != 2 * nbytes
        or any(character not in "0123456789abcdef" for character in value)
    ):
        raise ValueError(f"{path}: noncanonical byte descriptor")
    try:
        raw = bytes.fromhex(value)
    except ValueError as exc:
        raise ValueError(f"{path}: noncanonical byte descriptor") from exc
    if raw.hex() != value:
        raise ValueError(f"{path}: noncanonical byte descriptor")
    return raw


def _validate_coordinate_descriptor(value: Any, *, path: str) -> None:
    """Require exactly one recursively canonical descriptor emitted by `_coordinate_descriptor`."""
    if type(value) is not dict or type(value.get("kind")) is not str:
        raise ValueError(f"{path}: coordinate descriptor schema mismatch")
    kind = value["kind"]
    if kind == "null":
        if set(value) != {"kind"}:
            raise ValueError(f"{path}: null descriptor schema mismatch")
        return
    if kind == "bool":
        if set(value) != {"kind", "value"} or type(value["value"]) is not bool:
            raise ValueError(f"{path}: bool descriptor schema mismatch")
        return
    if kind == "int":
        if set(value) != {"kind", "value"} or type(value["value"]) is not int:
            raise ValueError(f"{path}: int descriptor schema mismatch")
        return
    if kind == "string":
        if set(value) != {"kind", "value"} or type(value["value"]) is not str:
            raise ValueError(f"{path}: string descriptor schema mismatch")
        return
    if kind == "built_in_float64":
        if set(value) != {"kind", "bytes_hex"}:
            raise ValueError(f"{path}: built-in-float descriptor schema mismatch")
        raw = _canonical_hex_bytes(value["bytes_hex"], nbytes=8, path=f"{path}.bytes_hex")
        exact = struct.unpack("!d", raw)[0]
        if not math.isfinite(exact) or _float_bytes(exact) != value["bytes_hex"]:
            raise ValueError(f"{path}: built-in-float descriptor is not canonical")
        return
    if kind == "ndarray_scalar":
        if (
            set(value) != {"kind", "dtype", "bytes_hex"}
            or type(value["dtype"]) is not str
        ):
            raise ValueError(f"{path}: ndarray-scalar descriptor schema mismatch")
        try:
            dtype = np.dtype(value["dtype"])
        except (TypeError, ValueError) as exc:
            raise ValueError(f"{path}: ndarray-scalar dtype mismatch") from exc
        if dtype.str != value["dtype"] or dtype.itemsize < 1:
            raise ValueError(f"{path}: ndarray-scalar dtype is not canonical")
        _canonical_hex_bytes(
            value["bytes_hex"], nbytes=dtype.itemsize, path=f"{path}.bytes_hex"
        )
        return
    if kind == "list":
        if set(value) != {"kind", "items"} or type(value["items"]) is not list:
            raise ValueError(f"{path}: list descriptor schema mismatch")
        for index, item in enumerate(value["items"]):
            _validate_coordinate_descriptor(item, path=f"{path}.items[{index}]")
        return
    if kind == "dict":
        if set(value) != {"kind", "entries"} or type(value["entries"]) is not list:
            raise ValueError(f"{path}: dict descriptor schema mismatch")
        keys: list[str] = []
        for index, entry in enumerate(value["entries"]):
            if (
                type(entry) is not dict
                or set(entry) != {"key", "value"}
                or type(entry["key"]) is not str
            ):
                raise ValueError(f"{path}.entries[{index}]: dict-entry schema mismatch")
            keys.append(entry["key"])
            _validate_coordinate_descriptor(
                entry["value"], path=f"{path}.entries[{index}].value"
            )
        if len(set(keys)) != len(keys):
            raise ValueError(f"{path}: duplicate dict descriptor key")
        return
    raise ValueError(f"{path}: unknown coordinate descriptor kind")


def _extract_path(root: Any, path: tuple[Mapping[str, Any], ...], *, state_root: str) -> Any:
    current = root
    for position, frozen_segment in enumerate(path):
        segment = _thaw(frozen_segment)
        tag, payload = next(iter(segment.items()))
        if tag == "field":
            if position != 0:
                raise ValueError("field segments are admitted only at the authenticated record root")
            if type(current) is CompletePolicyState:
                if payload not in _STATE_FIELDS:
                    raise ValueError("CompletePolicyState field is outside the semantic coordinate wire")
                current = current.semantic_dict()[payload]
            elif type(current) is PolicyTapeSlice:
                if state_root != "first_step.tape_slice" or payload not in _TAPE_SLICE_FIELDS:
                    raise ValueError("PolicyTapeSlice field is outside the admitted first-step wire")
                if payload == "uniforms":
                    current = current.uniforms
                else:
                    current = current.semantic_dict()[payload]
            else:
                raise ValueError("field segment does not target an authenticated record root")
        elif tag == "key":
            if type(current) is not dict or payload not in current:
                raise ValueError("key segment does not target an exact present built-in dict key")
            current = current[payload]
        elif tag == "index":
            if type(current) is list:
                if payload >= len(current):
                    raise ValueError("list index is out of range")
                current = current[payload]
            elif type(current) is np.ndarray:
                if current.ndim != 1 or payload >= current.shape[0]:
                    raise ValueError("ndarray index is out of range or not one-dimensional")
                current = current[payload]
            else:
                raise ValueError("index segment requires an exact list or ndarray")
        else:  # guarded by the spec constructor; retained as proof-by-poison defense.
            raise ValueError("unknown tagged path segment")
    return current


def _future_descriptor(challenge: FutureChallengeSpec, value: Any) -> dict[str, Any]:
    if type(value) is not float or not math.isfinite(value):
        raise ValueError("future leaf requires an exact finite built-in float")
    if value == 0.0 and math.copysign(1.0, value) < 0.0:
        raise ValueError("future leaf requires canonical positive zero")
    return {
        "challenge_id": challenge.challenge_id,
        "horizon": challenge.horizon,
        "dtype": "built_in_float64",
        "bytes_hex": _float_bytes(value),
    }


def _snapshot_descriptor_rows(value: Any, *, name: str, count: int) -> tuple[tuple[Mapping[str, Any], ...], ...]:
    if type(value) is not tuple or len(value) != count:
        raise ValueError(f"{name} row count/type mismatch")
    rows: list[tuple[Mapping[str, Any], ...]] = []
    for row_index, row in enumerate(value):
        if type(row) is not tuple:
            raise ValueError(f"{name}[{row_index}] requires an exact tuple")
        entries: list[Mapping[str, Any]] = []
        for item_index, item in enumerate(row):
            if type(item) is not dict:
                raise ValueError(f"{name}[{row_index}][{item_index}] requires an exact dict")
            entries.append(_snapshot(item, path=f"{name}[{row_index}][{item_index}]"))
        rows.append(tuple(entries))
    return tuple(rows)


def _residuals(base: FiberResidual, refined: FiberResidual) -> dict[str, Any]:
    return {
        "r_alg": {
            "score_membership": 0.0,
            "future_membership": 0.0,
            "projection_membership": 0.0,
            "refined_to_score_parent": 0.0,
            "base_fiber": _value_wire(base.r_alg),
            "refined_fiber": _value_wire(refined.r_alg),
        },
        "r_parent": 0.0,
        "r_identity": 0.0,
        "r_policy": 0.0,
        "r_time": 0.0,
        "r_native": {"NA": "pure_array_over_already_read_parents"},
        "r_endpoint": {"NA": "no_intervention"},
    }


@dataclass(frozen=True)
class ConstructedFutureQuotientCertificate:
    joins: tuple[TerminalPolicyJoinCertificate, ...]
    tapes: tuple[PolicyTape, ...]
    spec: PolicyStateProjectionSpec
    score_fiber_parent: ScoreFiberQuotient
    population_state_digests: tuple[str, ...]
    state_coordinate_descriptors: tuple[tuple[Mapping[str, Any], ...], ...]
    future_descriptors: tuple[tuple[Mapping[str, Any], ...], ...]
    future_values: np.ndarray
    score_keys: tuple[int, ...]
    score_membership: tuple[tuple[str, ...], ...]
    future_signatures: tuple[tuple[Mapping[str, Any], ...], ...]
    future_fiber_keys: tuple[int, ...]
    future_fiber_membership: tuple[tuple[str, ...], ...]
    projection_keys: tuple[int, ...]
    projection_membership: tuple[tuple[str, ...], ...]
    weights_descriptor: Mapping[str, Any]
    base_future_residual: FiberResidual
    refined_future_residual: FiberResidual
    expected_quotient_digest: str | None
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_FUTURE_SCHEMA_VERSION
    parent_digests: Mapping[str, Any] = field(init=False)
    residuals: Mapping[str, Any] = field(init=False)
    identity_binding_digest: str = field(init=False)
    void: Void | None = field(init=False)
    certificate_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if (
            type(self.identity_schema_version) is not str
            or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
            or type(self.schema_version) is not int
            or self.schema_version != CONSTRUCTED_FUTURE_SCHEMA_VERSION
        ):
            raise ValueError("constructed-future certificate schema mismatch")
        if type(self.spec) is not PolicyStateProjectionSpec:
            raise ValueError("constructed-future spec type mismatch")
        count = len(self.spec.population_order)
        if (
            type(self.joins) is not tuple
            or len(self.joins) != count
            or any(type(item) is not TerminalPolicyJoinCertificate for item in self.joins)
            or type(self.tapes) is not tuple
            or len(self.tapes) != count
            or any(type(item) is not PolicyTape for item in self.tapes)
        ):
            raise ValueError("constructed-future parent roster mismatch")
        joins = tuple(terminal_policy_join_from_mapping(deepcopy(item.as_dict())) for item in self.joins)
        tapes = tuple(PolicyTape.from_mapping(deepcopy(item.as_dict())) for item in self.tapes)
        spec = policy_state_projection_spec_from_mapping(deepcopy(self.spec.as_dict()))
        quotient = _score_quotient_from_mapping(deepcopy(self.score_fiber_parent.as_dict()))
        if quotient.schema_version != SCORE_FIBER_QUOTIENT_SCHEMA_VERSION:
            raise ValueError("constructed-future quotient schema mismatch")
        try:
            replay = _replay_constructed_future_materials(joins, tapes, spec)
        except Exception as exc:
            raise ValueError("constructed-future retained-parent replay mismatch") from exc
        if not type_exact_equal(quotient.as_dict(), replay.quotient.as_dict()):
            raise ValueError("constructed-future score parent is not derived from retained parents")
        if (
            type(self.population_state_digests) is not tuple
            or len(self.population_state_digests) != count
            or any(not _hex_digest(item) for item in self.population_state_digests)
            or len(set(self.population_state_digests)) != count
            or tuple(quotient.state_digests) != self.population_state_digests
            or replay.state_digests != self.population_state_digests
        ):
            raise ValueError("constructed-future population-state digest mismatch")
        coordinate_rows = _snapshot_descriptor_rows(
            self.state_coordinate_descriptors,
            name="state_coordinate_descriptors",
            count=count,
        )
        future_rows = _snapshot_descriptor_rows(
            self.future_descriptors,
            name="future_descriptors",
            count=count,
        )
        signatures = _snapshot_descriptor_rows(
            self.future_signatures,
            name="future_signatures",
            count=count,
        )
        if any(len(row) != len(spec.state_coordinates) for row in coordinate_rows):
            raise ValueError("state coordinate descriptor width mismatch")
        if any(len(row) != len(spec.future_challenges) for row in future_rows):
            raise ValueError("future descriptor width mismatch")
        if any(len(row) != len(spec.future_challenges) for row in signatures):
            raise ValueError("future signature width mismatch")
        for row_index, row in enumerate(coordinate_rows):
            for column, (entry, coordinate) in enumerate(zip(row, spec.state_coordinates)):
                wire = _thaw(entry)
                if (
                    type(wire) is not dict
                    or set(wire) != {"coordinate_id", "descriptor"}
                    or wire["coordinate_id"] != coordinate.coordinate_id
                    or type(wire["coordinate_id"]) is not str
                    or type(wire["descriptor"]) is not dict
                ):
                    raise ValueError("state coordinate descriptor schema/order mismatch")
                _validate_coordinate_descriptor(
                    wire["descriptor"],
                    path=f"state_coordinate_descriptors[{row_index}][{column}].descriptor",
                )
        if not _wire_equal(coordinate_rows, replay.coordinate_rows):
            raise ValueError("state coordinate descriptors do not replay from retained parents")
        future_values = _array_snapshot(self.future_values, dtype=np.dtype(np.float64), ndim=2)
        if future_values.shape != (count, len(spec.future_challenges)):
            raise ValueError("future value matrix shape mismatch")
        derived_signatures: list[tuple[dict[str, Any], ...]] = []
        for row_index, row in enumerate(future_rows):
            signature: list[dict[str, Any]] = []
            for column, (descriptor, challenge) in enumerate(zip(row, spec.future_challenges)):
                wire = _thaw(descriptor)
                expected_keys = {"challenge_id", "horizon", "dtype", "bytes_hex"}
                if type(wire) is not dict or set(wire) != expected_keys:
                    raise ValueError("future descriptor schema mismatch")
                if (
                    wire["challenge_id"] != challenge.challenge_id
                    or wire["horizon"] != challenge.horizon
                    or wire["dtype"] != "built_in_float64"
                ):
                    raise ValueError("future descriptor challenge mismatch")
                exact_value = _float_from_bytes(wire["bytes_hex"])
                if _float_bytes(float(future_values[row_index, column])) != wire["bytes_hex"]:
                    raise ValueError("future descriptor/value mismatch")
                if _float_bytes(exact_value) != wire["bytes_hex"]:
                    raise ValueError("future descriptor is not canonical")
                signature.append({
                    "challenge_id": challenge.challenge_id,
                    "bytes_hex": wire["bytes_hex"],
                })
            derived_signatures.append(tuple(signature))
        if not _wire_equal(tuple(derived_signatures), signatures):
            raise ValueError("future signature mismatch")
        if (
            not _wire_equal(future_rows, replay.future_rows)
            or not type_exact_equal(array_wire(future_values), array_wire(replay.future_values))
            or not _wire_equal(signatures, replay.signatures)
        ):
            raise ValueError("future descriptors/values do not replay from retained parents")
        integer_fields = (self.score_keys, self.future_fiber_keys, self.projection_keys)
        if any(
            type(values) is not tuple
            or len(values) != count
            or any(type(item) is not int or item < 0 for item in values)
            for values in integer_fields
        ):
            raise ValueError("constructed-future key wire mismatch")
        if (
            self.score_keys != tuple(quotient.fiber_keys)
            or self.score_keys != replay.score_keys
            or self.future_fiber_keys != replay.future_keys
            or self.projection_keys != replay.projection_keys
        ):
            raise ValueError("constructed-future score key mismatch")
        score_membership = _membership(self.score_keys, spec.population_order)
        future_membership = _membership(self.future_fiber_keys, spec.population_order)
        projection_membership = _membership(self.projection_keys, spec.population_order)
        if (
            self.score_membership != score_membership
            or self.future_fiber_membership != future_membership
            or self.projection_membership != projection_membership
            or score_membership != _membership(replay.score_keys, spec.population_order)
            or future_membership != _membership(replay.future_keys, spec.population_order)
            or projection_membership != _membership(replay.projection_keys, spec.population_order)
        ):
            raise ValueError("constructed-future membership mismatch")
        future_tokens = tuple(
            (score_key, tuple(
                (entry["challenge_id"], entry["bytes_hex"])
                for entry in row
            ))
            for score_key, row in zip(self.score_keys, derived_signatures)
        )
        expected_future_keys = _first_seen_keys(future_tokens)
        coordinate_tokens = tuple(
            (score_key, tuple(
                (entry["coordinate_id"], _digest("state_coordinate_descriptor", entry["descriptor"]))
                for entry in (_thaw(item) for item in row)
            ))
            for score_key, row in zip(self.score_keys, coordinate_rows)
        )
        expected_projection_keys = _first_seen_keys(coordinate_tokens)
        if self.future_fiber_keys != expected_future_keys or self.projection_keys != expected_projection_keys:
            raise ValueError("constructed-future exact key replay mismatch")
        if self.projection_keys != self.future_fiber_keys or projection_membership != future_membership:
            raise ValueError("constructed-future projection does not equal the unique future refinement")
        weights = _snapshot(self.weights_descriptor, path="constructed_future.weights_descriptor")
        if not _wire_equal(weights, {"kind": "unit_empirical", "weights": None}):
            raise ValueError("constructed-future weights must be exactly the unit empirical law")
        base = fiber_residual(
            np.asarray(self.score_keys, dtype=np.int64), future_values, binning=None, weights=None
        )
        refined = fiber_residual(
            np.asarray(self.future_fiber_keys, dtype=np.int64), future_values, binning=None, weights=None
        )
        if (
            type(self.base_future_residual) is not FiberResidual
            or type(self.refined_future_residual) is not FiberResidual
            or not type_exact_equal(_fiber_residual_wire(base), _fiber_residual_wire(self.base_future_residual))
            or not type_exact_equal(_fiber_residual_wire(refined), _fiber_residual_wire(self.refined_future_residual))
            or not type_exact_equal(_fiber_residual_wire(base), _fiber_residual_wire(replay.base))
            or not type_exact_equal(_fiber_residual_wire(refined), _fiber_residual_wire(replay.refined))
        ):
            raise ValueError("constructed-future residual replay mismatch")
        # Re-load the delegated records from their exact wires so every retained ndarray is
        # bytes-backed/read-only just like the policy parents and future matrix.
        base = _fiber_residual_from_mapping(_fiber_residual_wire(base))
        refined = _fiber_residual_from_mapping(_fiber_residual_wire(refined))
        payloads = _strict_json(_thaw(self.identity_payloads), path="constructed_future.identity_payloads")
        binding = _strict_json(_thaw(self.identity_binding), path="constructed_future.identity_binding")
        projection = constructed_future_identity_projection(joins, tapes, spec)
        canonical = canonical_identity_binding(payloads)
        if (
            tuple(payloads) != IDENTITY_MEMBERS
            or tuple(binding) != IDENTITY_MEMBERS
            or identity_binding_issues(
                binding, expected=canonical, identity_schema_version=self.identity_schema_version
            )
            or not type_exact_equal(payloads, projection)
            or not type_exact_equal(binding, canonical)
            or not _wire_equal(quotient.identity_binding, binding)
        ):
            raise ValueError("constructed-future identity mismatch")
        if self.expected_quotient_digest is not None and (
            not _hex_digest(self.expected_quotient_digest)
            or self.expected_quotient_digest != quotient.quotient_digest
        ):
            raise ValueError("constructed-future expected quotient digest mismatch")
        parents = {
            "spec": spec.spec_digest,
            "joins": [item.certificate_digest for item in joins],
            "tapes": [item.record_digest for item in tapes],
            "score_quotient": quotient.quotient_digest,
        }
        residuals = _residuals(base, refined)
        object.__setattr__(self, "joins", joins)
        object.__setattr__(self, "tapes", tapes)
        object.__setattr__(self, "spec", spec)
        object.__setattr__(self, "score_fiber_parent", quotient)
        object.__setattr__(self, "state_coordinate_descriptors", coordinate_rows)
        object.__setattr__(self, "future_descriptors", future_rows)
        object.__setattr__(self, "future_signatures", signatures)
        object.__setattr__(self, "future_values", future_values)
        object.__setattr__(self, "weights_descriptor", weights)
        object.__setattr__(self, "base_future_residual", base)
        object.__setattr__(self, "refined_future_residual", refined)
        object.__setattr__(self, "identity_payloads", _freeze(payloads))
        object.__setattr__(self, "identity_binding", _freeze(binding))
        object.__setattr__(self, "parent_digests", _freeze(parents))
        object.__setattr__(self, "residuals", _freeze(residuals))
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(binding))
        object.__setattr__(self, "void", refined.void)
        object.__setattr__(self, "certificate_digest", _digest(
            "constructed_future_quotient_certificate", self.semantic_dict()
        ))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "joins": [item.as_dict() for item in self.joins],
            "tapes": [item.as_dict() for item in self.tapes],
            "spec": self.spec.as_dict(),
            "score_fiber_parent": self.score_fiber_parent.as_dict(),
            "population_state_digests": list(self.population_state_digests),
            "state_coordinate_descriptors": [
                [_thaw(item) for item in row] for row in self.state_coordinate_descriptors
            ],
            "future_descriptors": [
                [_thaw(item) for item in row] for row in self.future_descriptors
            ],
            "future_values": array_wire(self.future_values),
            "score_keys": list(self.score_keys),
            "score_membership": [list(group) for group in self.score_membership],
            "future_signatures": [
                [_thaw(item) for item in row] for row in self.future_signatures
            ],
            "future_fiber_keys": list(self.future_fiber_keys),
            "future_fiber_membership": [list(group) for group in self.future_fiber_membership],
            "projection_keys": list(self.projection_keys),
            "projection_membership": [list(group) for group in self.projection_membership],
            "weights_descriptor": _thaw(self.weights_descriptor),
            "base_future_residual": _fiber_residual_wire(self.base_future_residual),
            "refined_future_residual": _fiber_residual_wire(self.refined_future_residual),
            "expected_quotient_digest": self.expected_quotient_digest,
            "identity_payloads": _thaw(self.identity_payloads),
            "identity_binding": _thaw(self.identity_binding),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
            "parent_digests": _thaw(self.parent_digests),
            "residuals": _thaw(self.residuals),
            "identity_binding_digest": self.identity_binding_digest,
            "void": None if self.void is None else _void_wire(self.void),
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "certificate_digest": self.certificate_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedFutureQuotientCertificate":
        return constructed_future_quotient_certificate_from_mapping(value)


def constructed_future_quotient_certificate_from_mapping(
    value: Any,
) -> ConstructedFutureQuotientCertificate:
    keys = (
        "joins", "tapes", "spec", "score_fiber_parent", "population_state_digests",
        "state_coordinate_descriptors", "future_descriptors", "future_values", "score_keys",
        "score_membership", "future_signatures", "future_fiber_keys", "future_fiber_membership",
        "projection_keys", "projection_membership", "weights_descriptor", "base_future_residual",
        "refined_future_residual", "expected_quotient_digest", "identity_payloads",
        "identity_binding", "identity_schema_version", "schema_version", "parent_digests",
        "residuals", "identity_binding_digest", "void", "certificate_digest",
    )
    wire = _exact_mapping(value, keys, name="ConstructedFutureQuotientCertificate")
    tuple_fields = (
        "joins", "tapes", "population_state_digests", "state_coordinate_descriptors",
        "future_descriptors", "score_keys", "score_membership", "future_signatures",
        "future_fiber_keys", "future_fiber_membership", "projection_keys", "projection_membership",
    )
    if any(type(wire[name]) is not list for name in tuple_fields):
        raise ValueError("ConstructedFutureQuotientCertificate tuple wire mismatch")
    record = ConstructedFutureQuotientCertificate(
        joins=tuple(terminal_policy_join_from_mapping(item) for item in wire["joins"]),
        tapes=tuple(PolicyTape.from_mapping(item) for item in wire["tapes"]),
        spec=policy_state_projection_spec_from_mapping(wire["spec"]),
        score_fiber_parent=_score_quotient_from_mapping(wire["score_fiber_parent"]),
        population_state_digests=tuple(wire["population_state_digests"]),
        state_coordinate_descriptors=tuple(
            tuple(item for item in row) for row in wire["state_coordinate_descriptors"]
        ),
        future_descriptors=tuple(
            tuple(item for item in row) for row in wire["future_descriptors"]
        ),
        future_values=array_from_wire(wire["future_values"], dtype=np.float64, ndim=2),
        score_keys=tuple(wire["score_keys"]),
        score_membership=tuple(tuple(group) for group in wire["score_membership"]),
        future_signatures=tuple(tuple(item for item in row) for row in wire["future_signatures"]),
        future_fiber_keys=tuple(wire["future_fiber_keys"]),
        future_fiber_membership=tuple(tuple(group) for group in wire["future_fiber_membership"]),
        projection_keys=tuple(wire["projection_keys"]),
        projection_membership=tuple(tuple(group) for group in wire["projection_membership"]),
        weights_descriptor=wire["weights_descriptor"],
        base_future_residual=_fiber_residual_from_mapping(wire["base_future_residual"]),
        refined_future_residual=_fiber_residual_from_mapping(wire["refined_future_residual"]),
        expected_quotient_digest=wire["expected_quotient_digest"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedFutureQuotientCertificate digest/wire mismatch")
    return record


def _refusal(
    reason: str,
    stage: str,
    detail: Mapping[str, Any],
    *,
    program_digest: Any,
    identity_payloads: Any,
    identity_binding: Any,
) -> PolicyRefusal:
    return pre_binding_refusal(
        reason,
        f"{_STAGE}.{stage}",
        _strict_json(dict(detail), path="constructed_future.refusal.detail"),
        attempted_identity_payloads=identity_payloads,
        attempted_identity_binding=identity_binding,
        program_digest=program_digest if _hex_digest(program_digest) else None,
    )


def _parent_refusal_reason(issues: Sequence[str], *, join: bool) -> str:
    if any("IDENTITY" in issue for issue in issues):
        return "identity_binding_mismatch"
    return "terminal_parent_mismatch" if join else "policy_parent_mismatch"


def _population_state_digest(
    population_id: str,
    join: TerminalPolicyJoinCertificate,
    tape: PolicyTape,
) -> str:
    return _digest("constructed_future_population_state", {
        "population_id": population_id,
        "pre_state_digest": join.step.pre_state.state_digest,
        "first_step_tape_digest": join.step.tape_slice.tape_digest,
        "join_digest": join.certificate_digest,
        "tape_digest": tape.record_digest,
    })


@dataclass(frozen=True)
class _ConstructedFutureReplay:
    state_digests: tuple[str, ...]
    quotient: ScoreFiberQuotient
    coordinate_rows: tuple[tuple[Mapping[str, Any], ...], ...]
    future_rows: tuple[tuple[Mapping[str, Any], ...], ...]
    future_values: np.ndarray
    signatures: tuple[tuple[Mapping[str, Any], ...], ...]
    score_keys: tuple[int, ...]
    future_keys: tuple[int, ...]
    projection_keys: tuple[int, ...]
    base: FiberResidual
    refined: FiberResidual


def _replay_constructed_future_materials(
    joins: tuple[TerminalPolicyJoinCertificate, ...],
    tapes: tuple[PolicyTape, ...],
    spec: PolicyStateProjectionSpec,
) -> _ConstructedFutureReplay:
    """Re-derive every certificate-owned material from retained exact P4/P2 parents."""
    count = len(spec.population_order)
    if (
        type(joins) is not tuple
        or len(joins) != count
        or any(type(item) is not TerminalPolicyJoinCertificate for item in joins)
        or type(tapes) is not tuple
        or len(tapes) != count
        or any(type(item) is not PolicyTape for item in tapes)
    ):
        raise ValueError("constructed-future replay parent roster mismatch")

    expected_join_bindings = tuple(_thaw(item) for item in spec.expected_join_identity_bindings)
    expected_tape_bindings = tuple(_thaw(item) for item in spec.expected_tape_identity_bindings)
    if (
        spec.expected_join_digests != tuple(item.certificate_digest for item in joins)
        or spec.expected_tape_digests != tuple(item.record_digest for item in tapes)
        or any(not _wire_equal(binding, item.identity_binding) for binding, item in zip(
            expected_join_bindings, joins
        ))
        or any(not _wire_equal(binding, item.identity_binding) for binding, item in zip(
            expected_tape_bindings, tapes
        ))
    ):
        raise ValueError("constructed-future replay detached parent mismatch")

    for index, join in enumerate(joins):
        issues = validate_terminal_policy_join(
            join,
            expected_terminal_program_digest=join.terminal.program.program_digest,
            expected_terminal_identity_binding=_thaw(join.terminal.identity_binding),
            expected_terminal_certificate_digest=join.terminal.certificate_digest,
            expected_policy_program_digest=join.step.program.program_record_digest,
            expected_step_identity_binding=_thaw(join.step.identity_binding),
            expected_step_digest=join.step.record_digest,
            expected_spec_digest=join.spec.spec_digest,
            expected_rollout_digest=join.rollout.snapshot_digest,
            expected_identity_binding=expected_join_bindings[index],
            expected_certificate_digest=spec.expected_join_digests[index],
        )
        if issues:
            raise ValueError("constructed-future replay P4 parent mismatch")
    for index, tape in enumerate(tapes):
        issues = validate_policy_tape(
            tape,
            expected_program_digest=tape.program_digest,
            expected_source_digest=tape.source.source_digest,
            expected_schedule_digest=tape.schedule.schedule_digest,
            expected_resolution_digest=tape.resolution.resolution_digest,
            expected_step_identity_bindings=tuple(
                _thaw(item) for item in tape.expected_step_identity_bindings
            ),
            expected_step_digests=tape.expected_step_digests,
            expected_identity_binding=expected_tape_bindings[index],
            expected_record_digest=spec.expected_tape_digests[index],
        )
        if issues:
            raise ValueError("constructed-future replay P2 parent mismatch")

    first = joins[0]
    common_program_wire = first.step.program.as_dict()
    actual_candidate_order = _policy_wires(first.step.program.candidate_order)
    actual_support_order = _policy_wires(first.step.processor.support)
    actual_processor = _processor_contract(first)
    actual_mapping = _terminal_mapping(first)
    actual_rollout = _rollout_contract(first)
    actual_branch = _branch_family(first)
    actual_numerical = first.step.program.semantic_dict()["numerical_environment"]
    common_ok = (
        first.step.program.program_record_digest == spec.program_digest
        and _wire_equal(actual_candidate_order, [_thaw(item) for item in spec.candidate_order])
        and _wire_equal(actual_support_order, [_thaw(item) for item in spec.support_order])
        and _wire_equal(actual_processor, spec.processor_contract)
        and first.step.selection.selector == spec.selector
        and _wire_equal(actual_mapping, spec.terminal_mapping)
        and _wire_equal(actual_rollout, spec.rollout_contract)
        and _wire_equal(actual_branch, spec.branch_family)
        and _wire_equal(actual_numerical, spec.numerical_environment)
    )
    for join in joins:
        common_ok = common_ok and (
            _wire_equal(join.step.program.as_dict(), common_program_wire)
            and _wire_equal(_policy_wires(join.step.program.candidate_order), actual_candidate_order)
            and _wire_equal(_policy_wires(join.step.processor.support), actual_support_order)
            and _wire_equal(_processor_contract(join), actual_processor)
            and join.step.selection.selector == spec.selector
            and _wire_equal(_terminal_mapping(join), actual_mapping)
            and _wire_equal(_rollout_contract(join), actual_rollout)
            and _wire_equal(_branch_family(join), actual_branch)
        )
    for tape in tapes:
        common_ok = common_ok and all(
            _wire_equal(step.program.as_dict(), common_program_wire) for step in tape.steps
        )
    if not common_ok:
        raise ValueError("constructed-future replay common-domain mismatch")

    projection = constructed_future_identity_projection(joins, tapes, spec)
    population_binding = canonical_identity_binding(projection)
    state_digests = tuple(
        _population_state_digest(population_id, join, tape)
        for population_id, join, tape in zip(spec.population_order, joins, tapes)
    )
    score_matrix = np.stack([join.step.processor.centered_scores for join in joins], axis=0)
    support_keys = tuple(
        manifest_digest({"policy_id": _thaw(item)}) for item in spec.support_order
    )
    processor_identity = {
        "processor": _thaw(spec.processor_contract),
        "selector": spec.selector,
    }
    quotient = exact_score_quotient(
        score_matrix,
        state_digests=state_digests,
        support_orders=(support_keys,) * count,
        processor_identities=(processor_identity,) * count,
        identity_bindings=(population_binding,) * count,
        identity_schema_versions=(IDENTITY_SCHEMA_VERSION,) * count,
    )
    quotient_issues = validate_score_fiber_quotient(quotient)
    if quotient.void is not None or quotient_issues:
        raise ValueError("constructed-future replay score-parent mismatch")

    for join, tape in zip(joins, tapes):
        if not (
            len(tape.steps) == spec.horizon
            and tape.trajectory_disposition != "RIGHT_CENSORED"
            and _wire_equal(join.step.as_dict(), tape.steps[0].as_dict())
            and _wire_equal(join.step.pre_state.as_dict(), tape.initial_state.as_dict())
            and all(challenge.horizon == len(tape.steps) for challenge in spec.future_challenges)
        ):
            raise ValueError("constructed-future replay time-alignment mismatch")

    coordinate_rows: list[tuple[Mapping[str, Any], ...]] = []
    future_rows: list[tuple[Mapping[str, Any], ...]] = []
    future_value_rows: list[list[float]] = []
    signatures: list[tuple[Mapping[str, Any], ...]] = []
    for join, tape in zip(joins, tapes):
        coordinates: list[Mapping[str, Any]] = []
        for coordinate in spec.state_coordinates:
            root = join.step.pre_state if coordinate.root == "pre_state" else join.step.tape_slice
            leaf = _extract_path(root, coordinate.path, state_root=coordinate.root)
            descriptor = _coordinate_descriptor(leaf)
            _validate_coordinate_descriptor(
                descriptor, path=f"replay.state_coordinate.{coordinate.coordinate_id}"
            )
            coordinates.append({
                "coordinate_id": coordinate.coordinate_id,
                "descriptor": descriptor,
            })
        coordinate_rows.append(tuple(coordinates))

        descriptors: list[Mapping[str, Any]] = []
        values: list[float] = []
        signature: list[Mapping[str, Any]] = []
        for challenge in spec.future_challenges:
            leaf = _extract_path(tape.final_state, challenge.path, state_root=challenge.root)
            descriptor = _future_descriptor(challenge, leaf)
            descriptors.append(descriptor)
            values.append(leaf)
            signature.append({
                "challenge_id": challenge.challenge_id,
                "bytes_hex": descriptor["bytes_hex"],
            })
        future_rows.append(tuple(descriptors))
        future_value_rows.append(values)
        signatures.append(tuple(signature))

    future_values = np.asarray(future_value_rows, dtype=np.float64, order="C")
    score_keys = tuple(int(item) for item in quotient.fiber_keys)
    future_keys = _first_seen_keys(tuple(
        (score_key, tuple((item["challenge_id"], item["bytes_hex"]) for item in row))
        for score_key, row in zip(score_keys, signatures)
    ))
    projection_keys = _first_seen_keys(tuple(
        (score_key, tuple(
            (entry["coordinate_id"], _digest("state_coordinate_descriptor", entry["descriptor"]))
            for entry in row
        ))
        for score_key, row in zip(score_keys, coordinate_rows)
    ))
    if projection_keys != future_keys:
        raise ValueError("constructed-future replay projection mismatch")
    base = fiber_residual(
        np.asarray(score_keys, dtype=np.int64), future_values, binning=None, weights=None
    )
    refined = fiber_residual(
        np.asarray(future_keys, dtype=np.int64), future_values, binning=None, weights=None
    )
    return _ConstructedFutureReplay(
        state_digests=state_digests,
        quotient=quotient,
        coordinate_rows=tuple(coordinate_rows),
        future_rows=tuple(future_rows),
        future_values=future_values,
        signatures=tuple(signatures),
        score_keys=score_keys,
        future_keys=future_keys,
        projection_keys=projection_keys,
        base=base,
        refined=refined,
    )


def compile_constructed_future_quotient(
    joins: tuple[TerminalPolicyJoinCertificate, ...],
    tapes: tuple[PolicyTape, ...],
    spec: PolicyStateProjectionSpec,
    *,
    expected_spec_digest: str,
    expected_join_digests: tuple[str, ...],
    expected_join_identity_bindings: tuple[Mapping[str, Any], ...],
    expected_tape_digests: tuple[str, ...],
    expected_tape_identity_bindings: tuple[Mapping[str, Any], ...],
    identity_payloads: Mapping[str, Any],
    expected_identity_binding: Mapping[str, Any],
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
    expected_quotient_digest: str | None = None,
    expected_certificate_digest: str | None = None,
) -> ConstructedFutureQuotientCertificate | PolicyRefusal:
    """Compile the exact finite P5-A quotient from already-read P4/P2 parents."""
    program_digest = spec.program_digest if type(spec) is PolicyStateProjectionSpec else None
    # 1. Exact record/schema/raw-wire types.
    if (
        type(joins) is not tuple
        or type(tapes) is not tuple
        or type(spec) is not PolicyStateProjectionSpec
        or any(type(item) is not TerminalPolicyJoinCertificate for item in joins)
        or any(type(item) is not PolicyTape for item in tapes)
        or type(expected_join_digests) is not tuple
        or type(expected_join_identity_bindings) is not tuple
        or any(type(item) is not dict for item in expected_join_identity_bindings)
        or type(expected_tape_digests) is not tuple
        or type(expected_tape_identity_bindings) is not tuple
        or any(type(item) is not dict for item in expected_tape_identity_bindings)
        or type(identity_payloads) is not dict
        or type(expected_identity_binding) is not dict
    ):
        return _refusal(
            "strict_wire_mismatch", "record",
            {"issue": "EXACT_RECORD_TYPE"},
            program_digest=program_digest,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    try:
        spec_clone = policy_state_projection_spec_from_mapping(deepcopy(spec.as_dict()))
        join_clones = tuple(
            terminal_policy_join_from_mapping(deepcopy(item.as_dict())) for item in joins
        )
        tape_clones = tuple(PolicyTape.from_mapping(deepcopy(item.as_dict())) for item in tapes)
    except Exception as exc:
        return _refusal(
            "strict_wire_mismatch", "record",
            {"error": type(exc).__name__},
            program_digest=program_digest,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    count = len(spec_clone.population_order)
    if len(join_clones) != count or len(tape_clones) != count:
        return _refusal(
            "physical_roster_mismatch", "record",
            {"population": count, "joins": len(join_clones), "tapes": len(tape_clones)},
            program_digest=program_digest,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )

    # 2. Detached pins.  The spec binds the same pins but never stores an expected self digest.
    detached_match = (
        _hex_digest(expected_spec_digest)
        and expected_spec_digest == spec_clone.spec_digest
        and expected_join_digests == spec_clone.expected_join_digests
        and expected_tape_digests == spec_clone.expected_tape_digests
        and len(expected_join_identity_bindings) == count
        and len(expected_tape_identity_bindings) == count
        and all(_wire_equal(a, b) for a, b in zip(
            expected_join_identity_bindings, spec_clone.expected_join_identity_bindings
        ))
        and all(_wire_equal(a, b) for a, b in zip(
            expected_tape_identity_bindings, spec_clone.expected_tape_identity_bindings
        ))
        and expected_join_digests == tuple(item.certificate_digest for item in join_clones)
        and expected_tape_digests == tuple(item.record_digest for item in tape_clones)
        and all(_wire_equal(binding, item.identity_binding) for binding, item in zip(
            expected_join_identity_bindings, join_clones
        ))
        and all(_wire_equal(binding, item.identity_binding) for binding, item in zip(
            expected_tape_identity_bindings, tape_clones
        ))
    )
    if not detached_match:
        return _refusal(
            "parent_digest_mismatch", "detached_pins", {},
            program_digest=program_digest,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )

    # 3. Deep P4/P2 replay under every direct and outer parent pin.
    for index, join in enumerate(join_clones):
        issues = validate_terminal_policy_join(
            join,
            expected_terminal_program_digest=join.terminal.program.program_digest,
            expected_terminal_identity_binding=_thaw(join.terminal.identity_binding),
            expected_terminal_certificate_digest=join.terminal.certificate_digest,
            expected_policy_program_digest=join.step.program.program_record_digest,
            expected_step_identity_binding=_thaw(join.step.identity_binding),
            expected_step_digest=join.step.record_digest,
            expected_spec_digest=join.spec.spec_digest,
            expected_rollout_digest=join.rollout.snapshot_digest,
            expected_identity_binding=_thaw(expected_join_identity_bindings[index]),
            expected_certificate_digest=expected_join_digests[index],
        )
        if issues:
            return _refusal(
                _parent_refusal_reason(issues, join=True), "join_replay",
                {"row": index, "issues": list(issues)},
                program_digest=program_digest,
                identity_payloads=identity_payloads,
                identity_binding=expected_identity_binding,
            )
    for index, tape in enumerate(tape_clones):
        issues = validate_policy_tape(
            tape,
            expected_program_digest=tape.program_digest,
            expected_source_digest=tape.source.source_digest,
            expected_schedule_digest=tape.schedule.schedule_digest,
            expected_resolution_digest=tape.resolution.resolution_digest,
            expected_step_identity_bindings=tuple(_thaw(item) for item in tape.expected_step_identity_bindings),
            expected_step_digests=tape.expected_step_digests,
            expected_identity_binding=_thaw(expected_tape_identity_bindings[index]),
            expected_record_digest=expected_tape_digests[index],
        )
        if issues:
            return _refusal(
                _parent_refusal_reason(issues, join=False), "tape_replay",
                {"row": index, "issues": list(issues)},
                program_digest=program_digest,
                identity_payloads=identity_payloads,
                identity_binding=expected_identity_binding,
            )

    # 4. Common finite policy domain.
    first = join_clones[0]
    common_program_wire = first.step.program.as_dict()
    actual_candidate_order = _policy_wires(first.step.program.candidate_order)
    actual_support_order = _policy_wires(first.step.processor.support)
    actual_processor = _processor_contract(first)
    actual_mapping = _terminal_mapping(first)
    actual_rollout = _rollout_contract(first)
    actual_branch = _branch_family(first)
    actual_numerical = first.step.program.semantic_dict()["numerical_environment"]
    common_ok = (
        first.step.program.program_record_digest == spec_clone.program_digest
        and _wire_equal(actual_candidate_order, [_thaw(item) for item in spec_clone.candidate_order])
        and _wire_equal(actual_support_order, [_thaw(item) for item in spec_clone.support_order])
        and _wire_equal(actual_processor, spec_clone.processor_contract)
        and first.step.selection.selector == spec_clone.selector
        and _wire_equal(actual_mapping, spec_clone.terminal_mapping)
        and _wire_equal(actual_rollout, spec_clone.rollout_contract)
        and _wire_equal(actual_branch, spec_clone.branch_family)
        and _wire_equal(actual_numerical, spec_clone.numerical_environment)
    )
    for join in join_clones:
        common_ok = common_ok and (
            _wire_equal(join.step.program.as_dict(), common_program_wire)
            and _wire_equal(_policy_wires(join.step.program.candidate_order), actual_candidate_order)
            and _wire_equal(_policy_wires(join.step.processor.support), actual_support_order)
            and _wire_equal(_processor_contract(join), actual_processor)
            and join.step.selection.selector == spec_clone.selector
            and _wire_equal(_terminal_mapping(join), actual_mapping)
            and _wire_equal(_rollout_contract(join), actual_rollout)
            and _wire_equal(_branch_family(join), actual_branch)
        )
    for tape in tape_clones:
        common_ok = common_ok and all(
            _wire_equal(step.program.as_dict(), common_program_wire) for step in tape.steps
        )
    if not common_ok:
        return _refusal(
            "program_contract_mismatch", "common_domain", {},
            program_digest=program_digest,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )

    # 5. Exact score parent.  Row digests bind the unique declared population unit, including the
    # authenticated first tape slice, so repeated physical prestates under different planted tapes
    # remain distinct population rows without changing score equality.
    try:
        projection = constructed_future_identity_projection(join_clones, tape_clones, spec_clone)
        population_binding = canonical_identity_binding(projection)
        state_digests = tuple(
            _population_state_digest(population_id, join, tape)
            for population_id, join, tape in zip(
                spec_clone.population_order, join_clones, tape_clones
            )
        )
        score_matrix = np.stack(
            [join.step.processor.centered_scores for join in join_clones], axis=0
        )
        support_keys = tuple(
            manifest_digest({"policy_id": _thaw(item)}) for item in spec_clone.support_order
        )
        processor_identity = {
            "processor": _thaw(spec_clone.processor_contract),
            "selector": spec_clone.selector,
        }
        quotient = exact_score_quotient(
            score_matrix,
            state_digests=state_digests,
            support_orders=(support_keys,) * count,
            processor_identities=(processor_identity,) * count,
            identity_bindings=(population_binding,) * count,
            identity_schema_versions=(IDENTITY_SCHEMA_VERSION,) * count,
        )
    except Exception as exc:
        return _refusal(
            "score_contract_mismatch", "score_parent",
            {"error": type(exc).__name__},
            program_digest=program_digest,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    quotient_issues = validate_score_fiber_quotient(quotient)
    if quotient.void is not None or quotient_issues:
        return _refusal(
            "score_contract_mismatch", "score_parent",
            {"issues": list(quotient_issues), "void": type(quotient.void).__name__ if quotient.void is not None else None},
            program_digest=program_digest,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )

    # 6. Join/tape/time alignment.  No right-censored chamber is a completed future.
    for index, (join, tape) in enumerate(zip(join_clones, tape_clones)):
        aligned = (
            len(tape.steps) == spec_clone.horizon
            and tape.trajectory_disposition != "RIGHT_CENSORED"
            and _wire_equal(join.step.as_dict(), tape.steps[0].as_dict())
            and _wire_equal(join.step.pre_state.as_dict(), tape.initial_state.as_dict())
            and all(challenge.horizon == len(tape.steps) for challenge in spec_clone.future_challenges)
        )
        if not aligned:
            return _refusal(
                "trajectory_discontinuity", "time_alignment", {"row": index},
                program_digest=program_digest,
                identity_payloads=identity_payloads,
                identity_binding=expected_identity_binding,
            )

    # 7. Exact coordinate/future extraction, k_* equality, and delegated residual replay.
    try:
        coordinate_rows: list[tuple[dict[str, Any], ...]] = []
        future_rows: list[tuple[dict[str, Any], ...]] = []
        future_values_rows: list[list[float]] = []
        signatures: list[tuple[dict[str, Any], ...]] = []
        for join, tape in zip(join_clones, tape_clones):
            coordinates: list[dict[str, Any]] = []
            for coordinate in spec_clone.state_coordinates:
                root = join.step.pre_state if coordinate.root == "pre_state" else join.step.tape_slice
                leaf = _extract_path(root, coordinate.path, state_root=coordinate.root)
                coordinates.append({
                    "coordinate_id": coordinate.coordinate_id,
                    "descriptor": _coordinate_descriptor(leaf),
                })
            coordinate_rows.append(tuple(coordinates))
            descriptors: list[dict[str, Any]] = []
            values: list[float] = []
            signature: list[dict[str, Any]] = []
            for challenge in spec_clone.future_challenges:
                leaf = _extract_path(tape.final_state, challenge.path, state_root=challenge.root)
                descriptor = _future_descriptor(challenge, leaf)
                descriptors.append(descriptor)
                values.append(leaf)
                signature.append({
                    "challenge_id": challenge.challenge_id,
                    "bytes_hex": descriptor["bytes_hex"],
                })
            future_rows.append(tuple(descriptors))
            future_values_rows.append(values)
            signatures.append(tuple(signature))
        future_values = np.asarray(future_values_rows, dtype=np.float64, order="C")
        score_keys = tuple(int(item) for item in quotient.fiber_keys)
        future_keys = _first_seen_keys(tuple(
            (score_key, tuple((item["challenge_id"], item["bytes_hex"]) for item in row))
            for score_key, row in zip(score_keys, signatures)
        ))
        projection_keys = _first_seen_keys(tuple(
            (score_key, tuple(
                (entry["coordinate_id"], _digest("state_coordinate_descriptor", entry["descriptor"]))
                for entry in row
            ))
            for score_key, row in zip(score_keys, coordinate_rows)
        ))
        if projection_keys != future_keys:
            return _refusal(
                "projection_contract_mismatch", "future_refinement",
                {"issue": "MERGE_OR_EXTRA_SPLIT"},
                program_digest=program_digest,
                identity_payloads=identity_payloads,
                identity_binding=expected_identity_binding,
            )
        base = fiber_residual(
            np.asarray(score_keys, dtype=np.int64), future_values, binning=None, weights=None
        )
        refined = fiber_residual(
            np.asarray(future_keys, dtype=np.int64), future_values, binning=None, weights=None
        )
    except Exception as exc:
        return _refusal(
            "projection_contract_mismatch", "extraction",
            {"error": type(exc).__name__},
            program_digest=program_digest,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )

    # 8. All-nine population identity.  Child identities are retained, not forced equal.
    if type(identity_schema_version) is not str or identity_schema_version != IDENTITY_SCHEMA_VERSION:
        return _refusal(
            "identity_schema_mismatch", "identity",
            {"expected": IDENTITY_SCHEMA_VERSION},
            program_digest=program_digest,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    try:
        payloads = _strict_json(identity_payloads, path="constructed_future.identity_payloads")
        binding = _strict_json(expected_identity_binding, path="constructed_future.identity_binding")
        canonical = canonical_identity_binding(payloads)
    except Exception as exc:
        return _refusal(
            "invalid_identity_binding", "identity", {"error": type(exc).__name__},
            program_digest=program_digest,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    if tuple(payloads) != IDENTITY_MEMBERS or tuple(binding) != IDENTITY_MEMBERS:
        return _refusal(
            "identity_member_set_mismatch", "identity", {},
            program_digest=program_digest,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    if (
        identity_binding_issues(binding, expected=canonical, identity_schema_version=identity_schema_version)
        or not type_exact_equal(payloads, projection)
        or not type_exact_equal(binding, canonical)
        or not type_exact_equal(binding, population_binding)
    ):
        return _refusal(
            "identity_binding_mismatch", "identity", {},
            program_digest=program_digest,
            identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )

    # 9. Outer quotient/certificate pins are checked only after the complete semantic replay.
    if expected_quotient_digest is not None and (
        not _hex_digest(expected_quotient_digest) or expected_quotient_digest != quotient.quotient_digest
    ):
        return post_binding_refusal(
            "parent_digest_mismatch", f"{_STAGE}.outer_quotient_pin", {},
            program_digest=spec_clone.program_digest, identity_binding=binding,
        )
    try:
        certificate = ConstructedFutureQuotientCertificate(
            joins=join_clones,
            tapes=tape_clones,
            spec=spec_clone,
            score_fiber_parent=quotient,
            population_state_digests=state_digests,
            state_coordinate_descriptors=tuple(coordinate_rows),
            future_descriptors=tuple(future_rows),
            future_values=future_values,
            score_keys=score_keys,
            score_membership=_membership(score_keys, spec_clone.population_order),
            future_signatures=tuple(signatures),
            future_fiber_keys=future_keys,
            future_fiber_membership=_membership(future_keys, spec_clone.population_order),
            projection_keys=projection_keys,
            projection_membership=_membership(projection_keys, spec_clone.population_order),
            weights_descriptor={"kind": "unit_empirical", "weights": None},
            base_future_residual=base,
            refined_future_residual=refined,
            expected_quotient_digest=expected_quotient_digest,
            identity_payloads=payloads,
            identity_binding=binding,
            identity_schema_version=identity_schema_version,
        )
    except Exception as exc:
        return post_binding_refusal(
            "parent_recovery_mismatch", f"{_STAGE}.certificate",
            {"error": type(exc).__name__},
            program_digest=spec_clone.program_digest, identity_binding=binding,
        )
    if expected_certificate_digest is not None and (
        not _hex_digest(expected_certificate_digest)
        or expected_certificate_digest != certificate.certificate_digest
    ):
        return post_binding_refusal(
            "record_digest_mismatch", f"{_STAGE}.certificate_pin", {},
            program_digest=spec_clone.program_digest, identity_binding=binding,
        )
    return certificate


def validate_constructed_future_quotient(
    certificate: ConstructedFutureQuotientCertificate,
    *,
    expected_spec_digest: str,
    expected_join_digests: tuple[str, ...],
    expected_join_identity_bindings: tuple[Mapping[str, Any], ...],
    expected_tape_digests: tuple[str, ...],
    expected_tape_identity_bindings: tuple[Mapping[str, Any], ...],
    expected_identity_binding: Mapping[str, Any],
    expected_quotient_digest: str | None = None,
    expected_certificate_digest: str | None = None,
) -> tuple[str, ...]:
    """Deeply recompile a P5-A certificate under detached outer pins."""
    if type(certificate) is not ConstructedFutureQuotientCertificate:
        return ("CERTIFICATE_TYPE",)
    try:
        wire = certificate.as_dict()
        replay = constructed_future_quotient_certificate_from_mapping(deepcopy(wire))
    except Exception:
        return ("STRICT_WIRE",)
    rebuilt = compile_constructed_future_quotient(
        replay.joins,
        replay.tapes,
        replay.spec,
        expected_spec_digest=expected_spec_digest,
        expected_join_digests=expected_join_digests,
        expected_join_identity_bindings=expected_join_identity_bindings,
        expected_tape_digests=expected_tape_digests,
        expected_tape_identity_bindings=expected_tape_identity_bindings,
        identity_payloads=_thaw(replay.identity_payloads),
        expected_identity_binding=expected_identity_binding,
        identity_schema_version=replay.identity_schema_version,
        expected_quotient_digest=expected_quotient_digest,
        expected_certificate_digest=expected_certificate_digest,
    )
    if isinstance(rebuilt, PolicyRefusal):
        return (f"RECOMPILE_{rebuilt.reason.upper()}",)
    issues: list[str] = []
    if not type_exact_equal(rebuilt.as_dict(), wire):
        issues.append("CERTIFICATE_RECOMPOSITION")
    if expected_certificate_digest is not None and expected_certificate_digest != wire["certificate_digest"]:
        issues.append("EXPECTED_CERTIFICATE_DIGEST")
    return tuple(dict.fromkeys(issues))


def recover_terminal_policy_join_roster(
    certificate: ConstructedFutureQuotientCertificate,
) -> tuple[TerminalPolicyJoinCertificate, ...]:
    if type(certificate) is not ConstructedFutureQuotientCertificate:
        raise ValueError("join roster recovery requires ConstructedFutureQuotientCertificate")
    replay = constructed_future_quotient_certificate_from_mapping(deepcopy(certificate.as_dict()))
    return tuple(
        terminal_policy_join_from_mapping(deepcopy(item.as_dict())) for item in replay.joins
    )


def recover_policy_tape_roster(
    certificate: ConstructedFutureQuotientCertificate,
) -> tuple[PolicyTape, ...]:
    if type(certificate) is not ConstructedFutureQuotientCertificate:
        raise ValueError("tape roster recovery requires ConstructedFutureQuotientCertificate")
    replay = constructed_future_quotient_certificate_from_mapping(deepcopy(certificate.as_dict()))
    return tuple(PolicyTape.from_mapping(deepcopy(item.as_dict())) for item in replay.tapes)


def recover_score_fiber_parent(
    certificate: ConstructedFutureQuotientCertificate,
) -> ScoreFiberQuotient:
    if type(certificate) is not ConstructedFutureQuotientCertificate:
        raise ValueError("score parent recovery requires ConstructedFutureQuotientCertificate")
    replay = constructed_future_quotient_certificate_from_mapping(deepcopy(certificate.as_dict()))
    return _score_quotient_from_mapping(deepcopy(replay.score_fiber_parent.as_dict()))

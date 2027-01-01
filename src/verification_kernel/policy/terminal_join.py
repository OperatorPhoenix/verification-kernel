"""Exact one-step FP-11 terminal to FP-12 policy/legacy-rollout admission.

This P4 adapter consumes only already-read records.  It does not accept or touch a model,
backend, forward route, callback, rollout helper, or RNG.  Terminal arithmetic, P1 policy
arithmetic, and the legacy rollout wire remain independent parents; this module only admits
their exact common domain and recovers every complete parent.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, field
import math
import struct
from typing import Any, Mapping

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..protocol.manifest import manifest_digest
from ..terminal.schema import (
    array_descriptor,
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)
from ..terminal.structural import (
    FiniteTerminalCertificate,
    validate_finite_terminal_certificate,
)
from .program import validate_policy_step
from .schema import (
    POLICY_SCHEMA_VERSION,
    PolicyID,
    PolicyRefusal,
    PolicyStepRecord,
    _freeze_json,
    _hex_digest,
    _thaw_json,
    array_from_wire,
    post_binding_refusal,
    pre_binding_refusal,
    step_from_mapping,
    strict_json_snapshot,
    type_exact_equal,
)


TERMINAL_POLICY_JOIN_SCHEMA_VERSION = 1
FULL_SUPPORT_RULE = "TERMINAL_OUTPUT_EQUALS_POLICY_CANDIDATES"
COMPLETE_STATE_RULE = "POLICY_PRE_STATE_EXACT_WIRE"
GREEDY_ROLLOUT_SCHEMA = "greedy_rollout.n1.list.v1"
SAMPLED_ROLLOUT_SCHEMA = "sampled_rollout.n1.record4.v1"
_SAMPLED_KEYS = ("u", "tok", "p_tok", "logp")


__all__ = [
    "TERMINAL_POLICY_JOIN_SCHEMA_VERSION",
    "FULL_SUPPORT_RULE",
    "COMPLETE_STATE_RULE",
    "GREEDY_ROLLOUT_SCHEMA",
    "SAMPLED_ROLLOUT_SCHEMA",
    "TerminalPolicyBindingSpec",
    "LegacyRolloutSnapshot",
    "TerminalPolicyJoinCertificate",
    "terminal_policy_binding_spec_from_mapping",
    "legacy_rollout_snapshot_from_mapping",
    "terminal_policy_join_from_mapping",
    "terminal_policy_identity_projection",
    "compile_terminal_policy_join",
    "validate_terminal_policy_join",
    "recover_terminal_parent",
    "recover_policy_step_parent",
    "recover_legacy_rollout_parent",
]


def _digest(tag: str, payload: Any) -> str:
    return manifest_digest({
        tag: payload,
        "policy_schema_version": POLICY_SCHEMA_VERSION,
        "terminal_policy_join_schema_version": TERMINAL_POLICY_JOIN_SCHEMA_VERSION,
    })


def _strict_id(name: str, value: Any) -> str:
    if type(value) is not str or not value or value.strip() != value:
        raise ValueError(f"{name} must be a non-empty trimmed built-in string")
    return value


def _strict_tuple(name: str, value: Any) -> tuple[Any, ...]:
    if type(value) is not tuple:
        raise ValueError(f"{name} must be an exact tuple")
    return value


def _strict_nonnegative_int(name: str, value: Any) -> int:
    if type(value) is not int or value < 0:
        raise ValueError(f"{name} must be a nonnegative built-in integer")
    return value


def _strict_float(name: str, value: Any, *, positive: bool = False) -> float:
    if type(value) is not float or not math.isfinite(value):
        raise ValueError(f"{name} must be a finite built-in float")
    if value == 0.0 and math.copysign(1.0, value) < 0.0:
        raise ValueError(f"{name} cannot be negative zero")
    if positive and value <= 0.0:
        raise ValueError(f"{name} must be positive")
    return value


def _same_float(left: Any, right: Any) -> bool:
    return (
        type(left) is float
        and type(right) is float
        and struct.pack(">d", left) == struct.pack(">d", right)
    )


def _same_array(left: Any, right: Any) -> bool:
    return (
        type(left) is np.ndarray
        and type(right) is np.ndarray
        and left.dtype == right.dtype
        and left.shape == right.shape
        and left.flags.c_contiguous
        and right.flags.c_contiguous
        and left.tobytes(order="C") == right.tobytes(order="C")
    )


def _exact_mapping(value: Any, keys: tuple[str, ...], *, name: str) -> dict[str, Any]:
    if type(value) is not dict or tuple(value) != keys:
        raise ValueError(f"{name} wire keys mismatch")
    return value


def _id_wire(values: tuple[PolicyID, ...]) -> list[dict[str, Any]]:
    return [value.as_dict() for value in values]


def _invocation_wire(
    *,
    mode: str,
    input_ids: tuple[int, ...],
    n: int,
    temperature: float | None,
    seed: int | None,
    top_k: int | None,
    top_p: float | None,
    record: bool,
    margin_grain: bool,
) -> dict[str, Any]:
    return {
        "mode": mode,
        "input_ids": list(input_ids),
        "n": n,
        "temperature": temperature,
        "seed": seed,
        "top_k": top_k,
        "top_p": top_p,
        "record": record,
        "margin_grain": margin_grain,
    }


def _identity_optional(name: str, value: Any, *, mode: str) -> Any:
    return {"NA": f"{name}_not_declared_for_{mode}"} if value is None else value


def _identity_invocation_wire(spec: "TerminalPolicyBindingSpec") -> dict[str, Any]:
    return {
        "mode": spec.mode,
        "input_ids": list(spec.input_ids),
        "n": spec.n,
        "temperature": _identity_optional("temperature", spec.temperature, mode=spec.mode),
        "seed": _identity_optional("seed", spec.seed, mode=spec.mode),
        "top_k": _identity_optional("top_k", spec.top_k, mode=spec.mode),
        "top_p": _identity_optional("top_p", spec.top_p, mode=spec.mode),
        "record": spec.record,
        "margin_grain": spec.margin_grain,
    }


def _identity_processor_wire(step: PolicyStepRecord) -> dict[str, Any]:
    wire = step.program.processor.as_dict()
    return {
        name: _identity_optional(name, value, mode=step.program.processor.mode)
        if name in {"temperature", "top_k", "top_p"} else value
        for name, value in wire.items()
    }


def _validate_invocation(
    *,
    mode: Any,
    input_ids: Any,
    n: Any,
    temperature: Any,
    seed: Any,
    top_k: Any,
    top_p: Any,
    record: Any,
    margin_grain: Any,
) -> tuple[int, ...]:
    if type(mode) is not str or mode not in {"greedy", "sampled"}:
        raise ValueError("rollout mode must be greedy or sampled")
    ids = _strict_tuple("input_ids", input_ids)
    if any(type(value) is not int or value < 0 for value in ids):
        raise ValueError("input_ids require nonnegative built-in integers")
    if type(n) is not int or n != 1:
        raise ValueError("P4 admits exactly n=1")
    if type(record) is not bool or type(margin_grain) is not bool or margin_grain:
        raise ValueError("record/margin_grain invocation mismatch")
    if mode == "greedy":
        if any(value is not None for value in (temperature, seed, top_k, top_p)):
            raise ValueError("greedy invocation cannot carry sampled parameters")
        if record:
            raise ValueError("greedy_rollout returns only a list")
    else:
        _strict_float("temperature", temperature, positive=True)
        _strict_nonnegative_int("seed", seed)
        if top_k is not None and (type(top_k) is not int or top_k < 1):
            raise ValueError("sampled top_k must be a positive built-in integer or None")
        if top_p is not None:
            _strict_float("top_p", top_p, positive=True)
            if top_p > 1.0:
                raise ValueError("sampled top_p must not exceed 1")
        if not record:
            raise ValueError("sampled P4 admission requires record=True")
    return ids


def _encode_raw_output(mode: str, value: Any) -> dict[str, Any]:
    if mode == "greedy":
        if type(value) is not list or any(type(item) is not int or item < 0 for item in value):
            raise ValueError("greedy raw output must be an exact list of nonnegative built-in integers")
        return {"python_type": "list", "items": list(value)}
    if type(value) is not tuple or len(value) != 2:
        raise ValueError("sampled raw output must be the exact (sequence, steps) tuple")
    sequence, steps = value
    if type(sequence) is not list or any(type(item) is not int or item < 0 for item in sequence):
        raise ValueError("sampled sequence must be an exact integer list")
    if type(steps) is not list or len(steps) != 1:
        raise ValueError("sampled n=1 output requires one exact step record")
    row = steps[0]
    if type(row) is not dict or tuple(row) != _SAMPLED_KEYS:
        raise ValueError("sampled record requires exactly u/tok/p_tok/logp in legacy order")
    u = _strict_float("sampled u", row["u"])
    if not 0.0 <= u < 1.0:
        raise ValueError("sampled u must lie in [0,1)")
    _strict_nonnegative_int("sampled tok", row["tok"])
    p_tok = _strict_float("sampled p_tok", row["p_tok"], positive=True)
    if p_tok > 1.0:
        raise ValueError("sampled p_tok must not exceed 1")
    logp = _strict_float("sampled logp", row["logp"])
    if logp > 0.0:
        raise ValueError("sampled logp must be nonpositive")
    return {
        "python_type": "tuple",
        "items": [list(sequence), [{key: row[key] for key in _SAMPLED_KEYS}]],
    }


def _decode_raw_output(mode: str, encoded: Any) -> list[int] | tuple[list[int], list[dict[str, Any]]]:
    wire = _thaw_json(encoded)
    wire = _exact_mapping(wire, ("python_type", "items"), name="raw_output")
    if mode == "greedy":
        if wire["python_type"] != "list" or type(wire["items"]) is not list:
            raise ValueError("greedy raw-output tag mismatch")
        return list(wire["items"])
    if wire["python_type"] != "tuple" or type(wire["items"]) is not list or len(wire["items"]) != 2:
        raise ValueError("sampled raw-output tag mismatch")
    sequence, steps = wire["items"]
    return (list(sequence), [dict(row) for row in steps])


@dataclass(frozen=True)
class LegacyRolloutSnapshot:
    snapshot_id: str
    schema_tag: str
    mode: str
    input_ids: tuple[int, ...]
    n: int
    temperature: float | None
    seed: int | None
    top_k: int | None
    top_p: float | None
    record: bool
    margin_grain: bool
    raw_output: object
    schema_version: int = TERMINAL_POLICY_JOIN_SCHEMA_VERSION
    snapshot_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _strict_id("rollout snapshot id", self.snapshot_id)
        ids = _validate_invocation(
            mode=self.mode,
            input_ids=self.input_ids,
            n=self.n,
            temperature=self.temperature,
            seed=self.seed,
            top_k=self.top_k,
            top_p=self.top_p,
            record=self.record,
            margin_grain=self.margin_grain,
        )
        expected_tag = GREEDY_ROLLOUT_SCHEMA if self.mode == "greedy" else SAMPLED_ROLLOUT_SCHEMA
        if type(self.schema_tag) is not str or self.schema_tag != expected_tag:
            raise ValueError("legacy rollout schema tag mismatch")
        if type(self.schema_version) is not int or self.schema_version != TERMINAL_POLICY_JOIN_SCHEMA_VERSION:
            raise ValueError("legacy rollout schema version mismatch")
        encoded = _encode_raw_output(self.mode, self.raw_output)
        recovered = _decode_raw_output(self.mode, encoded)
        sequence = recovered if self.mode == "greedy" else recovered[0]
        if len(sequence) != len(ids) + 1 or sequence[:-1] != list(ids):
            raise ValueError("legacy n=1 output does not preserve the declared prefix")
        object.__setattr__(self, "input_ids", tuple(ids))
        object.__setattr__(self, "raw_output", _freeze_json(encoded))
        object.__setattr__(self, "snapshot_digest", _digest(
            "legacy_rollout_snapshot", self.semantic_dict()
        ))

    def recover_raw_output(self) -> list[int] | tuple[list[int], list[dict[str, Any]]]:
        return _decode_raw_output(self.mode, self.raw_output)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "snapshot_id": self.snapshot_id,
            "schema_tag": self.schema_tag,
            **_invocation_wire(
                mode=self.mode,
                input_ids=self.input_ids,
                n=self.n,
                temperature=self.temperature,
                seed=self.seed,
                top_k=self.top_k,
                top_p=self.top_p,
                record=self.record,
                margin_grain=self.margin_grain,
            ),
            "raw_output": _thaw_json(self.raw_output),
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "snapshot_digest": self.snapshot_digest}


@dataclass(frozen=True)
class TerminalPolicyBindingSpec:
    binding_id: str
    terminal_labels: tuple[str, ...]
    policy_ids: tuple[PolicyID, ...]
    token_ids: tuple[int, ...]
    support_rule: str
    state_rule: str
    rollout_api: str
    rollout_schema_tag: str
    mode: str
    input_ids: tuple[int, ...]
    n: int
    temperature: float | None
    seed: int | None
    top_k: int | None
    top_p: float | None
    record: bool
    margin_grain: bool
    terminal_program_digest: str
    terminal_identity_binding_digest: str
    terminal_certificate_digest: str
    policy_program_digest: str
    step_identity_binding_digest: str
    step_digest: str
    rollout_digest: str
    schema_version: int = TERMINAL_POLICY_JOIN_SCHEMA_VERSION
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    spec_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _strict_id("terminal-policy binding id", self.binding_id)
        labels = _strict_tuple("terminal_labels", self.terminal_labels)
        policy_ids = _strict_tuple("policy_ids", self.policy_ids)
        token_ids = _strict_tuple("token_ids", self.token_ids)
        if (
            not labels
            or any(type(value) is not str or not value for value in labels)
            or len(set(labels)) != len(labels)
        ):
            raise ValueError("terminal labels must be a nonempty unique built-in string tuple")
        if (
            len(policy_ids) != len(labels)
            or any(type(value) is not PolicyID for value in policy_ids)
            or len(set(policy_ids)) != len(policy_ids)
        ):
            raise ValueError("policy IDs must form a unique ordered bijection")
        if (
            len(token_ids) != len(labels)
            or any(type(value) is not int or value < 0 for value in token_ids)
            or len(set(token_ids)) != len(token_ids)
            or token_ids != tuple(range(len(token_ids)))
        ):
            raise ValueError("token IDs must be the exact full score-vector index order")
        ids = _validate_invocation(
            mode=self.mode,
            input_ids=self.input_ids,
            n=self.n,
            temperature=self.temperature,
            seed=self.seed,
            top_k=self.top_k,
            top_p=self.top_p,
            record=self.record,
            margin_grain=self.margin_grain,
        )
        if any(type(getattr(self, name)) is not str for name in (
            "support_rule", "state_rule", "rollout_api", "rollout_schema_tag",
        )):
            raise ValueError("terminal-policy rule/API/schema fields require built-in strings")
        if self.support_rule != FULL_SUPPORT_RULE or self.state_rule != COMPLETE_STATE_RULE:
            raise ValueError("terminal-policy support/state rule mismatch")
        expected_api = "greedy_rollout" if self.mode == "greedy" else "sampled_rollout"
        expected_tag = GREEDY_ROLLOUT_SCHEMA if self.mode == "greedy" else SAMPLED_ROLLOUT_SCHEMA
        if self.rollout_api != expected_api or self.rollout_schema_tag != expected_tag:
            raise ValueError("terminal-policy rollout API/schema mismatch")
        for name in (
            "terminal_program_digest", "terminal_identity_binding_digest",
            "terminal_certificate_digest", "policy_program_digest",
            "step_identity_binding_digest", "step_digest", "rollout_digest",
        ):
            if not _hex_digest(getattr(self, name)):
                raise ValueError(f"terminal-policy {name} mismatch")
        if (
            type(self.schema_version) is not int
            or self.schema_version != TERMINAL_POLICY_JOIN_SCHEMA_VERSION
            or type(self.identity_schema_version) is not str
            or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
        ):
            raise ValueError("terminal-policy binding schema mismatch")
        object.__setattr__(self, "terminal_labels", tuple(labels))
        object.__setattr__(self, "policy_ids", tuple(policy_ids))
        object.__setattr__(self, "token_ids", tuple(token_ids))
        object.__setattr__(self, "input_ids", tuple(ids))
        object.__setattr__(self, "spec_digest", _digest(
            "terminal_policy_binding_spec", self.semantic_dict()
        ))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "binding_id": self.binding_id,
            "terminal_labels": list(self.terminal_labels),
            "policy_ids": _id_wire(self.policy_ids),
            "token_ids": list(self.token_ids),
            "support_rule": self.support_rule,
            "state_rule": self.state_rule,
            "rollout_api": self.rollout_api,
            "rollout_schema_tag": self.rollout_schema_tag,
            **_invocation_wire(
                mode=self.mode,
                input_ids=self.input_ids,
                n=self.n,
                temperature=self.temperature,
                seed=self.seed,
                top_k=self.top_k,
                top_p=self.top_p,
                record=self.record,
                margin_grain=self.margin_grain,
            ),
            "terminal_program_digest": self.terminal_program_digest,
            "terminal_identity_binding_digest": self.terminal_identity_binding_digest,
            "terminal_certificate_digest": self.terminal_certificate_digest,
            "policy_program_digest": self.policy_program_digest,
            "step_identity_binding_digest": self.step_identity_binding_digest,
            "step_digest": self.step_digest,
            "rollout_digest": self.rollout_digest,
            "schema_version": self.schema_version,
            "identity_schema_version": self.identity_schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "spec_digest": self.spec_digest}


class _JoinMismatch(ValueError):
    def __init__(self, reason: str, detail: Mapping[str, Any] | None = None):
        super().__init__(reason)
        self.reason = reason
        self.detail = {} if detail is None else dict(detail)


def _selected_probability(step: PolicyStepRecord) -> float:
    probabilities = step.processor.eligible_probabilities
    if probabilities is None:
        return 1.0
    try:
        index = step.processor.eligible_support.index(step.selection.selected_event_id)
    except ValueError as exc:
        raise _JoinMismatch("selection_admission_mismatch", {"field": "eligible_support"}) from exc
    return float(probabilities[index])


def _legacy_sampled_distribution(logits: np.ndarray, spec: TerminalPolicyBindingSpec) -> np.ndarray:
    if not (type(spec.temperature) is float):
        raise AssertionError('type(spec.temperature) is float')
    shifted = (logits - logits.max()) / spec.temperature
    masses = np.exp(shifted)
    masses /= masses.sum()
    if spec.top_k is not None and spec.top_k < len(masses):
        rank = np.argsort(masses)
        keep = rank[-spec.top_k:]
        if len(keep) and len(masses) > spec.top_k:
            cutoff = masses[keep].min()
            if int(np.count_nonzero(masses == cutoff)) > int(np.count_nonzero(masses[keep] == cutoff)):
                raise _JoinMismatch("rollout_value_mismatch", {"field": "ambiguous_top_k_cutoff"})
        restricted = np.zeros_like(masses)
        restricted[keep] = masses[keep]
        masses = restricted / restricted.sum()
    if spec.top_p is not None and spec.top_p < 1.0:
        order = np.argsort(masses)[::-1]
        count = int(np.searchsorted(np.cumsum(masses[order]), spec.top_p, side="left")) + 1
        if count < len(order):
            cutoff = masses[order[count - 1]]
            if int(np.count_nonzero(masses == cutoff)) > int(np.count_nonzero(masses[order[:count]] == cutoff)):
                raise _JoinMismatch("rollout_value_mismatch", {"field": "ambiguous_top_p_cutoff"})
        restricted = np.zeros_like(masses)
        restricted[order[:count]] = masses[order[:count]]
        masses = restricted / restricted.sum()
    cdf = np.cumsum(masses)
    if not _same_float(float(cdf[-1]), 1.0):
        raise _JoinMismatch("rollout_value_mismatch", {"field": "legacy_final_cdf"})
    return np.ascontiguousarray(masses, dtype=np.float64)


def _relation_evidence(
    terminal: FiniteTerminalCertificate,
    step: PolicyStepRecord,
    spec: TerminalPolicyBindingSpec,
    rollout: LegacyRolloutSnapshot,
) -> dict[str, Any]:
    terminal_labels = tuple(terminal.program.output_order)
    terminal_support = tuple(terminal.program.support_order)
    policy_ids = tuple(step.program.candidate_order)
    if terminal_labels != spec.terminal_labels or policy_ids != spec.policy_ids:
        raise _JoinMismatch("output_order_admission_mismatch")
    if spec.token_ids != tuple(range(len(spec.token_ids))):
        raise _JoinMismatch("output_order_admission_mismatch", {"field": "token_ids"})
    if terminal_support != spec.terminal_labels:
        raise _JoinMismatch("support_admission_mismatch", {"field": "terminal_support"})
    matching_rows = tuple(
        row for row in step.program.support_rows if row.state_digest == step.pre_state.state_digest
    )
    if (
        len(matching_rows) != 1
        or tuple(matching_rows[0].support) != spec.policy_ids
        or tuple(step.processor.support) != spec.policy_ids
    ):
        raise _JoinMismatch("support_admission_mismatch", {"field": "policy_support"})
    if not type_exact_equal(
        _invocation_wire(
            mode=spec.mode, input_ids=spec.input_ids, n=spec.n,
            temperature=spec.temperature, seed=spec.seed, top_k=spec.top_k,
            top_p=spec.top_p, record=spec.record, margin_grain=spec.margin_grain,
        ),
        _invocation_wire(
            mode=rollout.mode, input_ids=rollout.input_ids, n=rollout.n,
            temperature=rollout.temperature, seed=rollout.seed, top_k=rollout.top_k,
            top_p=rollout.top_p, record=rollout.record, margin_grain=rollout.margin_grain,
        ),
    ) or rollout.schema_tag != spec.rollout_schema_tag:
        raise _JoinMismatch("rollout_schema_mismatch", {"field": "invocation"})

    state_payload = terminal.source_record.get("state_payload")
    pre_state_wire = step.pre_state.as_dict()
    pre_state_semantic = step.pre_state.semantic_dict()
    if (
        type(state_payload) is not dict
        or not type_exact_equal(state_payload.get("policy_pre_state"), pre_state_wire)
        or not type_exact_equal(state_payload.get("branch"), pre_state_semantic["branch"])
        or not type_exact_equal(state_payload.get("controller"), pre_state_semantic["controller"])
        or not type_exact_equal(state_payload.get("memory"), pre_state_semantic["memory"])
    ):
        raise _JoinMismatch("state_admission_mismatch")

    try:
        logits = array_from_wire(terminal.delivery.logits, dtype=np.float64, ndim=1)
        centered = array_from_wire(terminal.delivery.centered_score, dtype=np.float64, ndim=1)
    except Exception as exc:
        raise _JoinMismatch("terminal_parent_mismatch", {"field": "delivery"}) from exc
    if len(logits) != len(spec.terminal_labels):
        raise _JoinMismatch("output_order_admission_mismatch", {"field": "score_cardinality"})
    if not _same_array(logits, step.score) or not _same_array(logits, step.processor.score_parent):
        raise _JoinMismatch("raw_score_admission_mismatch")
    if not _same_array(logits, step.processor.raw_scores):
        raise _JoinMismatch("raw_score_admission_mismatch", {"field": "processor_raw_scores"})
    if not _same_array(centered, step.processor.centered_scores):
        raise _JoinMismatch("centered_score_admission_mismatch")

    selected_policy = step.selection.selected_event_id
    try:
        selected_index = spec.policy_ids.index(selected_policy)
    except ValueError as exc:
        raise _JoinMismatch("selection_admission_mismatch", {"field": "selected_policy_id"}) from exc
    selected_label = spec.terminal_labels[selected_index]
    selected_token = spec.token_ids[selected_index]
    raw_output = rollout.recover_raw_output()
    sequence = raw_output if rollout.mode == "greedy" else raw_output[0]
    if sequence != [*spec.input_ids, selected_token]:
        raise _JoinMismatch("rollout_value_mismatch", {"field": "sequence"})

    sampled_record: dict[str, Any] | dict[str, str]
    if spec.mode == "greedy":
        maxima = np.flatnonzero(logits == logits.max())
        if len(maxima) != 1 or int(maxima[0]) != selected_index:
            raise _JoinMismatch("selection_admission_mismatch", {"field": "greedy_unique_maximum"})
        if (
            step.program.processor.mode != "greedy"
            or step.selection.selector != "greedy_first_declared"
            or step.selection.consumed_uniforms != 0
            or step.tape_slice.uniforms.size != 0
        ):
            raise _JoinMismatch("selection_admission_mismatch", {"field": "greedy_parent"})
        sampled_record = {"NA": "greedy_rollout_has_no_step_record"}
    else:
        if (
            step.program.processor.mode != "sampled"
            or step.selection.selector != "inverse_cdf_right"
            or step.selection.consumed_uniforms != 1
            or step.tape_slice.uniforms.size != 1
            or not _same_float(step.program.processor.temperature, spec.temperature)
            or step.program.processor.top_k != spec.top_k
            or not (
                step.program.processor.top_p is spec.top_p
                or _same_float(step.program.processor.top_p, spec.top_p)
            )
        ):
            raise _JoinMismatch("selection_admission_mismatch", {"field": "sampled_parent"})
        if not (type(raw_output) is tuple):
            raise AssertionError('type(raw_output) is tuple')
        row = raw_output[1][0]
        u = float(step.tape_slice.uniforms[0])
        probability = _selected_probability(step)
        expected_logp = float(np.log(np.float64(probability)))
        if (
            not _same_float(row["u"], u)
            or row["tok"] != selected_token
            or not _same_float(row["p_tok"], probability)
            or not _same_float(row["logp"], expected_logp)
        ):
            raise _JoinMismatch("rollout_value_mismatch", {"field": "sampled_record"})
        legacy_masses = _legacy_sampled_distribution(logits, spec)
        expanded = np.zeros_like(logits)
        if not (step.processor.eligible_probabilities is not None):
            raise AssertionError('step.processor.eligible_probabilities is not None')
        positions = {value: index for index, value in enumerate(spec.policy_ids)}
        for policy_id_value, mass in zip(
            step.processor.eligible_support, step.processor.eligible_probabilities
        ):
            expanded[positions[policy_id_value]] = mass
        if not _same_array(legacy_masses, np.ascontiguousarray(expanded)):
            raise _JoinMismatch("rollout_value_mismatch", {"field": "sampled_distribution"})
        legacy_index = min(
            int(np.searchsorted(np.cumsum(legacy_masses), np.float64(u), side="right")),
            len(legacy_masses) - 1,
        )
        if legacy_index != selected_token:
            raise _JoinMismatch("selection_admission_mismatch", {"field": "legacy_inverse_cdf"})
        sampled_record = {key: row[key] for key in _SAMPLED_KEYS}

    return {
        "mapped_orders": {
            "terminal_labels": list(spec.terminal_labels),
            "policy_ids": _id_wire(spec.policy_ids),
            "token_ids": list(spec.token_ids),
        },
        "mapped_support": {
            "terminal_labels": list(terminal_support),
            "policy_ids": _id_wire(tuple(step.processor.support)),
            "rule": spec.support_rule,
        },
        "raw_score": {
            "terminal": array_descriptor(logits),
            "policy_step": array_descriptor(step.score),
            "processor_parent": array_descriptor(step.processor.score_parent),
            "processor_raw": array_descriptor(step.processor.raw_scores),
        },
        "centered_score": {
            "terminal": array_descriptor(centered),
            "processor": array_descriptor(step.processor.centered_scores),
            "rule": "EXACT_PARENT_COMPATIBILITY_NO_RECENTER",
        },
        "complete_state": {
            "rule": spec.state_rule,
            "terminal_state_digest": terminal.state_digest,
            "policy_pre_state_digest": step.pre_state.state_digest,
            "policy_pre_state_wire_digest": _digest("policy_pre_state_wire", pre_state_wire),
        },
        "selection": {
            "terminal_label": selected_label,
            "policy_id": selected_policy.as_dict(),
            "token_id": selected_token,
            "selector": step.selection.selector,
            "selection_digest": step.selection.result_digest,
        },
        "rollout": {
            "schema_tag": rollout.schema_tag,
            "snapshot_digest": rollout.snapshot_digest,
            "sequence": list(sequence),
            "sampled_record": sampled_record,
        },
    }


def _parent_digests(
    terminal: FiniteTerminalCertificate,
    step: PolicyStepRecord,
    spec: TerminalPolicyBindingSpec,
    rollout: LegacyRolloutSnapshot,
) -> dict[str, str]:
    return {
        "terminal_program": terminal.program.program_digest,
        "terminal_identity": terminal.identity_binding_digest,
        "terminal_certificate": terminal.certificate_digest,
        "policy_program": step.program.program_record_digest,
        "policy_step_identity": step.identity_binding_digest,
        "policy_step": step.record_digest,
        "binding_spec": spec.spec_digest,
        "legacy_rollout": rollout.snapshot_digest,
    }


def _residuals() -> dict[str, Any]:
    return {
        "r_alg": 0.0,
        "r_parent": {"terminal": 0.0, "policy_step": 0.0, "rollout": 0.0},
        "r_identity": 0.0,
        "r_policy": 0.0,
        "r_time": 0.0,
        "r_native": {"NA": "pure_array_admission_over_already_read_parents"},
        "r_endpoint": {"NA": "no_intervention"},
    }


def terminal_policy_identity_projection(
    terminal: FiniteTerminalCertificate,
    step: PolicyStepRecord,
    spec: TerminalPolicyBindingSpec,
    rollout: LegacyRolloutSnapshot,
) -> dict[str, Any]:
    """Return the fixed all-nine joined identity after exact relation replay."""
    evidence = _relation_evidence(terminal, step, spec, rollout)
    parents = _parent_digests(terminal, step, spec, rollout)
    pre = step.pre_state.semantic_dict()
    post = step.post_state.semantic_dict()
    alignment_digest = _digest("terminal_policy_alignment", evidence)
    values = {
        "source": {
            "parents": parents,
            "terminal_parent_identity": deepcopy(terminal.identity_binding),
            "policy_parent_identity": _thaw_json(step.identity_binding),
        },
        "frame": {
            **deepcopy(evidence["mapped_orders"]),
            "binding_id": spec.binding_id,
        },
        "consumer": {
            "terminal_label": evidence["selection"]["terminal_label"],
            "policy_id": deepcopy(evidence["selection"]["policy_id"]),
            "token_id": evidence["selection"]["token_id"],
            "output_order": list(spec.terminal_labels),
        },
        "committee": {"pre": pre["committee"], "post": post["committee"]},
        "branch": {
            "terminal_pre": deepcopy(terminal.source_record["state_payload"]["branch"]),
            "policy_pre": pre["branch"],
            "policy_post": post["branch"],
            "rollout_arm": spec.mode,
        },
        "metric": {
            "dtype": np.dtype(np.float64).str,
            "equality": "byte_dtype_shape_order_exact",
            "centering_compatibility": "exact_parent_outputs_no_recenter",
        },
        "artifact": {
            "parents": parents,
            "alignment_digest": alignment_digest,
            "certificate_domain": "terminal_policy_join",
            "schema_version": TERMINAL_POLICY_JOIN_SCHEMA_VERSION,
        },
        "reference": {
            "input_ids": list(spec.input_ids),
            "pre_time": step.pre_state.time,
            "post_time": step.post_state.time,
            "pre_tape_cursor": step.pre_state.tape_cursor,
            "post_tape_cursor": step.post_state.tape_cursor,
        },
        "policy": {
            "program_digest": step.program.program_record_digest,
            "processor": _identity_processor_wire(step),
            "support_rule": spec.support_rule,
            "selector": step.selection.selector,
            "tape_digest": step.tape_slice.tape_digest,
            "guard_digest": step.guard.result_digest,
            "disposition": step.disposition,
            "invocation": _identity_invocation_wire(spec),
            "mapping": deepcopy(evidence["mapped_orders"]),
        },
    }
    ordered = {member: values[member] for member in IDENTITY_MEMBERS}
    return strict_json_snapshot(ordered, path="terminal_policy.identity_projection")


@dataclass(frozen=True)
class TerminalPolicyJoinCertificate:
    terminal: FiniteTerminalCertificate
    step: PolicyStepRecord
    spec: TerminalPolicyBindingSpec
    rollout: LegacyRolloutSnapshot
    relation_evidence: Mapping[str, Any]
    residuals: Mapping[str, Any]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = TERMINAL_POLICY_JOIN_SCHEMA_VERSION
    parent_digests: Mapping[str, Any] = field(init=False)
    identity_binding_digest: str = field(init=False)
    certificate_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if not all(type(value) is expected for value, expected in (
            (self.terminal, FiniteTerminalCertificate),
            (self.step, PolicyStepRecord),
            (self.spec, TerminalPolicyBindingSpec),
            (self.rollout, LegacyRolloutSnapshot),
        )):
            raise ValueError("terminal-policy certificate parent type mismatch")
        if (
            type(self.identity_schema_version) is not str
            or self.identity_schema_version != IDENTITY_SCHEMA_VERSION
            or type(self.schema_version) is not int
            or self.schema_version != TERMINAL_POLICY_JOIN_SCHEMA_VERSION
        ):
            raise ValueError("terminal-policy certificate schema mismatch")
        if any(type(value) is not dict for value in (
            self.relation_evidence,
            self.residuals,
            self.identity_payloads,
            self.identity_binding,
        )):
            raise ValueError("terminal-policy certificate mappings require exact built-in dicts")
        expected_evidence = _relation_evidence(self.terminal, self.step, self.spec, self.rollout)
        evidence = strict_json_snapshot(dict(self.relation_evidence), path="terminal_policy.relation")
        residuals = strict_json_snapshot(dict(self.residuals), path="terminal_policy.residuals")
        payloads = strict_json_snapshot(dict(self.identity_payloads), path="terminal_policy.identity_payloads")
        binding = strict_json_snapshot(dict(self.identity_binding), path="terminal_policy.identity_binding")
        if not type_exact_equal(evidence, expected_evidence):
            raise ValueError("terminal-policy relation evidence mismatch")
        if not type_exact_equal(residuals, _residuals()):
            raise ValueError("terminal-policy residual tuple mismatch")
        if tuple(payloads) != IDENTITY_MEMBERS or tuple(binding) != IDENTITY_MEMBERS:
            raise ValueError("terminal-policy identity member order mismatch")
        projection = terminal_policy_identity_projection(
            self.terminal, self.step, self.spec, self.rollout
        )
        if not type_exact_equal(payloads, projection):
            raise ValueError("terminal-policy identity projection mismatch")
        canonical = canonical_identity_binding(payloads)
        if not type_exact_equal(binding, canonical):
            raise ValueError("terminal-policy identity binding mismatch")
        parents = _parent_digests(self.terminal, self.step, self.spec, self.rollout)
        object.__setattr__(self, "relation_evidence", _freeze_json(evidence))
        object.__setattr__(self, "residuals", _freeze_json(residuals))
        object.__setattr__(self, "identity_payloads", _freeze_json(payloads))
        object.__setattr__(self, "identity_binding", _freeze_json(binding))
        object.__setattr__(self, "parent_digests", _freeze_json(parents))
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(binding))
        object.__setattr__(self, "certificate_digest", _digest(
            "terminal_policy_join_certificate", self.semantic_dict()
        ))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "terminal": self.terminal.as_dict(),
            "step": self.step.as_dict(),
            "spec": self.spec.as_dict(),
            "rollout": self.rollout.as_dict(),
            "relation_evidence": _thaw_json(self.relation_evidence),
            "residuals": _thaw_json(self.residuals),
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
            "parent_digests": _thaw_json(self.parent_digests),
            "identity_binding_digest": self.identity_binding_digest,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "certificate_digest": self.certificate_digest}


def legacy_rollout_snapshot_from_mapping(value: Any) -> LegacyRolloutSnapshot:
    keys = (
        "snapshot_id", "schema_tag", "mode", "input_ids", "n", "temperature", "seed",
        "top_k", "top_p", "record", "margin_grain", "raw_output", "schema_version",
        "snapshot_digest",
    )
    wire = _exact_mapping(value, keys, name="LegacyRolloutSnapshot")
    if type(wire["input_ids"]) is not list:
        raise ValueError("LegacyRolloutSnapshot input_ids wire mismatch")
    raw = _decode_raw_output(wire["mode"], wire["raw_output"])
    record = LegacyRolloutSnapshot(
        snapshot_id=wire["snapshot_id"], schema_tag=wire["schema_tag"], mode=wire["mode"],
        input_ids=tuple(wire["input_ids"]), n=wire["n"], temperature=wire["temperature"],
        seed=wire["seed"], top_k=wire["top_k"], top_p=wire["top_p"],
        record=wire["record"], margin_grain=wire["margin_grain"], raw_output=raw,
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("LegacyRolloutSnapshot digest/wire mismatch")
    return record


def terminal_policy_binding_spec_from_mapping(value: Any) -> TerminalPolicyBindingSpec:
    keys = (
        "binding_id", "terminal_labels", "policy_ids", "token_ids", "support_rule",
        "state_rule", "rollout_api", "rollout_schema_tag", "mode", "input_ids", "n",
        "temperature", "seed", "top_k", "top_p", "record", "margin_grain",
        "terminal_program_digest", "terminal_identity_binding_digest",
        "terminal_certificate_digest", "policy_program_digest", "step_identity_binding_digest",
        "step_digest", "rollout_digest", "schema_version", "identity_schema_version", "spec_digest",
    )
    wire = _exact_mapping(value, keys, name="TerminalPolicyBindingSpec")
    for name in ("terminal_labels", "policy_ids", "token_ids", "input_ids"):
        if type(wire[name]) is not list:
            raise ValueError(f"TerminalPolicyBindingSpec {name} wire mismatch")
    record = TerminalPolicyBindingSpec(
        binding_id=wire["binding_id"],
        terminal_labels=tuple(wire["terminal_labels"]),
        policy_ids=tuple(PolicyID.from_mapping(item) for item in wire["policy_ids"]),
        token_ids=tuple(wire["token_ids"]),
        support_rule=wire["support_rule"], state_rule=wire["state_rule"],
        rollout_api=wire["rollout_api"], rollout_schema_tag=wire["rollout_schema_tag"],
        mode=wire["mode"], input_ids=tuple(wire["input_ids"]), n=wire["n"],
        temperature=wire["temperature"], seed=wire["seed"], top_k=wire["top_k"],
        top_p=wire["top_p"], record=wire["record"], margin_grain=wire["margin_grain"],
        terminal_program_digest=wire["terminal_program_digest"],
        terminal_identity_binding_digest=wire["terminal_identity_binding_digest"],
        terminal_certificate_digest=wire["terminal_certificate_digest"],
        policy_program_digest=wire["policy_program_digest"],
        step_identity_binding_digest=wire["step_identity_binding_digest"],
        step_digest=wire["step_digest"], rollout_digest=wire["rollout_digest"],
        schema_version=wire["schema_version"], identity_schema_version=wire["identity_schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("TerminalPolicyBindingSpec digest/wire mismatch")
    return record


def terminal_policy_join_from_mapping(value: Any) -> TerminalPolicyJoinCertificate:
    keys = (
        "terminal", "step", "spec", "rollout", "relation_evidence", "residuals",
        "identity_payloads", "identity_binding", "identity_schema_version", "schema_version",
        "parent_digests", "identity_binding_digest", "certificate_digest",
    )
    wire = _exact_mapping(value, keys, name="TerminalPolicyJoinCertificate")
    terminal = FiniteTerminalCertificate.from_mapping(deepcopy(wire["terminal"]))
    step = step_from_mapping(deepcopy(wire["step"]))
    spec = terminal_policy_binding_spec_from_mapping(deepcopy(wire["spec"]))
    rollout = legacy_rollout_snapshot_from_mapping(deepcopy(wire["rollout"]))
    record = TerminalPolicyJoinCertificate(
        terminal=terminal, step=step, spec=spec, rollout=rollout,
        relation_evidence=wire["relation_evidence"], residuals=wire["residuals"],
        identity_payloads=wire["identity_payloads"], identity_binding=wire["identity_binding"],
        identity_schema_version=wire["identity_schema_version"], schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("TerminalPolicyJoinCertificate digest/wire mismatch")
    terminal_issues = validate_finite_terminal_certificate(
        record.terminal,
        expected_program_digest=record.terminal.program.program_digest,
        expected_identity_binding=wire["terminal"]["identity_binding"],
        expected_certificate_digest=record.terminal.certificate_digest,
    )
    step_issues = validate_policy_step(
        record.step,
        expected_program_digest=record.step.program.program_record_digest,
        expected_identity_binding=wire["step"]["identity_binding"],
        expected_record_digest=record.step.record_digest,
    )
    if record.terminal.void is not None or terminal_issues or step_issues:
        raise ValueError(
            "TerminalPolicyJoinCertificate parent semantic mismatch: "
            f"terminal={terminal_issues}, step={step_issues}"
        )
    return record


def _pre_refusal(
    reason: str,
    detail: Mapping[str, Any],
    *,
    program_digest: Any,
    identity_payloads: Any,
    identity_binding: Any,
) -> PolicyRefusal:
    return pre_binding_refusal(
        reason, "terminal_policy_join", detail,
        attempted_identity_payloads=identity_payloads,
        attempted_identity_binding=identity_binding,
        program_digest=program_digest if _hex_digest(program_digest) else None,
    )


def _pins_match(
    terminal: FiniteTerminalCertificate,
    step: PolicyStepRecord,
    spec: TerminalPolicyBindingSpec,
    rollout: LegacyRolloutSnapshot,
    *,
    expected_terminal_program_digest: Any,
    expected_terminal_identity_binding: Any,
    expected_terminal_certificate_digest: Any,
    expected_policy_program_digest: Any,
    expected_step_identity_binding: Any,
    expected_step_digest: Any,
    expected_spec_digest: Any,
    expected_rollout_digest: Any,
) -> bool:
    try:
        terminal_binding = terminal.identity_binding
        step_binding = step.as_dict()["identity_binding"]
        return (
            all(_hex_digest(value) for value in (
                expected_terminal_program_digest, expected_terminal_certificate_digest,
                expected_policy_program_digest, expected_step_digest, expected_spec_digest,
                expected_rollout_digest,
            ))
            and type(expected_terminal_identity_binding) is dict
            and type(expected_step_identity_binding) is dict
            and terminal.program.program_digest == expected_terminal_program_digest
            and type_exact_equal(terminal_binding, expected_terminal_identity_binding)
            and terminal.certificate_digest == expected_terminal_certificate_digest
            and step.program.program_record_digest == expected_policy_program_digest
            and type_exact_equal(step_binding, expected_step_identity_binding)
            and step.record_digest == expected_step_digest
            and spec.spec_digest == expected_spec_digest
            and rollout.snapshot_digest == expected_rollout_digest
            and spec.terminal_program_digest == expected_terminal_program_digest
            and spec.terminal_identity_binding_digest == identity_binding_digest(
                expected_terminal_identity_binding
            )
            and spec.terminal_certificate_digest == expected_terminal_certificate_digest
            and spec.policy_program_digest == expected_policy_program_digest
            and spec.step_identity_binding_digest == identity_binding_digest(
                expected_step_identity_binding
            )
            and spec.step_digest == expected_step_digest
            and spec.rollout_digest == expected_rollout_digest
        )
    except Exception:
        return False


def compile_terminal_policy_join(
    terminal: FiniteTerminalCertificate,
    step: PolicyStepRecord,
    spec: TerminalPolicyBindingSpec,
    rollout: LegacyRolloutSnapshot,
    *,
    expected_terminal_program_digest: str,
    expected_terminal_identity_binding: Mapping[str, Any],
    expected_terminal_certificate_digest: str,
    expected_policy_program_digest: str,
    expected_step_identity_binding: Mapping[str, Any],
    expected_step_digest: str,
    expected_spec_digest: str,
    expected_rollout_digest: str,
    identity_payloads: Mapping[str, Any],
    expected_identity_binding: Mapping[str, Any],
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
    expected_certificate_digest: str | None = None,
) -> TerminalPolicyJoinCertificate | PolicyRefusal:
    """Compile the exact P4 relation without executing any parent program."""
    program_digest = (
        step.program.program_record_digest
        if type(step) is PolicyStepRecord and hasattr(step, "program")
        else expected_policy_program_digest
    )
    if not all(type(value) is expected for value, expected in (
        (terminal, FiniteTerminalCertificate), (step, PolicyStepRecord),
        (spec, TerminalPolicyBindingSpec), (rollout, LegacyRolloutSnapshot),
    )):
        return _pre_refusal(
            "strict_wire_mismatch", {}, program_digest=program_digest,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
        )
    try:
        terminal_wire = terminal.as_dict()
        step_wire = step.as_dict()
        spec_wire = spec.as_dict()
        rollout_wire = rollout.as_dict()
        terminal_clone = FiniteTerminalCertificate.from_mapping(deepcopy(terminal_wire))
        step_clone = step_from_mapping(deepcopy(step_wire))
        spec_clone = terminal_policy_binding_spec_from_mapping(deepcopy(spec_wire))
        rollout_clone = legacy_rollout_snapshot_from_mapping(deepcopy(rollout_wire))
    except Exception as exc:
        return _pre_refusal(
            "strict_wire_mismatch", {"error": type(exc).__name__}, program_digest=program_digest,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
        )
    if not _pins_match(
        terminal, step, spec, rollout,
        expected_terminal_program_digest=expected_terminal_program_digest,
        expected_terminal_identity_binding=expected_terminal_identity_binding,
        expected_terminal_certificate_digest=expected_terminal_certificate_digest,
        expected_policy_program_digest=expected_policy_program_digest,
        expected_step_identity_binding=expected_step_identity_binding,
        expected_step_digest=expected_step_digest,
        expected_spec_digest=expected_spec_digest,
        expected_rollout_digest=expected_rollout_digest,
    ):
        return _pre_refusal(
            "parent_digest_mismatch", {}, program_digest=program_digest,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
        )
    terminal_issues = validate_finite_terminal_certificate(
        terminal,
        expected_program_digest=expected_terminal_program_digest,
        expected_identity_binding=expected_terminal_identity_binding,
        expected_certificate_digest=expected_terminal_certificate_digest,
    )
    if terminal.void is not None or terminal_issues:
        return _pre_refusal(
            "terminal_parent_mismatch", {"issues": list(terminal_issues)},
            program_digest=program_digest, identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    step_issues = validate_policy_step(
        step,
        expected_program_digest=expected_policy_program_digest,
        expected_identity_binding=expected_step_identity_binding,
        expected_record_digest=expected_step_digest,
    )
    if step_issues:
        return _pre_refusal(
            "policy_parent_mismatch", {"issues": list(step_issues)},
            program_digest=program_digest, identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    if not (
        type_exact_equal(terminal_clone.as_dict(), terminal_wire)
        and type_exact_equal(step_clone.as_dict(), step_wire)
        and type_exact_equal(spec_clone.as_dict(), spec_wire)
        and type_exact_equal(rollout_clone.as_dict(), rollout_wire)
        and type_exact_equal(rollout_clone.recover_raw_output(), rollout.recover_raw_output())
    ):
        return _pre_refusal(
            "parent_recovery_mismatch", {}, program_digest=program_digest,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
        )
    try:
        evidence = _relation_evidence(terminal_clone, step_clone, spec_clone, rollout_clone)
    except _JoinMismatch as exc:
        return _pre_refusal(
            exc.reason, exc.detail, program_digest=program_digest,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
        )
    if type(identity_schema_version) is not str or identity_schema_version != IDENTITY_SCHEMA_VERSION:
        return _pre_refusal(
            "identity_schema_mismatch", {"expected": IDENTITY_SCHEMA_VERSION},
            program_digest=program_digest, identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    try:
        projection = terminal_policy_identity_projection(
            terminal_clone, step_clone, spec_clone, rollout_clone
        )
        payloads = strict_json_snapshot(identity_payloads, path="terminal_policy.identity_payloads")
        binding = strict_json_snapshot(
            expected_identity_binding, path="terminal_policy.expected_identity_binding"
        )
        canonical = canonical_identity_binding(payloads)
    except Exception as exc:
        return _pre_refusal(
            "invalid_identity_binding", {"error": type(exc).__name__},
            program_digest=program_digest, identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    if tuple(payloads) != IDENTITY_MEMBERS:
        return _pre_refusal(
            "identity_member_set_mismatch", {}, program_digest=program_digest,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
        )
    if (
        type(expected_identity_binding) is not dict
        or tuple(binding) != IDENTITY_MEMBERS
        or identity_binding_issues(
            binding, expected=canonical, identity_schema_version=identity_schema_version
        )
        or not type_exact_equal(binding, canonical)
        or not type_exact_equal(payloads, projection)
    ):
        return _pre_refusal(
            "identity_binding_mismatch", {}, program_digest=program_digest,
            identity_payloads=identity_payloads, identity_binding=expected_identity_binding,
        )
    try:
        certificate = TerminalPolicyJoinCertificate(
            terminal=terminal_clone, step=step_clone, spec=spec_clone, rollout=rollout_clone,
            relation_evidence=evidence, residuals=_residuals(), identity_payloads=payloads,
            identity_binding=binding, identity_schema_version=identity_schema_version,
        )
    except Exception as exc:
        return _pre_refusal(
            "parent_recovery_mismatch", {"error": type(exc).__name__},
            program_digest=program_digest, identity_payloads=identity_payloads,
            identity_binding=expected_identity_binding,
        )
    if expected_certificate_digest is not None and (
        not _hex_digest(expected_certificate_digest)
        or certificate.certificate_digest != expected_certificate_digest
    ):
        return post_binding_refusal(
            "record_digest_mismatch", "terminal_policy_join", {},
            program_digest=expected_policy_program_digest, identity_binding=binding,
        )
    return certificate


def validate_terminal_policy_join(
    certificate: TerminalPolicyJoinCertificate,
    *,
    expected_terminal_program_digest: str,
    expected_terminal_identity_binding: Mapping[str, Any],
    expected_terminal_certificate_digest: str,
    expected_policy_program_digest: str,
    expected_step_identity_binding: Mapping[str, Any],
    expected_step_digest: str,
    expected_spec_digest: str,
    expected_rollout_digest: str,
    expected_identity_binding: Mapping[str, Any],
    expected_certificate_digest: str | None = None,
) -> tuple[str, ...]:
    """Deeply rebuild a P4 certificate against every detached parent pin."""
    if type(certificate) is not TerminalPolicyJoinCertificate:
        return ("CERTIFICATE_TYPE",)
    try:
        wire = certificate.as_dict()
    except Exception:
        return ("CERTIFICATE_WIRE",)
    rebuilt = compile_terminal_policy_join(
        certificate.terminal, certificate.step, certificate.spec, certificate.rollout,
        expected_terminal_program_digest=expected_terminal_program_digest,
        expected_terminal_identity_binding=expected_terminal_identity_binding,
        expected_terminal_certificate_digest=expected_terminal_certificate_digest,
        expected_policy_program_digest=expected_policy_program_digest,
        expected_step_identity_binding=expected_step_identity_binding,
        expected_step_digest=expected_step_digest,
        expected_spec_digest=expected_spec_digest,
        expected_rollout_digest=expected_rollout_digest,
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
        replay = terminal_policy_join_from_mapping(deepcopy(wire))
        if not type_exact_equal(replay.as_dict(), wire):
            issues.append("STRICT_WIRE")
    except Exception:
        issues.append("STRICT_WIRE")
    return tuple(dict.fromkeys(issues))


def recover_terminal_parent(certificate: TerminalPolicyJoinCertificate) -> FiniteTerminalCertificate:
    if type(certificate) is not TerminalPolicyJoinCertificate:
        raise ValueError("terminal parent recovery requires TerminalPolicyJoinCertificate")
    return FiniteTerminalCertificate.from_mapping(deepcopy(certificate.terminal.as_dict()))


def recover_policy_step_parent(certificate: TerminalPolicyJoinCertificate) -> PolicyStepRecord:
    if type(certificate) is not TerminalPolicyJoinCertificate:
        raise ValueError("policy parent recovery requires TerminalPolicyJoinCertificate")
    return step_from_mapping(deepcopy(certificate.step.as_dict()))


def recover_legacy_rollout_parent(
    certificate: TerminalPolicyJoinCertificate,
) -> list[int] | tuple[list[int], list[dict[str, Any]]]:
    if type(certificate) is not TerminalPolicyJoinCertificate:
        raise ValueError("rollout parent recovery requires TerminalPolicyJoinCertificate")
    return certificate.rollout.recover_raw_output()

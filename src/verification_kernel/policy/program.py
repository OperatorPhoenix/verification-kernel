"""Pure one-step Pi/Sel/T/G compiler for the finite FP-12 policy class."""
from __future__ import annotations

import math
from typing import Any, Mapping

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..protocol.manifest import manifest_digest
from ..terminal.schema import canonical_identity_binding, identity_binding_issues
from .schema import (
    POLICY_SCHEMA_VERSION,
    CompletePolicyState,
    FinitePolicyProgram,
    GuardClause,
    GuardResult,
    PolicyID,
    PolicyRefusal,
    PolicyStepRecord,
    PolicyTapeSlice,
    ProcessorResult,
    SelectionResult,
    TransitionResult,
    external_items_digest,
    guard_result_issues,
    post_binding_refusal,
    pre_binding_refusal,
    processor_result_issues,
    program_issues,
    score_row_digest,
    selection_result_issues,
    state_issues,
    step_from_mapping,
    strict_json_snapshot,
    tape_issues,
    transition_result_issues,
    type_exact_equal,
)

__all__ = [
    "process_score",
    "select_event",
    "transition_state",
    "evaluate_guard",
    "compile_policy_step",
    "validate_policy_step",
    "execution_identity_projection",
]


def _digest(tag: str, payload: Any) -> str:
    return manifest_digest({tag: payload, "schema_version": POLICY_SCHEMA_VERSION})


def _issues_detail(issues: tuple[str, ...]) -> dict[str, Any]:
    return {"issues": list(issues)}


def _program_refusal(program: Any, stage: str, issues: tuple[str, ...]) -> PolicyRefusal:
    support_rows = getattr(program, "support_rows", ())
    if type(support_rows) is not tuple:
        support_rows = ()
    if "NUMERICAL_ENVIRONMENT" in issues:
        reason = "numerical_environment_mismatch"
    elif any(issue.endswith("SUPPORT_DUPLICATE") for issue in issues):
        reason = "duplicate_support"
    elif any(
        issue.endswith("SUPPORT_TYPE")
        and type(getattr(row, "support", None)) is tuple
        and not row.support
        for issue in issues
        for row in support_rows
    ):
        reason = "empty_support"
    elif "TRANSITION_KEY_DUPLICATE" in issues:
        reason = "transition_ambiguous"
    elif any(issue.startswith("PROCESSOR_") for issue in issues):
        reason = "processor_contract_mismatch"
    else:
        reason = "program_contract_mismatch"
    program_digest = getattr(program, "program_record_digest", None)
    if not (type(program_digest) is str and len(program_digest) == 64
            and all(char in "0123456789abcdef" for char in program_digest)):
        program_digest = None
    try:
        program_wire = program.as_dict()
        attempted_payloads = program_wire["identity_payloads"]
        attempted_binding = program_wire["identity_binding"]
    except Exception:
        attempted_payloads = getattr(program, "identity_payloads", {})
        attempted_binding = getattr(program, "identity_binding", {})
    return pre_binding_refusal(
        reason,
        stage,
        _issues_detail(issues),
        attempted_identity_payloads=attempted_payloads,
        attempted_identity_binding=attempted_binding,
        program_digest=program_digest,
    )


def _exact_array(value: Any, *, length: int | None = None) -> tuple[str, ...]:
    issues: list[str] = []
    if type(value) is not np.ndarray:
        return ("ARRAY_TYPE",)
    if value.dtype != np.dtype(np.float64):
        issues.append("ARRAY_DTYPE")
    if value.ndim != 1:
        issues.append("ARRAY_RANK")
    if not value.flags.c_contiguous:
        issues.append("ARRAY_ORDER")
    if value.dtype.kind in "fc" and not bool(np.all(np.isfinite(value))):
        issues.append("ARRAY_NONFINITE")
    if length is not None and value.ndim == 1 and value.size != length:
        issues.append("ARRAY_LENGTH")
    return tuple(issues)


def _result_digest_ok(tag: str, result: Any) -> bool:
    try:
        return result.result_digest == _digest(tag, result.semantic_dict())
    except Exception:
        return False


def _rank_indices(values: np.ndarray) -> tuple[int, ...]:
    return tuple(int(index) for index in np.argsort(-values, kind="stable"))


def _rank_groups(values: np.ndarray, support: tuple[PolicyID, ...]) -> tuple[tuple[PolicyID, ...], ...]:
    order = _rank_indices(values)
    groups: list[list[PolicyID]] = []
    previous: np.float64 | None = None
    for index in order:
        value = np.float64(values[index])
        if previous is None or bool(value != previous):
            groups.append([])
            previous = value
        groups[-1].append(support[index])
    return tuple(tuple(group) for group in groups)


def _renormalize(values: np.ndarray) -> np.ndarray | None:
    if type(values) is not np.ndarray or values.dtype != np.dtype(np.float64) or values.ndim != 1 or not values.size:
        return None
    total = np.float64(values.sum(dtype=np.float64))
    if not math.isfinite(float(total)) or not bool(total > 0):
        return None
    normalized = values.copy(order="C")
    normalized /= total
    if not bool(np.all(np.isfinite(normalized))) or bool(np.any(normalized < 0)):
        return None
    return normalized


def _cut_splits_tie(values: np.ndarray, rank: tuple[int, ...], keep_count: int) -> bool:
    if keep_count <= 0 or keep_count >= len(rank):
        return False
    threshold = np.float64(values[rank[keep_count - 1]])
    return any(bool(np.float64(values[index]) == threshold) for index in rank[keep_count:])


def _processor_program_issues(
    program: FinitePolicyProgram,
    processed: ProcessorResult,
) -> tuple[str, ...]:
    """Bind a self-valid processor result back to the declared program semantics."""
    issues: list[str] = []
    if processed.program_digest != program.program_record_digest:
        issues.append("PROGRAM_DIGEST")
    if processed.candidate_order != program.candidate_order:
        issues.append("CANDIDATE_ORDER")
    try:
        if score_row_digest(processed.score_parent, program.candidate_order) != processed.score_digest:
            issues.append("SCORE_PARENT_DIGEST")
    except Exception:
        issues.append("SCORE_PARENT")
    if processed.mode != program.processor.mode:
        issues.append("MODE")
    rows = tuple(row for row in program.support_rows if row.state_digest == processed.state_digest)
    if len(rows) != 1:
        return tuple(dict.fromkeys([*issues, "SUPPORT_ROW_COUNT"]))
    row = rows[0]
    if processed.support_row_digest != row.row_digest:
        issues.append("SUPPORT_ROW_DIGEST")
    if processed.support != row.support:
        issues.append("SUPPORT")
    if _exact_array(processed.score_parent, length=len(program.candidate_order)):
        return tuple(dict.fromkeys([*issues, "SCORE_PARENT"]))
    candidate_index = {candidate: index for index, candidate in enumerate(program.candidate_order)}
    try:
        raw = np.ascontiguousarray(np.asarray([
            processed.score_parent[candidate_index[candidate]] for candidate in row.support
        ], dtype=np.float64))
    except Exception:
        return tuple(dict.fromkeys([*issues, "SCORE_SUPPORT_EXTRACTION"]))
    if not _same_array(processed.raw_scores, raw):
        issues.append("RAW_SCORES")

    total = np.float64(0.0)
    for value in raw:
        total = np.float64(total + np.float64(value))
    mean = np.float64(total / np.float64(len(raw)))
    centered = np.empty_like(raw)
    for index, value in enumerate(raw):
        centered[index] = np.float64(np.float64(value) - mean)
    if not _same_array(processed.centered_scores, centered):
        issues.append("CENTER")
    trace: list[dict[str, Any]] = [
        {"stage": "support", "status": "EXECUTED", "support": [item.as_dict() for item in row.support]},
        {"stage": "center", "status": "DIAGNOSTIC", "mean": float(mean)},
    ]

    if program.processor.mode == "greedy":
        eligible = row.support
        masses = raw
        if processed.probabilities is not None or processed.eligible_probabilities is not None:
            issues.append("GREEDY_MASS")
        if processed.eligible_support != eligible:
            issues.append("GREEDY_SUPPORT")
    else:
        temperature = program.processor.temperature
        if type(temperature) is not float:
            return tuple(dict.fromkeys([*issues, "TEMPERATURE"]))
        probabilities = _renormalize(np.ascontiguousarray(
            np.exp((raw - raw.max()) / temperature), dtype=np.float64
        ))
        if probabilities is None:
            return tuple(dict.fromkeys([*issues, "NORMALIZATION"]))
        if not _same_array(processed.probabilities, probabilities):
            issues.append("PROBABILITIES")
        eligible = row.support
        masses = probabilities.copy(order="C")
        trace.append({"stage": "temperature", "status": "EXECUTED", "temperature": temperature})

        top_k = program.processor.top_k
        if top_k is not None:
            if top_k > len(eligible):
                issues.append("TOP_K_RANGE")
            elif top_k == len(eligible):
                trace.append({"stage": "top_k", "status": "SKIPPED_IDENTITY", "top_k": top_k})
            else:
                rank = _rank_indices(masses)
                if _cut_splits_tie(masses, rank, top_k):
                    issues.append("TOP_K_TIE")
                keep = set(rank[:top_k])
                kept = tuple(index for index in range(len(eligible)) if index in keep)
                prior_support = eligible
                eligible = tuple(prior_support[index] for index in kept)
                normalized = _renormalize(np.ascontiguousarray(masses[list(kept)], dtype=np.float64))
                if normalized is None:
                    issues.append("TOP_K_NORMALIZATION")
                else:
                    masses = normalized
                trace.append({
                    "stage": "top_k", "status": "EXECUTED", "top_k": top_k,
                    "rank_order": [prior_support[index].as_dict() for index in rank],
                })

        top_p = program.processor.top_p
        if top_p is not None:
            if top_p == 1.0:
                trace.append({"stage": "top_p", "status": "SKIPPED_IDENTITY", "top_p": top_p})
            elif masses.size:
                rank = _rank_indices(masses)
                ranked_cdf = np.cumsum(masses[list(rank)], dtype=np.float64)
                keep_count = int(np.searchsorted(ranked_cdf, np.float64(top_p), side="left")) + 1
                if not (0 < keep_count <= len(rank)):
                    issues.append("TOP_P_RANGE")
                else:
                    if _cut_splits_tie(masses, rank, keep_count):
                        issues.append("TOP_P_TIE")
                    keep = set(rank[:keep_count])
                    kept = tuple(index for index in range(len(eligible)) if index in keep)
                    prior_support = eligible
                    eligible = tuple(prior_support[index] for index in kept)
                    normalized = _renormalize(np.ascontiguousarray(masses[list(kept)], dtype=np.float64))
                    if normalized is None:
                        issues.append("TOP_P_NORMALIZATION")
                    else:
                        masses = normalized
                    trace.append({
                        "stage": "top_p", "status": "EXECUTED", "top_p": top_p,
                        "rank_order": [prior_support[index].as_dict() for index in rank],
                        "keep_count": keep_count,
                    })
        if processed.eligible_support != eligible:
            issues.append("ELIGIBLE_SUPPORT")
        if not _same_array(processed.eligible_probabilities, masses):
            issues.append("ELIGIBLE_PROBABILITIES")

    rank = _rank_indices(masses)
    if processed.rank_order != tuple(eligible[index] for index in rank):
        issues.append("RANK_ORDER")
    if processed.rank_groups != _rank_groups(masses, eligible):
        issues.append("RANK_GROUPS")
    try:
        if not type_exact_equal(processed.semantic_dict()["trace"], trace):
            issues.append("TRACE")
    except Exception:
        issues.append("TRACE")
    return tuple(dict.fromkeys(issues))


def _selection_program_issues(
    program: FinitePolicyProgram,
    selection: SelectionResult,
    *,
    tape_slice: PolicyTapeSlice | None = None,
    state: CompletePolicyState | None = None,
) -> tuple[str, ...]:
    """Bind selection mode and realized draw ownership to program/tape authority."""
    issues: list[str] = []
    expected_selector = program.processor.selector
    processor = selection.processor_parent
    owned_tape = selection.tape_slice
    if selection.program_digest != program.program_record_digest:
        issues.append("PROGRAM_DIGEST")
    if selection.processor_digest != processor.result_digest:
        issues.append("PROCESSOR_DIGEST")
    if selection.tape_digest != owned_tape.tape_digest:
        issues.append("OWNED_TAPE_DIGEST")
    processor_issues = _processor_program_issues(program, processor)
    issues.extend(f"PROCESSOR_{issue}" for issue in processor_issues)
    if selection.selector != expected_selector:
        issues.append("SELECTOR_MODE")
    if selection.tie_owners != (selection.selected_event_id,):
        issues.append("OWNER")
    if state is not None:
        if processor.state_digest != state.state_digest:
            issues.append("STATE_DIGEST")
    if tape_slice is not None:
        try:
            if not type_exact_equal(owned_tape.as_dict(), tape_slice.as_dict()):
                issues.append("TAPE_PARENT")
        except Exception:
            issues.append("TAPE_PARENT")

    if expected_selector == "greedy_first_declared":
        support = processor.support
        if len(owned_tape.uniforms) != 0 or selection.consumed_uniforms != 0 or selection.cdf is not None:
            issues.append("GREEDY_TAPE")
        if support:
            maximum = np.float64(processor.raw_scores.max())
            contenders = tuple(index for index, value in enumerate(processor.raw_scores)
                               if bool(value == maximum))
            selected_index = contenders[0]
            selected_event = support[selected_index]
            expected_trace = [{
                "stage": "greedy", "rule": "first_declared",
                "maximal_contenders": [support[index].as_dict() for index in contenders],
            }]
            if (selection.selected_support_index != selected_index
                    or selection.selected_event_id != selected_event):
                issues.append("GREEDY_OWNER")
            try:
                if not type_exact_equal(selection.semantic_dict()["trace"], expected_trace):
                    issues.append("TRACE")
            except Exception:
                issues.append("TRACE")
    else:
        support = processor.eligible_support
        masses = processor.eligible_probabilities
        if (len(owned_tape.uniforms) != 1 or selection.consumed_uniforms != 1
                or type(masses) is not np.ndarray or not len(support)):
            issues.append("SAMPLED_TAPE")
        else:
            cdf = np.cumsum(masses, dtype=np.float64)
            cdf[-1] = np.float64(1.0)
            uniform = np.float64(owned_tape.uniforms[0])
            selected_index = int(np.searchsorted(cdf, uniform, side="right"))
            selected_event = support[selected_index]
            if not _same_array(selection.cdf, cdf):
                issues.append("CDF")
            if (selection.selected_support_index != selected_index
                    or selection.selected_event_id != selected_event):
                issues.append("CDF_OWNER")
            expected_trace = [{"stage": "inverse_cdf", "side": "right", "uniform": float(uniform)}]
            try:
                if not type_exact_equal(selection.semantic_dict()["trace"], expected_trace):
                    issues.append("TRACE")
            except Exception:
                issues.append("TRACE")
    return tuple(dict.fromkeys(issues))


def _transition_program_issues(
    program: FinitePolicyProgram,
    transition: TransitionResult,
) -> tuple[str, ...]:
    """Bind a transition result to the exact declared table row and state literal."""
    issues: list[str] = []
    if transition.program_digest != program.program_record_digest:
        issues.append("PROGRAM_DIGEST")
    rows = tuple(
        row for row in program.transition_rows
        if row.state_digest == transition.pre_state_digest
        and row.event_id == transition.selected_event_id
        and row.external_items_digest == transition.external_items_digest
    )
    if len(rows) != 1:
        return tuple(dict.fromkeys([*issues, "TRANSITION_ROW_COUNT"]))
    row = rows[0]
    if transition.transition_row_digest != row.row_digest:
        issues.append("TRANSITION_ROW_DIGEST")
    try:
        if not type_exact_equal(transition.next_state.as_dict(), row.next_state.as_dict()):
            issues.append("NEXT_STATE")
    except Exception:
        issues.append("NEXT_STATE")
    if transition.next_state_digest != row.next_state.state_digest:
        issues.append("NEXT_STATE_DIGEST")
    return tuple(dict.fromkeys(issues))


def process_score(
    program: FinitePolicyProgram,
    score: np.ndarray,
    state: CompletePolicyState,
) -> ProcessorResult | PolicyRefusal:
    """Apply the declared support/processor law without touching a model or RNG."""
    p_issues = program_issues(program)
    if p_issues:
        return _program_refusal(program, "processor", p_issues)
    s_issues = state_issues(state)
    if s_issues:
        return pre_binding_refusal(
            "state_contract_mismatch", "processor", _issues_detail(s_issues),
            program_digest=program.program_record_digest,
        )
    score_issues = _exact_array(score, length=len(program.candidate_order))
    if score_issues:
        reason = "non_finite_score" if "ARRAY_NONFINITE" in score_issues else "score_contract_mismatch"
        return pre_binding_refusal(
            reason, "processor", _issues_detail(score_issues), program_digest=program.program_record_digest
        )
    rows = tuple(row for row in program.support_rows if row.state_digest == state.state_digest)
    if len(rows) != 1:
        return pre_binding_refusal(
            "state_support_mismatch", "processor", {"matching_rows": len(rows)},
            program_digest=program.program_record_digest,
        )
    row = rows[0]
    candidate_index = {candidate: index for index, candidate in enumerate(program.candidate_order)}
    if not row.support:
        return pre_binding_refusal(
            "empty_support", "processor", {}, program_digest=program.program_record_digest
        )
    if len(set(row.support)) != len(row.support):
        return pre_binding_refusal(
            "duplicate_support", "processor", {}, program_digest=program.program_record_digest
        )
    try:
        indices = tuple(candidate_index[candidate] for candidate in row.support)
    except KeyError:
        return pre_binding_refusal(
            "state_support_mismatch", "processor", {"issues": ["UNKNOWN_SUPPORT_ID"]},
            program_digest=program.program_record_digest,
        )
    raw = np.asarray([score[index] for index in indices], dtype=np.float64)
    raw = np.ascontiguousarray(raw)
    total = np.float64(0.0)
    for value in raw:
        total = np.float64(total + np.float64(value))
    mean = np.float64(total / np.float64(len(raw)))
    centered = np.empty_like(raw)
    for index, value in enumerate(raw):
        centered[index] = np.float64(np.float64(value) - mean)
    base_trace: list[dict[str, Any]] = [
        {"stage": "support", "status": "EXECUTED", "support": [item.as_dict() for item in row.support]},
        {"stage": "center", "status": "DIAGNOSTIC", "mean": float(mean)},
    ]
    if program.processor.mode == "greedy":
        rank = _rank_indices(raw)
        return ProcessorResult(
            program.program_record_digest, score, program.candidate_order, state.state_digest, row.row_digest,
            "greedy", row.support, raw, centered, None, row.support, None,
            _rank_groups(raw, row.support), tuple(row.support[index] for index in rank), tuple(base_trace),
        )

    temperature = program.processor.temperature
    if not (type(temperature) is float):
        raise AssertionError('type(temperature) is float')
    shifted = (raw - raw.max()) / temperature
    probabilities = np.exp(shifted)
    probabilities = _renormalize(np.ascontiguousarray(probabilities, dtype=np.float64))
    if probabilities is None:
        return pre_binding_refusal(
            "normalization_failure", "processor", {"stage": "temperature"},
            program_digest=program.program_record_digest,
        )
    support = row.support
    eligible = support
    masses = probabilities.copy(order="C")
    trace = [*base_trace, {"stage": "temperature", "status": "EXECUTED", "temperature": temperature}]

    top_k = program.processor.top_k
    if top_k is not None:
        if top_k > len(eligible):
            return pre_binding_refusal(
                "processor_contract_mismatch", "processor", {"issues": ["TOP_K_RANGE"]},
                program_digest=program.program_record_digest,
            )
        if top_k == len(eligible):
            trace.append({"stage": "top_k", "status": "SKIPPED_IDENTITY", "top_k": top_k})
        else:
            rank = _rank_indices(masses)
            if _cut_splits_tie(masses, rank, top_k):
                return pre_binding_refusal(
                    "ambiguous_truncation_tie", "processor", {"stage": "top_k", "top_k": top_k},
                    program_digest=program.program_record_digest,
                )
            keep = set(rank[:top_k])
            kept_indices = tuple(index for index in range(len(eligible)) if index in keep)
            eligible = tuple(eligible[index] for index in kept_indices)
            normalized = _renormalize(np.ascontiguousarray(masses[list(kept_indices)], dtype=np.float64))
            if normalized is None:
                return pre_binding_refusal(
                    "normalization_failure", "processor", {"stage": "top_k"},
                    program_digest=program.program_record_digest,
                )
            masses = normalized
            trace.append({"stage": "top_k", "status": "EXECUTED", "top_k": top_k,
                          "rank_order": [support[index].as_dict() for index in rank]})

    top_p = program.processor.top_p
    if top_p is not None:
        if top_p == 1.0:
            trace.append({"stage": "top_p", "status": "SKIPPED_IDENTITY", "top_p": top_p})
        else:
            rank = _rank_indices(masses)
            ranked_cdf = np.cumsum(masses[list(rank)], dtype=np.float64)
            keep_count = int(np.searchsorted(ranked_cdf, np.float64(top_p), side="left")) + 1
            if keep_count < 1 or keep_count > len(rank):
                return pre_binding_refusal(
                    "normalization_failure", "processor", {"stage": "top_p"},
                    program_digest=program.program_record_digest,
                )
            if _cut_splits_tie(masses, rank, keep_count):
                return pre_binding_refusal(
                    "ambiguous_truncation_tie", "processor", {"stage": "top_p", "top_p": top_p},
                    program_digest=program.program_record_digest,
                )
            keep = set(rank[:keep_count])
            kept_indices = tuple(index for index in range(len(eligible)) if index in keep)
            ranked_ids = [eligible[index].as_dict() for index in rank]
            eligible = tuple(eligible[index] for index in kept_indices)
            normalized = _renormalize(np.ascontiguousarray(masses[list(kept_indices)], dtype=np.float64))
            if normalized is None:
                return pre_binding_refusal(
                    "normalization_failure", "processor", {"stage": "top_p"},
                    program_digest=program.program_record_digest,
                )
            masses = normalized
            trace.append({"stage": "top_p", "status": "EXECUTED", "top_p": top_p,
                          "rank_order": ranked_ids, "keep_count": keep_count})

    final_rank = _rank_indices(masses)
    return ProcessorResult(
        program.program_record_digest, score, program.candidate_order, state.state_digest, row.row_digest,
        "sampled", row.support, raw, centered, probabilities, eligible, masses,
        _rank_groups(masses, eligible), tuple(eligible[index] for index in final_rank), tuple(trace),
    )


def select_event(
    program: FinitePolicyProgram,
    processed: ProcessorResult,
    tape_slice: PolicyTapeSlice,
) -> SelectionResult | PolicyRefusal:
    p_issues = program_issues(program)
    if p_issues:
        return _program_refusal(program, "selector", p_issues)
    processed_issues = processor_result_issues(processed)
    if processed_issues:
        return pre_binding_refusal(
            "parent_digest_mismatch", "selector", {"parent": "processor", "issues": list(processed_issues)},
            program_digest=program.program_record_digest,
        )
    if processed.program_digest != program.program_record_digest:
        return pre_binding_refusal(
            "parent_digest_mismatch", "selector", {"parent": "program"},
            program_digest=program.program_record_digest,
        )
    processor_program_issues = _processor_program_issues(program, processed)
    if processor_program_issues:
        return pre_binding_refusal(
            "parent_digest_mismatch", "selector",
            {"parent": "processor_program", "issues": list(processor_program_issues)},
            program_digest=program.program_record_digest,
        )
    t_issues = tape_issues(tape_slice)
    if t_issues:
        return pre_binding_refusal(
            "tape_contract_mismatch", "selector", _issues_detail(t_issues),
            program_digest=program.program_record_digest,
        )
    if processed.mode == "greedy":
        if len(tape_slice.uniforms) != 0:
            return pre_binding_refusal(
                "uniform_cardinality_mismatch", "selector", {"expected": 0, "actual": len(tape_slice.uniforms)},
                program_digest=program.program_record_digest,
            )
        maximum = np.float64(processed.raw_scores.max())
        owner_indices = tuple(index for index, value in enumerate(processed.raw_scores) if bool(value == maximum))
        selected_index = owner_indices[0]
        selected_owner = processed.support[selected_index]
        contenders = tuple(processed.support[index] for index in owner_indices)
        return SelectionResult(
            program.program_record_digest, processed, tape_slice,
            "greedy_first_declared", selected_owner, selected_index, (selected_owner,), 0, None,
            ({"stage": "greedy", "rule": "first_declared",
              "maximal_contenders": [item.as_dict() for item in contenders]},),
        )

    if len(tape_slice.uniforms) != 1:
        return pre_binding_refusal(
            "uniform_cardinality_mismatch", "selector", {"expected": 1, "actual": len(tape_slice.uniforms)},
            program_digest=program.program_record_digest,
        )
    uniform = np.float64(tape_slice.uniforms[0])
    if not math.isfinite(float(uniform)) or bool(uniform < 0) or not bool(uniform < 1):
        return pre_binding_refusal(
            "invalid_uniform", "selector", {"uniform": float(uniform)},
            program_digest=program.program_record_digest,
        )
    probabilities = processed.eligible_probabilities
    if probabilities is None or not len(probabilities) or not bool(probabilities[-1] > 0):
        return pre_binding_refusal(
            "normalization_failure", "selector", {"stage": "cdf"},
            program_digest=program.program_record_digest,
        )
    cdf = np.cumsum(probabilities, dtype=np.float64)
    earlier = cdf[:-1]
    if (not bool(np.all(np.isfinite(cdf))) or bool(np.any(earlier < 0)) or bool(np.any(earlier > 1))
            or (len(cdf) > 1 and bool(np.any(cdf[1:] < cdf[:-1])))):
        return pre_binding_refusal(
            "normalization_failure", "selector", {"stage": "cdf"},
            program_digest=program.program_record_digest,
        )
    cdf[-1] = np.float64(1.0)
    selected_index = int(np.searchsorted(cdf, uniform, side="right"))
    if selected_index < 0 or selected_index >= len(cdf) or not bool(probabilities[selected_index] > 0):
        return pre_binding_refusal(
            "selector_undefined", "selector", {"selected_index": selected_index},
            program_digest=program.program_record_digest,
        )
    event = processed.eligible_support[selected_index]
    return SelectionResult(
        program.program_record_digest, processed, tape_slice,
        "inverse_cdf_right", event, selected_index, (event,), 1, cdf,
        ({"stage": "inverse_cdf", "side": "right", "uniform": float(uniform)},),
    )


def transition_state(
    program: FinitePolicyProgram,
    state: CompletePolicyState,
    selection: SelectionResult,
    tape_slice: PolicyTapeSlice,
) -> TransitionResult | PolicyRefusal:
    p_issues = program_issues(program)
    if p_issues:
        return _program_refusal(program, "transition", p_issues)
    if state_issues(state):
        return pre_binding_refusal(
            "state_contract_mismatch", "transition", _issues_detail(state_issues(state)),
            program_digest=program.program_record_digest,
        )
    selection_issues = selection_result_issues(selection)
    if selection_issues:
        return pre_binding_refusal(
            "parent_digest_mismatch", "transition", {"parent": "selection", "issues": list(selection_issues)},
            program_digest=program.program_record_digest,
        )
    if selection.program_digest != program.program_record_digest:
        return pre_binding_refusal(
            "parent_digest_mismatch", "transition", {"parent": "program"},
            program_digest=program.program_record_digest,
        )
    t_issues = tape_issues(tape_slice)
    if t_issues:
        return pre_binding_refusal(
            "tape_contract_mismatch", "transition", _issues_detail(t_issues),
            program_digest=program.program_record_digest,
        )
    if selection.tape_digest != tape_slice.tape_digest:
        return pre_binding_refusal(
            "parent_digest_mismatch", "transition", {"issues": ["SELECTION_TAPE_PARENT"]},
            program_digest=program.program_record_digest,
        )
    if state.tape_cursor != tape_slice.start:
        return pre_binding_refusal(
            "tape_cursor_mismatch", "transition",
            {"expected": state.tape_cursor, "actual": tape_slice.start},
            program_digest=program.program_record_digest,
        )
    selection_program_issues = _selection_program_issues(
        program, selection, tape_slice=tape_slice, state=state
    )
    if selection_program_issues:
        return pre_binding_refusal(
            "parent_digest_mismatch", "transition",
            {"parent": "selection_program", "issues": list(selection_program_issues)},
            program_digest=program.program_record_digest,
        )
    key = (state.state_digest, selection.selected_event_id, tape_slice.external_items_digest)
    rows = tuple(
        row for row in program.transition_rows
        if (row.state_digest, row.event_id, row.external_items_digest) == key
    )
    if not rows:
        return pre_binding_refusal(
            "transition_undefined", "transition", {"key": [state.state_digest,
                selection.selected_event_id.as_dict(), tape_slice.external_items_digest]},
            program_digest=program.program_record_digest,
        )
    if len(rows) != 1:
        return pre_binding_refusal(
            "transition_ambiguous", "transition", {"matching_rows": len(rows)},
            program_digest=program.program_record_digest,
        )
    row = rows[0]
    next_state = row.next_state
    transition_issues: list[str] = []
    if next_state.time != state.time + 1:
        transition_issues.append("TIME_ADVANCE")
    if next_state.tape_cursor != tape_slice.end:
        transition_issues.append("TAPE_CURSOR_ADVANCE")
    if transition_issues:
        return pre_binding_refusal(
            "transition_state_mismatch", "transition", {"issues": transition_issues},
            program_digest=program.program_record_digest,
        )
    return TransitionResult(
        program.program_record_digest, state.state_digest, selection.result_digest,
        tape_slice.tape_digest, tape_slice.external_items_digest, row.row_digest,
        selection.selected_event_id, next_state,
    )


def _clause_matches(clause: GuardClause, state_digest: str, event: PolicyID) -> bool:
    if clause.match_kind == "always":
        return True
    if clause.match_kind == "state_digest":
        return clause.state_digest == state_digest
    if clause.match_kind == "event":
        return clause.event_id == event
    return clause.state_digest == state_digest and clause.event_id == event


def evaluate_guard(
    program: FinitePolicyProgram,
    transition: TransitionResult,
    selection: SelectionResult,
) -> GuardResult | PolicyRefusal:
    p_issues = program_issues(program)
    if p_issues:
        return _program_refusal(program, "guard", p_issues)
    transition_issues = transition_result_issues(transition)
    if transition_issues:
        return pre_binding_refusal(
            "parent_digest_mismatch", "guard", {"parent": "transition", "issues": list(transition_issues)},
            program_digest=program.program_record_digest,
        )
    selection_issues = selection_result_issues(selection)
    if selection_issues:
        return pre_binding_refusal(
            "parent_digest_mismatch", "guard", {"parent": "selection", "issues": list(selection_issues)},
            program_digest=program.program_record_digest,
        )
    if (transition.program_digest != program.program_record_digest
            or selection.program_digest != program.program_record_digest
            or transition.selection_digest != selection.result_digest
            or transition.selected_event_id != selection.selected_event_id
            or transition.pre_state_digest != selection.processor_parent.state_digest
            or transition.tape_digest != selection.tape_digest
            or transition.external_items_digest != selection.tape_slice.external_items_digest):
        return pre_binding_refusal(
            "parent_digest_mismatch", "guard", {"issues": ["PARENT_CHAIN"]},
            program_digest=program.program_record_digest,
        )
    selection_program_issues = _selection_program_issues(program, selection)
    transition_program_issues = _transition_program_issues(program, transition)
    if selection_program_issues or transition_program_issues:
        return pre_binding_refusal(
            "parent_digest_mismatch", "guard", {
                "selection_program_issues": list(selection_program_issues),
                "transition_program_issues": list(transition_program_issues),
            }, program_digest=program.program_record_digest,
        )
    evaluated = tuple(clause.clause_id for clause in program.guard_clauses)
    matching = tuple(
        clause for clause in program.guard_clauses
        if _clause_matches(clause, transition.next_state_digest, selection.selected_event_id)
    )
    if not matching:
        return pre_binding_refusal(
            "guard_undefined", "guard", {"evaluated_clause_ids": list(evaluated)},
            program_digest=program.program_record_digest,
        )
    priority = min(clause.priority for clause in matching)
    owners = tuple(clause for clause in matching if clause.priority == priority)
    dispositions = {(clause.disposition, clause.route_target) for clause in owners}
    if len(dispositions) != 1:
        return pre_binding_refusal(
            "guard_conflict", "guard", {"owner_clause_ids": [clause.clause_id for clause in owners]},
            program_digest=program.program_record_digest,
        )
    disposition, route_target = next(iter(dispositions))
    return GuardResult(
        program.program_record_digest, transition.result_digest, selection.result_digest,
        transition.next_state_digest, selection.selected_event_id, evaluated,
        tuple(clause.clause_id for clause in matching), tuple(clause.clause_id for clause in owners),
        priority, disposition, route_target,
    )


def execution_identity_projection(
    program: FinitePolicyProgram,
    score_digest: str,
    pre_state: CompletePolicyState,
    tape_slice: PolicyTapeSlice,
    processor: ProcessorResult,
    selection: SelectionResult,
    transition: TransitionResult,
    guard: GuardResult,
) -> dict[str, Any]:
    """Return the four load-bearing execution identity payloads frozen in Run Queue §18."""
    processor_identity = {
        key: ({"NA": "not_declared"} if value is None else value)
        for key, value in program.processor.as_dict().items()
    }
    pre_state_wire = pre_state.semantic_dict()
    post_state_wire = transition.next_state.semantic_dict()
    return {
        "branch": {"pre": pre_state_wire["branch"], "post": post_state_wire["branch"]},
        "committee": {"pre": pre_state_wire["committee"], "post": post_state_wire["committee"]},
        "policy": {
            "program_record_digest": program.program_record_digest,
            "processor": processor_identity,
            "selected_event_id": selection.selected_event_id.as_dict(),
            "transition_row_digest": transition.transition_row_digest,
            "guard_owner_clause_ids": list(guard.owner_clause_ids),
        },
        "artifact": {
            "score_digest": score_digest,
            "pre_state_digest": pre_state.state_digest,
            "tape_digest": tape_slice.tape_digest,
            "processor_digest": processor.result_digest,
            "selection_digest": selection.result_digest,
            "transition_digest": transition.result_digest,
            "guard_digest": guard.result_digest,
        },
    }


def _execution_identity_issues(
    payloads: Any,
    binding: Any,
    projection: Mapping[str, Any],
    *,
    identity_schema_version: str,
) -> tuple[str, ...]:
    issues: list[str] = []
    if identity_schema_version != IDENTITY_SCHEMA_VERSION:
        issues.append("IDENTITY_SCHEMA")
    if type(payloads) is not dict or set(payloads) != set(IDENTITY_MEMBERS):
        issues.append("IDENTITY_PAYLOAD_MEMBERS")
        return tuple(issues)
    if type(binding) is not dict:
        issues.append("IDENTITY_BINDING_TYPE")
        return tuple(issues)
    try:
        snapshot = strict_json_snapshot(payloads, path="execution.identity_payloads")
        canonical = canonical_identity_binding(snapshot)
    except Exception:
        return tuple(issues + ["IDENTITY_PAYLOAD_WIRE"])
    if (identity_binding_issues(binding, expected=canonical, identity_schema_version=identity_schema_version)
            or not type_exact_equal(canonical, binding)):
        issues.append("IDENTITY_BINDING")
    for member, expected in projection.items():
        if member not in payloads or not type_exact_equal(payloads[member], expected):
            issues.append(f"IDENTITY_{member.upper()}_CROSSBIND")
    return tuple(dict.fromkeys(issues))


def compile_policy_step(
    program: FinitePolicyProgram,
    score: np.ndarray,
    state: CompletePolicyState,
    tape_slice: PolicyTapeSlice,
    *,
    identity_payloads: Mapping[str, Any],
    identity_binding: Mapping[str, Any],
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
) -> PolicyStepRecord | PolicyRefusal:
    p_issues = program_issues(program)
    if p_issues:
        return _program_refusal(program, "compile", p_issues)
    if type(identity_schema_version) is not str or identity_schema_version != IDENTITY_SCHEMA_VERSION:
        attempted_schema = {
            "type": type(identity_schema_version).__name__,
            "value": str(identity_schema_version),
        }
        return pre_binding_refusal(
            "identity_schema_mismatch", "compile", {"expected": IDENTITY_SCHEMA_VERSION,
                                                       "actual": attempted_schema},
            attempted_identity_payloads=identity_payloads,
            attempted_identity_binding=identity_binding,
            program_digest=program.program_record_digest,
        )
    if type(identity_payloads) is not dict or set(identity_payloads) != set(IDENTITY_MEMBERS):
        return pre_binding_refusal(
            "identity_member_set_mismatch", "compile", {},
            attempted_identity_payloads=identity_payloads,
            attempted_identity_binding=identity_binding,
            program_digest=program.program_record_digest,
        )
    try:
        payload_snapshot = strict_json_snapshot(identity_payloads, path="execution.identity_payloads")
        canonical = canonical_identity_binding(payload_snapshot)
    except Exception as exc:
        return pre_binding_refusal(
            "invalid_identity_binding", "compile", {"error": type(exc).__name__},
            attempted_identity_payloads=identity_payloads,
            attempted_identity_binding=identity_binding,
            program_digest=program.program_record_digest,
        )
    if (type(identity_binding) is not dict
            or identity_binding_issues(identity_binding, expected=canonical)
            or not type_exact_equal(identity_binding, canonical)):
        return pre_binding_refusal(
            "identity_binding_mismatch", "compile", {},
            attempted_identity_payloads=payload_snapshot,
            attempted_identity_binding=identity_binding,
            program_digest=program.program_record_digest,
        )

    def attempted(refusal: PolicyRefusal) -> PolicyRefusal:
        return pre_binding_refusal(
            refusal.reason, refusal.stage, refusal.detail,
            attempted_identity_payloads=payload_snapshot,
            attempted_identity_binding=identity_binding,
            program_digest=program.program_record_digest,
        )

    pre_state_issues = state_issues(state)
    pre_tape_issues = tape_issues(tape_slice)
    if not pre_state_issues and not pre_tape_issues and state.tape_cursor != tape_slice.start:
        return pre_binding_refusal(
            "tape_cursor_mismatch", "compile",
            {"expected": state.tape_cursor, "actual": tape_slice.start},
            attempted_identity_payloads=payload_snapshot,
            attempted_identity_binding=identity_binding,
            program_digest=program.program_record_digest,
        )

    processor = process_score(program, score, state)
    if isinstance(processor, PolicyRefusal):
        return attempted(processor)
    selection = select_event(program, processor, tape_slice)
    if isinstance(selection, PolicyRefusal):
        return attempted(selection)
    transition = transition_state(program, state, selection, tape_slice)
    if isinstance(transition, PolicyRefusal):
        return attempted(transition)
    guard = evaluate_guard(program, transition, selection)
    if isinstance(guard, PolicyRefusal):
        return attempted(guard)
    score_digest = processor.score_digest
    projection = execution_identity_projection(
        program, score_digest, state, tape_slice, processor, selection, transition, guard
    )
    identity_issues = _execution_identity_issues(
        payload_snapshot, identity_binding, projection, identity_schema_version=identity_schema_version
    )
    if identity_issues:
        return pre_binding_refusal(
            "identity_binding_mismatch", "compile", _issues_detail(identity_issues),
            attempted_identity_payloads=payload_snapshot,
            attempted_identity_binding=identity_binding,
            program_digest=program.program_record_digest,
        )
    residuals = {
        "r_alg": 0.0,
        "r_identity": 0.0,
        "r_policy": 0.0,
        "r_time": 0.0,
        "r_parent": {"NA": "forward_relation"},
        "r_native": {"NA": "pure_array_plant"},
        "r_endpoint": {"NA": "no_edit"},
    }
    return PolicyStepRecord(
        program, score, score_digest, state, tape_slice, processor, selection, transition, guard,
        transition.next_state, guard.disposition, guard.route_target, residuals,
        payload_snapshot, canonical, identity_schema_version,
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


def _independent_rank(values: np.ndarray) -> tuple[int, ...]:
    return tuple(sorted(range(len(values)), key=lambda index: (-float(values[index]), index)))


def _independent_groups(
    values: np.ndarray,
    support: tuple[PolicyID, ...],
) -> tuple[tuple[PolicyID, ...], ...]:
    groups: list[list[PolicyID]] = []
    previous: np.float64 | None = None
    for index in _independent_rank(values):
        value = np.float64(values[index])
        if previous is None or bool(value != previous):
            groups.append([])
            previous = value
        groups[-1].append(support[index])
    return tuple(tuple(group) for group in groups)


def _independent_normalize(values: np.ndarray) -> np.ndarray:
    result = np.ascontiguousarray(values, dtype=np.float64).copy(order="C")
    total = np.float64(result.sum(dtype=np.float64))
    result /= total
    return result


def _independent_step_issues(record: PolicyStepRecord) -> tuple[str, ...]:
    """Recompose Pi/Sel/T/G without calling any public compiler operation."""
    issues: list[str] = []
    program = record.program
    rows = tuple(row for row in program.support_rows if row.state_digest == record.pre_state.state_digest)
    if len(rows) != 1:
        return ("INDEPENDENT_SUPPORT_ROW",)
    row = rows[0]
    candidate_index = {candidate: index for index, candidate in enumerate(program.candidate_order)}
    try:
        raw = np.empty(len(row.support), dtype=np.float64)
        for index, candidate in enumerate(row.support):
            raw[index] = np.float64(record.score[candidate_index[candidate]])
    except Exception:
        return ("INDEPENDENT_SUPPORT_EXTRACTION",)
    total = np.float64(0.0)
    for value in raw:
        total = np.float64(total + np.float64(value))
    mean = np.float64(total / np.float64(len(raw)))
    centered = np.empty_like(raw)
    for index, value in enumerate(raw):
        centered[index] = np.float64(np.float64(value) - mean)
    if record.processor.support != row.support or not _same_array(record.processor.raw_scores, raw):
        issues.append("INDEPENDENT_PROCESSOR_SUPPORT")
    if not _same_array(record.processor.centered_scores, centered):
        issues.append("INDEPENDENT_PROCESSOR_CENTER")
    base_trace: list[dict[str, Any]] = [
        {"stage": "support", "status": "EXECUTED", "support": [item.as_dict() for item in row.support]},
        {"stage": "center", "status": "DIAGNOSTIC", "mean": float(mean)},
    ]

    eligible = row.support
    eligible_masses: np.ndarray | None = None
    if program.processor.mode == "greedy":
        rank = _independent_rank(raw)
        if record.processor.probabilities is not None or record.processor.eligible_probabilities is not None:
            issues.append("INDEPENDENT_PROCESSOR_GREEDY_MASS")
        if record.processor.eligible_support != eligible:
            issues.append("INDEPENDENT_PROCESSOR_GREEDY_ELIGIBLE")
        if record.processor.rank_order != tuple(eligible[index] for index in rank):
            issues.append("INDEPENDENT_PROCESSOR_RANK")
        if record.processor.rank_groups != _independent_groups(raw, eligible):
            issues.append("INDEPENDENT_PROCESSOR_GROUPS")
        trace = base_trace
    else:
        temperature = program.processor.temperature
        if type(temperature) is not float:
            return tuple(issues + ["INDEPENDENT_PROCESSOR_TEMPERATURE"])
        shifted = (raw - raw.max()) / temperature
        weights = np.exp(shifted)
        probabilities = _independent_normalize(weights)
        if not _same_array(record.processor.probabilities, probabilities):
            issues.append("INDEPENDENT_PROCESSOR_SOFTMAX")
        eligible_masses = probabilities.copy(order="C")
        trace = [*base_trace, {
            "stage": "temperature", "status": "EXECUTED", "temperature": temperature,
        }]
        top_k = program.processor.top_k
        if top_k is not None:
            if top_k == len(eligible):
                trace.append({"stage": "top_k", "status": "SKIPPED_IDENTITY", "top_k": top_k})
            elif 0 < top_k < len(eligible):
                rank = _independent_rank(eligible_masses)
                cutoff = np.float64(eligible_masses[rank[top_k - 1]])
                if any(bool(np.float64(eligible_masses[index]) == cutoff) for index in rank[top_k:]):
                    issues.append("INDEPENDENT_PROCESSOR_TOP_K_TIE")
                keep = set(rank[:top_k])
                kept = tuple(index for index in range(len(eligible)) if index in keep)
                prior_support = eligible
                eligible = tuple(prior_support[index] for index in kept)
                eligible_masses = _independent_normalize(eligible_masses[list(kept)])
                trace.append({
                    "stage": "top_k", "status": "EXECUTED", "top_k": top_k,
                    "rank_order": [prior_support[index].as_dict() for index in rank],
                })
            else:
                issues.append("INDEPENDENT_PROCESSOR_TOP_K_RANGE")
        top_p = program.processor.top_p
        if top_p is not None and eligible_masses is not None:
            if top_p == 1.0:
                trace.append({"stage": "top_p", "status": "SKIPPED_IDENTITY", "top_p": top_p})
            else:
                rank = _independent_rank(eligible_masses)
                ranked_cdf = np.cumsum(eligible_masses[list(rank)], dtype=np.float64)
                keep_count = int(np.searchsorted(ranked_cdf, np.float64(top_p), side="left")) + 1
                if not (0 < keep_count <= len(rank)):
                    issues.append("INDEPENDENT_PROCESSOR_TOP_P_RANGE")
                else:
                    cutoff = np.float64(eligible_masses[rank[keep_count - 1]])
                    if any(bool(np.float64(eligible_masses[index]) == cutoff) for index in rank[keep_count:]):
                        issues.append("INDEPENDENT_PROCESSOR_TOP_P_TIE")
                    keep = set(rank[:keep_count])
                    kept = tuple(index for index in range(len(eligible)) if index in keep)
                    prior_support = eligible
                    ranked_ids = [prior_support[index].as_dict() for index in rank]
                    eligible = tuple(prior_support[index] for index in kept)
                    eligible_masses = _independent_normalize(eligible_masses[list(kept)])
                    trace.append({
                        "stage": "top_p", "status": "EXECUTED", "top_p": top_p,
                        "rank_order": ranked_ids, "keep_count": keep_count,
                    })
        if record.processor.eligible_support != eligible or not _same_array(
            record.processor.eligible_probabilities, eligible_masses
        ):
            issues.append("INDEPENDENT_PROCESSOR_TRUNCATION")
        if eligible_masses is not None:
            rank = _independent_rank(eligible_masses)
            if record.processor.rank_order != tuple(eligible[index] for index in rank):
                issues.append("INDEPENDENT_PROCESSOR_RANK")
            if record.processor.rank_groups != _independent_groups(eligible_masses, eligible):
                issues.append("INDEPENDENT_PROCESSOR_GROUPS")
    if not type_exact_equal(record.processor.semantic_dict()["trace"], trace):
        issues.append("INDEPENDENT_PROCESSOR_TRACE")

    if program.processor.mode == "greedy":
        maximum = np.float64(raw[0])
        for value in raw[1:]:
            if bool(np.float64(value) > maximum):
                maximum = np.float64(value)
        contenders = tuple(index for index, value in enumerate(raw) if bool(np.float64(value) == maximum))
        selected_index = contenders[0]
        selected = row.support[selected_index]
        selection_trace = [{
            "stage": "greedy", "rule": "first_declared",
            "maximal_contenders": [row.support[index].as_dict() for index in contenders],
        }]
        if (
            record.selection.selector != "greedy_first_declared"
            or record.selection.selected_event_id != selected
            or record.selection.selected_support_index != selected_index
            or record.selection.tie_owners != (selected,)
            or record.selection.consumed_uniforms != 0
            or record.selection.cdf is not None
        ):
            issues.append("INDEPENDENT_SELECTION_GREEDY")
    else:
        selection_trace = []
        if eligible_masses is None or len(record.tape_slice.uniforms) != 1:
            issues.append("INDEPENDENT_SELECTION_TAPE")
            selected = record.selection.selected_event_id
            selected_index = record.selection.selected_support_index
        else:
            uniform = np.float64(record.tape_slice.uniforms[0])
            cdf = np.cumsum(eligible_masses, dtype=np.float64)
            cdf[-1] = np.float64(1.0)
            selected_index = int(np.searchsorted(cdf, uniform, side="right"))
            selected = eligible[selected_index]
            selection_trace = [{"stage": "inverse_cdf", "side": "right", "uniform": float(uniform)}]
            if (
                record.selection.selector != "inverse_cdf_right"
                or record.selection.selected_event_id != selected
                or record.selection.selected_support_index != selected_index
                or record.selection.tie_owners != (selected,)
                or record.selection.consumed_uniforms != 1
                or not _same_array(record.selection.cdf, cdf)
            ):
                issues.append("INDEPENDENT_SELECTION_CDF")
    if not type_exact_equal(record.selection.semantic_dict()["trace"], selection_trace):
        issues.append("INDEPENDENT_SELECTION_TRACE")

    transition_rows = tuple(
        transition_row for transition_row in program.transition_rows
        if transition_row.state_digest == record.pre_state.state_digest
        and transition_row.event_id == selected
        and transition_row.external_items_digest == record.tape_slice.external_items_digest
    )
    if len(transition_rows) != 1:
        issues.append("INDEPENDENT_TRANSITION_ROW")
        next_state = record.transition.next_state
    else:
        transition_row = transition_rows[0]
        next_state = transition_row.next_state
        if (
            record.transition.transition_row_digest != transition_row.row_digest
            or record.transition.selected_event_id != selected
            or not type_exact_equal(record.transition.next_state.as_dict(), next_state.as_dict())
            or record.transition.next_state_digest != next_state.state_digest
        ):
            issues.append("INDEPENDENT_TRANSITION_STATE")
        if next_state.time != record.pre_state.time + 1 or next_state.tape_cursor != record.tape_slice.end:
            issues.append("INDEPENDENT_TRANSITION_TIME")

    evaluated = tuple(clause.clause_id for clause in program.guard_clauses)
    matching: list[GuardClause] = []
    for clause in program.guard_clauses:
        if clause.match_kind == "always":
            match = True
        elif clause.match_kind == "state_digest":
            match = clause.state_digest == next_state.state_digest
        elif clause.match_kind == "event":
            match = clause.event_id == selected
        else:
            match = clause.state_digest == next_state.state_digest and clause.event_id == selected
        if match:
            matching.append(clause)
    if not matching:
        issues.append("INDEPENDENT_GUARD_UNDEFINED")
    else:
        priority = min(clause.priority for clause in matching)
        owners = tuple(clause for clause in matching if clause.priority == priority)
        disposition = owners[0].disposition
        route_target = owners[0].route_target
        if any((clause.disposition, clause.route_target) != (disposition, route_target) for clause in owners[1:]):
            issues.append("INDEPENDENT_GUARD_CONFLICT")
        if (
            record.guard.evaluated_clause_ids != evaluated
            or record.guard.matching_clause_ids != tuple(clause.clause_id for clause in matching)
            or record.guard.owner_clause_ids != tuple(clause.clause_id for clause in owners)
            or record.guard.owner_priority != priority
            or record.guard.disposition != disposition
            or record.guard.route_target != route_target
        ):
            issues.append("INDEPENDENT_GUARD_RESULT")
    if (
        not type_exact_equal(record.post_state.as_dict(), next_state.as_dict())
        or record.disposition != record.guard.disposition
        or record.route_target != record.guard.route_target
        or record.post_state.time != record.pre_state.time + 1
        or record.pre_state.tape_cursor != record.tape_slice.start
        or record.post_state.tape_cursor != record.tape_slice.end
    ):
        issues.append("INDEPENDENT_APPEND")
    return tuple(dict.fromkeys(issues))


def validate_policy_step(
    record: PolicyStepRecord,
    *,
    expected_program_digest: str,
    expected_identity_binding: Mapping[str, Any],
    expected_record_digest: str | None = None,
) -> tuple[str, ...]:
    """Deeply and independently replay one step against external identity pins."""
    if type(record) is not PolicyStepRecord:
        return ("RECORD_TYPE",)
    issues: list[str] = []
    program = getattr(record, "program", None)
    score = getattr(record, "score", None)
    pre_state = getattr(record, "pre_state", None)
    tape_slice = getattr(record, "tape_slice", None)
    processor = getattr(record, "processor", None)
    selection = getattr(record, "selection", None)
    transition = getattr(record, "transition", None)
    guard = getattr(record, "guard", None)
    post_state = getattr(record, "post_state", None)
    program_ok = type(program) is FinitePolicyProgram
    pre_state_ok = type(pre_state) is CompletePolicyState
    tape_ok = type(tape_slice) is PolicyTapeSlice
    processor_ok = type(processor) is ProcessorResult
    selection_ok = type(selection) is SelectionResult
    transition_ok = type(transition) is TransitionResult
    guard_ok = type(guard) is GuardResult
    post_state_ok = type(post_state) is CompletePolicyState
    try:
        wire = record.as_dict()
    except Exception:
        wire = None
        issues.append("STRICT_WIRE")
    if type(getattr(record, "schema_version", None)) is not int or record.schema_version != POLICY_SCHEMA_VERSION:
        issues.append("SCHEMA_VERSION")
    if (type(getattr(record, "identity_schema_version", None)) is not str
            or record.identity_schema_version != IDENTITY_SCHEMA_VERSION):
        issues.append("IDENTITY_SCHEMA")
    program_digest = getattr(program, "program_record_digest", None)
    if (
        type(expected_program_digest) is not str
        or len(expected_program_digest) != 64
        or any(char not in "0123456789abcdef" for char in expected_program_digest)
        or program_digest != expected_program_digest
    ):
        issues.append("EXPECTED_PROGRAM_DIGEST")
    record_binding = None if wire is None else wire.get("identity_binding")
    if expected_identity_binding is getattr(record, "identity_binding", None):
        expected_binding_wire = record_binding
    elif type(expected_identity_binding) is dict:
        expected_binding_wire = expected_identity_binding
    else:
        expected_binding_wire = None
    if expected_binding_wire is None or not type_exact_equal(record_binding, expected_binding_wire):
        issues.append("EXPECTED_IDENTITY_BINDING")
    if expected_record_digest is not None and (
        type(expected_record_digest) is not str
        or len(expected_record_digest) != 64
        or any(char not in "0123456789abcdef" for char in expected_record_digest)
        or getattr(record, "record_digest", None) != expected_record_digest
    ):
        issues.append("EXPECTED_RECORD_DIGEST")

    issues.extend(f"PROGRAM_{issue}" for issue in program_issues(program))
    score_length = len(program.candidate_order) if program_ok and type(program.candidate_order) is tuple else None
    score_failures = _exact_array(score, length=score_length)
    issues.extend(f"SCORE_{issue}" for issue in score_failures)
    issues.extend(f"PRE_{issue}" for issue in state_issues(pre_state))
    issues.extend(f"TAPE_{issue}" for issue in tape_issues(tape_slice))
    issues.extend(f"PROCESSOR_{issue}" for issue in processor_result_issues(processor))
    issues.extend(f"SELECTION_{issue}" for issue in selection_result_issues(selection))
    issues.extend(f"TRANSITION_{issue}" for issue in transition_result_issues(transition))
    issues.extend(f"GUARD_{issue}" for issue in guard_result_issues(guard))
    issues.extend(f"POST_{issue}" for issue in state_issues(post_state))

    try:
        if (not program_ok
                or score_row_digest(score, program.candidate_order) != getattr(record, "score_digest", None)):
            issues.append("SCORE_DIGEST")
    except Exception:
        issues.append("SCORE_DIGEST")

    def parent_check(ready: bool, actual: Any, expected: Any, code: str) -> None:
        if ready and actual != expected:
            issues.append(code)

    parent_check(processor_ok and program_ok, getattr(processor, "program_digest", None), program_digest,
                 "PROCESSOR_PROGRAM_PARENT")
    parent_check(processor_ok and pre_state_ok, getattr(processor, "state_digest", None),
                 pre_state.state_digest if pre_state_ok else None,
                 "PROCESSOR_STATE_PARENT")
    parent_check(processor_ok, getattr(processor, "score_digest", None), getattr(record, "score_digest", None),
                 "PROCESSOR_SCORE_PARENT")
    if processor_ok and program_ok and (
        processor.candidate_order != program.candidate_order
        or not _same_array(processor.score_parent, score)
    ):
        issues.append("PROCESSOR_SCORE_SNAPSHOT_PARENT")
    parent_check(selection_ok and program_ok, getattr(selection, "program_digest", None), program_digest,
                 "SELECTION_PROGRAM_PARENT")
    parent_check(selection_ok and processor_ok, getattr(selection, "processor_digest", None),
                 processor.result_digest if processor_ok else None,
                 "SELECTION_PROCESSOR_PARENT")
    parent_check(selection_ok and tape_ok, getattr(selection, "tape_digest", None),
                 tape_slice.tape_digest if tape_ok else None,
                 "SELECTION_TAPE_PARENT")
    if selection_ok and processor_ok:
        try:
            if not type_exact_equal(selection.processor_parent.as_dict(), processor.as_dict()):
                issues.append("SELECTION_PROCESSOR_SNAPSHOT_PARENT")
        except Exception:
            issues.append("SELECTION_PROCESSOR_SNAPSHOT_PARENT")
    if selection_ok and tape_ok:
        try:
            if not type_exact_equal(selection.tape_slice.as_dict(), tape_slice.as_dict()):
                issues.append("SELECTION_TAPE_SNAPSHOT_PARENT")
        except Exception:
            issues.append("SELECTION_TAPE_SNAPSHOT_PARENT")
    parent_check(transition_ok and program_ok, getattr(transition, "program_digest", None), program_digest,
                 "TRANSITION_PROGRAM_PARENT")
    parent_check(transition_ok and pre_state_ok, getattr(transition, "pre_state_digest", None),
                 pre_state.state_digest if pre_state_ok else None,
                 "TRANSITION_STATE_PARENT")
    parent_check(transition_ok and selection_ok, getattr(transition, "selection_digest", None),
                 selection.result_digest if selection_ok else None,
                 "TRANSITION_SELECTION_PARENT")
    parent_check(transition_ok and tape_ok, getattr(transition, "tape_digest", None),
                 tape_slice.tape_digest if tape_ok else None,
                 "TRANSITION_TAPE_PARENT")
    parent_check(transition_ok and tape_ok, getattr(transition, "external_items_digest", None),
                 tape_slice.external_items_digest if tape_ok else None, "TRANSITION_EXTERNAL_PARENT")
    parent_check(guard_ok and program_ok, getattr(guard, "program_digest", None), program_digest,
                 "GUARD_PROGRAM_PARENT")
    parent_check(guard_ok and transition_ok, getattr(guard, "transition_digest", None),
                 transition.result_digest if transition_ok else None,
                 "GUARD_TRANSITION_PARENT")
    parent_check(guard_ok and selection_ok, getattr(guard, "selection_digest", None),
                 selection.result_digest if selection_ok else None,
                 "GUARD_SELECTION_PARENT")
    parent_check(guard_ok and transition_ok, getattr(guard, "post_state_digest", None),
                 transition.next_state_digest if transition_ok else None,
                 "GUARD_STATE_PARENT")
    if post_state_ok and transition_ok:
        try:
            if not type_exact_equal(post_state.as_dict(), transition.next_state.as_dict()):
                issues.append("POST_STATE_PARENT")
        except Exception:
            issues.append("POST_STATE_PARENT")
    if guard_ok and (
        getattr(record, "disposition", None) != guard.disposition
        or getattr(record, "route_target", None) != guard.route_target
    ):
        issues.append("DISPOSITION_PARENT")
    if pre_state_ok and tape_ok and pre_state.tape_cursor != tape_slice.start:
        issues.append("PRE_TAPE_CURSOR")
    if post_state_ok and tape_ok and post_state.tape_cursor != tape_slice.end:
        issues.append("POST_TAPE_CURSOR")

    if program_ok and processor_ok:
        try:
            issues.extend(f"PROCESSOR_PROGRAM_{issue}" for issue in _processor_program_issues(program, processor))
        except Exception:
            issues.append("PROCESSOR_PROGRAM_WIRE")
    if program_ok and selection_ok:
        try:
            issues.extend(f"SELECTION_PROGRAM_{issue}" for issue in _selection_program_issues(
                program, selection,
                tape_slice=tape_slice if tape_ok else None,
                state=pre_state if pre_state_ok else None,
            ))
        except Exception:
            issues.append("SELECTION_PROGRAM_WIRE")
    if program_ok and transition_ok:
        try:
            issues.extend(f"TRANSITION_PROGRAM_{issue}" for issue in _transition_program_issues(
                program, transition
            ))
        except Exception:
            issues.append("TRANSITION_PROGRAM_WIRE")

    if wire is not None:
        if all((program_ok, pre_state_ok, tape_ok, processor_ok, selection_ok, transition_ok, guard_ok)):
            try:
                payloads = wire["identity_payloads"]
                binding = wire["identity_binding"]
                canonical = canonical_identity_binding(payloads)
                if not type_exact_equal(canonical, binding):
                    issues.append("IDENTITY_BINDING")
                projection = execution_identity_projection(
                    program, getattr(record, "score_digest", None), pre_state, tape_slice,
                    processor, selection, transition, guard,
                )
                issues.extend(_execution_identity_issues(
                    payloads, binding, projection,
                    identity_schema_version=getattr(record, "identity_schema_version", None),
                ))
            except Exception:
                issues.append("IDENTITY_WIRE")
        else:
            issues.append("IDENTITY_WIRE")
        expected_residuals = {
            "r_alg": 0.0,
            "r_identity": 0.0,
            "r_policy": 0.0,
            "r_time": 0.0,
            "r_parent": {"NA": "forward_relation"},
            "r_native": {"NA": "pure_array_plant"},
            "r_endpoint": {"NA": "no_edit"},
        }
        if not type_exact_equal(wire.get("residuals"), expected_residuals):
            issues.append("RESIDUALS")
        try:
            if getattr(record, "record_digest", None) != _digest("policy_step_record", record.semantic_dict()):
                issues.append("RECORD_DIGEST")
        except Exception:
            issues.append("RECORD_DIGEST")
        try:
            if not type_exact_equal(step_from_mapping(wire).as_dict(), wire):
                issues.append("RECORD_ROUNDTRIP")
        except Exception:
            issues.append("RECORD_ROUNDTRIP")

    structural_ok = all((
        program_ok, type(score) is np.ndarray, pre_state_ok, tape_ok, processor_ok,
        selection_ok, transition_ok, guard_ok, post_state_ok,
    ))
    if structural_ok:
        try:
            issues.extend(_independent_step_issues(record))
        except Exception:
            issues.append("INDEPENDENT_WIRE")
    return tuple(dict.fromkeys(issues))

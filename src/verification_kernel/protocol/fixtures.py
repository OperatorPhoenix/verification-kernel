"""Planted protocol records for the protocol gate's negative controls."""
from __future__ import annotations

from typing import Any


def valid_manifest() -> dict[str, Any]:
    return {
        "schema_version": 1,
        "phase": "frozen",
        "reader": {"name": "bridge_margin", "exact_context": "frozen operating point", "certificate": "native residual <= 1e-9"},
        "unit": {"id_fields": ["event_id", "pair_id"], "source_fields": ["specimen_id"]},
        "selection": {
            "coordinate_fields": ["final_reflexivity"],
            "matched_fields": ["final_reflexivity"],
            "frozen_fields": ["final_reflexivity"],
            "target_access": "final_only",
        },
        "statistic": {
            "name": "paired endpoint margin", "kind": "trajectory", "direction": "greater",
            "endpoint_fields": ["final_reflexivity"], "selection_conditioned": True,
        },
        "null": {
            "kind": "within_match_pair_swap", "exchangeable_unit": "matched pair",
            "exchangeability_keys": ["pair_id"],
            "preserve_fields": ["checkpoint_id", "operating_point_id", "pair_id"], "validated": True,
        },
        "reachability": {"null_min": -1.0, "null_max": 1.0, "bar": 0.4},
        "guards": [{"name": "margin_floor", "policy": "flag", "report_by": ["checkpoint_id", "operating_point_id"]}],
        "evidence": {"spec_source": "independent", "score_mode": "absolute", "calibration": {"same_machinery": False, "n": 0}},
        "scope": {"licensed": "the stated registered association", "not_established": "a causal architectural interpretation"},
        "provenance": {"reader_revision": "reader@abc", "scorer_revision": "score@def", "input_hashes": ["weights@123"], "freeze_revision": "freeze@456"},
    }


def selection_leak_manifest() -> dict[str, Any]:
    value = valid_manifest()
    value["statistic"]["selection_conditioned"] = False
    return value


def bad_trajectory_manifest() -> dict[str, Any]:
    value = valid_manifest()
    value["null"]["preserve_fields"].remove("operating_point_id")
    return value


def thin_margin_manifest() -> dict[str, Any]:
    value = valid_manifest()
    value["guards"][0]["policy"] = "drop"
    return value


def saturated_manifest() -> dict[str, Any]:
    value = valid_manifest()
    value["evidence"] = {"spec_source": "image-derived", "score_mode": "absolute", "calibration": {"same_machinery": False, "n": 0}}
    return value


def good_sidecar_rows() -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    return (
        [{"event_id": "e1", "margin": 0.2}, {"event_id": "e2", "margin": 0.8}],
        [{"event_id": "e1", "condition": "low"}, {"event_id": "e2", "condition": "high"}],
    )


def duplicate_sidecar_rows() -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    base, sidecar = good_sidecar_rows()
    sidecar.append({"event_id": "e1", "condition": "duplicate"})
    return base, sidecar


def nested_factor_rows() -> list[dict[str, str]]:
    return [
        {"family": "a", "type": "alpha"}, {"family": "a", "type": "alpha"},
        {"family": "b", "type": "beta"}, {"family": "b", "type": "beta"},
    ]


def crossed_factor_rows() -> list[dict[str, str]]:
    return [
        {"family": "a", "type": "alpha"}, {"family": "a", "type": "beta"},
        {"family": "b", "type": "alpha"}, {"family": "b", "type": "beta"},
    ]


def certificate_events() -> list[dict[str, float | str]]:
    return [
        {"event_id": "e1", "residual": 2e-12},
        {"event_id": "e2", "residual": -4e-12},
    ]


def claim_evidence(protocol_digest: str, run_id: str) -> dict[str, Any]:
    return {
        "schema_version": 1,
        "claim_id": "bridge-association",
        "protocol_digest": protocol_digest,
        "run_id": run_id,
        "event_key_fields": ["event_id"],
        "certificate": {"residual_field": "residual", "tolerance": 1e-9},
        "statistic": {"name": "registered margin", "registered": True, "status": "pass"},
        "controls": [{"name": "matched null", "required": True, "status": "pass"}],
        "claim": {"requested_grain": "event", "evidence_grain": "event", "licensed_grains": ["event"]},
    }


def null_reference_rows() -> list[dict[str, float | str]]:
    common = {"checkpoint_id": "ckpt-1", "operating_point_id": "op-1", "pair_id": "pair-1"}
    return [
        {"event_id": "e1", "positive_signal": 1.0, **common},
        {"event_id": "e2", "positive_signal": 1.0, **common},
    ]


def null_draw_rows() -> list[dict[str, float | str]]:
    rows: list[dict[str, float | str]] = []
    for draw_id, score in (("d1", -0.2), ("d2", 0.2), ("d3", 0.7)):
        rows.extend([
            {"draw_id": draw_id, "event_id": "e1", "donor_event_id": "e1", "score": score, "positive_signal": 0.0},
            {"draw_id": draw_id, "event_id": "e2", "donor_event_id": "e2", "score": score, "positive_signal": 0.0},
        ])
    return rows


def null_audit_spec() -> dict[str, Any]:
    return {
        "schema_version": 1,
        "key_fields": ["event_id"],
        "draw_field": "draw_id",
        "donor_key_fields": ["donor_event_id"],
        "score_field": "score",
        "min_draws": 3,
        "positive_control": {"reference_field": "positive_signal", "null_field": "positive_signal", "direction": "greater", "min_gap": 0.5},
    }


def calibrated_manifest() -> dict[str, Any]:
    value = valid_manifest()
    value["evidence"] = {"spec_source": "image-derived", "score_mode": "relative", "calibration": {"same_machinery": True, "n": 2}}
    return value


def calibration_rows() -> list[dict[str, float]]:
    return [{"score": -0.1}, {"score": 0.1}]


def trajectory_alignment_spec() -> dict[str, Any]:
    return {
        "schema_version": 1,
        "trajectory_id_fields": ["neuron_id"],
        "event_id_field": "event_id",
        "checkpoint_field": "checkpoint_id",
        "checkpoint_order": ["c0", "c1", "c2"],
        "phase_field": "phase",
        "phase_by_checkpoint": {"c0": "early", "c1": "formation", "c2": "late"},
        "operating_point_identity_fields": ["operating_point_id"],
        "state_fields": ["state_id"],
        "score_fields": ["score"],
    }


def trajectory_rows() -> list[dict[str, float | str]]:
    phase = {"c0": "early", "c1": "formation", "c2": "late"}
    rows: list[dict[str, float | str]] = []
    for neuron, offset in (("n1", 0.0), ("n2", 0.1)):
        for index, checkpoint in enumerate(("c0", "c1", "c2")):
            rows.append({
                "event_id": f"{neuron}-{checkpoint}", "neuron_id": neuron,
                "checkpoint_id": checkpoint, "phase": phase[checkpoint],
                "operating_point_id": "prompt-a-pos-5", "state_id": f"state-{checkpoint}",
                "score": float(index) + offset,
            })
    return rows


def clustered_manifest() -> dict[str, Any]:
    """A frozen protocol whose null exchanges whole correlated FAMILIES (the [171] block grain, machine-readable)."""
    value = valid_manifest()
    value["unit"] = {"id_fields": ["event_id"], "source_fields": ["specimen_id"]}
    value["selection"] = {
        "coordinate_fields": ["condition"], "matched_fields": ["condition"],
        "frozen_fields": ["condition"], "target_access": "none",
    }
    value["statistic"] = {
        "name": "family-grain margin", "kind": "cross_section", "direction": "greater",
        "endpoint_fields": ["family_margin"], "selection_conditioned": False,
    }
    value["null"] = {
        "kind": "between_family_swap", "exchangeable_unit": "correlated family",
        "exchangeability_keys": ["family_id"], "preserve_fields": ["stratum_id"], "validated": True,
    }
    return value


def clustered_reference_rows() -> list[dict[str, Any]]:
    """Two correlated families (F1={s1,s2}, F2={s3,s4}) inside one matched stratum."""
    common = {"stratum_id": "strat-A", "positive_signal": 1.0}
    return [
        {"event_id": "s1", "family_id": "F1", **common},
        {"event_id": "s2", "family_id": "F1", **common},
        {"event_id": "s3", "family_id": "F2", **common},
        {"event_id": "s4", "family_id": "F2", **common},
    ]


def _clustered_draws(donor_by_target: dict[str, str]) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for draw_id, score in (("d1", -0.2), ("d2", 0.3), ("d3", 0.7)):
        for target in ("s1", "s2", "s3", "s4"):
            rows.append({"draw_id": draw_id, "event_id": target, "donor_event_id": donor_by_target[target],
                         "score": score, "positive_signal": 0.0})
    return rows


def block_respecting_draw_rows() -> list[dict[str, Any]]:
    """A whole-family swap F1<->F2: every family's members draw donors from a SINGLE other family (respects the block)."""
    return _clustered_draws({"s1": "s3", "s2": "s4", "s3": "s1", "s4": "s2"})


def flat_permutation_draw_rows() -> list[dict[str, Any]]:
    """A flat STATE-grain permutation: F1={s1,s2} scatters donors across F1 and F2 — the [171] anti-conservative split."""
    return _clustered_draws({"s1": "s1", "s2": "s3", "s3": "s2", "s4": "s4"})


def clustered_null_audit_spec() -> dict[str, Any]:
    return {
        "schema_version": 1,
        "key_fields": ["event_id"],
        "draw_field": "draw_id",
        "donor_key_fields": ["donor_event_id"],
        "score_field": "score",
        "min_draws": 3,
        "positive_control": {"reference_field": "positive_signal", "null_field": "positive_signal", "direction": "greater", "min_gap": 0.5},
    }

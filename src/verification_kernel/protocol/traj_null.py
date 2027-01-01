"""traj_null.py — the statistic-specific exchangeable-null GENERATOR for trajectory statistics (CERT-NULL,
FORWARD_MECHANICS §61.3 / PFOLLOW_PLAN.md §3).

The trajectory-null family already had two halves and was MISSING the third:

  - `trajectory.py` (`align_trajectory_rows`) is the ALIGNMENT lint the §61.3 debt names — it proves a
    checkpoint-indexed event table preserves `checkpoint_id` and `operating_point_id`. It GENERATES NOTHING.
  - `null_audit.py` (`audit_null_calibration`) is the AUDITOR — it validates that a REALIZED null is a genuine
    element of Sym(R) (donor map injective+surjective; `preserve_fields` agree; `exchangeability_keys` blocks
    map bijectively; `draw_scheme` = permutation vs an explicitly-named `resample_with_replacement`;
    FM.582/FM.583). It CONSUMES draws; it makes none.
  - THIS module is the generator: it PRODUCES the draws the auditor certifies, for a specific statistic, at a
    specific exchangeable grain. It mirrors the `nulls.py` house style — deterministic in `seed`, FROM-TAPE
    (it permutes the RECORDED per-block labels; no re-forward), records the exchangeable unit and every draw's
    permutation (no silent fallback).

THE EXCHANGEABILITY CLASS (PFOLLOW_PLAN.md §3.1/§3.2). For a p_follow condition-contrast under common random
numbers (CRN — base/edit/shams share one uniform tape per seed), the exchangeable unit is the SEED and the
label permuted within it is the CONDITION: an entropy-driven common-cause event fires all conditions at the
same step (a tie, conservative), and permuting the condition label within a seed is a genuine element of
Sym(R) that maps each seed-block to ITSELF bijectively and preserves checkpoint_id/operating_point_id
(constant within a seed). The per-STEP-within-ONE-trajectory grain has NO exact exchangeable null (FM.111: the
trajectory is not a Cartesian product of one-step cells — crossing an early selector wall changes every later
token; steps are not exchangeable). A per-step relabeling IS a valid Sym over the step SET, so the auditor
cannot catch it — the REFUSAL must live HERE, in the generator (`exchangeability_class`). The survivor-sorted
mean-p_follow climb is structurally guaranteed (napkin 20b) — typed vacuous, never shipped as a null.

HOW THE PAIRED STATISTIC MEETS null_audit's MEAN. `audit_null_calibration` summarizes each draw by the MEAN
over the reference set of the per-row null score, and requires that mean's empirical range to bracket the
declared bar (napkin 20b). A within-block permutation leaves the GLOBAL mean of the raw values INVARIANT (it
only relabels), so a raw-value null would give a degenerate range and the reachability check would be
inapplicable. This generator therefore emits the null score as the SIGNED paired contribution
`role[target_condition] · value[donor]` — the sign fixed by the TARGET's own condition, the value taken from
the (permuted) DONOR. Then the auditor's flat mean IS the paired-difference statistic and its range is
non-degenerate: the reachability guard becomes meaningful, exactly as napkin 20b requires. This is the
2-condition primary committed form; the k>2 Friedman-rank form supplies `roles` as the per-condition rank
weights.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Sequence

import numpy as np

from .schema import ProtocolIssue


# The exchangeable units that HAVE an exact label-exchangeability null for a trajectory statistic (they permute
# labels ACROSS MATCHED TRAJECTORIES), and the ones that do NOT (typed, not forced — PFOLLOW_PLAN.md §3.2).
ADMISSIBLE_UNITS = {
    "seed": "the CRN block — the shared-uniform-tape seed; permuting the condition label within a seed is an "
            "exact label-exchangeability null that respects the FM.111 trajectory dependence structure",
    "condition_within_seed": "an alias of 'seed' for the condition-contrast form",
    "matched_pair": "a matched trajectory pair (the within-pair swap)",
}
NONEXCHANGEABLE_UNITS = {
    "step": "per-step within ONE trajectory — steps are NOT exchangeable (FM.111: the trajectory is not a "
            "Cartesian product of one-step cells; crossing an early selector wall changes every later token). "
            "A per-step relabeling is a valid Sym over the step SET, so the AUDITOR cannot catch it — the "
            "admissible null is across matched trajectories, never across steps.",
    "survivor_mean": "the survivor-sorted mean p_follow(t) climb is structurally guaranteed (napkin 20b) — "
                     "no null can make it a discriminator; typed vacuous.",
}


def exchangeability_class(unit: str) -> dict[str, Any]:
    """Type a proposed exchangeable unit for a trajectory statistic. Returns
    {'admissible': bool, 'unit': str, 'reason': str}. Admissible units permute labels across MATCHED
    TRAJECTORIES; 'step' and 'survivor_mean' have NO exact exchangeable null (PFOLLOW_PLAN.md §3.2). The
    refusal of 'step' MUST live here because a per-step permutation is a valid Sym(R) the auditor would
    rubber-stamp — only the generator knows the FM.111 dependence structure it would destroy."""
    if unit in ADMISSIBLE_UNITS:
        return {"admissible": True, "unit": unit, "reason": ADMISSIBLE_UNITS[unit]}
    if unit in NONEXCHANGEABLE_UNITS:
        return {"admissible": False, "unit": unit, "reason": NONEXCHANGEABLE_UNITS[unit]}
    return {"admissible": False, "unit": unit,
            "reason": f"unknown exchangeable unit {unit!r} — not a declared trajectory-null class"}


def baseline_contrast_class() -> dict[str, Any]:
    """The Q4 SECONDARY form typed: a single-condition 'p_follow beats the untruncated baseline' claim. The
    baseline is the EXACT from-weights untruncated p_follow — a deterministic quantity — so its admissible
    null is an across-matched-trajectories baseline contrast with its OWN reachable-range print, NOT a
    permutation null. Returned typed so a caller cannot dress it as a permutation (gate)."""
    return {"draw_scheme": "baseline", "permutation": False,
            "reason": "the untruncated p_follow baseline is a deterministic from-weights quantity; the "
                      "single-condition claim uses an across-matched-trajectories baseline contrast with its "
                      "own reachable-range print, never a within-seed permutation null"}


@dataclass(frozen=True)
class TrajNull:
    """The generated null: a set of within-block label-permutation draws in null_audit format, or a typed
    REFUSED/VOID with the reason."""

    status: str                                     # "PASS" | "VOID" | "REFUSED"
    exchangeable_unit: str
    draw_scheme: str                                # "permutation"
    reference_rows: tuple[Mapping[str, Any], ...]
    null_rows: tuple[Mapping[str, Any], ...]
    permutations: tuple[Mapping[str, Any], ...]     # per-draw: {block -> [donor label per reference label]}
    issues: tuple[ProtocolIssue, ...]

    @property
    def ok(self) -> bool:
        return self.status == "PASS"

    def has_code(self, code: str) -> bool:
        return any(issue.code == code for issue in self.issues)


def _issue(code: str, path: str, message: str) -> ProtocolIssue:
    return ProtocolIssue(code=code, path=path, message=message)


def _event_key(block: Any, label: Any) -> str:
    return f"{block}||{label}"


def within_seed_permutation_null(
    events: Sequence[Mapping[str, Any]],
    n_draws: int,
    seed: int,
    *,
    unit: str = "seed",
    block_field: str = "seed",
    label_field: str = "condition",
    value_field: str = "value",
    roles: Mapping[Any, float] | None = None,
    preserve_fields: Sequence[str] = ("checkpoint_id", "operating_point_id"),
    key_field: str = "event_id",
    donor_field: str = "donor_event_id",
    draw_field: str = "draw_id",
    score_field: str = "score",
    control_field: str = "positive_signal",
) -> TrajNull:
    """Generate `n_draws` within-block label-permutation draws for a CRN trajectory statistic, in the
    null_audit format (feeds `audit_null_calibration` as Sym(R); FM.582/FM.583). Deterministic in `seed`;
    FROM-TAPE (it permutes the recorded per-block labels — no re-forward).

    Each `event` is a per-(block, label) trajectory statistic: a dict carrying `block_field` (the seed),
    `label_field` (the condition), `value_field` (the statistic — follow_frac / first_break / a within-seed
    rank), and every `preserve_fields`. Within each block the label is permuted independently per draw, so
    each block maps to itself BIJECTIVELY and checkpoint_id/operating_point_id (constant within a block) are
    preserved. The null score is the SIGNED paired contribution `role[target_label]·value[donor]` (see the
    module docstring) so the auditor's mean is the paired-difference statistic with a non-degenerate range.

    REFUSES a non-exchangeable `unit` (status 'REFUSED', FM.111). VOIDs (never ships) an unbalanced design, a
    block with <2 labels (a within-block permutation is then the identity — vacuous, napkin 20b), a duplicate
    (block, label), or a missing role/preserve field. `roles` defaults to {sorted labels: -1, +1} for the
    2-condition primary form; k>2 needs explicit rank weights."""
    cls = exchangeability_class(unit)
    if not cls["admissible"]:
        return TrajNull("REFUSED", unit, "permutation", (), (), (),
                        (_issue("nonexchangeable_unit", "unit", cls["reason"]),))

    issues: list[ProtocolIssue] = []
    if not isinstance(events, Sequence) or isinstance(events, (str, bytes)) or not events:
        return TrajNull("VOID", unit, "permutation", (), (), (),
                        (_issue("required_events", "events", "must be a non-empty sequence of (block,label) events"),))

    # Index events by (block, label); collect the global label set and per-block labels.
    by_key: dict[tuple[Any, Any], Mapping[str, Any]] = {}
    blocks: dict[Any, list[Any]] = {}
    labels: set[Any] = set()
    for idx, ev in enumerate(events):
        if not isinstance(ev, Mapping):
            issues.append(_issue("event_not_mapping", f"events[{idx}]", "must be an object"))
            continue
        missing = [f for f in (block_field, label_field, value_field, *preserve_fields) if f not in ev]
        if missing:
            issues.append(_issue("missing_event_field", f"events[{idx}]", f"missing fields {sorted(set(missing))}"))
            continue
        val = ev[value_field]
        if isinstance(val, bool) or not isinstance(val, (int, float)) or not np.isfinite(val):
            issues.append(_issue("nonfinite_value", f"events[{idx}].{value_field}", "must be finite numeric"))
            continue
        b, l = ev[block_field], ev[label_field]
        if (b, l) in by_key:
            issues.append(_issue("duplicate_event", f"events[{idx}]", f"duplicate (block,label)=({b!r},{l!r})"))
            continue
        by_key[(b, l)] = ev
        blocks.setdefault(b, []).append(l)
        labels.add(l)
    if issues:
        return TrajNull("VOID", unit, "permutation", (), (), (), tuple(issues))

    label_list = sorted(labels, key=repr)
    # Balanced CRN: every block runs every condition (so the within-block permutation is over the same set).
    for b, ls in blocks.items():
        if sorted(ls, key=repr) != label_list:
            issues.append(_issue("unbalanced_blocks", "events",
                                 f"block {b!r} labels {sorted(ls, key=repr)} != global {label_list}"))
    if len(label_list) < 2:
        issues.append(_issue("vacuous_permutation", "events",
                             f"only {len(label_list)} label(s): a within-block permutation is the identity "
                             f"(no null width, napkin 20b)"))
    # Roles for the signed paired contribution.
    if roles is None:
        if len(label_list) == 2:
            roles = {label_list[0]: -1.0, label_list[1]: +1.0}
        else:
            issues.append(_issue("roles_required", "roles",
                                 f"k={len(label_list)} conditions need explicit rank weights (the Friedman form)"))
    elif any(l not in roles for l in label_list):
        issues.append(_issue("roles_incomplete", "roles",
                             f"roles must cover every label {label_list}"))
    if issues:
        return TrajNull("VOID", unit, "permutation", (), (), (), tuple(issues))

    # Canonical reference rows (the REAL labeling; score = signed own contribution).
    reference_rows = []
    value = {(b, l): float(by_key[(b, l)][value_field]) for (b, l) in by_key}
    for b in sorted(blocks, key=repr):
        for l in label_list:
            ev = by_key[(b, l)]
            row = {key_field: _event_key(b, l), block_field: b, label_field: l,
                   value_field: value[(b, l)], score_field: roles[l] * value[(b, l)],
                   control_field: 1.0}
            for pf in preserve_fields:
                row[pf] = ev[pf]
            reference_rows.append(row)

    # The draws: an independent within-block permutation of the labels per draw, deterministic in `seed`.
    rng = np.random.default_rng(int(seed))
    null_rows = []
    permutations = []
    block_order = sorted(blocks, key=repr)
    for d in range(int(n_draws)):
        draw_id = f"d{d}"
        perm_record: dict[Any, list[Any]] = {}
        for b in block_order:
            donor_labels = [label_list[i] for i in rng.permutation(len(label_list))]
            perm_record[b] = donor_labels
            for tgt_i, tgt_label in enumerate(label_list):
                donor_label = donor_labels[tgt_i]
                null_rows.append({
                    draw_field: draw_id,
                    key_field: _event_key(b, tgt_label),
                    donor_field: _event_key(b, donor_label),
                    # SIGNED paired contribution: sign from the TARGET's own condition, value from the DONOR.
                    score_field: roles[tgt_label] * value[(b, donor_label)],
                    control_field: 0.0,
                })
        permutations.append({"draw_id": draw_id, "blocks": perm_record})

    return TrajNull("PASS", unit, "permutation", tuple(reference_rows), tuple(null_rows),
                    tuple(permutations), ())


def null_score_range(traj_null: TrajNull, *, draw_field: str = "draw_id", score_field: str = "score") -> tuple:
    """The empirical per-draw MEAN range of a generated null (the auditor's statistic), for the napkin-20b
    reachable-range print: (null_min, null_max, n_draws). A within-block permutation gives a NON-degenerate
    range only because the score is the signed paired contribution (module docstring)."""
    per_draw: dict[str, list[float]] = {}
    for row in traj_null.null_rows:
        per_draw.setdefault(row[draw_field], []).append(float(row[score_field]))
    means = [float(np.mean(v)) for v in per_draw.values() if v]
    if not means:
        return (None, None, 0)
    return (min(means), max(means), len(means))

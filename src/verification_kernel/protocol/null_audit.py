"""Audit declared null draws and calibration populations at event grain."""
from __future__ import annotations

from dataclasses import asdict, dataclass
import json
import math
from statistics import fmean
from typing import Any, Mapping, Sequence

from .manifest import lint_protocol_manifest
from .schema import ProtocolIssue


@dataclass(frozen=True)
class NullAudit:
    """A conservative PASS/VOID audit of a concrete null realization."""

    status: str
    draw_count: int
    null_min: float | None
    null_max: float | None
    positive_control_gap: float | None
    issues: tuple[ProtocolIssue, ...]

    @property
    def ok(self) -> bool:
        return self.status == "PASS"

    def has_code(self, code: str) -> bool:
        return any(issue.code == code for issue in self.issues)

    def as_dict(self) -> dict[str, Any]:
        return {
            **asdict(self),
            "ok": self.ok,
            "issues": [issue.as_dict() for issue in self.issues],
        }


def null_audit_template() -> dict[str, Any]:
    """Return an intentionally incomplete null/calibration audit declaration."""
    return {
        "schema_version": 1,
        "key_fields": ["event_id"],
        "draw_field": "draw_id",
        "donor_key_fields": ["donor_event_id"],
        "score_field": "REPLACE null statistic field",
        "min_draws": "REPLACE minimum draws",
        "positive_control": {
            "reference_field": "REPLACE positive-control field",
            "null_field": "REPLACE positive-control field",
            "direction": "greater",
            "min_gap": "REPLACE positive-control gap",
        },
        "calibration": {"score_field": "REPLACE calibration score field"},
    }


def _issue(issues: list[ProtocolIssue], code: str, path: str, message: str) -> None:
    issues.append(ProtocolIssue(code=code, path=path, message=message))


def _mapping(root: Mapping[str, Any], key: str, issues: list[ProtocolIssue], path: str = "") -> Mapping[str, Any] | None:
    value = root.get(key)
    here = f"{path}.{key}" if path else key
    if not isinstance(value, Mapping):
        _issue(issues, "required_mapping", here, "must be an object")
        return None
    return value


def _string(root: Mapping[str, Any], key: str, issues: list[ProtocolIssue], path: str = "") -> str | None:
    value = root.get(key)
    here = f"{path}.{key}" if path else key
    if not isinstance(value, str) or not value.strip():
        _issue(issues, "required_string", here, "must be a non-empty string")
        return None
    if value.startswith("REPLACE"):
        _issue(issues, "template_placeholder", here, "replace template placeholders before auditing")
    return value


def _strings(root: Mapping[str, Any], key: str, issues: list[ProtocolIssue], path: str = "") -> list[str] | None:
    value = root.get(key)
    here = f"{path}.{key}" if path else key
    if not isinstance(value, list) or not value or any(not isinstance(item, str) or not item.strip() for item in value):
        _issue(issues, "required_string_list", here, "must be a non-empty list of strings")
        return None
    if len(set(value)) != len(value):
        _issue(issues, "duplicate_field", here, "must not repeat a field name")
    if any(item.startswith("REPLACE") for item in value):
        _issue(issues, "template_placeholder", here, "replace template placeholders before auditing")
    return value


def _positive_int(root: Mapping[str, Any], key: str, issues: list[ProtocolIssue], path: str = "") -> int | None:
    value = root.get(key)
    here = f"{path}.{key}" if path else key
    if isinstance(value, bool) or not isinstance(value, int) or value < 1:
        _issue(issues, "required_positive_int", here, "must be an integer >= 1")
        return None
    return value


def _nonnegative(root: Mapping[str, Any], key: str, issues: list[ProtocolIssue], path: str = "") -> float | None:
    value = root.get(key)
    here = f"{path}.{key}" if path else key
    if isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(value) or value < 0:
        _issue(issues, "required_nonnegative_number", here, "must be a finite number >= 0")
        return None
    return float(value)


PERMUTATION = "permutation"
RESAMPLE_WITH_REPLACEMENT = "resample_with_replacement"
DRAW_SCHEMES = (PERMUTATION, RESAMPLE_WITH_REPLACEMENT)


def _draw_scheme(null_spec: Mapping[str, Any] | None, issues: list[ProtocolIssue]) -> str:
    """The declared draw scheme (FM.583).  ``permutation`` is the DEFAULT and the only scheme that earns the phrase
    "every draw permutes"; it carries the injectivity/surjectivity/block-bijection obligations.

    ``resample_with_replacement`` is a DIFFERENT null — it must be named explicitly AND state its own
    ``exchangeability_claim`` (what it holds fixed, and why its draws are exchangeable under it).  This is the point of
    the fix: a with-replacement draw is not a permutation null that happened to collide, and it may never be reached by
    a permutation null silently failing its obligation.  An unknown scheme is refused rather than defaulted."""
    if not isinstance(null_spec, Mapping):
        return PERMUTATION
    scheme = null_spec.get("draw_scheme", PERMUTATION)
    if scheme not in DRAW_SCHEMES:
        _issue(issues, "unknown_draw_scheme", "null.draw_scheme",
               f"must be one of {sorted(DRAW_SCHEMES)}; got {scheme!r}")
        return PERMUTATION                                    # refuse-and-bind: the strict obligations still apply
    if scheme == RESAMPLE_WITH_REPLACEMENT:
        claim = null_spec.get("exchangeability_claim")
        if not isinstance(claim, str) or not claim.strip():
            _issue(issues, "resample_missing_exchangeability_claim", "null.exchangeability_claim",
                   "a with-replacement null must declare its own exchangeability claim (a non-empty string): it is a "
                   "DIFFERENT null from the permutation null, not a relaxation of it")
    return scheme


def _key(row: Mapping[str, Any], fields: Sequence[str]) -> str:
    return json.dumps([row[field] for field in fields], sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def _mean_field(rows: Sequence[Mapping[str, Any]], field: str, issues: list[ProtocolIssue], path: str) -> float | None:
    values: list[float] = []
    for index, row in enumerate(rows):
        value = row.get(field) if isinstance(row, Mapping) else None
        if isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(value):
            _issue(issues, "missing_finite_field", f"{path}[{index}].{field}", "must be finite numeric")
        else:
            values.append(float(value))
    return float(fmean(values)) if len(values) == len(rows) and values else None


def _design_roles(
    rows: Sequence[Mapping[str, Any]], role_field: str | None, allowed_roles: set[str] | None,
    issues: list[ProtocolIssue], path: str,
) -> None:
    if role_field is None or allowed_roles is None:
        return
    if not isinstance(rows, Sequence) or isinstance(rows, (str, bytes)):
        return
    for index, row in enumerate(rows):
        if not isinstance(row, Mapping):
            continue
        role = row.get(role_field)
        if role == "target":
            _issue(issues, "design_target_access", f"{path}[{index}].{role_field}", "design-controls mode cannot receive target rows")
        elif role not in allowed_roles:
            _issue(issues, "invalid_design_role", f"{path}[{index}].{role_field}", f"must be one of {sorted(allowed_roles)}")


def audit_null_calibration(
    protocol: Mapping[str, Any],
    reference_rows: Sequence[Mapping[str, Any]],
    null_rows: Sequence[Mapping[str, Any]],
    audit: Mapping[str, Any],
    *,
    calibration_rows: Sequence[Mapping[str, Any]] = (),
    allow_design_controls: bool = False,
) -> NullAudit:
    """Audit a concrete null realization against its frozen protocol contract.

    Each null row names a target event via ``key_fields`` and the event from
    which its null value was drawn via ``donor_key_fields``.  The auditor proves
    donor and target agree on every protocol-declared preserved field, every
    draw covers every reference event exactly once, the registered bar lies in
    the empirical null range, and a declared positive control moves.  For
    image-derived protocols it additionally binds the realized calibration
    population to the frozen calibration count.

    THE PERMUTATION OBLIGATION (the FM.582/FM.583 fix).  The pre-fix auditor proved
    only that each draw supplies ONE ROW PER REFERENCE KEY and that donors preserve
    the protected fields.  It never checked the DONOR MAP.  Two different targets
    could draw the SAME donor, and the map need not be a permutation of the reference
    set at all — so the catalog phrase "every draw permutes" was strictly stronger
    than the source, and every matched-null p-value computed on this path inherited
    the gap.  The auditor now proves the donor map ``q_d`` is a genuine element of
    ``Sym(R)``:

    * ``donor_not_injective`` — two targets drew the same donor.  The issue message
      NAMES the colliding donor and every target key that collided on it.
    * ``donor_not_surjective`` — the donor image misses reference events (equivalently
      some donor is over-used).  The message names the un-drawn keys.

    Likewise the BLOCK clause is now a BIJECTION, not merely a no-split rule:

    * ``exchangeability_block_split`` — one target block drew from several donor
      blocks (the [171] anti-conservative shatter; pre-existing check).
    * ``exchangeability_block_reuse`` — several target blocks drew from ONE donor
      block.  The pre-fix code permitted this; it is not a permutation of blocks.
    * ``exchangeability_block_not_surjective`` — the donor-block image misses target
      blocks.

    SAMPLING WITH REPLACEMENT IS A DIFFERENT NULL, NOT A SILENT DEGRADATION OF THIS
    ONE.  A caller who genuinely wants resampling must say so EXPLICITLY, under its
    own name, with its own exchangeability claim: ``null.draw_scheme =
    "resample_with_replacement"`` plus a non-empty ``null.exchangeability_claim``
    stating what that null holds fixed and why its draws are exchangeable.  Under
    that scheme the injectivity/surjectivity/bijection obligations are lifted (they
    are not obligations OF that null) and everything else still binds.  The default
    scheme is ``"permutation"``; an unknown scheme is refused
    (``unknown_draw_scheme``), and a resampling scheme without its claim is refused
    (``resample_missing_exchangeability_claim``).  Absent an
    ``exchangeability_keys`` declaration the BLOCK checks are skipped (backward
    compatible; the prose ``exchangeable_unit`` remains advisory) — but the
    EVENT-grain permutation obligation above always binds under the default scheme.
    """
    issues: list[ProtocolIssue] = []
    protocol_report = lint_protocol_manifest(protocol, require_frozen=not allow_design_controls)
    issues.extend(protocol_report.issues)
    if allow_design_controls and (not isinstance(protocol, Mapping) or protocol.get("phase") != "design"):
        _issue(issues, "design_controls_requires_design_phase", "phase", "design-controls mode requires protocol phase='design'")
    if not isinstance(audit, Mapping):
        _issue(issues, "audit_mapping", "audit", "must be an object")
        audit = {}
    if audit.get("schema_version") != 1:
        _issue(issues, "schema_version", "audit.schema_version", "must equal 1")
    key_fields = _strings(audit, "key_fields", issues, "audit")
    donor_fields = _strings(audit, "donor_key_fields", issues, "audit")
    draw_field = _string(audit, "draw_field", issues, "audit")
    score_field = _string(audit, "score_field", issues, "audit")
    min_draws = _positive_int(audit, "min_draws", issues, "audit")
    design_role_field = None
    allowed_design_roles = None
    if allow_design_controls:
        if audit.get("design_control_only") is not True:
            _issue(issues, "design_controls_not_declared", "audit.design_control_only", "must be true in design-controls mode")
        design_role_field = _string(audit, "design_role_field", issues, "audit")
        declared_roles = _strings(audit, "allowed_design_roles", issues, "audit")
        if declared_roles is not None:
            allowed_design_roles = set(declared_roles)
            permitted = {"control", "calibration", "fixture"}
            if not allowed_design_roles or not allowed_design_roles <= permitted:
                _issue(issues, "invalid_design_role_set", "audit.allowed_design_roles", f"must be a non-empty subset of {sorted(permitted)}")
    if key_fields is not None and donor_fields is not None and len(key_fields) != len(donor_fields):
        _issue(issues, "donor_key_arity", "audit.donor_key_fields", "must have the same arity as key_fields")

    _design_roles(reference_rows, design_role_field, allowed_design_roles, issues, "reference_rows")
    _design_roles(null_rows, design_role_field, allowed_design_roles, issues, "null_rows")
    _design_roles(calibration_rows, design_role_field, allowed_design_roles, issues, "calibration_rows")
    reference: dict[str, Mapping[str, Any]] = {}
    if not isinstance(reference_rows, Sequence) or isinstance(reference_rows, (str, bytes)) or not reference_rows:
        _issue(issues, "required_reference_rows", "reference_rows", "must be a non-empty sequence of event objects")
    elif key_fields is not None:
        for index, row in enumerate(reference_rows):
            path = f"reference_rows[{index}]"
            if not isinstance(row, Mapping):
                _issue(issues, "event_not_mapping", path, "must be an object")
                continue
            missing = [field for field in key_fields if field not in row]
            if missing:
                _issue(issues, "missing_event_key", path, f"missing key fields {missing}")
                continue
            try:
                event_key = _key(row, key_fields)
            except (TypeError, ValueError):
                _issue(issues, "noncanonical_event_key", path, "key values must be JSON-serializable")
                continue
            if event_key in reference:
                _issue(issues, "duplicate_event_key", path, "reference event key is not unique")
            else:
                reference[event_key] = row

    null_by_draw: dict[str, dict[str, Mapping[str, Any]]] = {}
    null_scores: dict[str, list[float]] = {}
    # exchangeability_keys: the declared correlated BLOCK the permutation must move as a WHOLE unit ([171] made
    # executable — a flat state-grain permutation splits a correlated family and reads anti-conservative). Optional;
    # when declared, every draw's donor assignment is checked to keep each target block within a single donor block.
    null_spec_top = protocol.get("null") if isinstance(protocol, Mapping) else None
    exch_keys = ([field for field in null_spec_top["exchangeability_keys"] if isinstance(field, str)]
                 if isinstance(null_spec_top, Mapping) and isinstance(null_spec_top.get("exchangeability_keys"), list)
                 else [])
    # THE DRAW SCHEME (FM.583). "permutation" (the default, and the ONLY scheme the phrase "every draw permutes"
    # describes) carries the injectivity/surjectivity/block-bijection obligations below. Sampling WITH REPLACEMENT is a
    # DIFFERENT null with a different exchangeability claim — it must be named explicitly and declare that claim, never
    # arrived at by a permutation null silently failing to be one.
    scheme = _draw_scheme(null_spec_top, issues)
    permutation_required = scheme == PERMUTATION
    block_donors: dict[tuple[str, str], set[str]] = {}   # (draw_id, target_block) -> the donor blocks it drew from
    donor_targets: dict[tuple[str, str], list[str]] = {}  # (draw_id, donor_key)   -> the targets that drew it
    null_sequence = isinstance(null_rows, Sequence) and not isinstance(null_rows, (str, bytes)) and bool(null_rows)
    if not null_sequence:
        _issue(issues, "required_null_rows", "null_rows", "must be a non-empty sequence of draw rows")
    elif key_fields is not None and donor_fields is not None and draw_field is not None:
        preserve_fields = []
        null_spec = protocol.get("null") if isinstance(protocol, Mapping) else None
        if isinstance(null_spec, Mapping) and isinstance(null_spec.get("preserve_fields"), list):
            preserve_fields = [field for field in null_spec["preserve_fields"] if isinstance(field, str)]
        for index, row in enumerate(null_rows):
            path = f"null_rows[{index}]"
            if not isinstance(row, Mapping):
                _issue(issues, "event_not_mapping", path, "must be an object")
                continue
            if draw_field not in row:
                _issue(issues, "missing_draw_id", path, f"missing {draw_field}")
                continue
            try:
                draw_id = json.dumps(row[draw_field], sort_keys=True, ensure_ascii=False, separators=(",", ":"))
            except (TypeError, ValueError):
                _issue(issues, "noncanonical_draw_id", f"{path}.{draw_field}", "must be JSON-serializable")
                continue
            missing_target = [field for field in key_fields if field not in row]
            missing_donor = [field for field in donor_fields if field not in row]
            if missing_target:
                _issue(issues, "missing_event_key", path, f"missing target key fields {missing_target}")
                continue
            if missing_donor:
                _issue(issues, "missing_donor_key", path, f"missing donor key fields {missing_donor}")
                continue
            try:
                target_key = _key(row, key_fields)
                donor_key = json.dumps([row[field] for field in donor_fields], sort_keys=True, ensure_ascii=False, separators=(",", ":"))
            except (TypeError, ValueError):
                _issue(issues, "noncanonical_event_key", path, "target/donor keys must be JSON-serializable")
                continue
            draw = null_by_draw.setdefault(draw_id, {})
            if target_key in draw:
                _issue(issues, "duplicate_null_target", path, "a draw may name each target event only once")
            draw[target_key] = row
            donor_targets.setdefault((draw_id, donor_key), []).append(target_key)     # the donor-map image, per draw
            target = reference.get(target_key)
            donor = reference.get(donor_key)
            if target is None:
                _issue(issues, "orphan_null_target", path, "target event is absent from the reference rows")
            if donor is None:
                _issue(issues, "orphan_null_donor", path, "donor event is absent from the reference rows")
            if target is not None and donor is not None:
                mismatched = [field for field in preserve_fields if target.get(field) != donor.get(field)]
                if mismatched:
                    _issue(issues, "null_preservation_violation", path, f"donor crosses preserved fields {mismatched}")
                if exch_keys:
                    missing_block = [key for key in exch_keys if key not in target or key not in donor]
                    if missing_block:
                        _issue(issues, "missing_exchangeability_key", path, f"target/donor missing block key(s) {missing_block}")
                    else:
                        target_block = _key(target, exch_keys)
                        block_donors.setdefault((draw_id, target_block), set()).add(_key(donor, exch_keys))
            if score_field is not None:
                value = row.get(score_field)
                if isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(value):
                    _issue(issues, "missing_null_score", f"{path}.{score_field}", "must be finite numeric")
                else:
                    null_scores.setdefault(draw_id, []).append(float(value))

    for draw_id, rows in null_by_draw.items():
        if set(rows) != set(reference):
            missing = len(set(reference) - set(rows))
            orphan = len(set(rows) - set(reference))
            _issue(issues, "incomplete_null_draw", f"draw[{draw_id}]", f"must cover every reference event exactly once (missing={missing}, orphan={orphan})")
    # ------------------------------------------------------------------------------------------------------------
    # THE PERMUTATION OBLIGATION (FM.582/FM.583). Everything above proves the TARGET side is a bijection onto the
    # reference set (one row per key, each key once). NOTHING above constrains the DONOR side: two targets could draw
    # the same donor and the donor map need not be onto R. That is not a permutation, and a matched-null p computed on
    # a non-permutation draw is not the p it claims to be. Prove Sym(R) explicitly — and NAME the colliding keys.
    # ------------------------------------------------------------------------------------------------------------
    if permutation_required:
        for draw_id in sorted(null_by_draw):
            drawn = {donor: tgts for (d, donor), tgts in donor_targets.items() if d == draw_id}
            collisions = {donor: sorted(tgts) for donor, tgts in drawn.items() if len(tgts) > 1}
            if collisions:
                named = "; ".join(f"donor {donor} drawn by targets {tgts}" for donor, tgts in sorted(collisions.items()))
                _issue(issues, "donor_not_injective", f"draw[{draw_id}]",
                       f"the donor map is NOT injective — {named}. A permutation null requires every target to draw a "
                       f"DISTINCT donor; sampling with replacement is a different null "
                       f"(declare null.draw_scheme='resample_with_replacement' with its own exchangeability_claim)")
            if reference:
                missing_donors = sorted(set(reference) - set(drawn))
                if missing_donors:
                    _issue(issues, "donor_not_surjective", f"draw[{draw_id}]",
                           f"the donor map is NOT surjective onto the reference set — never-drawn key(s) "
                           f"{missing_donors}. A permutation of R uses every reference event exactly once as a donor")
    # Whole-block permutation: a target block whose members drew donors from MORE THAN ONE donor block was SPLIT —
    # the flat state-grain permutation the family-grain exchangeable unit forbids (the [171] anti-conservative mode).
    for (draw_id, target_block), donor_blocks in block_donors.items():
        if len(donor_blocks) > 1:
            _issue(issues, "exchangeability_block_split", f"draw[{draw_id}]",
                   f"exchangeable block {target_block} split across donor blocks {sorted(donor_blocks)}; "
                   f"a permutation at exchangeability_keys={exch_keys} must move whole blocks, not split state grain")
    # ... and the BLOCK map must be a BIJECTION, not merely split-free: the pre-fix clause permitted SEVERAL target
    # blocks to reuse ONE donor block (FM.583), which is a block-grain sampling-with-replacement wearing a permutation's
    # name. Prove both directions at the block grain too.
    if permutation_required and exch_keys:
        for draw_id in sorted({d for (d, _b) in block_donors}):
            per_draw = {tb: db for (d, tb), db in block_donors.items() if d == draw_id}
            image: dict[str, list[str]] = {}
            for target_block, donor_blocks in per_draw.items():
                for db in donor_blocks:
                    image.setdefault(db, []).append(target_block)
            reused = {db: sorted(tbs) for db, tbs in image.items() if len(tbs) > 1}
            if reused:
                named = "; ".join(f"donor block {db} reused by target blocks {tbs}" for db, tbs in sorted(reused.items()))
                _issue(issues, "exchangeability_block_reuse", f"draw[{draw_id}]",
                       f"the block map is NOT injective — {named}. A permutation at exchangeability_keys={exch_keys} "
                       f"must be a BIJECTION of blocks, not a with-replacement draw over blocks")
            unmapped = sorted(set(per_draw) - set(image))
            if unmapped:
                _issue(issues, "exchangeability_block_not_surjective", f"draw[{draw_id}]",
                       f"the block map misses target block(s) {unmapped} in its donor image; a block permutation "
                       f"uses every block exactly once as a donor block")
    draw_count = len(null_by_draw)
    if min_draws is not None and draw_count < min_draws:
        _issue(issues, "insufficient_null_support", "null_rows", f"requires at least {min_draws} complete draws; got {draw_count}")

    draw_means = [float(fmean(values)) for draw_id, values in null_scores.items()
                  if draw_id in null_by_draw and len(values) == len(reference)]
    null_min = min(draw_means) if draw_means else None
    null_max = max(draw_means) if draw_means else None
    statistic = protocol.get("statistic") if isinstance(protocol, Mapping) else None
    reachability = protocol.get("reachability") if isinstance(protocol, Mapping) else None
    direction = statistic.get("direction") if isinstance(statistic, Mapping) else None
    bar = reachability.get("bar") if isinstance(reachability, Mapping) else None
    if null_min is None or null_max is None:
        _issue(issues, "unreadable_null_range", "null_rows", "cannot compute a complete per-draw null statistic")
    elif isinstance(bar, (int, float)) and not isinstance(bar, bool):
        if direction in {"greater", "less"} and not (null_min < float(bar) < null_max):
            _issue(issues, "unreachable_empirical_bar", "reachability.bar", f"bar {bar:g} must lie strictly inside observed null range [{null_min:g}, {null_max:g}]")
        elif direction == "two-sided":
            magnitudes = [abs(value) for value in draw_means]
            if not (min(magnitudes) < float(bar) < max(magnitudes)):
                _issue(issues, "unreachable_empirical_bar", "reachability.bar", "two-sided bar must lie inside observed null magnitudes")

    control = _mapping(audit, "positive_control", issues, "audit")
    control_gap = None
    if control is not None:
        ref_field = _string(control, "reference_field", issues, "audit.positive_control")
        null_field = _string(control, "null_field", issues, "audit.positive_control")
        control_direction = _string(control, "direction", issues, "audit.positive_control")
        min_gap = _nonnegative(control, "min_gap", issues, "audit.positive_control")
        if control_direction is not None and control_direction not in {"greater", "less"}:
            _issue(issues, "unknown_control_direction", "audit.positive_control.direction", "must be greater or less")
        if ref_field is not None and null_field is not None and reference_rows and null_rows:
            ref_mean = _mean_field(reference_rows, ref_field, issues, "reference_rows")
            null_mean = _mean_field(null_rows, null_field, issues, "null_rows")
            if ref_mean is not None and null_mean is not None:
                control_gap = ref_mean - null_mean if control_direction == "greater" else null_mean - ref_mean
                if min_gap is not None and control_gap < min_gap:
                    _issue(issues, "positive_control_not_moved", "audit.positive_control", f"observed gap {control_gap:g} is below required {min_gap:g}")

    evidence = protocol.get("evidence") if isinstance(protocol, Mapping) else None
    image_derived = isinstance(evidence, Mapping) and evidence.get("spec_source") == "image-derived"
    if image_derived:
        calibration = _mapping(audit, "calibration", issues, "audit")
        declared = evidence.get("calibration", {}).get("n") if isinstance(evidence.get("calibration"), Mapping) else None
        calibration_score = _string(calibration, "score_field", issues, "audit.calibration") if calibration is not None else None
        if not isinstance(calibration_rows, Sequence) or isinstance(calibration_rows, (str, bytes)) or not calibration_rows:
            _issue(issues, "required_calibration_rows", "calibration_rows", "image-derived protocol requires realized calibration rows")
        else:
            if isinstance(declared, (int, float)) and len(calibration_rows) != int(declared):
                _issue(issues, "calibration_n_mismatch", "calibration_rows", f"frozen n={int(declared)} but got {len(calibration_rows)} rows")
            if calibration_score is not None:
                _mean_field(calibration_rows, calibration_score, issues, "calibration_rows")

    status = "PASS" if not issues else "VOID"
    return NullAudit(
        status=status,
        draw_count=draw_count,
        null_min=null_min,
        null_max=null_max,
        positive_control_gap=control_gap,
        issues=tuple(issues),
    )

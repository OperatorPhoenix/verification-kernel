"""Dependency-free linting and templates for ATLAS protocol artifacts."""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
import json
import math
import re
from typing import Any, Mapping

from .schema import ProtocolIssue, SCHEMA_VERSION, ValidationReport


PHASES = frozenset({"design", "frozen", "executing", "scoring", "banked", "parked"})
FROZEN_PHASES = frozenset({"frozen", "executing", "scoring", "banked"})
RUN_STATUSES = frozenset({"planned", "running", "complete", "failed"})
CLOSURE_PHASES = frozenset({"planned", "executed", "verified", "rejected"})
HASH_RE = re.compile(r"^[0-9a-f]{64}$")


def _issue(issues: list[ProtocolIssue], code: str, path: str, message: str) -> None:
    issues.append(ProtocolIssue(code=code, path=path, message=message))


def _mapping(
    root: Mapping[str, Any], key: str, issues: list[ProtocolIssue], path: str = ""
) -> Mapping[str, Any] | None:
    value = root.get(key)
    here = f"{path}.{key}" if path else key
    if not isinstance(value, Mapping):
        _issue(issues, "required_mapping", here, "must be an object")
        return None
    return value


def _nonempty_string(
    root: Mapping[str, Any], key: str, issues: list[ProtocolIssue], path: str = ""
) -> str | None:
    value = root.get(key)
    here = f"{path}.{key}" if path else key
    if not isinstance(value, str) or not value.strip():
        _issue(issues, "required_string", here, "must be a non-empty string")
        return None
    if value.startswith("REPLACE"):
        _issue(issues, "template_placeholder", here, "replace template placeholders before linting")
    return value


def _strings(
    root: Mapping[str, Any], key: str, issues: list[ProtocolIssue], path: str = "", *, min_items: int = 1
) -> list[str] | None:
    value = root.get(key)
    here = f"{path}.{key}" if path else key
    if not isinstance(value, list) or len(value) < min_items or any(
        not isinstance(item, str) or not item.strip() for item in value
    ):
        _issue(issues, "required_string_list", here, f"must be a list of at least {min_items} non-empty strings")
        return None
    if len(set(value)) != len(value):
        _issue(issues, "duplicate_field", here, "must not repeat a field name")
    if any(item.startswith("REPLACE") for item in value):
        _issue(issues, "template_placeholder", here, "replace template placeholders before linting")
    return value


def _boolean(
    root: Mapping[str, Any], key: str, issues: list[ProtocolIssue], path: str = ""
) -> bool | None:
    value = root.get(key)
    here = f"{path}.{key}" if path else key
    if not isinstance(value, bool):
        _issue(issues, "required_boolean", here, "must be true or false")
        return None
    return value


def _number(
    root: Mapping[str, Any], key: str, issues: list[ProtocolIssue], path: str = ""
) -> float | None:
    value = root.get(key)
    here = f"{path}.{key}" if path else key
    if isinstance(value, bool) or not isinstance(value, (int, float)) or not math.isfinite(value):
        _issue(issues, "required_finite_number", here, "must be a finite number")
        return None
    return float(value)


def _phase(root: Mapping[str, Any], issues: list[ProtocolIssue], *, allowed: set[str] | frozenset[str] = PHASES) -> str | None:
    value = _nonempty_string(root, "phase", issues)
    if value is not None and value not in allowed:
        _issue(issues, "unknown_phase", "phase", f"must be one of {sorted(allowed)}")
        return None
    return value


def manifest_digest(manifest: Mapping[str, Any]) -> str:
    """Hash the canonical JSON form used to freeze a protocol specification."""
    encoded = json.dumps(manifest, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    return sha256(encoded.encode("utf-8")).hexdigest()


def protocol_manifest_template() -> dict[str, Any]:
    """Return a fill-in template; lint it after replacing every ``REPLACE`` value."""
    return {
        "schema_version": SCHEMA_VERSION,
        "phase": "design",
        "reader": {
            "name": "REPLACE reader name",
            "exact_context": "REPLACE operating-point and reader contract",
            "certificate": "REPLACE native-read certificate and tolerance",
        },
        "unit": {"id_fields": ["event_id", "pair_id"], "source_fields": ["specimen_id"]},
        "selection": {
            "coordinate_fields": ["REPLACE selection coordinate"],
            "matched_fields": ["REPLACE matched/control coordinate"],
            "frozen_fields": ["REPLACE selection coordinate", "REPLACE matched/control coordinate"],
            "target_access": "none",
        },
        "statistic": {
            "name": "REPLACE statistic",
            "kind": "cross_section",
            "direction": "greater",
            "endpoint_fields": ["REPLACE endpoint"],
            "selection_conditioned": False,
        },
        "null": {
            "kind": "REPLACE null construction",
            "exchangeable_unit": "REPLACE exchangeable unit",
            "exchangeability_keys": ["REPLACE exchangeable block key"],
            "preserve_fields": ["specimen_id"],
            "validated": False,
        },
        "reachability": {"null_min": -1.0, "null_max": 1.0, "bar": 0.25},
        "guards": [{"name": "margin_floor", "policy": "flag", "report_by": ["specimen_id"]}],
        "evidence": {
            "spec_source": "independent",
            "score_mode": "absolute",
            "calibration": {"same_machinery": False, "n": 0},
        },
        "scope": {"licensed": "REPLACE licensed claim", "not_established": "REPLACE exclusions"},
        "provenance": {
            "reader_revision": "REPLACE revision",
            "scorer_revision": "REPLACE revision",
            "input_hashes": ["REPLACE hash"],
            "freeze_revision": "",
        },
    }


def run_manifest_template() -> dict[str, Any]:
    """Return the standard per-run provenance envelope."""
    return {
        "schema_version": SCHEMA_VERSION,
        "run_id": "REPLACE run identifier",
        "protocol_digest": "",
        "phase": "frozen",
        "status": "planned",
        "inputs": [{"name": "weights", "sha256": ""}],
        "artifacts": [{"name": "events", "path": "events.json", "sha256": ""}],
        "events": {"schema_version": SCHEMA_VERSION, "base_key_fields": ["event_id"], "sidecars": []},
        "provenance": {"reader_revision": "REPLACE revision", "scorer_revision": "REPLACE revision"},
    }


def manipulation_closure_template() -> dict[str, Any]:
    """Return a closure card for forecast → native re-derivation → actual."""
    return {
        "schema_version": SCHEMA_VERSION,
        "phase": "planned",
        "target": {"id": "REPLACE target", "coordinate": "REPLACE coordinate"},
        "operation": {
            "kind": "REPLACE weight edit",
            "mode": "functional_rederivation",
            "parameters": {"alpha": "REPLACE magnitude"},
            "predicted_endpoint": "REPLACE forecast field",
        },
        "verification": {
            "native_rederivation": True,
            "actual_endpoint": "REPLACE actual field",
            "residual": "REPLACE forecast-minus-actual field",
            "tolerance": 0.0,
        },
        "provenance": {"reader_revision": "REPLACE revision", "input_hashes": ["REPLACE hash"]},
    }


def lint_protocol_manifest(manifest: Mapping[str, Any], *, require_frozen: bool = False) -> ValidationReport:
    """Validate a scientific protocol before it becomes a frozen experiment record."""
    issues: list[ProtocolIssue] = []
    if not isinstance(manifest, Mapping):
        return ValidationReport((ProtocolIssue("root_mapping", "$", "manifest must be an object"),))
    if manifest.get("schema_version") != SCHEMA_VERSION:
        _issue(issues, "schema_version", "schema_version", f"must equal {SCHEMA_VERSION}")
    phase = _phase(manifest, issues)

    reader = _mapping(manifest, "reader", issues)
    if reader is not None:
        for key in ("name", "exact_context", "certificate"):
            _nonempty_string(reader, key, issues, "reader")

    unit = _mapping(manifest, "unit", issues)
    unit_ids = _strings(unit, "id_fields", issues, "unit") if unit is not None else None
    if unit is not None:
        _strings(unit, "source_fields", issues, "unit")

    selection = _mapping(manifest, "selection", issues)
    coordinates = matched = frozen_fields = None
    if selection is not None:
        coordinates = _strings(selection, "coordinate_fields", issues, "selection")
        matched = _strings(selection, "matched_fields", issues, "selection")
        frozen_fields = _strings(selection, "frozen_fields", issues, "selection")
        target_access = _nonempty_string(selection, "target_access", issues, "selection")
        if target_access is not None and target_access not in {"none", "final_only", "target"}:
            _issue(issues, "unknown_target_access", "selection.target_access", "must be none, final_only, or target")

    statistic = _mapping(manifest, "statistic", issues)
    endpoints = selection_conditioned = kind = direction = None
    if statistic is not None:
        _nonempty_string(statistic, "name", issues, "statistic")
        kind = _nonempty_string(statistic, "kind", issues, "statistic")
        if kind is not None and kind not in {"cross_section", "trajectory"}:
            _issue(issues, "unknown_statistic_kind", "statistic.kind", "must be cross_section or trajectory")
        direction = _nonempty_string(statistic, "direction", issues, "statistic")
        if direction is not None and direction not in {"greater", "less", "two-sided"}:
            _issue(issues, "unknown_direction", "statistic.direction", "must be greater, less, or two-sided")
        endpoints = _strings(statistic, "endpoint_fields", issues, "statistic")
        selection_conditioned = _boolean(statistic, "selection_conditioned", issues, "statistic")

    if coordinates is not None and endpoints is not None:
        overlap = sorted(set(coordinates) & set(endpoints))
        if overlap and not selection_conditioned:
            _issue(issues, "selection_endpoint_overlap", "selection.coordinate_fields", f"endpoint overlap {overlap} requires selection_conditioned=true")
        if overlap and selection_conditioned and (matched is None or not set(overlap) <= set(matched)):
            _issue(issues, "unmatched_conditioned_selection", "selection.matched_fields", f"must contain selection-conditioned endpoint fields {overlap}")
    if phase in FROZEN_PHASES and coordinates is not None and frozen_fields is not None:
        unfrozen = sorted(set(coordinates) - set(frozen_fields))
        if unfrozen:
            _issue(issues, "unfrozen_selection", "selection.frozen_fields", f"must freeze coordinate fields {unfrozen}")

    null = _mapping(manifest, "null", issues)
    preserve_fields = None
    if null is not None:
        _nonempty_string(null, "kind", issues, "null")
        _nonempty_string(null, "exchangeable_unit", issues, "null")
        # exchangeability_keys: the MACHINE-READABLE exchangeable block (the [171] lesson made executable). Optional
        # for backward compatibility — the prose exchangeable_unit stays — but validated as a non-empty string list
        # when present so the auditor can enforce whole-block permutation at that grain.
        if "exchangeability_keys" in null:
            _strings(null, "exchangeability_keys", issues, "null")
        preserve_fields = _strings(null, "preserve_fields", issues, "null")
        validated = _boolean(null, "validated", issues, "null")
        if validated is False and (require_frozen or phase in FROZEN_PHASES):
            _issue(issues, "unvalidated_null", "null.validated", "must be true before a protocol is frozen")
        if null.get("kind") == "within_match_pair_swap" and (unit_ids is None or "pair_id" not in unit_ids):
            _issue(issues, "pair_swap_without_pair_id", "unit.id_fields", "within_match_pair_swap requires pair_id")
    if kind == "trajectory":
        required = {"checkpoint_id", "operating_point_id"}
        missing = sorted(required - set(preserve_fields or []))
        if missing:
            _issue(issues, "trajectory_null_not_preserved", "null.preserve_fields", f"trajectory null must preserve {missing}")

    reachability = _mapping(manifest, "reachability", issues)
    if reachability is not None:
        lower = _number(reachability, "null_min", issues, "reachability")
        upper = _number(reachability, "null_max", issues, "reachability")
        bar = _number(reachability, "bar", issues, "reachability")
        if lower is not None and upper is not None and lower >= upper:
            _issue(issues, "invalid_null_range", "reachability", "null_min must be strictly below null_max")
        if lower is not None and upper is not None and bar is not None and lower < upper:
            if direction == "greater" and not bar < upper:
                _issue(issues, "unreachable_bar", "reachability.bar", "greater-than bar must be below null_max")
            elif direction == "less" and not bar > lower:
                _issue(issues, "unreachable_bar", "reachability.bar", "less-than bar must be above null_min")
            elif direction == "two-sided" and (not lower < 0 < upper or not 0 < bar <= max(abs(lower), abs(upper))):
                _issue(issues, "unreachable_two_sided_bar", "reachability", "two-sided null must straddle zero and have a positive reachable bar")

    guards = manifest.get("guards")
    if not isinstance(guards, list) or not guards:
        _issue(issues, "required_guard_list", "guards", "must be a non-empty list")
    else:
        for index, guard in enumerate(guards):
            path = f"guards[{index}]"
            if not isinstance(guard, Mapping):
                _issue(issues, "required_mapping", path, "must be an object")
                continue
            _nonempty_string(guard, "name", issues, path)
            policy = _nonempty_string(guard, "policy", issues, path)
            if policy == "drop":
                _issue(issues, "silent_guard_drop", f"{path}.policy", "guards must flag or use a separately validated exclusion bar; never drop silently")
            elif policy is not None and policy not in {"flag", "exclude_with_validated_bar"}:
                _issue(issues, "unknown_guard_policy", f"{path}.policy", "must be flag or exclude_with_validated_bar")
            _strings(guard, "report_by", issues, path)

    evidence = _mapping(manifest, "evidence", issues)
    if evidence is not None:
        spec_source = _nonempty_string(evidence, "spec_source", issues, "evidence")
        score_mode = _nonempty_string(evidence, "score_mode", issues, "evidence")
        if spec_source is not None and spec_source not in {"independent", "image-derived"}:
            _issue(issues, "unknown_spec_source", "evidence.spec_source", "must be independent or image-derived")
        if score_mode is not None and score_mode not in {"absolute", "relative"}:
            _issue(issues, "unknown_score_mode", "evidence.score_mode", "must be absolute or relative")
        calibration = _mapping(evidence, "calibration", issues, "evidence")
        if calibration is not None:
            same_machinery = _boolean(calibration, "same_machinery", issues, "evidence.calibration")
            n = _number(calibration, "n", issues, "evidence.calibration")
            if spec_source == "image-derived" and score_mode != "relative":
                _issue(issues, "image_derived_absolute_score", "evidence.score_mode", "image-derived specs require a relative calibration score")
            if spec_source == "image-derived" and same_machinery is not True:
                _issue(issues, "calibration_machinery_mismatch", "evidence.calibration.same_machinery", "image-derived calibration must use the same machinery")
            if spec_source == "image-derived" and (n is None or n <= 0):
                _issue(issues, "missing_calibration_population", "evidence.calibration.n", "image-derived calibration requires n > 0")

    scope = _mapping(manifest, "scope", issues)
    if scope is not None:
        _nonempty_string(scope, "licensed", issues, "scope")
        _nonempty_string(scope, "not_established", issues, "scope")

    provenance = _mapping(manifest, "provenance", issues)
    if provenance is not None:
        for key in ("reader_revision", "scorer_revision"):
            _nonempty_string(provenance, key, issues, "provenance")
        _strings(provenance, "input_hashes", issues, "provenance")
        if require_frozen or phase in FROZEN_PHASES:
            frozen = _nonempty_string(provenance, "freeze_revision", issues, "provenance")
            if frozen is None:
                _issue(issues, "missing_freeze_revision", "provenance.freeze_revision", "a frozen/executing/scored/banked protocol needs its freeze revision")

    digest = None
    try:
        digest = manifest_digest(manifest)
    except (TypeError, ValueError):
        _issue(issues, "noncanonical_manifest", "$", "must be JSON-serializable to receive a freeze digest")
    return ValidationReport(tuple(issues), digest)


def _hash_entries(
    root: Mapping[str, Any], key: str, issues: list[ProtocolIssue]
) -> None:
    entries = root.get(key)
    if not isinstance(entries, list) or not entries:
        _issue(issues, "required_artifact_list", key, "must be a non-empty list")
        return
    for index, entry in enumerate(entries):
        path = f"{key}[{index}]"
        if not isinstance(entry, Mapping):
            _issue(issues, "required_mapping", path, "must be an object")
            continue
        _nonempty_string(entry, "name", issues, path)
        if key == "artifacts":
            _nonempty_string(entry, "path", issues, path)
        digest = _nonempty_string(entry, "sha256", issues, path)
        if digest is not None and not HASH_RE.fullmatch(digest):
            _issue(issues, "invalid_sha256", f"{path}.sha256", "must be 64 lowercase hexadecimal characters")


def lint_run_manifest(manifest: Mapping[str, Any]) -> ValidationReport:
    """Validate a per-run provenance record and its event schema declaration."""
    issues: list[ProtocolIssue] = []
    if not isinstance(manifest, Mapping):
        return ValidationReport((ProtocolIssue("root_mapping", "$", "run manifest must be an object"),))
    if manifest.get("schema_version") != SCHEMA_VERSION:
        _issue(issues, "schema_version", "schema_version", f"must equal {SCHEMA_VERSION}")
    _nonempty_string(manifest, "run_id", issues)
    digest = _nonempty_string(manifest, "protocol_digest", issues)
    if digest is not None and not HASH_RE.fullmatch(digest):
        _issue(issues, "invalid_protocol_digest", "protocol_digest", "must be a protocol manifest SHA-256")
    _phase(manifest, issues, allowed=FROZEN_PHASES | {"parked"})
    status = _nonempty_string(manifest, "status", issues)
    if status is not None and status not in RUN_STATUSES:
        _issue(issues, "unknown_run_status", "status", f"must be one of {sorted(RUN_STATUSES)}")
    _hash_entries(manifest, "inputs", issues)
    _hash_entries(manifest, "artifacts", issues)
    events = _mapping(manifest, "events", issues)
    if events is not None:
        if events.get("schema_version") != SCHEMA_VERSION:
            _issue(issues, "event_schema_version", "events.schema_version", f"must equal {SCHEMA_VERSION}")
        base_keys = _strings(events, "base_key_fields", issues, "events")
        sidecars = events.get("sidecars")
        if not isinstance(sidecars, list):
            _issue(issues, "required_sidecar_list", "events.sidecars", "must be a list")
        else:
            seen_names: set[str] = set()
            for index, sidecar in enumerate(sidecars):
                path = f"events.sidecars[{index}]"
                if not isinstance(sidecar, Mapping):
                    _issue(issues, "required_mapping", path, "must be an object")
                    continue
                name = _nonempty_string(sidecar, "name", issues, path)
                if name is not None:
                    if name in seen_names:
                        _issue(issues, "duplicate_sidecar_name", f"{path}.name", "sidecar names must be unique")
                    seen_names.add(name)
                keys = _strings(sidecar, "key_fields", issues, path)
                _strings(sidecar, "descriptor_fields", issues, path)
                if base_keys is not None and keys is not None and not set(keys) <= set(base_keys):
                    _issue(issues, "sidecar_key_not_base_key", f"{path}.key_fields", "must be drawn from events.base_key_fields")
    provenance = _mapping(manifest, "provenance", issues)
    if provenance is not None:
        _nonempty_string(provenance, "reader_revision", issues, "provenance")
        _nonempty_string(provenance, "scorer_revision", issues, "provenance")
    return ValidationReport(tuple(issues))


def lint_manipulation_closure(card: Mapping[str, Any]) -> ValidationReport:
    """Validate that an intervention card closes by native re-derivation, never a hook."""
    issues: list[ProtocolIssue] = []
    if not isinstance(card, Mapping):
        return ValidationReport((ProtocolIssue("root_mapping", "$", "closure card must be an object"),))
    if card.get("schema_version") != SCHEMA_VERSION:
        _issue(issues, "schema_version", "schema_version", f"must equal {SCHEMA_VERSION}")
    _phase(card, issues, allowed=CLOSURE_PHASES)
    target = _mapping(card, "target", issues)
    if target is not None:
        _nonempty_string(target, "id", issues, "target")
        _nonempty_string(target, "coordinate", issues, "target")
    operation = _mapping(card, "operation", issues)
    if operation is not None:
        _nonempty_string(operation, "kind", issues, "operation")
        mode = _nonempty_string(operation, "mode", issues, "operation")
        if mode is not None and mode not in {"functional_rederivation", "weight_edit"}:
            _issue(issues, "unsupported_operation_mode", "operation.mode", "must be functional_rederivation or weight_edit; live hooks are not permitted")
        parameters = operation.get("parameters")
        if not isinstance(parameters, Mapping) or not parameters:
            _issue(issues, "required_mapping", "operation.parameters", "must be a non-empty object")
        _nonempty_string(operation, "predicted_endpoint", issues, "operation")
    verification = _mapping(card, "verification", issues)
    if verification is not None:
        native = _boolean(verification, "native_rederivation", issues, "verification")
        if native is False:
            _issue(issues, "non_native_verification", "verification.native_rederivation", "must be true; hook-mutated forwards are not verification")
        _nonempty_string(verification, "actual_endpoint", issues, "verification")
        _nonempty_string(verification, "residual", issues, "verification")
        tolerance = _number(verification, "tolerance", issues, "verification")
        if tolerance is not None and tolerance < 0:
            _issue(issues, "negative_tolerance", "verification.tolerance", "must be non-negative")
    provenance = _mapping(card, "provenance", issues)
    if provenance is not None:
        _nonempty_string(provenance, "reader_revision", issues, "provenance")
        _strings(provenance, "input_hashes", issues, "provenance")
    return ValidationReport(tuple(issues))


def filled_run_manifest(protocol: Mapping[str, Any]) -> dict[str, Any]:
    """A useful local starting point after a protocol is frozen.

    This helper intentionally uses zero hashes for concrete artifacts.  Replace
    them with content hashes before calling :func:`lint_run_manifest`.
    """
    run = deepcopy(run_manifest_template())
    run["protocol_digest"] = manifest_digest(protocol)
    for key in ("inputs", "artifacts"):
        run[key][0]["sha256"] = "0" * 64
    return run

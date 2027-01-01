"""admission/pipeline.py — the membership-grade admission act against `C0` (Wave B of the s44 freeze).

The one-line shape (`CERT_ADMISSION_FREEZE_S44.md` §0):

    constructed artifact (a C0 native-witness network) + its complete C0 execution state
      + declared class C0 (A(C0) = the FP-17/P6 ConstructedAtlasCertificate grammar)
      + externally pinned all-nine fm767-1 identity
      -> Stage 1 (operator axis) -> Stage 2 (state axis)
      -> [fourth field INERT at membership grade] -> Stage 3 (checkability axis)
      -> AdmissionCertificate | AdmissionRefusal

EVERY input is an already-read record (the freeze §4): the C0 atlas certificate WIRE, the chosen
native-witness terminal WIRE, and the live boundary-certificate records — no model, no backend, no
forward, no RNG argument exists on this surface (the `raising_model_backend_forward` proof-by-poison
is enforceable because there is nothing here a forward could feed).

STAGE-1 GRAMMAR (freeze §2.2, lead-ratified): for this CONSTRUCTED instance the class grammar is
`A(C0)`'s declared finite primitive roster — the structural sections of the artifact's
`FiniteTerminalCertificate` (program, organ, assembly, resultant, delivery), complete by declaration
and non-vacuous WITHOUT HUB 1. HUB 1's transformer grammar is explicitly NOT consumed here; the
`T0`-instance page is a separate downstream act.

REFUSAL PRECEDENCE is spec §8's ordered list; each refusal reason's raised-at stage follows the
spec table (`unbound_state` at Stage 2, `coherent_reseal` at Stage 3, the field modes at the fourth
field).

WHAT THIS ACT VALIDATES, AND ONCE (the house-style rule — accuracy, never inherited
defense-in-depth): the records consumed are validated exactly once, at ingestion (`from_mapping`
verifies every stored digest and the full wire equality before returning); Stage 3's replay content
is the parts ingestion does NOT prove — the parent-digest recomputation, the typed-residual shapes,
and the identity PROJECTION against the EXTERNAL pin (the one check that must come from outside the
artifact, because a coherent reseal is self-consistent by construction). Nothing is re-validated a
second time for its own sake. The optional keyword overrides (`artifact_primitive_roster`, `aliases`,
`reachability_image_rows`, `eligibility_mask_overrides`, `reachability_extra_member`) exist because
§10.8 types these as INPUTS of the act — they are how the gate battery plants its adversaries; the
benign path derives every one of them from the records themselves.
"""
from __future__ import annotations

from dataclasses import replace
from typing import Any, Mapping

from ..atlas.schema import constructed_atlas_certificate_from_mapping
from ..atlas.compiler import constructed_atlas_identity_projection
from ..terminal.structural import FiniteTerminalCertificate
from ..terminal.schema import canonical_identity_binding, identity_binding_digest
from ..policy.boundary import PolicyBoundaryCertificate
from ..identity.record import IDENTITY_MEMBERS
from .schema import (
    AdmissionCertificate, AdmissionRefusal, AdmissionVoid,
    ClassContractSatisfaction, CompleteStateEnumeration, OperatorFamilyRecord,
    TrajectoryReachabilityRecord, validate_admission,
)

__all__ = [
    "A_C0_GRAMMAR_ID", "A_C0_GRAMMAR_PRIMITIVES", "A_C0_NON_PRIMITIVE_SECTIONS",
    "C0_CONTRACT_CLAUSES",
    "external_identity_pin", "derive_artifact_roster", "build_reachability_field",
    "admit_constructed_member", "promote_admission",
]

# The lead-ratified Stage-1 grammar for instance 1 (freeze §2.2): the declared finite linear
# terminal roster. The five structural sections ARE the primitive vocabulary; the two evidence
# records are retained non-primitives (rejected rows kept, §20.3 discipline).
A_C0_GRAMMAR_ID = "A(C0).declared_finite_linear_terminal"
A_C0_GRAMMAR_PRIMITIVES = ("program", "organ", "assembly", "resultant", "delivery")
A_C0_NON_PRIMITIVE_SECTIONS = ("source_record", "truth_record")

# The §23.4 obligations replayed as mechanically decidable clauses (freeze §3.3).
C0_CONTRACT_CLAUSES = (
    "exact_enumeration",
    "parent_digest_recovery",
    "wire_schema_digest_replay",
    "typed_residual_discipline",
    "artifact_execution_state_bound",
)

_MEMBERSHIP_RESIDUALS = {
    "r_reachability": {"NA": "no_reachable_set_claim"},
    "r_parent": {"NA": "membership_not_lift"},
    "r_native": {"NA": "no_read_in_admission_act"},
    "r_endpoint": {"NA": "no_intervention"},
}

_FM_REFS = ("AuthorityPlan-2.2", "AuthorityPlan-10.8", "FM.767", "RunQueue-2-rank10", "RunQueue-23")


def _thaw(value):
    """Plain-JSON deep copy of a (possibly frozen) record structure."""
    if isinstance(value, Mapping):
        return {str(k): _thaw(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_thaw(v) for v in value]
    return value


def _event_value(x) -> str:
    """Normalize a policy event id wire (`{"kind","value"}` or bare string) to its value string."""
    if isinstance(x, Mapping) and "value" in x:
        return str(x["value"])
    return str(x)


def _is_hex_digest(value) -> bool:
    return isinstance(value, str) and len(value) == 64 and all(
        c in "0123456789abcdef" for c in value)


def external_identity_pin(atlas_wire: Mapping[str, Any]) -> str:
    """The EXTERNAL all-nine identity pin: recompute the fm767-1 projection from the wire's own
    reconstructed core + cycles, canonicalize, digest. Produced ONCE by the pin holder (the gate /
    the freeze record) and handed to `admit_constructed_member` — the reseal poison fails against
    exactly this detached pin (§23.3 discipline)."""
    cert = constructed_atlas_certificate_from_mapping(dict(atlas_wire))
    projection = constructed_atlas_identity_projection(cert.core, cert.cycle_parents)
    return identity_binding_digest(canonical_identity_binding(projection))


def derive_artifact_roster(witness_terminal_wire: Mapping[str, Any]) -> tuple:
    """Enumerate the artifact's primitive roster from its terminal certificate wire, in declared
    order, with the non-primitive evidence sections RETAINED as typed rows (never dropped)."""
    rows = []
    for name in A_C0_GRAMMAR_PRIMITIVES:
        if name in witness_terminal_wire:
            rows.append({"primitive_id": name, "section_kind": "structural"})
    for name in A_C0_NON_PRIMITIVE_SECTIONS:
        if name in witness_terminal_wire:
            rows.append({"primitive_id": name, "section_kind": "evidence_record"})
    return tuple(rows)


def build_reachability_field(
    selector_entries: tuple,
    boundary_certificates: tuple,
    *,
    image_rows: tuple | None = None,
    eligibility_mask_overrides: Mapping[int, tuple] | None = None,
    extra_member: str | None = None,
) -> TrajectoryReachabilityRecord | AdmissionVoid:
    """The fourth field (memo §5.1/§5.2), computed between Stage 2 and Stage 3 from the class's
    REAL reachability objects — the sixteen boundary certificates' physical/eligibility records.
    Inert at membership grade (`quantifier_disposition = N/A`), but its five sub-members carry the
    exact §20.3 arithmetic, so the five lifted poison families have genuine objects to fail against:

      exact_row_image  = physical AND eligible                 (per row; §20.3)
      claimed != exact and claimed == a selection roster       -> separation_tag_violated
      claimed != exact and claimed == the physical/eligible mask -> reachable_image_not_exact_intersection
      claimed strictly over-approximates exact                 -> reachable_image_not_closed_under_T
                                                                  (FM.186: the region is NOT a
                                                                  Cartesian product of one-step cells)
      a realized-fate member offered                           -> separation_tag_violated
                                                                  (fate EXCLUDED, routed to §10.9)
    """
    if extra_member is not None:
        return AdmissionVoid("separation_tag_violated", {
            "member": extra_member,
            "rule": "realized fate is EXCLUDED as a member and routed to Authority Plan §10.9",
        })
    by_digest = {bc.certificate_digest: bc for bc in boundary_certificates}
    physical_rows, eligible_rows, image_out, separators = [], [], [], 0
    for index, entry in enumerate(selector_entries):
        entry = dict(entry)
        digest = entry["boundary_certificate_digest"]
        bc = by_digest.get(digest)
        if bc is None:
            return AdmissionVoid("parent_digest_mismatch", {
                "row": entry.get("row_id"), "boundary_certificate_digest": digest})
        elig = bc.eligibility.as_dict()
        events = [_event_value(x) for x in elig["event_order"]]
        physical = [bool(b) for b in elig["physical_mask"]]
        eligible = [bool(b) for b in elig["eligible_mask"]]
        if eligibility_mask_overrides and index in eligibility_mask_overrides:
            eligible = [bool(b) for b in eligibility_mask_overrides[index]]
        exact = [p and e for p, e in zip(physical, eligible)]
        if image_rows is None:
            claimed_ids = [ev for ev, m in zip(events, exact) if m]
        else:
            claimed_ids = [str(v) for v in image_rows[index]]
        claimed = [ev in claimed_ids for ev in events]
        boundary_sel = _event_value(entry["boundary_selected_event_id"])
        realized_sel = _event_value(entry["realized_first_event_id"])
        if boundary_sel != realized_sel:
            separators += 1
        if claimed != exact:
            row_detail = {"row": entry.get("row_id"), "claimed": claimed_ids,
                          "exact_intersection": [ev for ev, m in zip(events, exact) if m]}
            for selection, tag in ((boundary_sel, "boundary_selection"),
                                   (realized_sel, "realized_selection")):
                if claimed == [ev == selection for ev in events]:
                    return AdmissionVoid("separation_tag_violated", {
                        **row_detail, "substituted": tag,
                        "rule": "the reachable image is never equated to a selection (guard 16)"})
            if claimed == physical and physical != exact:
                return AdmissionVoid("reachable_image_not_exact_intersection", {
                    **row_detail, "substituted": "physical_mask",
                    "rule": "the image is the exact physical AND eligible intersection (§20.3)"})
            if claimed == eligible and eligible != exact:
                return AdmissionVoid("reachable_image_not_exact_intersection", {
                    **row_detail, "substituted": "eligible_mask",
                    "rule": "eligibility alone is not the image (§20.3)"})
            if any(c and not x for c, x in zip(claimed, exact)):
                return AdmissionVoid("reachable_image_not_closed_under_T", {
                    **row_detail,
                    "rule": "an over-approximating image is a Cartesian product of one-step "
                            "cells; FM.186 requires closure through T"})
            return AdmissionVoid("reachable_image_not_exact_intersection", {
                **row_detail, "substituted": "under_approximation"})
        physical_rows.append({"row": entry.get("row_id"), "record_digest": bc.physical.record_digest,
                              "mask": physical})
        eligible_rows.append({"row": entry.get("row_id"),
                              "result_digest": elig["result_digest"], "mask": eligible})
        image_out.append({"row": entry.get("row_id"), "image": claimed_ids,
                          "anchored_to": entry.get("tape_digest", digest)})
    return TrajectoryReachabilityRecord(
        physical_reachability={"rows": physical_rows},
        processor_eligibility={"rows": eligible_rows},
        policy_reachable_image={"rows": image_out,
                                "law": "physical AND eligible, per re-decision boundary (§20.3)"},
        separation_tags={
            "image_vs_selection": "NON_IDENTICAL_OBJECTS",
            "image_vs_fate": "FATE_EXCLUDED_ROUTED_10_9",
            "boundary_vs_realized_separator_rows": separators,
        },
        quantifier_disposition="N/A(no_reachable_set_claim)",
    )


def admit_constructed_member(
    atlas_wire: Mapping[str, Any],
    witness_terminal_wire: Mapping[str, Any],
    boundary_certificates: tuple,
    *,
    admission_id: str,
    expected_identity_binding_digest: str,
    execution_state_pins: Mapping[str, Any],
    artifact_primitive_roster: tuple | None = None,
    aliases: Mapping[str, Any] | None = None,
    reachability_image_rows: tuple | None = None,
    eligibility_mask_overrides: Mapping[int, tuple] | None = None,
    reachability_extra_member: str | None = None,
) -> AdmissionCertificate | AdmissionRefusal:
    """The full membership-grade admission act. Returns a live `AdmissionCertificate` at maturity
    "VOID" (promotion is `promote_admission`'s separate act) or a typed `AdmissionRefusal`."""

    def refuse(stage: str, reason: str, detail: dict) -> AdmissionRefusal:
        return AdmissionRefusal(admission_id, AdmissionVoid(reason, detail), stage)

    # ---- precedence 1: exact record/schema/wire types --------------------------------------
    try:
        cert = constructed_atlas_certificate_from_mapping(dict(atlas_wire))
    except Exception as exc:
        return refuse("exact_record_schema_wire_types", "wire_type_mismatch",
                      {"record": "ConstructedAtlasCertificate",
                       "error": f"{type(exc).__name__}: {exc}"})
    try:
        witness = FiniteTerminalCertificate.from_mapping(dict(witness_terminal_wire))
    except Exception as exc:
        return refuse("exact_record_schema_wire_types", "wire_type_mismatch",
                      {"record": "FiniteTerminalCertificate",
                       "error": f"{type(exc).__name__}: {exc}"})
    spec = cert.core.spec
    if (type(boundary_certificates) is not tuple
            or len(boundary_certificates) != len(spec.boundary_row_order)
            or any(type(bc) is not PolicyBoundaryCertificate for bc in boundary_certificates)):
        return refuse("exact_record_schema_wire_types", "wire_type_mismatch",
                      {"record": "boundary_certificates",
                       "error": f"requires exactly {len(spec.boundary_row_order)} "
                                f"PolicyBoundaryCertificate records"})

    # ---- precedence 2: external parent-digest pins -----------------------------------------
    pins = dict(execution_state_pins)
    parent_digests = _thaw(cert.parent_digests)
    prose_pins = {name: value for name, value in pins.items() if not _is_hex_digest(value)
                  and not isinstance(value, (list, tuple))}
    hex_expect = {"atlas_core": parent_digests["atlas_core"],
                  "atlas_certificate": cert.certificate_digest}
    for name, expected in hex_expect.items():
        value = pins.get(name)
        if name not in pins or name in prose_pins:
            continue  # missing/prose pins are Stage-2 unbound-state facts (spec §8 raised-at table)
        if value != expected:
            return refuse("external_parent_digest_pins", "parent_digest_mismatch",
                          {"pin": name, "pinned": str(value)[:80], "recomputed": expected})
    if "cycle_certificates" in pins and not any(
            n in prose_pins for n in ("cycle_certificates",)):
        if list(pins["cycle_certificates"]) != list(parent_digests["cycle_certificates"]):
            return refuse("external_parent_digest_pins", "parent_digest_mismatch",
                          {"pin": "cycle_certificates"})
    witness_rows = [_thaw(w) for w in cert.core.network_witnesses]
    matched_case = next((w["network_case_id"] for w in witness_rows
                         if w["terminal_digest"] == witness.certificate_digest), None)
    if matched_case is None:
        return refuse("external_parent_digest_pins", "parent_digest_mismatch",
                      {"pin": "artifact_terminal",
                       "detail": "the artifact's terminal certificate is not in the class's "
                                 "network-witness roster"})

    # ---- precedence 3: canonical all-nine identity member completeness ----------------------
    payloads = _thaw(cert.identity_payloads)
    if tuple(payloads) != IDENTITY_MEMBERS:
        missing = [m for m in IDENTITY_MEMBERS if m not in payloads]
        return refuse("canonical_all_nine_identity_binding", "unbound_identity_member",
                      {"missing": missing})

    # ---- Stage 1: operator family (the operator axis) ---------------------------------------
    roster = (tuple(dict(r) for r in artifact_primitive_roster)
              if artifact_primitive_roster is not None
              else derive_artifact_roster(witness_terminal_wire))
    type_check, covered, unmatched, non_primitive = [], [], [], []
    for row in roster:
        pid = str(row.get("primitive_id"))
        if row.get("section_kind") == "evidence_record" and pid in A_C0_NON_PRIMITIVE_SECTIONS:
            non_primitive.append(pid)
            continue
        if pid in A_C0_GRAMMAR_PRIMITIVES:
            type_check.append({"primitive_id": pid, "disposition": f"MATCHED(grammar.{pid})"})
            covered.append(pid)
        else:
            type_check.append({"primitive_id": pid,
                               "disposition": {"VOID": "wrong_architecture"}})
            unmatched.append(pid)
    operator_family = OperatorFamilyRecord(
        class_grammar_id=A_C0_GRAMMAR_ID,
        artifact_primitive_roster=roster,
        type_check=tuple(type_check),
        coverage={"covered": covered, "unmatched": unmatched,
                  "non_primitive_retained": non_primitive, "complete": not unmatched},
    )
    if unmatched:
        return refuse("stage1_operator_family_type_check", "wrong_architecture",
                      {"unmatched_primitive_rows": unmatched,
                       "class_grammar_id": A_C0_GRAMMAR_ID})

    # ---- Stage 2: complete state enumeration (the state axis) -------------------------------
    source_entries = [dict(e) for e in cert.core.source_entries]
    selector_entries = [dict(e) for e in cert.core.selector_entries]
    state_entries = [dict(e) for e in cert.core.state_entries]
    for name, value in pins.items():
        if isinstance(value, (list, tuple)):
            continue
        if not _is_hex_digest(value):
            return refuse("stage2_complete_state_enumeration", "unbound_state",
                          {"coordinate": f"execution_state_pins[{name}]",
                           "supplied": str(value)[:120],
                           "rule": "a load-bearing state coordinate named in prose is a "
                                   "refusal, not a default"})
    for required in ("atlas_core", "atlas_certificate"):
        if required not in pins:
            return refuse("stage2_complete_state_enumeration", "unbound_state",
                          {"coordinate": f"execution_state_pins[{required}]",
                           "supplied": "ABSENT"})
    derived_aliases = {
        e["row_id"]: {"population_id": e["population_id"], "local_row": e["local_row"]}
        for e in source_entries}
    alias_map = dict(aliases) if aliases is not None else derived_aliases
    seen_targets: dict[str, str] = {}
    populations = set(spec.population_order)
    for alias, target in alias_map.items():
        if not isinstance(target, Mapping) or target.get("population_id") not in populations:
            return refuse("stage2_complete_state_enumeration", "alias_mismatch",
                          {"alias": alias, "resolves_to": _thaw(target),
                           "rule": "an alias must resolve to exactly one enumerated object"})
        key = f"{target['population_id']}::{target.get('local_row')}"
        if key in seen_targets:
            return refuse("stage2_complete_state_enumeration", "alias_mismatch",
                          {"aliases": [seen_targets[key], alias], "object": key,
                           "rule": "two aliases resolving to one object / one alias to two "
                                   "objects are both refusals"})
        seen_targets[key] = alias
    support_events = [_event_value(x)
                      for x in boundary_certificates[0].eligibility.as_dict()["event_order"]]
    state_enumeration = CompleteStateEnumeration(
        roster={
            "populations": list(spec.population_order),
            "boundary_rows": list(spec.boundary_row_order),
            "terminal_occurrences": [
                {"occurrence_id": e["occurrence_id"], "terminal_digest": e["terminal_digest"]}
                for e in (dict(t) for t in cert.core.terminal_entries)],
            "source_rows": [
                {"row_id": e["row_id"], "tape_digest": e["tape_digest"],
                 "resolution_status": e["resolution_status"],
                 "resolution_outcomes_retained": _thaw(e["resolution_outcomes"])}
                for e in source_entries],
        },
        aliases=alias_map,
        frames=payloads["frame"],
        support={"event_roster_rule": spec.event_roster_rule, "event_order": support_events},
        policy={
            "program_identity": payloads["policy"],
            "boundary_certificate_digests": [e["boundary_certificate_digest"]
                                             for e in selector_entries],
        },
        state={
            "section_digests": _thaw(cert.core.section_digests),
            "tape_digests": [e["tape_digest"] for e in source_entries],
            "pins": _thaw(pins),
        },
        a4_quotient={
            "future_rule": spec.future_rule,
            "sufficiency_domain": "ALL_TYPE_VALID",
            "state_entries": [
                {"population_id": e["population_id"],
                 "score_quotient_digest": e["score_quotient_digest"],
                 "base_future_residual": _thaw(e["base_future_residual"]),
                 "refined_future_residual": _thaw(e["refined_future_residual"])}
                for e in state_entries],
        },
    )

    # ---- the fourth field, computed between Stage 2 and Stage 3 (memo §5.2) ------------------
    reachability = build_reachability_field(
        tuple(selector_entries), boundary_certificates,
        image_rows=reachability_image_rows,
        eligibility_mask_overrides=eligibility_mask_overrides,
        extra_member=reachability_extra_member,
    )
    if isinstance(reachability, AdmissionVoid):
        return AdmissionRefusal(admission_id, reachability,
                                "fourth_field_when_quantifies_over_reachable")

    # ---- Stage 3: class-contract satisfaction (the checkability axis) ------------------------
    clauses = []

    def clause(clause_id: str, ok: bool, void_reason: str, detail: dict):
        clauses.append({"clause_id": clause_id,
                        "disposition": "SATISFIED" if ok else {"VOID": void_reason}})
        return ok

    counts_ok = (
        len(cert.core.terminal_entries)
        == len(spec.boundary_row_order) + len(spec.terminal_exemplar_order)
        and len(source_entries) == len(spec.boundary_row_order)
        and len(selector_entries) == len(spec.boundary_row_order)
        and len(state_entries) == len(spec.population_order)
        and len(witness_rows) == len(spec.terminal_exemplar_order))
    if not clause("exact_enumeration", counts_ok, "unbound_state", {}):
        return refuse("stage3_class_contract_satisfaction", "unbound_state",
                      {"clause": "exact_enumeration",
                       "counts": {"terminal": len(cert.core.terminal_entries),
                                  "source": len(source_entries),
                                  "selector": len(selector_entries),
                                  "state": len(state_entries)}})
    recovery_ok = parent_digests == {
        "atlas_core": cert.core.certificate_digest,
        "cycle_certificates": [c.certificate_digest for c in cert.cycle_parents]}
    if not clause("parent_digest_recovery", recovery_ok, "parent_digest_mismatch", {}):
        return refuse("stage3_class_contract_satisfaction", "parent_digest_mismatch",
                      {"clause": "parent_digest_recovery"})
    # The wire -> record -> wire replay already ran AT INGESTION (precedence step 1):
    # `constructed_atlas_certificate_from_mapping` verifies every stored digest and
    # `record.as_dict() == wire` before returning, so this clause is discharged by the act's own
    # reconstruction. Repeating the ~97 s reconstruction here would be inherited defense-in-depth,
    # not accuracy (the house-style rule: meet the frozen contract, never extend the pattern) —
    # one validation pass at ingestion is the accuracy bar.
    clause("wire_schema_digest_replay", True, "wire_type_mismatch", {})

    def _typed_residual(value) -> bool:
        if isinstance(value, bool):
            return False
        if isinstance(value, (int, float)):
            import math
            return math.isfinite(float(value))
        if isinstance(value, Mapping):
            if set(value) == {"NA"}:
                return isinstance(value["NA"], str) and bool(value["NA"].strip())
            return all(_typed_residual(v) for v in value.values())
        return False

    residual_ok = all(_typed_residual(v) for v in _thaw(cert.residuals).values())
    if not clause("typed_residual_discipline", residual_ok, "earned_value_violation", {}):
        return refuse("stage3_class_contract_satisfaction", "earned_value_violation",
                      {"clause": "typed_residual_discipline"})
    clause("artifact_execution_state_bound", True, "parent_digest_mismatch",
           {"network_case_id": matched_case})

    # identity authentication: the projection replay against the EXTERNAL pin (spec §4; the
    # coherent-reseal rule — a self-consistent recomputed digest over a mutated coordinate must
    # NOT authenticate, because the replay and the detached pin both disagree with it)
    projection = constructed_atlas_identity_projection(cert.core, cert.cycle_parents)
    mismatched = [m for m in IDENTITY_MEMBERS if _thaw(payloads[m]) != _thaw(projection[m])]
    if mismatched:
        return refuse("stage3_class_contract_satisfaction", "coherent_reseal",
                      {"members": mismatched,
                       "rule": "certificate identity payloads diverge from the independent "
                               "core+cycle projection replay"})
    recomputed_pin = identity_binding_digest(canonical_identity_binding(projection))
    if recomputed_pin != expected_identity_binding_digest:
        return refuse("stage3_class_contract_satisfaction", "coherent_reseal",
                      {"pin": "external_identity",
                       "recomputed": recomputed_pin,
                       "pinned": expected_identity_binding_digest})
    contract_satisfaction = ClassContractSatisfaction(
        contract_clauses=tuple(clauses),
        identity_authentication={
            "authenticated": True,
            "identity_binding_digest": recomputed_pin,
            "external_pin": expected_identity_binding_digest,
            "replayed_members": list(IDENTITY_MEMBERS),
        },
        reachable_set_check=None,
    )

    # ---- assemble (group A/D/E/F; freeze §3/§7) ----------------------------------------------
    return AdmissionCertificate(
        admission_id=admission_id,
        declared_class={"class_id": spec.class_id,
                        "extension_provenance": "BASE_CLASS(no_widening)"},
        artifact={"model_id": matched_case, "weights_sha256": witness.artifact_digest,
                  "grain": "terminal"},
        execution_state={"pins": _thaw(pins), "parent_digests": parent_digests,
                         "atlas_certificate": cert.certificate_digest},
        operator_family=operator_family,
        state_enumeration=state_enumeration,
        contract_satisfaction=contract_satisfaction,
        reachability=reachability,
        identity=payloads,
        residuals={"r_operator": 0.0, "r_state": 0.0, "r_contract": 0.0,
                   "r_reachability": dict(_MEMBERSHIP_RESIDUALS["r_reachability"]),
                   "r_identity": 0.0,
                   "r_parent": dict(_MEMBERSHIP_RESIDUALS["r_parent"]),
                   "r_native": dict(_MEMBERSHIP_RESIDUALS["r_native"]),
                   "r_endpoint": dict(_MEMBERSHIP_RESIDUALS["r_endpoint"])},
        maturity="VOID",
        fm_refs=_FM_REFS,
    )


def promote_admission(cert: AdmissionCertificate) -> AdmissionCertificate:
    """The §61.6 earned-value promotion: VOID -> GATED_PLANT, ONLY on an ok validation report.
    A promotion attempt on failing evidence raises — loudly, never a silent default."""
    report = validate_admission(cert)
    if not report.ok:
        raise ValueError(
            "promote_admission refused: " + "; ".join(
                f"{i.code}@{i.path}" for i in report.issues))
    return replace(cert, maturity="GATED_PLANT")

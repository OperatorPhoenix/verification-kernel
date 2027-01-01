"""admission/schema.py — the CERT-ADMISSION certificate records (Run Queue §2 rank 10, membership grade).

WAVE A of `CERT_ADMISSION_FREEZE_S44.md` §8, built under that FROZEN page (both lead-ratification
points resolved at the s44 freeze) and its binding parent `CERT_ADMISSION_SPEC_S44.md` (W3). The
records realize spec §1's `AdmissionCertificate` (groups A–F), the three stage records (§2–§4), the
fourth field `TrajectoryReachabilityRecord` (§5 — ONE field, five typed sub-members, R2 resolved),
the nine-member fm767-1 identity binding (§6), the residual tuple (§7), and the typed-refusal
vocabulary with the §61.6 earned-value production rule (§8: VOID is the INITIAL status of every
read; only positive evidence promotes it to a value).

THE LIFTRECORD DISCIPLINE (spec §1, `lifts/schema.py:160/205/219`): a record is CONSTRUCTED freely
by an adapter and TRUSTED only after `validate_admission` returns an ok report — the constructor
never silently repairs; `as_dict`/`from_mapping` are lossless and reconstruct typed voids and typed
NAs exactly; a dropped field surfaces as absent, which the validator refuses, never defaults.

THE REASON VOCABULARY. The seven reasons of spec §8's table are carried verbatim. Four additional
reasons realize the spec's own "plus the field-level modes" clause and the §8 refusal-precedence
steps 1–2 that the seven do not cover — each a [JUDGMENT] of this Wave-A build, recorded here:
  wire_type_mismatch        precedence step 1 (exact record/schema/wire types)
  parent_digest_mismatch    precedence step 2 (external parent-digest pins)
  reachable_image_not_exact_intersection   fourth-field mode (§20.3: image = physical AND eligible)
  separation_tag_violated                  fourth-field mode (guard 16: image ≠ selection ≠ fate)

MATURITY LIFECYCLE (§61.6 / spec §8): every certificate initialises at maturity "VOID";
`promote_admission` (pipeline.py) is the ONLY producer of "GATED_PLANT", and only on an ok
validation report. A refusal is a separate type carrying NO number and NO live certificate digest
(spec §8).

THE ONE RULE OF EVIDENCE: this module is pure record arithmetic — no model, no backend, no forward,
no hook, no RNG. The admission act consumes already-read records only (freeze §4).
"""
from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import Any, Mapping

from ..protocol.schema import ProtocolIssue, ValidationReport
from ..protocol.manifest import manifest_digest
from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION

__all__ = [
    "ADMISSION_SCHEMA_VERSION", "ADMISSION_VOID_REASONS", "REFUSAL_PRECEDENCE",
    "QUANTIFIER_DISPOSITIONS", "SUFFICIENCY_DOMAINS", "RESIDUAL_SLOTS",
    "AdmissionVoid", "is_admission_void",
    "OperatorFamilyRecord", "CompleteStateEnumeration", "ClassContractSatisfaction",
    "TrajectoryReachabilityRecord", "AdmissionCertificate", "AdmissionRefusal",
    "validate_admission",
]

ADMISSION_SCHEMA_VERSION = 1

# spec §8's seven + the four field-level/precedence carriers (module docstring — [JUDGMENT]).
ADMISSION_VOID_REASONS = frozenset({
    "wrong_architecture",            # Stage 1: an artifact primitive has no class-grammar match
    "unbound_state",                 # Stage 2: a load-bearing coordinate named in prose, not supplied
    "alias_mismatch",                # Stage 2: an alias resolves to two objects, or to none
    "coherent_reseal",               # Stage 3: a coherently recomputed digest over a MUTATED coordinate
    "unbound_identity_member",       # identity: one of the nine fm767-1 members neither BOUND nor NA
    "reachable_image_not_closed_under_T",       # fourth field: FM.186 (no Cartesian product of cells)
    "earned_value_violation",        # any: a manufactured number where the quantity is typed-undefined
    "wire_type_mismatch",            # precedence 1: exact record/schema/wire types
    "parent_digest_mismatch",        # precedence 2: external parent-digest pins
    "reachable_image_not_exact_intersection",   # fourth field: image ≠ physical AND eligible (§20.3)
    "separation_tag_violated",       # fourth field: image equated to selection/fate (guard 16)
})

# spec §8's ordered refusal precedence (reference constant; the pipeline implements the order).
REFUSAL_PRECEDENCE = (
    "exact_record_schema_wire_types",
    "external_parent_digest_pins",
    "canonical_all_nine_identity_binding",
    "stage1_operator_family_type_check",
    "stage2_complete_state_enumeration",
    "stage3_class_contract_satisfaction",
    "fourth_field_when_quantifies_over_reachable",
    "identity_projection_and_output_digest_pin",
)

QUANTIFIER_DISPOSITIONS = (
    "QUANTIFIES_OVER_REACHABLE",
    "NOT_QUANTIFIED",
    "N/A(no_reachable_set_claim)",
)

SUFFICIENCY_DOMAINS = ("ALL_TYPE_VALID", "REACHABLE_IMAGE_ONLY", "UNRESOLVED_R1")

# spec §7 — every slot typed; the freeze §7 binds the membership-grade NA reasons verbatim.
RESIDUAL_SLOTS = (
    "r_operator", "r_state", "r_contract", "r_reachability",
    "r_identity", "r_parent", "r_native", "r_endpoint",
)


# ================================================================== the typed VOID
@dataclass(frozen=True)
class AdmissionVoid:
    """A typed absence (the LiftVoid pattern, `lifts/schema.py:120`): falsy, arithmetic raises,
    prints `ADMISSION_VOID(reason)`, reason drawn from the closed vocabulary that IS the contract."""

    reason: str
    detail: dict = field(default_factory=dict)

    def __post_init__(self):
        if self.reason not in ADMISSION_VOID_REASONS:
            raise ValueError(
                f"AdmissionVoid: unknown reason {self.reason!r} (the vocabulary is the contract)")

    def __bool__(self):
        return False

    def __repr__(self):
        if not self.detail:
            return f"ADMISSION_VOID({self.reason})"
        bits = ", ".join(f"{k}={v!r}" for k, v in sorted(self.detail.items()))
        return f"ADMISSION_VOID({self.reason}; {bits})"

    __str__ = __repr__

    def _no_arith(self, *_a, **_k):
        raise TypeError(f"arithmetic on {self!r}: this quantity has no value")

    __add__ = __radd__ = __sub__ = __rsub__ = _no_arith
    __mul__ = __rmul__ = __truediv__ = __rtruediv__ = __float__ = _no_arith

    def as_dict(self) -> dict:
        return {"__admission_void__": self.reason, "detail": dict(self.detail)}


def is_admission_void(x) -> bool:
    """True iff `x` is a typed `AdmissionVoid`. Use this, never `if not x`."""
    return isinstance(x, AdmissionVoid)


def _enc(v):
    return v.as_dict() if is_admission_void(v) else v


def _dec(v):
    if isinstance(v, Mapping) and "__admission_void__" in v:
        return AdmissionVoid(v["__admission_void__"], dict(v.get("detail", {})))
    return v


def _digest(tag: str, payload: Mapping[str, Any]) -> str:
    return manifest_digest({tag: payload, "schema_version": ADMISSION_SCHEMA_VERSION})


def _freeze(value):
    """Deep-copy into plain JSON types (dict/list/str/int/float/bool/None) so a stored mapping
    cannot alias caller state. Typed voids encode as tagged dicts."""
    if is_admission_void(value):
        return value
    if isinstance(value, Mapping):
        return {str(k): _freeze(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_freeze(v) for v in value]
    if value is None or isinstance(value, (str, int, float, bool)):
        return value
    raise ValueError(f"admission wire refuses non-JSON leaf {type(value).__name__}")


# ================================================================== the three stage records
@dataclass(frozen=True)
class OperatorFamilyRecord:
    """Stage 1 (spec §2) — the operator axis. Per-primitive TYPED match dispositions, never a
    scalar coverage fraction (napkin 20c ASSERT-THE-TYPE); rejected/unmatched rows RETAINED."""

    class_grammar_id: str
    artifact_primitive_roster: tuple          # ({primitive_id, section_kind}, ...) — rejected retained
    type_check: tuple                          # ({primitive_id, disposition}, ...) disposition =
                                               #   "MATCHED(<grammar_primitive_id>)" | tagged void dict
    coverage: Mapping[str, Any]                # {covered: [...], unmatched: [...], non_primitive: [...]}
    record_digest: str = field(init=False)

    def __post_init__(self):
        object.__setattr__(self, "artifact_primitive_roster",
                           tuple(_freeze(r) for r in self.artifact_primitive_roster))
        object.__setattr__(self, "type_check", tuple(_freeze(r) for r in self.type_check))
        object.__setattr__(self, "coverage", _freeze(self.coverage))
        object.__setattr__(self, "record_digest", _digest("admission_operator_family", {
            "class_grammar_id": self.class_grammar_id,
            "artifact_primitive_roster": list(self.artifact_primitive_roster),
            "type_check": list(self.type_check),
            "coverage": self.coverage,
        }))

    def as_dict(self) -> dict[str, Any]:
        return {
            "class_grammar_id": self.class_grammar_id,
            "artifact_primitive_roster": list(self.artifact_primitive_roster),
            "type_check": list(self.type_check),
            "coverage": dict(self.coverage),
            "record_digest": self.record_digest,
        }

    @classmethod
    def from_mapping(cls, m: Mapping[str, Any]) -> "OperatorFamilyRecord":
        rec = cls(str(m["class_grammar_id"]), tuple(m["artifact_primitive_roster"]),
                  tuple(m["type_check"]), dict(m["coverage"]))
        if rec.record_digest != m["record_digest"]:
            raise ValueError("OperatorFamilyRecord digest/wire mismatch")
        return rec


@dataclass(frozen=True)
class CompleteStateEnumeration:
    """Stage 2 (spec §3) — the state axis. §10.8's verbatim list (roster, aliases, frames, support,
    policy, state) plus the `a4_quotient` with its explicit `sufficiency_domain` tag."""

    roster: Mapping[str, Any]
    aliases: Mapping[str, Any]                 # alias -> object key, BY NAME
    frames: Mapping[str, Any]
    support: Mapping[str, Any]
    policy: Mapping[str, Any]                  # the admitted Pi/Sel/T/G program as a STATE coordinate
    state: Mapping[str, Any]
    a4_quotient: Mapping[str, Any]             # {..., sufficiency_domain: SUFFICIENCY_DOMAINS}
    record_digest: str = field(init=False)

    def __post_init__(self):
        for name in ("roster", "aliases", "frames", "support", "policy", "state", "a4_quotient"):
            object.__setattr__(self, name, _freeze(getattr(self, name)))
        object.__setattr__(self, "record_digest", _digest("admission_state_enumeration", {
            name: getattr(self, name)
            for name in ("roster", "aliases", "frames", "support", "policy", "state", "a4_quotient")
        }))

    def as_dict(self) -> dict[str, Any]:
        d = {name: getattr(self, name)
             for name in ("roster", "aliases", "frames", "support", "policy", "state", "a4_quotient")}
        d["record_digest"] = self.record_digest
        return d

    @classmethod
    def from_mapping(cls, m: Mapping[str, Any]) -> "CompleteStateEnumeration":
        rec = cls(*(dict(m[name]) for name in
                    ("roster", "aliases", "frames", "support", "policy", "state", "a4_quotient")))
        if rec.record_digest != m["record_digest"]:
            raise ValueError("CompleteStateEnumeration digest/wire mismatch")
        return rec


@dataclass(frozen=True)
class ClassContractSatisfaction:
    """Stage 3 (spec §4) — the checkability axis. Each clause mechanically decidable
    (`SATISFIED` | tagged void); the reseal rule: a coherently recomputed digest over a MUTATED
    coordinate MUST NOT authenticate. `reachable_set_check` present iff the fourth field's
    disposition is QUANTIFIES_OVER_REACHABLE (memo §5.2)."""

    contract_clauses: tuple                    # ({clause_id, disposition}, ...)
    identity_authentication: Mapping[str, Any]
    reachable_set_check: Mapping[str, Any] | None
    record_digest: str = field(init=False)

    def __post_init__(self):
        object.__setattr__(self, "contract_clauses",
                           tuple(_freeze(r) for r in self.contract_clauses))
        object.__setattr__(self, "identity_authentication", _freeze(self.identity_authentication))
        object.__setattr__(self, "reachable_set_check",
                           None if self.reachable_set_check is None
                           else _freeze(self.reachable_set_check))
        object.__setattr__(self, "record_digest", _digest("admission_contract_satisfaction", {
            "contract_clauses": list(self.contract_clauses),
            "identity_authentication": self.identity_authentication,
            "reachable_set_check": self.reachable_set_check,
        }))

    def as_dict(self) -> dict[str, Any]:
        return {
            "contract_clauses": list(self.contract_clauses),
            "identity_authentication": dict(self.identity_authentication),
            "reachable_set_check": (None if self.reachable_set_check is None
                                    else dict(self.reachable_set_check)),
            "record_digest": self.record_digest,
        }

    @classmethod
    def from_mapping(cls, m: Mapping[str, Any]) -> "ClassContractSatisfaction":
        rec = cls(tuple(m["contract_clauses"]), dict(m["identity_authentication"]),
                  None if m["reachable_set_check"] is None else dict(m["reachable_set_check"]))
        if rec.record_digest != m["record_digest"]:
            raise ValueError("ClassContractSatisfaction digest/wire mismatch")
        return rec


@dataclass(frozen=True)
class TrajectoryReachabilityRecord:
    """The fourth field (spec §5; memo §5.1 members verbatim) — ONE field, FIVE typed sub-members
    (R2 resolved: a scalar would make the §20.5 substitutions invisible). Defaults inert:
    `quantifier_disposition = N/A(no_reachable_set_claim)` carries the whole sub-certificate inert
    on a membership-only certificate. Realized fate is EXCLUDED as a member (routed to Authority
    Plan §10.9 occupancy)."""

    physical_reachability: Mapping[str, Any]
    processor_eligibility: Mapping[str, Any]
    policy_reachable_image: Mapping[str, Any]
    separation_tags: Mapping[str, Any]
    quantifier_disposition: str = "N/A(no_reachable_set_claim)"
    record_digest: str = field(init=False)

    def __post_init__(self):
        for name in ("physical_reachability", "processor_eligibility",
                     "policy_reachable_image", "separation_tags"):
            object.__setattr__(self, name, _freeze(getattr(self, name)))
        object.__setattr__(self, "record_digest", _digest("admission_reachability", {
            "physical_reachability": self.physical_reachability,
            "processor_eligibility": self.processor_eligibility,
            "policy_reachable_image": self.policy_reachable_image,
            "separation_tags": self.separation_tags,
            "quantifier_disposition": self.quantifier_disposition,
        }))

    def as_dict(self) -> dict[str, Any]:
        return {
            "physical_reachability": dict(self.physical_reachability),
            "processor_eligibility": dict(self.processor_eligibility),
            "policy_reachable_image": dict(self.policy_reachable_image),
            "separation_tags": dict(self.separation_tags),
            "quantifier_disposition": self.quantifier_disposition,
            "record_digest": self.record_digest,
        }

    @classmethod
    def from_mapping(cls, m: Mapping[str, Any]) -> "TrajectoryReachabilityRecord":
        rec = cls(dict(m["physical_reachability"]), dict(m["processor_eligibility"]),
                  dict(m["policy_reachable_image"]), dict(m["separation_tags"]),
                  str(m["quantifier_disposition"]))
        if rec.record_digest != m["record_digest"]:
            raise ValueError("TrajectoryReachabilityRecord digest/wire mismatch")
        return rec


# ================================================================== the certificate + refusal
_CERT_FIELDS = (
    "schema_version", "admission_id", "declared_class", "artifact", "execution_state",
    "operator_family", "state_enumeration", "contract_satisfaction", "reachability",
    "identity", "identity_schema_version", "residuals", "void", "maturity",
    "fm_refs", "theory_refs",
)


@dataclass(frozen=True)
class AdmissionCertificate:
    """spec §1 groups A–F. Constructed freely; trusted only after `validate_admission` ok.
    `maturity` initialises "VOID" (§61.6 earned-value); `promote_admission` is the only
    GATED_PLANT producer. `void` must be None on a live certificate — a refusing act returns
    `AdmissionRefusal` instead (a refusal carries no live certificate digest)."""

    admission_id: str
    declared_class: Mapping[str, Any]          # {class_id, extension_provenance}
    artifact: Mapping[str, Any]                # {model_id, weights_sha256, grain}
    execution_state: Mapping[str, Any]         # the complete parent-digest roster (pins)
    operator_family: OperatorFamilyRecord
    state_enumeration: CompleteStateEnumeration
    contract_satisfaction: ClassContractSatisfaction
    reachability: TrajectoryReachabilityRecord
    identity: Mapping[str, Any]                # the nine fm767-1 members, BOUND or {"NA": reason}
    residuals: Mapping[str, Any]               # the eight RESIDUAL_SLOTS, each float | {"NA": reason}
    maturity: str = "VOID"
    void: AdmissionVoid | None = None
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = ADMISSION_SCHEMA_VERSION
    fm_refs: tuple = ()
    theory_refs: tuple = ()
    certificate_digest: str = field(init=False)

    def __post_init__(self):
        object.__setattr__(self, "declared_class", _freeze(self.declared_class))
        object.__setattr__(self, "artifact", _freeze(self.artifact))
        object.__setattr__(self, "execution_state", _freeze(self.execution_state))
        object.__setattr__(self, "identity", _freeze(self.identity))
        object.__setattr__(self, "residuals", _freeze(self.residuals))
        object.__setattr__(self, "fm_refs", tuple(self.fm_refs))
        object.__setattr__(self, "theory_refs", tuple(self.theory_refs))
        object.__setattr__(self, "certificate_digest",
                           _digest("admission_certificate", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "admission_id": self.admission_id,
            "declared_class": dict(self.declared_class),
            "artifact": dict(self.artifact),
            "execution_state": dict(self.execution_state),
            "operator_family": self.operator_family.as_dict(),
            "state_enumeration": self.state_enumeration.as_dict(),
            "contract_satisfaction": self.contract_satisfaction.as_dict(),
            "reachability": self.reachability.as_dict(),
            "identity": dict(self.identity),
            "identity_schema_version": self.identity_schema_version,
            "residuals": dict(self.residuals),
            "void": _enc(self.void),
            "maturity": self.maturity,
            "fm_refs": list(self.fm_refs),
            "theory_refs": list(self.theory_refs),
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "certificate_digest": self.certificate_digest}

    @classmethod
    def from_mapping(cls, m: Mapping[str, Any]) -> "AdmissionCertificate":
        missing = [k for k in _CERT_FIELDS if k not in m]
        if missing:
            raise ValueError(f"AdmissionCertificate wire missing fields {missing}")
        rec = cls(
            admission_id=str(m["admission_id"]),
            declared_class=dict(m["declared_class"]),
            artifact=dict(m["artifact"]),
            execution_state=dict(m["execution_state"]),
            operator_family=OperatorFamilyRecord.from_mapping(m["operator_family"]),
            state_enumeration=CompleteStateEnumeration.from_mapping(m["state_enumeration"]),
            contract_satisfaction=ClassContractSatisfaction.from_mapping(m["contract_satisfaction"]),
            reachability=TrajectoryReachabilityRecord.from_mapping(m["reachability"]),
            identity=dict(m["identity"]),
            residuals=dict(m["residuals"]),
            maturity=str(m["maturity"]),
            void=_dec(m["void"]),
            identity_schema_version=str(m["identity_schema_version"]),
            schema_version=int(m["schema_version"]),
            fm_refs=tuple(m["fm_refs"]),
            theory_refs=tuple(m["theory_refs"]),
        )
        if rec.certificate_digest != m["certificate_digest"]:
            raise ValueError("AdmissionCertificate digest/wire mismatch")
        return rec


@dataclass(frozen=True)
class AdmissionRefusal:
    """A typed refusal (spec §8): carries the void, the precedence stage reached, and NO number and
    NO live certificate digest."""

    admission_id: str
    void: AdmissionVoid
    stage_reached: str                          # a member of REFUSAL_PRECEDENCE

    def __post_init__(self):
        if not is_admission_void(self.void):
            raise ValueError("AdmissionRefusal requires a typed AdmissionVoid")
        if self.stage_reached not in REFUSAL_PRECEDENCE:
            raise ValueError(f"unknown refusal stage {self.stage_reached!r}")

    def as_dict(self) -> dict[str, Any]:
        return {"admission_id": self.admission_id, "void": self.void.as_dict(),
                "stage_reached": self.stage_reached}


# ================================================================== the refusal validator
def _is_na(value) -> bool:
    return (isinstance(value, Mapping) and set(value) == {"NA"}
            and isinstance(value["NA"], str) and bool(value["NA"].strip()))


def _is_hex_digest(value) -> bool:
    return isinstance(value, str) and len(value) == 64 and all(
        c in "0123456789abcdef" for c in value)


def validate_admission(cert: AdmissionCertificate) -> ValidationReport:
    """The trust gate (the `validate_lift` pattern): a typed report, never a repaired record."""
    issues: list[ProtocolIssue] = []

    def err(code, path, message):
        issues.append(ProtocolIssue(code=code, path=path, message=message))

    if cert.schema_version != ADMISSION_SCHEMA_VERSION:
        err("SCHEMA_VERSION_MISMATCH", "schema_version",
            f"record is v{cert.schema_version}, this validator is v{ADMISSION_SCHEMA_VERSION}")
    if cert.identity_schema_version != IDENTITY_SCHEMA_VERSION:
        err("IDENTITY_SCHEMA_VERSION_MISMATCH", "identity_schema_version",
            f"{cert.identity_schema_version!r} != {IDENTITY_SCHEMA_VERSION!r}")

    # group A — an artifact name WITHOUT a hash is not an identity (spec §1; record.py §62.1)
    if not str(cert.declared_class.get("class_id", "")).strip():
        err("DECLARED_CLASS_UNBOUND", "declared_class.class_id", "class_id is empty")
    if not str(cert.declared_class.get("extension_provenance", "")).strip():
        err("DECLARED_CLASS_UNBOUND", "declared_class.extension_provenance",
            "extension_provenance is empty (spec §11.2 lineage member)")
    if not str(cert.artifact.get("model_id", "")).strip():
        err("ARTIFACT_UNBOUND", "artifact.model_id", "model_id is empty")
    if not _is_hex_digest(cert.artifact.get("weights_sha256")):
        err("ARTIFACT_UNBOUND", "artifact.weights_sha256",
            "a name without a hash is not an identity (spec §1)")
    if not str(cert.artifact.get("grain", "")).strip():
        err("ARTIFACT_UNBOUND", "artifact.grain", "grain is empty")

    # group D — the nine members, exactly, each BOUND or explicit typed NA
    ident = cert.identity
    if tuple(ident) != IDENTITY_MEMBERS:
        missing = [m for m in IDENTITY_MEMBERS if m not in ident]
        extra = [m for m in ident if m not in IDENTITY_MEMBERS]
        err("IDENTITY_MEMBER_SET", "identity",
            f"identity must carry exactly the nine fm767-1 members in order; "
            f"missing={missing} extra={extra} (VOID(unbound_identity_member))")
    for member in IDENTITY_MEMBERS:
        value = ident.get(member)
        if member not in ident:
            continue  # already reported by the member-set error
        bound = ((isinstance(value, str) and bool(value.strip()))
                 or (isinstance(value, Mapping) and value and not _is_na(value))
                 or _is_na(value))
        if not bound:
            err("IDENTITY_MEMBER_UNBOUND", f"identity.{member}",
                "member is neither BOUND (non-empty digest/payload) nor explicit {'NA': reason}")

    # group E — every residual slot typed; earned value is never manufactured (§61.6)
    if tuple(cert.residuals) != RESIDUAL_SLOTS:
        err("RESIDUAL_SLOT_SET", "residuals",
            f"residuals must carry exactly {RESIDUAL_SLOTS} in order; got {tuple(cert.residuals)}")
    for slot in RESIDUAL_SLOTS:
        value = cert.residuals.get(slot)
        if slot not in cert.residuals:
            continue
        if isinstance(value, (int, float)) and not isinstance(value, bool):
            if not math.isfinite(float(value)):
                err("RESIDUAL_NOT_FINITE", f"residuals.{slot}", f"{value!r} is not finite")
        elif not _is_na(value):
            err("RESIDUAL_UNTYPED", f"residuals.{slot}",
                "slot must be a finite float or exact {'NA': reason}")

    # the earned-value rule at the reachability slot: a NUMBER there requires the field load-bearing
    r_reach = cert.residuals.get("r_reachability")
    quantifier = cert.reachability.quantifier_disposition
    if quantifier not in QUANTIFIER_DISPOSITIONS:
        err("QUANTIFIER_DISPOSITION_UNKNOWN", "reachability.quantifier_disposition",
            f"{quantifier!r} not in {QUANTIFIER_DISPOSITIONS}")
    if (isinstance(r_reach, (int, float)) and not isinstance(r_reach, bool)
            and quantifier != "QUANTIFIES_OVER_REACHABLE"):
        err("EARNED_VALUE_VIOLATION", "residuals.r_reachability",
            "a number printed where the quantity is typed-undefined "
            "(field inert; §61.6 — VOID(earned_value_violation))")

    # the fourth field / Stage-3 coupling (memo §5.2)
    check = cert.contract_satisfaction.reachable_set_check
    if quantifier == "QUANTIFIES_OVER_REACHABLE" and check is None:
        err("REACHABLE_SET_CHECK_MISSING", "contract_satisfaction.reachable_set_check",
            "disposition quantifies over the reachable set but Stage 3 carries no check")
    if quantifier != "QUANTIFIES_OVER_REACHABLE" and check is not None:
        err("REACHABLE_SET_CHECK_SPURIOUS", "contract_satisfaction.reachable_set_check",
            "field is inert yet Stage 3 carries a reachable-set check")

    # the R1 freeze-blocker: the membership form must stay R1-free (spec §10)
    domain = cert.state_enumeration.a4_quotient.get("sufficiency_domain")
    if domain not in SUFFICIENCY_DOMAINS:
        err("SUFFICIENCY_DOMAIN_UNKNOWN", "state_enumeration.a4_quotient.sufficiency_domain",
            f"{domain!r} not in {SUFFICIENCY_DOMAINS}")
    elif domain == "UNRESOLVED_R1":
        err("UNRESOLVED_R1_FREEZE_BLOCKER", "state_enumeration.a4_quotient.sufficiency_domain",
            "the trajectory-grain form is R1-blocked (spec §10); the membership form may not "
            "carry UNRESOLVED_R1")

    # stage positivity: no tagged void may survive inside a live certificate's stage rows
    for row in cert.operator_family.type_check:
        disp = row.get("disposition")
        if not (isinstance(disp, str) and disp.startswith("MATCHED(")):
            err("STAGE_NOT_POSITIVE", "operator_family.type_check",
                f"non-positive primitive disposition {disp!r} on a live certificate")
    for clause in cert.contract_satisfaction.contract_clauses:
        if clause.get("disposition") != "SATISFIED":
            err("STAGE_NOT_POSITIVE", "contract_satisfaction.contract_clauses",
                f"clause {clause.get('clause_id')!r} is {clause.get('disposition')!r}")
    if cert.contract_satisfaction.identity_authentication.get("authenticated") is not True:
        err("STAGE_NOT_POSITIVE", "contract_satisfaction.identity_authentication",
            "identity authentication is not positive")

    # refusal semantics: a live certificate never carries a void
    if cert.void is not None:
        err("VOID_ON_LIVE_CERTIFICATE", "void",
            "a refusing act returns AdmissionRefusal; a certificate carrying a void is neither")

    # maturity may not outrun its evidence (§61.6): only VOID or GATED_PLANT are legal here,
    # and GATED_PLANT is only legal when nothing above fired
    if cert.maturity not in ("VOID", "GATED_PLANT"):
        err("MATURITY_UNKNOWN", "maturity", f"{cert.maturity!r} is not a legal admission maturity")
    if cert.maturity == "GATED_PLANT" and issues:
        err("MATURITY_EXCEEDS_EVIDENCE", "maturity",
            "GATED_PLANT claimed while the validator holds errors (§61.6 earned value)")

    return ValidationReport(issues=tuple(issues))

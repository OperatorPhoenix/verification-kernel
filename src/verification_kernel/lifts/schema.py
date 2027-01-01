"""lifts/schema.py — the reusable CROSS-GRAIN LIFT RECORD (CERT-LIFT-SCHEMA, run-queue rank 3).

THE C102 SUCCESSOR. `FORWARD_MECHANICS.md` §55.9 / §61.4's C102 row states the debt literally: "the
reusable protocol still lacks first-class parent artifact, coarsening-map, and parent-residual fields"
(`OPEN_AUTHORITY`; implementation and gate `EXECUTION_BLOCKED`). This module is that record — the
typed, serializable, gate-enforced envelope ANY reader attaches when it computes a cross-grain lift.

WHAT A LIFT OWES (FM.245 / §61.7 guard 6): a child is a lift of the SAME object only when a declared
coarsening `pi_G` satisfies `pi_G(Q_{G+1}) = Q_G` at its numerical floor. Child closure WITHOUT the
parent-recovery bar "may establish a useful adjacent object, but not a conservative extension of the
parent." So a lift owes BOTH bars, and this record refuses to exist with either missing:

    child_residual   = ‖recompose(child) − target_{G+1}‖ → 0     (the child's own closure)
    parent_residual  = ‖pi_G(child) − parent‖ → 0                (FM.245 conservative recovery)

THE SIGNED-TV CLAUSE (FM.766 / C105 / §61.7 guard 9). For a SIGNED fan, "coarsening contracts signed
total variation and can hide cancellation; a refinement jump names that hidden mass." The record
carries `‖pi_#mu‖₁ ≤ ‖mu‖₁` (`tv_contraction ≥ 0`), the conserved net, `kappa_parent ≤ kappa_child`,
and the `refinement_jump` that NAMES the hidden cancellation — VOID at zero net (kappa is undefined),
never a fabricated 0. See `pushforward.py`.

VALUE CLOSURE IS NOT IDENTITY CLOSURE (FM.767 / C106 / §61.7 guard 11). "A mislabeled object can
satisfy FM.767 numerically." So every record binds the identity family SEPARATELY from its residual
bars — `source, frame, consumer, committee, branch, metric, artifact` (and `reference, policy` for
paired-evaluation / policy-crossing lifts). The member NAMES are the nine FM.767 members (lead ruling
2026-07-14 — `reference`, not `controller`; a controller digest is a drawer-level EXTRA, never an
identity member). A REQUIRED member absent is REFUSED, never
defaulted — and `consumer` is REQUIRED for a SCORED fan (a margin-derived object scored on the wrong
target manufactures phantoms — the [208]/[209] 19c lesson); a lifted object with provably no consumer
projection carries an explicit `{"NA": reason}`, never an omitted field.

THIS IS THE RUNTIME REALIZATION OF THE LANDED VARIABLE-MAP DOCUMENTATION CONTRACT. The variable-map's
`recovery.{map, child_residual, parent_residual}` on every exact `refines`, `pushes_forward`, or
`quotients` edge is the
DOCUMENTATION grain; a `LiftRecord` is the executable witness of the SAME edge, carrying the actual
float residuals + the identity binding + the signed-TV clause when a reader EXECUTES that edge. Field
names align 1:1 on purpose; this module does not invent a parallel vocabulary.

REFUSAL SEMANTICS (never defaulted). `validate_lift` REFUSES — a typed `ValidationReport` with errors,
never a repaired record — when a bar is missing/over-floor, the TV contraction is negative, the kappa
inequality is reversed, a required identity member is absent, the coarsening name is empty, the edge
kind is not a grain change, or the schema version does not match. A refused `LiftRecord` carries its
`void` and every score field is that same `void` (the sufficiency/fiber.py discipline — a refused
object never leaks a number).

THE ONE RULE OF EVIDENCE. This module is pure arithmetic on caller-supplied records. It never runs a
model, never installs a hook, never mutates a parameter — the residuals are produced by the readers
whose outputs the adapters wrap (`adapters.py`); the record is the serializable envelope + the refusal.
"""
from __future__ import annotations

import math
from dataclasses import asdict, dataclass, field
from typing import Any, Mapping

from ..protocol.schema import ProtocolIssue, ValidationReport
# The FM.767 identity family + its schema version are a SINGLE SOURCE OF TRUTH shared with the sibling
# identity/ drawer (lead amendment 2026-07-14): IMPORT the landed constants, never re-declare the tuple,
# so divergence is STRUCTURALLY impossible. A plain vocabulary-constant import — NOT gate composition
# (the compose-by-flag rule governs gate modules, not shared vocabulary constants).
from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION

__all__ = [
    "SCHEMA_VERSION", "IDENTITY_SCHEMA_VERSION", "IDENTITY_FAMILY", "GRAIN_CHANGE_KINDS",
    "LiftVoid", "is_lift_void", "LiftRecord", "LIFT_RECORD_SCHEMA",
    "required_identity", "validate_lift", "refused_record",
]

SCHEMA_VERSION = 1

# The FM.767 identity family (nine members): {source, frame, consumer, committee, branch, metric,
# artifact, reference, policy} — `reference` in, NO `controller` (a controller digest is a drawer-level
# EXTRA field for trajectory/response lifts, never an identity member). `IDENTITY_MEMBERS` and
# `IDENTITY_SCHEMA_VERSION` are IMPORTED from identity/record.py above (the single source of truth, so
# the two drawers cannot drift); `IDENTITY_FAMILY` is the drawer-local alias — this drawer's API is
# unchanged.
IDENTITY_FAMILY = IDENTITY_MEMBERS

# The variable-map `edge_kinds` that are grain CHANGES (a lift is a grain change; other kinds are not
# lifts and are refused).
GRAIN_CHANGE_KINDS = frozenset({"refines", "pushes_forward", "recomposes", "quotients"})

# The REQUIRED identity members per edge kind (the frozen §2.3 table + the lead's Q2 amendment). Time
# recomposition owes committee+branch (the G1 hazard — a trajectory lift that omits the committee/branch
# coordinate is exactly the discrete re-decision event a smooth account drops).
_REQUIRED_IDENTITY = {
    "pushes_forward": ("source", "frame", "metric", "artifact"),
    "refines": ("source", "frame", "metric", "artifact"),
    "quotients": ("source", "frame", "artifact"),
    "recomposes": ("source", "frame", "metric", "artifact", "committee", "branch"),
}


def required_identity(edge_kind: str, scored: bool, reference_consumer: bool = False) -> tuple[str, ...]:
    """The REQUIRED identity members for an `edge_kind`. A SCORED `pushes_forward`/`refines` fan
    additionally REQUIRES `consumer` — the fan exists only relative to a declared score direction
    (Q2 amendment; the 19c phantom lesson). A lift whose consumer is a TRUTH/REFERENCE consumer
    (the paired-evaluation class) additionally REQUIRES `reference`; elsewhere `reference` is typed-NA
    under the explicit-NA convention (not in the required set) — lead ruling 2026-07-14."""
    # The exact score quotient binds support, processor, branch, policy, and every other FM.767
    # coordinate before score equality is even meaningful.  Preserve that stronger producer
    # contract instead of weakening it to the generic census-quotient minimum.
    base = IDENTITY_FAMILY if edge_kind == "quotients" else _REQUIRED_IDENTITY.get(edge_kind, ())
    if scored and edge_kind in ("pushes_forward", "refines") and "consumer" not in base:
        base = base + ("consumer",)
    if reference_consumer and "reference" not in base:
        base = base + ("reference",)
    return base


# ================================================================== the typed VOID
_LIFT_VOID_REASONS = frozenset({
    "zero_net",         # M = Σμ == 0 → kappa is undefined (FM.766 "conditioning is VOID at zero net")
    "empty_fan",        # the fan has no cells → no total variation to report
    "non_finite",       # a NaN/inf in a fan value
    "upstream_refusal", # a wrapped reader refused before either numerical bar existed
})


@dataclass(frozen=True)
class LiftVoid:
    """A typed absence, OWNED by the lifts drawer (disjoint from sufficiency.Void's frozen vocabulary).
    Falsy, prints as `LIFT_VOID(reason)`, arithmetic raises — the signed-TV clause refuses to emit a
    fabricated kappa at zero net (the FM.365/FM.366 defect this drawer does not reproduce)."""

    reason: str
    detail: dict = field(default_factory=dict)

    def __post_init__(self):
        if self.reason not in _LIFT_VOID_REASONS:
            raise ValueError(f"LiftVoid: unknown reason {self.reason!r} (the vocabulary is the contract)")

    def __bool__(self):
        return False

    def __repr__(self):
        if not self.detail:
            return f"LIFT_VOID({self.reason})"
        bits = ", ".join(f"{k}={v!r}" for k, v in sorted(self.detail.items()))
        return f"LIFT_VOID({self.reason}; {bits})"

    __str__ = __repr__

    def _no_arith(self, *_a, **_k):
        raise TypeError(f"arithmetic on {self!r}: this quantity has no value")

    __add__ = __radd__ = __sub__ = __rsub__ = _no_arith
    __mul__ = __rmul__ = __truediv__ = __rtruediv__ = __float__ = _no_arith

    def as_dict(self) -> dict:
        return {"__lift_void__": self.reason, "detail": dict(self.detail)}


def is_lift_void(x) -> bool:
    """True iff `x` is a typed `LiftVoid`. Use this, never `if not x` (a legitimate 0.0 is also falsy)."""
    return isinstance(x, LiftVoid)


# ================================================================== the record
@dataclass(frozen=True)
class LiftRecord:
    """The typed, serializable record of ONE cross-grain lift (FM.245/766/767; C102/C105/C106).

    A record is CONSTRUCTED freely (an adapter fills it from a reader's outputs); it is TRUSTED only
    after `validate_lift` returns an ok report. A refused record carries `void` (a `LiftVoid`) — but
    note: `validate_lift`, not the constructor, is the gate; the constructor never silently repairs.
    """

    # --- A. identity of the two objects (FM.245 declared coarsening; C102 first-class parent artifact)
    schema_version: int
    lift_id: str
    edge_kind: str                          # one of GRAIN_CHANGE_KINDS
    child_artifact: Mapping[str, Any]       # {grain, read_identity_digest, ...}
    parent_artifact: Mapping[str, Any]      # the coarse object's identity — the FIRST-CLASS parent
    coarsening_map: Mapping[str, str]       # {name, kind} — BY NAME, never prose (= recovery.map)

    # --- B. the two residual bars (§61.7 guard 6: a lift owes BOTH)
    child_residual: float | None            # = recovery.child_residual (the reader's own closure)
    parent_residual: float | None           # = recovery.parent_residual (FM.245 pi_G(child) → parent)
    residual_floor: float                   # 0.0 byte-identical code path; ≤1e-12 cross-path (napkin 10)

    # --- C. the signed-TV clause (FM.766 / C105 / guard 9) — signed-fan lifts only; else None
    signed_tv_child: float | None = None
    signed_tv_parent: float | None = None
    tv_contraction: float | None = None     # child − parent, REQUIRED ≥ 0
    net_mass: float | None = None           # M = Σμ, conserved by the pushforward
    kappa_child: object | None = None       # (P+|N|)/M or LiftVoid(zero_net)
    kappa_parent: object | None = None
    refinement_jump: Mapping[str, Any] | None = None   # {tv, kappa} — the hidden cancellation, NAMED
    tv_void_reason: str | None = None       # "zero_net" when M == 0 (kappa VOID)

    # --- D. the identity family (FM.767 / C106 / guard 11) — value closure ≠ identity closure
    identity: Mapping[str, Any] = field(default_factory=dict)   # member -> digest str | {"NA": reason}
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    scored: bool = False                    # is the lifted object defined relative to a score direction?
    reference_consumer: bool = False        # is the consumer a truth/reference consumer (paired-eval)?

    # --- E. disposition + provenance
    maturity: str = "OPEN_AUTHORITY"        # from the variable-map maturities vocab
    fm_refs: tuple = ()
    theory_refs: tuple = ()
    void: object = None                     # a LiftVoid if this record refuses; then scores are that void

    # ---- serialization ---------------------------------------------------------------------------
    def as_dict(self) -> dict[str, Any]:
        """Lossless JSON-round-trippable dict. Floats keep full fp64 repr (no truncation — the
        napkin-10 fidelity hazard). `LiftVoid` kappas and the record's own `void` serialize as tagged
        dicts so `from_mapping` reconstructs them exactly."""
        d = asdict(self)
        d["kappa_child"] = _enc(self.kappa_child)
        d["kappa_parent"] = _enc(self.kappa_parent)
        d["void"] = _enc(self.void)
        d["fm_refs"] = list(self.fm_refs)
        d["theory_refs"] = list(self.theory_refs)
        d["identity"] = {k: _enc(v) for k, v in self.identity.items()}
        return d

    @classmethod
    def from_mapping(cls, m: Mapping[str, Any]) -> "LiftRecord":
        """Reconstruct a record from `as_dict` output — EVERY field, no defaulting of a present-but-null
        member (a dropped field surfaces as absent, which `validate_lift` then refuses)."""
        m = dict(m)
        kw = dict(
            schema_version=int(m["schema_version"]),
            lift_id=str(m["lift_id"]),
            edge_kind=str(m["edge_kind"]),
            child_artifact=dict(m["child_artifact"]),
            parent_artifact=dict(m["parent_artifact"]),
            coarsening_map=dict(m["coarsening_map"]),
            child_residual=_opt_float(m["child_residual"]),
            parent_residual=_opt_float(m["parent_residual"]),
            residual_floor=float(m["residual_floor"]),
            signed_tv_child=_opt_float(m.get("signed_tv_child")),
            signed_tv_parent=_opt_float(m.get("signed_tv_parent")),
            tv_contraction=_opt_float(m.get("tv_contraction")),
            net_mass=_opt_float(m.get("net_mass")),
            kappa_child=_dec(m.get("kappa_child")),
            kappa_parent=_dec(m.get("kappa_parent")),
            refinement_jump=(None if m.get("refinement_jump") is None else dict(m["refinement_jump"])),
            tv_void_reason=m.get("tv_void_reason"),
            identity={k: _dec(v) for k, v in dict(m.get("identity", {})).items()},
            identity_schema_version=str(m.get("identity_schema_version", "")),
            scored=bool(m.get("scored", False)),
            reference_consumer=bool(m.get("reference_consumer", False)),
            maturity=str(m.get("maturity", "OPEN_AUTHORITY")),
            fm_refs=tuple(m.get("fm_refs", ())),
            theory_refs=tuple(m.get("theory_refs", ())),
            void=_dec(m.get("void")),
        )
        return cls(**kw)


def _enc(v):
    """Encode a value for serialization: a LiftVoid becomes a tagged dict; everything else passes."""
    return v.as_dict() if is_lift_void(v) else v


def _dec(v):
    """Inverse of `_enc`: a tagged dict becomes a LiftVoid; everything else passes."""
    if isinstance(v, Mapping) and "__lift_void__" in v:
        return LiftVoid(v["__lift_void__"], dict(v.get("detail", {})))
    return v


def _opt_float(v):
    return None if v is None else float(v)


# ================================================================== the JSON-Schema document
# Exported so an external JSON-Schema validator can consume the same contract; `validate_lift` adds the
# cross-field checks (both-bars, TV-sign, kappa-inequality, identity-completeness) JSON Schema cannot
# express (exactly as protocol/schema.py splits the two).
LIFT_RECORD_SCHEMA: dict[str, Any] = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "https://atlas.tools/schema/lift-record-v1.json",
    "type": "object",
    "required": [
        "schema_version", "lift_id", "edge_kind", "child_artifact", "parent_artifact",
        "coarsening_map", "child_residual", "parent_residual", "residual_floor", "identity",
        "identity_schema_version", "scored", "reference_consumer", "maturity",
    ],
    "properties": {
        "schema_version": {"const": SCHEMA_VERSION},
        "lift_id": {"type": "string", "minLength": 1},
        "edge_kind": {"enum": sorted(GRAIN_CHANGE_KINDS)},
        "child_artifact": {"type": "object"},
        "parent_artifact": {"type": "object"},
        "coarsening_map": {"type": "object", "required": ["name", "kind"]},
        "child_residual": {"type": ["number", "null"]},
        "parent_residual": {"type": ["number", "null"]},
        "residual_floor": {"type": "number", "minimum": 0.0},
        "identity": {"type": "object"},
        "identity_schema_version": {"const": IDENTITY_SCHEMA_VERSION},
        "scored": {"type": "boolean"},
        "reference_consumer": {"type": "boolean"},
        "maturity": {"type": "string", "minLength": 1},
    },
}


# ================================================================== the refusal validator
def validate_lift(record: LiftRecord) -> ValidationReport:
    """The refusal gate. Returns a `ValidationReport` (from protocol/schema) with an error `ProtocolIssue`
    for EVERY violated contract; `report.ok` is False if any error fires. A lift missing either residual
    bar, or any required identity member, or with a reversed kappa inequality or negative TV contraction,
    is REFUSED — never repaired or defaulted."""
    issues: list[ProtocolIssue] = []

    def err(code, path, message):
        issues.append(ProtocolIssue(code=code, path=path, message=message))

    # --- (5) schema version — no silent migration
    if record.schema_version != SCHEMA_VERSION:
        err("SCHEMA_VERSION_MISMATCH", "schema_version",
            f"record is v{record.schema_version}, this validator is v{SCHEMA_VERSION}")
    if record.identity_schema_version != IDENTITY_SCHEMA_VERSION:
        err("IDENTITY_SCHEMA_VERSION_MISMATCH", "identity_schema_version",
            f"record uses {record.identity_schema_version!r}, expected {IDENTITY_SCHEMA_VERSION!r}")

    # --- (4) the coarsening map + edge kind are grain-change objects
    if record.edge_kind not in GRAIN_CHANGE_KINDS:
        err("EDGE_KIND_NOT_A_LIFT", "edge_kind",
            f"{record.edge_kind!r} is not a grain change ({sorted(GRAIN_CHANGE_KINDS)})")
    name = (record.coarsening_map or {}).get("name")
    if not name:
        err("COARSENING_MAP_UNNAMED", "coarsening_map.name",
            "the coarsening/recovery map must be named (never prose)")

    # --- (1) BOTH residual bars present, finite, at floor (guard 6 — a lift owes both)
    for slot in ("child_residual", "parent_residual"):
        val = getattr(record, slot)
        if val is None:
            err("MISSING_RESIDUAL_BAR", slot, f"{slot} is absent — a lift owes both bars (FM.245)")
        elif not math.isfinite(val):
            err("NON_FINITE_RESIDUAL", slot, f"{slot} is not finite ({val!r})")
        elif abs(val) > record.residual_floor:
            err("RESIDUAL_OVER_FLOOR", slot,
                f"{slot}={val:.3e} exceeds residual_floor {record.residual_floor:.3e}")

    # --- (2) the signed-TV clause, when present (guard 9 / FM.766)
    if _is_signed_fan_record(record):
        if record.tv_void_reason == "zero_net":
            pass  # a legitimate VOID: kappa is undefined at zero net, not a violation
        else:
            if record.tv_contraction is not None and record.tv_contraction < -record.residual_floor:
                err("TV_CONTRACTION_NEGATIVE", "tv_contraction",
                    f"coarsening cannot create total variation: tv_contraction={record.tv_contraction:.3e} < 0")
            kc, kp = record.kappa_child, record.kappa_parent
            if is_lift_void(kc) or is_lift_void(kp):
                err("KAPPA_VOID_WITHOUT_ZERO_NET", "kappa",
                    "a VOID kappa must declare tv_void_reason='zero_net'")
            elif kc is not None and kp is not None and float(kp) > float(kc) + record.residual_floor:
                err("KAPPA_INEQUALITY_REVERSED", "kappa_parent",
                    f"FM.766 requires kappa_parent ≤ kappa_child: {float(kp):.4f} > {float(kc):.4f}")
            if record.net_mass is not None and record.signed_tv_parent is not None:
                # net conservation is checked by the producer; here we only refuse a stored NaN
                if not math.isfinite(record.net_mass):
                    err("NET_MASS_NOT_FINITE", "net_mass", "stored net mass is not finite")

    # --- (3) identity-family completeness by kind (guard 11 — value closure ≠ identity closure)
    needed = required_identity(record.edge_kind, record.scored, record.reference_consumer)
    if not isinstance(record.identity, Mapping):
        err("IDENTITY_BINDING_INVALID", "identity", "identity must be a member-to-binding mapping")
        ident: Mapping[str, Any] = {}
    else:
        ident = record.identity
    for member in needed:
        if member not in IDENTITY_FAMILY:
            err("IDENTITY_MEMBER_UNKNOWN", f"identity.{member}", f"{member!r} is not in the identity family")
        present = ident.get(member, None)
        if present is None or (isinstance(present, str) and present == ""):
            err("IDENTITY_MEMBER_MISSING", f"identity.{member}",
                f"required identity member {member!r} is absent for edge_kind={record.edge_kind}"
                + (" (scored fan)" if record.scored and member == "consumer" else ""))
    for member in ident:
        if member not in IDENTITY_FAMILY:
            err("IDENTITY_MEMBER_UNKNOWN", f"identity.{member}",
                f"{member!r} is not a member of the identity family {IDENTITY_FAMILY}")
            continue
        value = ident[member]
        if isinstance(value, str) and value.strip():
            continue
        if (isinstance(value, Mapping) and set(value) == {"NA"}
                and isinstance(value["NA"], str) and value["NA"].strip()):
            continue
        err("IDENTITY_BINDING_INVALID", f"identity.{member}",
            "identity binding must be a non-empty BOUND digest or {'NA': non-empty reason}")

    # --- maturity may not outrun its residuals (Amendment 1: keyed to residual_floor, not literal 0)
    if record.maturity == "EXACT_IDENTITY":
        for slot in ("child_residual", "parent_residual"):
            val = getattr(record, slot)
            if val is not None and math.isfinite(val) and abs(val) > record.residual_floor:
                err("MATURITY_EXCEEDS_RESIDUAL", "maturity",
                    f"EXACT_IDENTITY claimed with {slot}={val:.3e} over floor {record.residual_floor:.3e}")

    return ValidationReport(issues=tuple(issues))


def _is_signed_fan_record(record: LiftRecord) -> bool:
    """A record carries the signed-TV clause iff any of its TV fields is populated."""
    return any(getattr(record, s) is not None
               for s in ("signed_tv_child", "signed_tv_parent", "tv_contraction")) \
        or record.tv_void_reason is not None


def refused_record(lift_id: str, void: LiftVoid, *, edge_kind: str = "pushes_forward") -> LiftRecord:
    """A minimal REFUSED record — every score field is the same `void`, no number leaks (the fiber.py
    discipline). Used when a producer cannot even form the residual bars (e.g. an empty fan)."""
    return LiftRecord(
        schema_version=SCHEMA_VERSION, lift_id=lift_id, edge_kind=edge_kind,
        child_artifact={}, parent_artifact={}, coarsening_map={"name": "", "kind": ""},
        child_residual=None, parent_residual=None, residual_floor=0.0,
        void=void,
    )

"""temporal_recurrent_schema.py -- the two-field event report + saltation transport + the
certificate/delta/reduction schema for the temporal/recurrent event-composition rung (s53; the
F4-ranked lift; frozen contract TEMPORAL_RECURRENT_INSTANTIATION_S53.md, draft body
DRAFT_TEMPORAL_C2_CONTRACT_S53.md as committed at fa83b05).

This module is the schema keystone (draft section 3).  It owns, in dependency order:

  * the (1.8) EVIDENCE / (1.7) SEMANTIC status vocabularies and the two-field ``EventReport``
    (F3-R1: both layers, never one; the construction-time refusal of "censored => no event");
  * ``saltation_transport`` (deliverable 5 / D4: the ATTAINED/transversal event-crossing derivative
    transport Xi, HYBRID section 7.2's Aizerman-Gantmakher form; a non-transversal crossing is a typed
    REFUSAL, never a number);
  * the typed residual family (draft section 4 -- every disposition a typed field, no Boolean verdict);
  * ``RecordTableEntry`` / ``TemporalRecurrentDelta`` / ``TemporalRecurrentCertificate`` /
    ``ParentReductionRecord`` (the aggregate-Merkle record table; the T1 A(.) genre).

The rung is exact-declared arithmetic (the H49 authority class): the analytic layer is stored as exact
rationals (``fractions.Fraction`` serialized as ``"num/den"`` strings), never floats.  Every record is a
frozen dataclass, strict-JSON round-trippable, and ``manifest_digest``-sealed.

House disciplines honored here: no ``sufficient``/``attained``/``converged``/``settled`` Boolean field
(the section 4 family is all typed dispositions); ASCII only; the FM.767 nine-member identity is BOUND,
with event-phase / trajectory-index kept as STATE, never identity (cell 12).
"""
from __future__ import annotations

from dataclasses import dataclass, field, fields
from fractions import Fraction
import math
from types import MappingProxyType
from typing import Any, Mapping

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..protocol.manifest import HASH_RE, manifest_digest
from ..terminal.schema import (
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)


__all__ = [
    "TEMPORAL_RECURRENT_SCHEMA_VERSION",
    "EVIDENCE_STATUSES",
    "SEMANTIC_OUTCOMES",
    "TR_RESIDUAL_KEYS",
    "TR_REFUSAL_REASONS",
    "TemporalRecurrentRefusal",
    "EventReport",
    "event_report_from_mapping",
    "saltation_transport",
    "omega_continuation",
    "horizon_typing",
    "RecordTableEntry",
    "TemporalRecurrentDelta",
    "TemporalRecurrentCertificate",
    "ParentReductionRecord",
    "temporal_recurrent_identity_payloads",
    "temporal_recurrent_identity_binding",
    "frac_to_str",
    "frac_from_str",
    "freeze_json",
    "thaw_json",
    "tr_digest",
    "TEMPORAL_RECURRENT_IDENTITY_BINDING_DIGEST",
]


TEMPORAL_RECURRENT_SCHEMA_VERSION = 1
_ZERO_DIGEST = "0" * 64
_MAPPING_PROXY_TYPE = type(MappingProxyType({}))

# (1.8) EVIDENCE layer -- what a finite executed schedule proves.  ALWAYS present on a report.
EVIDENCE_STATUSES = ("REALIZED", "BRACKETED", "RIGHT_CENSORED")
# (1.7) SEMANTIC layer -- the outcome of the event problem itself.  Present ONLY when separately
# derived (a monotonicity/sign certificate, an exact-event authority, or a domain argument); else NA.
SEMANTIC_OUTCOMES = (
    "ATTAINED",
    "UNATTAINED_INFIMUM",
    "NO_EVENT",
    "HORIZON",
    "TERMINAL",
    "DIVERGENT",
)

# The typed residual family (draft section 4).  Every field a typed disposition -- NO Boolean verdict.
TR_RESIDUAL_KEYS = (
    "r_alg",       # FM.765/FM.184 forward four-term closure + the declared monodromy closure
    "r_event",     # (1.7) SEMANTIC outcome per event; tied to the analytic oracle; NA where not derived
    "r_evidence",  # (1.8) EVIDENCE status per event; ALWAYS present
    "r_train",     # training-identity event-term on the SAME plant (class-event and churn SEPARATE)
    "r_saltation", # event-crossing derivative transport Xi (ATTAINED/transversal only); refusal otherwise
    "r_recur",     # recurrence closure: events recurring across cycles; the FM.507 cycle residue
    "r_zeno",      # accumulation-exposure typing (F3-R3): NONE on the step clock, or the declared stratum
    "r_horizon",   # per-event horizon typing (F3-R4): sampling => RIGHT_CENSORED; "evolve until H" => HORIZON
    "r_parent",    # parent recovery two-path pointer, exact +0.0 comparison
    "r_identity",  # nine FM.767 coordinates BOUND or typed NA; phase/index are STATE, never identity
    "r_time",      # event-step order, simultaneity ownership (tau* ties among a), FM.184 status
    "r_native",    # representative constructed-net endpoint floor (gpt2 EAGER + neox MATH-sdpa)
    "r_endpoint",  # NA (no_intervention)
)

# The typed-refusal reason vocabulary (part of the schema contract, not free-form prose).
TR_REFUSAL_REASONS = frozenset({
    "NONTRANSVERSAL_REFUSED",       # cell 9 adversary B: grad(h).f- == 0 at the crossing, no saltation number
    "OMEGA_REFUSED",                # cell 6: continuation past a Zeno accumulation is refused
    "branch_constancy_uncertified", # cell 5: a smooth-law fit across a window spanning an event
    "unattained_infimum_reset",     # cell 1/8: a reset dispatched at an infimum (no event state)
    "non_realized_reset",           # cell 8: a reset fed a BRACKETED/RIGHT_CENSORED report
    "censored_asserts_no_event",    # cell 2: a censored/bracketed report asserting NO_EVENT
    "schema_mismatch",
    "identity_mismatch",
    "record_table_mismatch",
    "parent_recovery_mismatch",
    "native_mismatch",
    "unknown_event",
    "unknown_plant",
    "horizon_type_mismatch",
})


# --------------------------------------------------------------------------------------------------
# shared low-level primitives (self-contained; no sibling module imports at load time)
# --------------------------------------------------------------------------------------------------
def frac_to_str(value: Fraction) -> str:
    """Serialize an exact rational as ``"num/den"`` (or ``"num"`` when integral).  The rung's analytic
    truth is exact rational arithmetic (the H49 authority class); floats never carry attainment truth."""
    if type(value) is not Fraction:
        raise ValueError("frac_to_str requires an exact fractions.Fraction")
    return str(value)


def frac_from_str(value: Any) -> Fraction:
    """Inverse of :func:`frac_to_str`; rejects anything that is not a canonical rational string."""
    if type(value) is not str or not value:
        raise ValueError("frac_from_str requires a nonempty built-in string")
    parsed = Fraction(value)
    if str(parsed) != value:
        raise ValueError(f"non-canonical rational string {value!r} (want {str(parsed)!r})")
    return parsed


def freeze_json(value: Any, *, path: str = "json") -> Any:
    """Recursively freeze a strict-JSON value (dict -> MappingProxyType, list -> tuple); rejects
    non-finite floats and non-string keys.  Mirrors the temporal_native freeze pattern."""
    if isinstance(value, Mapping):
        if any(type(key) is not str for key in value):
            raise ValueError(f"{path} mapping keys must be built-in strings")
        return MappingProxyType(
            {key: freeze_json(item, path=f"{path}.{key}") for key, item in value.items()}
        )
    if type(value) in (tuple, list):
        return tuple(freeze_json(item, path=f"{path}[{i}]") for i, item in enumerate(value))
    if value is None or type(value) in (str, int, bool):
        return value
    if type(value) is float:
        if not math.isfinite(value):
            raise ValueError(f"{path} contains a non-finite float")
        return value
    raise ValueError(f"{path} contains unsupported type {type(value).__name__}")


def thaw_json(value: Any) -> Any:
    """Inverse of :func:`freeze_json`: MappingProxyType -> dict, tuple -> list."""
    if isinstance(value, Mapping):
        return {str(key): thaw_json(item) for key, item in value.items()}
    if type(value) in (tuple, list):
        return [thaw_json(item) for item in value]
    return value


def tr_digest(tag: str, payload: Any) -> str:
    """Canonical manifest digest of one rung payload through the repository's canonical-JSON sha256."""
    return manifest_digest({tag: thaw_json(payload), "schema_version": TEMPORAL_RECURRENT_SCHEMA_VERSION})


def _hex(name: str, value: Any) -> str:
    if type(value) is not str or HASH_RE.fullmatch(value) is None:
        raise ValueError(f"{name} requires a lowercase 64-hex SHA-256 digest")
    return value


def _identifier(name: str, value: Any) -> str:
    if type(value) is not str or not value or value.strip() != value:
        raise ValueError(f"{name} requires a nonempty canonical built-in string")
    return value


# --------------------------------------------------------------------------------------------------
# the rung identity (FM.767 nine members; phase/index are STATE, never identity -- cell 12)
# --------------------------------------------------------------------------------------------------
_TR_EXTENSION_ID = "constructed.class_extension.finite_C2_to_temporal_recurrent.event_composition"
_TR_AXIS = "temporal_recurrent.event_composition"
_TR_REDUCTION = "temporal_recurrent.disable_events_and_recurrence"

_TR_IDENTITY_PAYLOADS = {
    "source": {"source_id": "constructed.temporal_recurrent.event_plant"},
    "frame": {
        "frame_id": (
            "temporal_recurrent.declared_recurrent_event_plant"
            "[drift,threshold,reset,mode_switch,Q_drift,Q_jump,N_cycles,fixed_smooth_branch]"
        )
    },
    "consumer": {"consumer_id": "constructed_atlas.temporal_recurrent"},
    "committee": {"NA": "event-composition deltas are not committee membership"},
    "branch": {"branch_id": _TR_AXIS},
    "metric": {"metric_id": "exact.declared_rational_plus_fp64_native_floor"},
    "artifact": {"artifact_id": _TR_EXTENSION_ID},
    "reference": {"reference_id": "FM184_EVENT_TYPING_JOIN_S52+FM.765+TRAINING_HYBRID_CALCULUS"},
    "policy": {"policy_id": _TR_REDUCTION},
}


def temporal_recurrent_identity_payloads() -> dict[str, Any]:
    """The nine FM.767 identity payloads for the rung.  Event-phase and trajectory-index are STATE
    (they live on the plant records), and are deliberately absent from the identity family (cell 12)."""
    return {key: dict(value) for key, value in _TR_IDENTITY_PAYLOADS.items()}


def temporal_recurrent_identity_binding() -> dict[str, Any]:
    """The canonical nine-member identity binding of :func:`temporal_recurrent_identity_payloads`."""
    return canonical_identity_binding(temporal_recurrent_identity_payloads())


TEMPORAL_RECURRENT_IDENTITY_BINDING_DIGEST = identity_binding_digest(
    temporal_recurrent_identity_binding()
)


def _validate_identity(payloads: Any, binding: Any, *, path: str) -> tuple[dict, dict, str]:
    payloads = thaw_json(payloads)
    binding = thaw_json(binding)
    if type(payloads) is not dict or tuple(payloads) != IDENTITY_MEMBERS:
        raise ValueError(f"{path} identity member/order mismatch")
    expected = canonical_identity_binding(payloads)
    if identity_binding_issues(binding, expected=expected):
        raise ValueError(f"{path} identity binding mismatch")
    return payloads, binding, identity_binding_digest(binding)


# --------------------------------------------------------------------------------------------------
# typed refusal (the sibling of terminal.TerminalRefusal / sufficiency.Void; no numerical value)
# --------------------------------------------------------------------------------------------------
@dataclass(frozen=True)
class TemporalRecurrentRefusal:
    """A typed refusal for the rung.  ``reason`` is one of :data:`TR_REFUSAL_REASONS`; ``detail`` proves
    the refusal.  Falsy, prints as ``TR_REFUSAL(reason)``, and arithmetic on it raises -- a refused
    saltation / a refused omega-continuation has NO number, by construction (draft section 3)."""

    reason: str
    detail: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if self.reason not in TR_REFUSAL_REASONS:
            raise ValueError(f"TemporalRecurrentRefusal: unknown reason {self.reason!r}")
        object.__setattr__(self, "detail", freeze_json(thaw_json(self.detail), path="tr_refusal.detail"))

    def __bool__(self) -> bool:
        return False

    def __repr__(self) -> str:
        if not self.detail:
            return f"TR_REFUSAL({self.reason})"
        bits = ", ".join(f"{k}={v!r}" for k, v in sorted(thaw_json(self.detail).items()))
        return f"TR_REFUSAL({self.reason}; {bits})"

    __str__ = __repr__

    def _no_arith(self, *_a: Any, **_k: Any) -> Any:
        raise TypeError(f"arithmetic on {self!r}: this quantity has no value")

    __add__ = __radd__ = __sub__ = __rsub__ = _no_arith
    __mul__ = __rmul__ = __truediv__ = __rtruediv__ = __float__ = _no_arith

    def as_dict(self) -> dict[str, Any]:
        return {"status": self.reason, "detail": thaw_json(self.detail)}


# --------------------------------------------------------------------------------------------------
# the two-field EVENT REPORT (F3-R1; the schema keystone)
# --------------------------------------------------------------------------------------------------
@dataclass(frozen=True)
class EventReport:
    """One located event's two-field report (F3-R1: both layers, never one).

    ``evidence_status``  -- always present, in :data:`EVIDENCE_STATUSES` ((1.8)).
    ``semantic_outcome`` -- ``{"status": <in SEMANTIC_OUTCOMES>, "certificate_digest": <hex>}`` when
                            separately derived, ELSE ``{"status": "NA", "reason": <str>}`` ((1.7)).
    ``tau_star``         -- ``{"value": <rational-str>}`` for a located time, ELSE a typed NA/CENSORED.
    ``reset_admissible`` -- True IFF ``evidence_status == "REALIZED"`` (F3-R5 precondition, by
                            construction).

    __post_init__ REFUSES the two most dangerous G1 untyped assumptions at construction:
      * a RIGHT_CENSORED / BRACKETED report whose ``semantic_outcome.status == "NO_EVENT"``
        ("censored => no event" is a semantic claim owing its own derivation -- F3-R1);
      * ``reset_admissible`` True on any non-REALIZED status (F3-R5, by construction).
    """

    event_id: str
    evidence_status: str
    semantic_outcome: Mapping[str, Any]
    tau_star: Mapping[str, Any]
    reset_admissible: bool
    report_digest: str = _ZERO_DIGEST

    def __post_init__(self) -> None:
        _identifier("event_report.event_id", self.event_id)
        if self.evidence_status not in EVIDENCE_STATUSES:
            raise ValueError("event_report.evidence_status outside EVIDENCE_STATUSES")
        semantic = thaw_json(self.semantic_outcome)
        if type(semantic) is not dict or "status" not in semantic:
            raise ValueError("event_report.semantic_outcome requires a status mapping")
        status = semantic["status"]
        if status == "NA":
            if tuple(semantic) != ("status", "reason") or type(semantic["reason"]) is not str:
                raise ValueError("NA semantic_outcome requires exactly status/reason")
        elif status in SEMANTIC_OUTCOMES:
            if tuple(semantic) != ("status", "certificate_digest"):
                raise ValueError("derived semantic_outcome requires exactly status/certificate_digest")
            _hex("event_report.semantic_outcome.certificate_digest", semantic["certificate_digest"])
        else:
            raise ValueError("event_report.semantic_outcome.status outside SEMANTIC_OUTCOMES + NA")
        # F3-R1: a censored/bracketed report may NOT assert NO_EVENT (a semantic claim owing derivation).
        if self.evidence_status in ("RIGHT_CENSORED", "BRACKETED") and status == "NO_EVENT":
            raise ValueError("F3-R1: a non-REALIZED report cannot assert semantic NO_EVENT")
        tau = thaw_json(self.tau_star)
        if type(tau) is not dict or not tau:
            raise ValueError("event_report.tau_star requires a nonempty mapping")
        if "value" in tau:
            if tuple(tau) != ("value",):
                raise ValueError("located tau_star requires exactly value")
            frac_from_str(tau["value"])
        elif tuple(tau) != ("status", "reason") or type(tau.get("reason")) is not str:
            raise ValueError("non-located tau_star requires exactly status/reason")
        if type(self.reset_admissible) is not bool:
            raise ValueError("event_report.reset_admissible must be a built-in bool")
        # F3-R5, by construction: resets consume REALIZED events only.
        if self.reset_admissible != (self.evidence_status == "REALIZED"):
            raise ValueError("F3-R5: reset_admissible == (evidence_status == REALIZED) by construction")
        object.__setattr__(self, "semantic_outcome", freeze_json(semantic, path="event_report.semantic"))
        object.__setattr__(self, "tau_star", freeze_json(tau, path="event_report.tau_star"))
        digest = tr_digest("temporal_recurrent_event_report", self.semantic_dict())
        if self.report_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("event_report.report_digest mismatch")
        object.__setattr__(self, "report_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "event_id": self.event_id,
            "evidence_status": self.evidence_status,
            "semantic_outcome": thaw_json(self.semantic_outcome),
            "tau_star": thaw_json(self.tau_star),
            "reset_admissible": self.reset_admissible,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "report_digest": self.report_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "EventReport":
        return event_report_from_mapping(value)


def event_report_from_mapping(value: Any) -> EventReport:
    keys = tuple(f.name for f in fields(EventReport))
    if type(value) is not dict or tuple(value) != keys:
        raise ValueError("EventReport field/order mismatch")
    record = EventReport(
        event_id=value["event_id"],
        evidence_status=value["evidence_status"],
        semantic_outcome=value["semantic_outcome"],
        tau_star=value["tau_star"],
        reset_admissible=value["reset_admissible"],
        report_digest=value["report_digest"],
    )
    if record.as_dict() != value:
        raise ValueError("EventReport digest/wire mismatch")
    return record


# --------------------------------------------------------------------------------------------------
# the saltation transport Xi (deliverable 5 / D4; ATTAINED + transversal stratum ONLY)
# --------------------------------------------------------------------------------------------------
def saltation_transport(plant: Any, event_id: str) -> Mapping[str, Any]:
    """Xi across a REALIZED transversal event (HYBRID section 7.2; FM184_EVENT_TYPING_JOIN_S52 section 4):

        Xi = DR + (f_plus - DR f_minus) grad(h)^T / (grad(h)^T f_minus)

    the classical Aizerman-Gantmakher event-crossing derivative-transport factor FM's monodromy
    composition omits between smooth stretches.  Returns the exact rational Xi as a strict-JSON mapping
    ``{"status": "ATTAINED", "xi": [[...],[...]], "naive_monodromy_DR": [[...],[...]], ...}`` (entries are
    canonical rational strings).

    A non-transversal crossing (``grad(h)^T f_minus == 0``) returns the typed REFUSAL
    ``{"status": "NONTRANSVERSAL_REFUSED", ...}`` -- never a number (draft section 3 / cell 9 adversary B).
    An unknown event id or a non-transversal declared event function are typed refusals, not exceptions.
    """
    from .temporal_recurrent_plants import RecurrentTrajectoryPlant  # deferred: avoid a load-time cycle

    if type(plant) is not RecurrentTrajectoryPlant:
        return TemporalRecurrentRefusal("unknown_plant", {"error": "saltation requires a plant"}).as_dict()
    fn = {f.event_id: f for f in plant.event_functions}
    if type(event_id) is not str or event_id not in fn:
        return TemporalRecurrentRefusal("unknown_event", {"event_id": event_id}).as_dict()
    if fn[event_id].declared_semantic != "ATTAINED":
        return TemporalRecurrentRefusal(
            "NONTRANSVERSAL_REFUSED",
            {"event_id": event_id, "reason": "saltation is defined on the ATTAINED stratum only"},
        ).as_dict()
    if not fn[event_id].transversal:
        return TemporalRecurrentRefusal(
            "NONTRANSVERSAL_REFUSED",
            {"event_id": event_id, "reason": "grad(h)^T f_minus == 0 at the crossing"},
        ).as_dict()
    # The declared plant scalars, exact rational.  grad(h) = (1, 0) for the threshold h = u - Theta.
    a = frac_from_str(plant.drift_u)
    g_minus = frac_from_str(plant.drift_w_pre)
    g_plus = frac_from_str(plant.drift_w_post)
    kappa = frac_from_str(plant.reset_kick)
    denom = a  # grad(h)^T f_minus = (1,0) . (a, g_minus) = a
    if denom == 0:
        return TemporalRecurrentRefusal(
            "NONTRANSVERSAL_REFUSED", {"event_id": event_id, "reason": "grad(h)^T f_minus == 0"}
        ).as_dict()
    # DR = [[1, 0], [kappa, 1]]  (reset R(u, w) = (u - Theta, w + kappa * u)).
    dr = [[Fraction(1), Fraction(0)], [kappa, Fraction(1)]]
    f_minus = [a, g_minus]
    f_plus = [a, g_plus]
    dr_fminus = [
        dr[0][0] * f_minus[0] + dr[0][1] * f_minus[1],
        dr[1][0] * f_minus[0] + dr[1][1] * f_minus[1],
    ]
    resid = [f_plus[0] - dr_fminus[0], f_plus[1] - dr_fminus[1]]  # f_plus - DR f_minus
    grad_h = [Fraction(1), Fraction(0)]
    # Xi[i][j] = DR[i][j] + resid[i] * grad_h[j] / denom
    xi = [
        [dr[i][j] + resid[i] * grad_h[j] / denom for j in range(2)]
        for i in range(2)
    ]
    return {
        "status": "ATTAINED",
        "event_id": event_id,
        "xi": [[frac_to_str(xi[i][j]) for j in range(2)] for i in range(2)],
        "naive_monodromy_DR": [[frac_to_str(dr[i][j]) for j in range(2)] for i in range(2)],
        "grad_h_dot_f_minus": frac_to_str(denom),
        "transversal": True,
    }


# --------------------------------------------------------------------------------------------------
# the Zeno / accumulation reader (F3-R3) and the horizon typer (F3-R4)
# --------------------------------------------------------------------------------------------------
def omega_continuation(plant: Any, *, past_accumulation: bool) -> Mapping[str, Any]:
    """The F3-R3 finite-event-term reader.  On the discrete step clock the finite event-term is a
    FINITE trace (``r_zeno`` NONE).  A plant declaring a Zeno ACCUMULATION, on which continuation PAST
    the accumulation time is requested (summing the atomic series), yields a typed OMEGA_REFUSED -- the
    finite event-term never crosses an accumulation; continuation there needs its own declared
    completion (the omega-layer), never the infinite sum (cell 6)."""
    from .temporal_recurrent_plants import RecurrentTrajectoryPlant  # deferred: avoid a load-time cycle

    if type(plant) is not RecurrentTrajectoryPlant:
        return TemporalRecurrentRefusal("unknown_plant", {"error": "omega_continuation requires a plant"}).as_dict()
    zeno = thaw_json(plant.zeno_exposure)
    if zeno.get("status") == "ACCUMULATION":
        if past_accumulation:
            return TemporalRecurrentRefusal(
                "OMEGA_REFUSED",
                {
                    "reason": "the finite event-term never crosses a Zeno accumulation (F3-R3)",
                    "accumulation_time": zeno.get("accumulation_time"),
                },
            ).as_dict()
        return {"status": "FINITE_TRACE", "before_accumulation": True,
                "accumulation_time": zeno.get("accumulation_time")}
    # The discrete step clock: finitely many steps, no accumulation.
    return {"status": "NONE", "reason": "finite step clock: N declared cycles"}


def horizon_typing(horizon_kind: str, *, as_semantic_outcome: bool = False) -> Mapping[str, Any]:
    """The F3-R4 horizon typer.  A sampling / checkpoint horizon is RIGHT_CENSORED EVIDENCE (never an
    outcome -- napkin 0f's matched-elapsed rule is this typing's statistical shadow); a declared
    "evolve until H" is a SEMANTIC HORIZON.  A sampling horizon that is asked to emit a SEMANTIC outcome
    is a typed REFUSAL, never an outcome (cell 7 adversary)."""
    if horizon_kind in ("sampling", "checkpoint", "fixed_T"):
        if as_semantic_outcome:
            return TemporalRecurrentRefusal(
                "horizon_type_mismatch",
                {"reason": "a sampling/checkpoint horizon is RIGHT_CENSORED evidence, not a semantic outcome",
                 "horizon_kind": horizon_kind},
            ).as_dict()
        return {"layer": "evidence", "status": "RIGHT_CENSORED", "horizon_kind": horizon_kind}
    if horizon_kind == "evolve_until_H":
        return {"layer": "semantic", "status": "HORIZON", "horizon_kind": horizon_kind}
    return TemporalRecurrentRefusal(
        "horizon_type_mismatch", {"reason": "unknown horizon kind", "horizon_kind": horizon_kind}
    ).as_dict()


# --------------------------------------------------------------------------------------------------
# the record table + delta + certificate + parent-reduction (the T1 A(.) genre)
# --------------------------------------------------------------------------------------------------
@dataclass(frozen=True)
class RecordTableEntry:
    """One aggregate-Merkle record-table row: id, type, content digest, schema version."""

    record_id: str
    record_type: str
    record_digest: str
    schema_version: int

    def __post_init__(self) -> None:
        _identifier("record_table_entry.record_id", self.record_id)
        _identifier("record_table_entry.record_type", self.record_type)
        _hex("record_table_entry.record_digest", self.record_digest)
        if type(self.schema_version) is not int or self.schema_version != TEMPORAL_RECURRENT_SCHEMA_VERSION:
            raise ValueError("record_table_entry schema version mismatch")

    def as_dict(self) -> dict[str, Any]:
        return {
            "record_id": self.record_id,
            "record_type": self.record_type,
            "record_digest": self.record_digest,
            "schema_version": self.schema_version,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "RecordTableEntry":
        if type(value) is not dict or tuple(value) != (
            "record_id", "record_type", "record_digest", "schema_version"
        ):
            raise ValueError("RecordTableEntry field/order mismatch")
        return cls(**value)


def _residual_family(residuals: Any, *, path: str) -> dict[str, Any]:
    residuals = thaw_json(residuals)
    if type(residuals) is not dict or tuple(residuals) != TR_RESIDUAL_KEYS:
        raise ValueError(f"{path} residual keys/order mismatch")
    # No Boolean verdict field (draft section 4).
    for key, value in residuals.items():
        if type(value) is bool:
            raise ValueError(f"{path} residual {key} must be a typed disposition, not a Boolean")
    return residuals


@dataclass(frozen=True)
class TemporalRecurrentDelta:
    """The compiled rung delta: the ordered record table, atlas sections, the typed residual family
    (with the r_parent recovery pointer), cost NA, pins, native-witness digest, recovery digest, and the
    nine-member identity.  The T1 ``ConstructedAtlasT1Delta`` genre, adapted to the event calculi."""

    schema_version: int
    delta_id: str
    record_table: tuple[RecordTableEntry, ...]
    atlas_sections: Mapping[str, Any]
    residuals: Mapping[str, Any]
    cost_projection: Mapping[str, Any]
    parent_certificate_digest: str
    extension_id: str
    native_witness_digest: str
    recovery_digest: str
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    delta_digest: str = _ZERO_DIGEST

    def __post_init__(self) -> None:
        if type(self.schema_version) is not int or self.schema_version != TEMPORAL_RECURRENT_SCHEMA_VERSION:
            raise ValueError("delta schema version mismatch")
        _identifier("delta.delta_id", self.delta_id)
        if type(self.record_table) is not tuple or not self.record_table or any(
            type(e) is not RecordTableEntry for e in self.record_table
        ):
            raise ValueError("delta record_table must be a nonempty RecordTableEntry tuple")
        if len({e.record_id for e in self.record_table}) != len(self.record_table):
            raise ValueError("delta record ids not distinct")
        if len({e.record_digest for e in self.record_table}) != len(self.record_table):
            raise ValueError("delta record digests not distinct")
        sections = thaw_json(self.atlas_sections)
        if type(sections) is not dict or not sections or any(
            HASH_RE.fullmatch(v) is None for v in sections.values()
        ):
            raise ValueError("delta atlas_sections malformed")
        residuals = _residual_family(self.residuals, path="delta")
        r_parent = residuals["r_parent"]
        if type(r_parent) is not dict or r_parent.get("status") != "COMPUTED_SEPARATELY" or (
            r_parent.get("recovery_digest") != self.recovery_digest
        ):
            raise ValueError("delta r_parent must be the typed recovery pointer tying recovery_digest")
        cost = thaw_json(self.cost_projection)
        if cost != {"status": "NA", "reason": "no_added_temporal_recurrent_cost_law"}:
            raise ValueError("delta cost_projection must be NA (no invented cost law)")
        _hex("delta.parent_certificate_digest", self.parent_certificate_digest)
        _identifier("delta.extension_id", self.extension_id)
        _hex("delta.native_witness_digest", self.native_witness_digest)
        _hex("delta.recovery_digest", self.recovery_digest)
        payloads, binding, _ = _validate_identity(
            self.identity_payloads, self.identity_binding, path="delta"
        )
        if type(self.identity_schema_version) is not str or self.identity_schema_version != IDENTITY_SCHEMA_VERSION:
            raise ValueError("delta identity schema version mismatch")
        object.__setattr__(self, "atlas_sections", freeze_json(sections, path="delta.atlas_sections"))
        object.__setattr__(self, "residuals", freeze_json(residuals, path="delta.residuals"))
        object.__setattr__(self, "cost_projection", freeze_json(cost, path="delta.cost"))
        object.__setattr__(self, "identity_payloads", freeze_json(payloads, path="delta.identity_payloads"))
        object.__setattr__(self, "identity_binding", freeze_json(binding, path="delta.identity_binding"))
        digest = tr_digest("temporal_recurrent_delta", self.semantic_dict())
        if self.delta_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("delta digest mismatch")
        object.__setattr__(self, "delta_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "delta_id": self.delta_id,
            "record_table": [e.as_dict() for e in self.record_table],
            "atlas_sections": thaw_json(self.atlas_sections),
            "residuals": thaw_json(self.residuals),
            "cost_projection": thaw_json(self.cost_projection),
            "parent_certificate_digest": self.parent_certificate_digest,
            "extension_id": self.extension_id,
            "native_witness_digest": self.native_witness_digest,
            "recovery_digest": self.recovery_digest,
            "identity_payloads": thaw_json(self.identity_payloads),
            "identity_binding": thaw_json(self.identity_binding),
            "identity_schema_version": self.identity_schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "delta_digest": self.delta_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "TemporalRecurrentDelta":
        keys = tuple(f.name for f in fields(TemporalRecurrentDelta))
        if type(value) is not dict or tuple(value) != keys:
            raise ValueError("TemporalRecurrentDelta field/order mismatch")
        record = cls(
            schema_version=value["schema_version"],
            delta_id=value["delta_id"],
            record_table=tuple(RecordTableEntry.from_mapping(e) for e in value["record_table"]),
            atlas_sections=value["atlas_sections"],
            residuals=value["residuals"],
            cost_projection=value["cost_projection"],
            parent_certificate_digest=value["parent_certificate_digest"],
            extension_id=value["extension_id"],
            native_witness_digest=value["native_witness_digest"],
            recovery_digest=value["recovery_digest"],
            identity_payloads=value["identity_payloads"],
            identity_binding=value["identity_binding"],
            identity_schema_version=value["identity_schema_version"],
            delta_digest=value["delta_digest"],
        )
        if record.as_dict() != value:
            raise ValueError("TemporalRecurrentDelta digest/wire mismatch")
        return record


def validate_temporal_recurrent_delta(value: Any) -> tuple[str, ...]:
    if type(value) is not TemporalRecurrentDelta:
        return ("TYPE",)
    try:
        rebuilt = TemporalRecurrentDelta.from_mapping(value.as_dict())
    except (TypeError, ValueError):
        return ("WIRE",)
    if rebuilt.delta_digest != value.delta_digest:
        return ("DIGEST",)
    return ()


@dataclass(frozen=True)
class ParentReductionRecord:
    """The two-route parent recovery-by-construction record (deliverable 6).  Disabling the four
    additions (semantic layer, forward event-term, recurrence, training axis) reduces the rung to the
    accepted finite-C2 member; two independent structural routes tie at ``r_parent == +0.0`` and both
    reproduce the finite-C2 banked ``parent_certificate_digest`` (cell 10)."""

    schema_version: int
    reduction_id: str
    reduction_name: str
    parent_certificate_digest: str
    route_a_parent_digest: str
    route_b_parent_digest: str
    r_parent: float
    disabled_deltas: tuple[str, ...]
    recovery_digest: str = _ZERO_DIGEST

    def __post_init__(self) -> None:
        if type(self.schema_version) is not int or self.schema_version != TEMPORAL_RECURRENT_SCHEMA_VERSION:
            raise ValueError("reduction schema version mismatch")
        _identifier("reduction.reduction_id", self.reduction_id)
        _identifier("reduction.reduction_name", self.reduction_name)
        _hex("reduction.parent_certificate_digest", self.parent_certificate_digest)
        _hex("reduction.route_a_parent_digest", self.route_a_parent_digest)
        _hex("reduction.route_b_parent_digest", self.route_b_parent_digest)
        # r_parent == +0.0 EXACTLY, and only when both routes tie the banked parent digest byte-for-byte.
        two_route_tie = (
            self.route_a_parent_digest == self.parent_certificate_digest
            and self.route_b_parent_digest == self.parent_certificate_digest
        )
        if type(self.r_parent) is not float or self.r_parent != 0.0 or math.copysign(1.0, self.r_parent) < 0.0:
            raise ValueError("reduction r_parent must be exact positive-zero float")
        if not two_route_tie:
            raise ValueError("reduction two-route parent recovery does not tie the banked digest")
        if type(self.disabled_deltas) is not tuple or not self.disabled_deltas or any(
            type(d) is not str or not d for d in self.disabled_deltas
        ):
            raise ValueError("reduction disabled_deltas must be a nonempty string tuple")
        digest = tr_digest("temporal_recurrent_parent_reduction", self.semantic_dict())
        if self.recovery_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("reduction recovery_digest mismatch")
        object.__setattr__(self, "recovery_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "reduction_id": self.reduction_id,
            "reduction_name": self.reduction_name,
            "parent_certificate_digest": self.parent_certificate_digest,
            "route_a_parent_digest": self.route_a_parent_digest,
            "route_b_parent_digest": self.route_b_parent_digest,
            "r_parent": self.r_parent,
            "disabled_deltas": list(self.disabled_deltas),
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "recovery_digest": self.recovery_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "ParentReductionRecord":
        keys = tuple(f.name for f in fields(ParentReductionRecord))
        if type(value) is not dict or tuple(value) != keys:
            raise ValueError("ParentReductionRecord field/order mismatch")
        record = cls(
            schema_version=value["schema_version"],
            reduction_id=value["reduction_id"],
            reduction_name=value["reduction_name"],
            parent_certificate_digest=value["parent_certificate_digest"],
            route_a_parent_digest=value["route_a_parent_digest"],
            route_b_parent_digest=value["route_b_parent_digest"],
            r_parent=value["r_parent"],
            disabled_deltas=tuple(value["disabled_deltas"]),
            recovery_digest=value["recovery_digest"],
        )
        if record.as_dict() != value:
            raise ValueError("ParentReductionRecord digest/wire mismatch")
        return record


@dataclass(frozen=True)
class TemporalRecurrentCertificate:
    """The assembled A(rung) certificate: the accepted finite-C2 parent ONCE (by digest), the rung delta
    ONCE (by digest), the typed residual family, cost NA, the native-witness and recovery digests, and
    the nine-member identity.  The T1 ``ConstructedAtlasT1Certificate`` genre."""

    schema_version: int
    certificate_id: str
    delta_digest: str
    parent_certificate_digest: str
    residuals: Mapping[str, Any]
    cost_projection: Mapping[str, Any]
    native_witness_digest: str
    recovery_digest: str
    r_native: float
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    certificate_digest: str = _ZERO_DIGEST

    def __post_init__(self) -> None:
        if type(self.schema_version) is not int or self.schema_version != TEMPORAL_RECURRENT_SCHEMA_VERSION:
            raise ValueError("certificate schema version mismatch")
        _identifier("certificate.certificate_id", self.certificate_id)
        _hex("certificate.delta_digest", self.delta_digest)
        _hex("certificate.parent_certificate_digest", self.parent_certificate_digest)
        residuals = _residual_family(self.residuals, path="certificate")
        if residuals["r_parent"].get("recovery_digest") != self.recovery_digest:
            raise ValueError("certificate r_parent pointer does not tie recovery_digest")
        cost = thaw_json(self.cost_projection)
        if cost != {"status": "NA", "reason": "no_added_temporal_recurrent_cost_law"}:
            raise ValueError("certificate cost_projection must be NA")
        _hex("certificate.native_witness_digest", self.native_witness_digest)
        _hex("certificate.recovery_digest", self.recovery_digest)
        if type(self.r_native) is not float or not math.isfinite(self.r_native) or self.r_native < 0.0:
            raise ValueError("certificate r_native must be a finite non-negative float")
        payloads, binding, _ = _validate_identity(
            self.identity_payloads, self.identity_binding, path="certificate"
        )
        if type(self.identity_schema_version) is not str or self.identity_schema_version != IDENTITY_SCHEMA_VERSION:
            raise ValueError("certificate identity schema version mismatch")
        object.__setattr__(self, "residuals", freeze_json(residuals, path="certificate.residuals"))
        object.__setattr__(self, "cost_projection", freeze_json(cost, path="certificate.cost"))
        object.__setattr__(self, "identity_payloads", freeze_json(payloads, path="certificate.identity_payloads"))
        object.__setattr__(self, "identity_binding", freeze_json(binding, path="certificate.identity_binding"))
        digest = tr_digest("temporal_recurrent_certificate", self.semantic_dict())
        if self.certificate_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("certificate digest mismatch")
        object.__setattr__(self, "certificate_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "certificate_id": self.certificate_id,
            "delta_digest": self.delta_digest,
            "parent_certificate_digest": self.parent_certificate_digest,
            "residuals": thaw_json(self.residuals),
            "cost_projection": thaw_json(self.cost_projection),
            "native_witness_digest": self.native_witness_digest,
            "recovery_digest": self.recovery_digest,
            "r_native": self.r_native,
            "identity_payloads": thaw_json(self.identity_payloads),
            "identity_binding": thaw_json(self.identity_binding),
            "identity_schema_version": self.identity_schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "certificate_digest": self.certificate_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "TemporalRecurrentCertificate":
        keys = tuple(f.name for f in fields(TemporalRecurrentCertificate))
        if type(value) is not dict or tuple(value) != keys:
            raise ValueError("TemporalRecurrentCertificate field/order mismatch")
        record = cls(
            schema_version=value["schema_version"],
            certificate_id=value["certificate_id"],
            delta_digest=value["delta_digest"],
            parent_certificate_digest=value["parent_certificate_digest"],
            residuals=value["residuals"],
            cost_projection=value["cost_projection"],
            native_witness_digest=value["native_witness_digest"],
            recovery_digest=value["recovery_digest"],
            r_native=value["r_native"],
            identity_payloads=value["identity_payloads"],
            identity_binding=value["identity_binding"],
            identity_schema_version=value["identity_schema_version"],
            certificate_digest=value["certificate_digest"],
        )
        if record.as_dict() != value:
            raise ValueError("TemporalRecurrentCertificate digest/wire mismatch")
        return record


def validate_temporal_recurrent_certificate(value: Any) -> tuple[str, ...]:
    if type(value) is not TemporalRecurrentCertificate:
        return ("TYPE",)
    try:
        rebuilt = TemporalRecurrentCertificate.from_mapping(value.as_dict())
    except (TypeError, ValueError):
        return ("WIRE",)
    if rebuilt.certificate_digest != value.certificate_digest:
        return ("DIGEST",)
    return ()

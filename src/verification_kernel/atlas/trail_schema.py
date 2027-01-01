"""trail_schema.py -- the ASSUMPTION TRAIL / RETRACTION schema: the typed home for the
hypothesis-record ONTOLOGICAL BREAK that experiment [298] MEASURED at the temporal_recurrent drawer
cells 2/8 (the search rung; ATLAS-EXPERIMENTS commit e70c1b4).

This is rung TWO of the measure->type->plant arc (frozen contract DRAFT_TRAIL_SCHEMA_CONTRACT_S57.md
@ daaec3f; the s53 freeze-before-source genre):

  [298] MEASURED the break  (a DPLL search needs a LIFO assumption trail with an up-the-lattice
                             RETRACTION event; neither is expressible in the drawer's forward-monotone
                             ``EventReport`` vocabulary, nor as the settle loop's output re-injection)
  --> THIS MODULE TYPES it  (the named successor; a schema CONTRACT, no probe/forward/plant)
  --> the SEARCH-NET rung PLANTS the typed object (rung three; NOT this pass).

The object [298] named is the **assumption trail**: a LIFO stack of ``(decision, branch-point state
handle)`` pairs, with a NEW paired event vocabulary -- ``DECISION`` (the push) and ``RETRACTION`` (the
pop / up-the-lattice restore).  The trail's CONTENTS type cleanly as STATE (FM.767 cell 12 extends
verbatim); the trail's STRUCTURE (the stack + the retraction) is what the drawer's flat two-field
report cannot hold.  This module realizes the contract section 2 roster: a typed refusal sibling of
``TemporalRecurrentRefusal``, the ``StateHandle`` branch-point handle, the ``AssumptionRecord`` trail
element, the ``AssumptionStack`` LIVE LIFO object (push/retract PURE, the order machine-enforced -- no
API removes a non-top element), the ``RetractionEvent`` up-the-lattice restore (a DISTINCT type from
``EventReport``, carrying ``restore_handle`` where the report carries ``reset_admissible``), and the
sealed ``TrailRecord`` citizen (``content_digest`` excludes realization + identity; ``trail_digest``
seals them in -- ONE typed object, three ``REALIZATIONS`` substrates).

House style is inherited VERBATIM from the drawer (``temporal_recurrent_schema.py``): every record a
frozen dataclass, strict-JSON round-trippable, digest-sealed, ASCII only, NO Boolean-verdict field
(typed dispositions only).  Unlike the drawer this schema carries no rationals -- only integer counts,
canonical decision LABELS, and content digests.  The low-level primitives (``freeze_json`` /
``thaw_json`` / ``tr_digest`` / ``HASH_RE`` / ``_ZERO_DIGEST``) and the FM.767 identity machinery are
REUSED BY IMPORT (the toolbox "lift, don't copy" rule), never reimplemented.

Grade (contract section 7): the schema types + the LIFO/handle-match invariants + the push/retract
operations + the identity/state discipline + the content/realization digest laws are DERIVED_CONTRACT;
the founding instance (root 3171's trail tied to [298]'s banked answer sheet) is GATED_PLANT; the
context_text (CoT) realization and the in-net carrier are OPEN_AUTHORITY debts this pass FEEDS, not
closes (D4/D5; the parser and the in-net plant are future instruments).

Vocabulary note (contract correction C-1, load-bearing): the ``(variable, value)`` committed at a
branch point is the assumption's DECISION LABEL / discriminator -- it is STATE, NEVER FM.767 identity.
"identity" is reserved for the nine-member CONSTRUCTION identity (the DPLL reasoner).  Smuggling a
decision / handle / depth into the identity family is a typed refusal (cell 4).

Contract AMENDMENT (s58, ruling LD-1 ADOPTED; the disclosed additive rider at the head of
DRAFT_TRAIL_SCHEMA_CONTRACT_S57.md): the PER-EVENT restore-identity half.  ``AssumptionRecord`` gains
an OPTIONAL ``decision_identity`` (the identity-binding digest in force when the decision was PUSHED)
and ``RetractionEvent`` gains an OPTIONAL ``restore_identity`` (the identity the restore ASSERTS);
when BOTH are present at a pop they MUST match, else the typed ``restore_identity_mismatch`` refusal
(the P10 residue CLOSED; the per-event teeth, sibling of the value-half ``handle_mismatch``).  The
half is governed by the SEAL-EXCLUSION law: both fields are EXCLUDED from every sealed digest
(``semantic_dict`` is unchanged; the event wire embeds the seal view ``sealed_dict``), so every
already-banked record's ``record_digest`` / ``event_digest`` / ``content_digest`` / ``trail_digest``
is byte-identical -- the identity half is digest-INVISIBLE and enforced LIVE (at ``retract`` / replay),
never a re-seal of banked records.  OPTIONAL over versioned (a ``None`` default keeps every existing
record a valid citizen whose identity half is UNCERTIFIED until it accretes the check).
"""
from __future__ import annotations

from dataclasses import dataclass, field, fields
from types import MappingProxyType
from typing import Any, Mapping, Optional

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..terminal.schema import (
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)
# The drawer primitives, REUSED BY IMPORT (contract section 7 / D1; never copied).  ``tr_digest`` seals
# with the shared ``TEMPORAL_RECURRENT_SCHEMA_VERSION`` -- the trail records carry no schema_version
# FIELD, so the version lives only in the seal (build resolution 1).
from .temporal_recurrent_schema import (
    HASH_RE,
    SEMANTIC_OUTCOMES,
    EventReport,
    _ZERO_DIGEST,
    freeze_json,
    thaw_json,
    tr_digest,
)


__all__ = [
    "REALIZATIONS",
    "SEARCH_VERDICTS",
    "TRAIL_EVENT_KINDS",
    "TRAIL_REFUSAL_REASONS",
    "TrailSchemaRefusal",
    "StateHandle",
    "AssumptionRecord",
    "AssumptionStack",
    "RetractionEvent",
    "TrailRecord",
    "reasoner_identity_payloads",
    "reasoner_identity_binding",
    "guard_identity_payloads",
    "build_trail_record",
    "validate_trail_record",
]


# --------------------------------------------------------------------------------------------------
# 2a. the vocabularies (module-level constants; contract section 2a)
# --------------------------------------------------------------------------------------------------
# the substrate field -- ONE object, three realizations (harness measured; context_text/in_net typed).
REALIZATIONS = ("harness", "context_text", "in_net_carrier")
# the search VERDICT enum -- ABOVE the settle-level SEMANTIC_OUTCOMES, NEVER merged (contract C-2 / D3).
SEARCH_VERDICTS = ("SOLVED", "UNSAT")
# the two paired trail events: push = DECISION, pop = RETRACTION (D3: DECISION is an EVENT, not a verdict).
TRAIL_EVENT_KINDS = ("DECISION", "RETRACTION")

TRAIL_REFUSAL_REASONS = frozenset({
    "retract_without_push",         # cell 1: retract on an empty stack
    "non_lifo_retract",             # cell 1: retract of a non-top element (order violated)
    "handle_mismatch",              # cell 1/3: restore_handle != the matched push's branch-point handle
    "restore_identity_mismatch",    # cell 10 (s58 amendment): restore_identity != the popped push's decision_identity (the per-event identity half of restore)
    "state_handle_uncertified",     # cell 1: kind=full but state_digest != digest(full)
    "verdict_outside_enum",         # a TrailRecord verdict status not in SEARCH_VERDICTS + NA
    "decision_in_identity_family",  # cell 4: a decision/handle/depth smuggled into the FM.767 identity payloads
    "retraction_as_event_report",   # cell 2: a RETRACTION/DECISION/SOLVED/UNSAT tag pushed into an EventReport
    "realization_unknown",          # a realization not in REALIZATIONS
    "content_digest_mismatch",      # cell 6/7: a content_digest that does not seal the content
    "schema_mismatch",              # generic wire/field/order mismatch
})

# The trail-STATE key universe barred from the FM.767 identity family (section 3 / C-1).  None of these
# collides with IDENTITY_MEMBERS; a payload carrying any of them is smuggling STATE into identity.
_TRAIL_STATE_KEYS = frozenset({
    "decision", "branch_point_handle", "handle", "depth", "realization", "stats", "entries",
    "restore_handle", "retracted_decision", "verdict", "content_digest", "trail_digest", "events",
})


# --------------------------------------------------------------------------------------------------
# shared low-level guards (self-contained; the drawer's byte-for-byte _hex / _identifier pattern)
# --------------------------------------------------------------------------------------------------
def _hex(name: str, value: Any) -> str:
    if type(value) is not str or HASH_RE.fullmatch(value) is None:
        raise ValueError(f"schema_mismatch: {name} requires a lowercase 64-hex SHA-256 digest")
    return value


def _identifier(name: str, value: Any) -> str:
    if type(value) is not str or not value or value.strip() != value:
        raise ValueError(f"schema_mismatch: {name} requires a nonempty canonical built-in string")
    return value


def _state_digest(frozen_state: Any) -> str:
    """The content digest of a canonicalized saved state -- the StateHandle equality key (section 2c)."""
    return tr_digest("trail_state_handle_full", thaw_json(frozen_state))


# --------------------------------------------------------------------------------------------------
# 2b. the typed refusal (the sibling of TemporalRecurrentRefusal / TerminalRefusal; no numerical value)
# --------------------------------------------------------------------------------------------------
@dataclass(frozen=True)
class TrailSchemaRefusal:
    """A typed refusal for the trail schema.  ``reason`` is one of :data:`TRAIL_REFUSAL_REASONS`;
    ``detail`` a strict-JSON mapping proving the refusal.  Falsy, prints as ``TRAIL_REFUSAL(reason)``,
    and arithmetic on it raises -- a refused trail operation has NO number, by construction (section
    2b).  Modeled byte-for-byte on the drawer's ``TemporalRecurrentRefusal``."""

    reason: str
    detail: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if self.reason not in TRAIL_REFUSAL_REASONS:
            raise ValueError(f"TrailSchemaRefusal: unknown reason {self.reason!r}")
        object.__setattr__(self, "detail", freeze_json(thaw_json(self.detail), path="trail_refusal.detail"))

    def __bool__(self) -> bool:
        return False

    def __repr__(self) -> str:
        if not self.detail:
            return f"TRAIL_REFUSAL({self.reason})"
        bits = ", ".join(f"{k}={v!r}" for k, v in sorted(thaw_json(self.detail).items()))
        return f"TRAIL_REFUSAL({self.reason}; {bits})"

    __str__ = __repr__

    def _no_arith(self, *_a: Any, **_k: Any) -> Any:
        raise TypeError(f"arithmetic on {self!r}: this quantity has no value")

    __add__ = __radd__ = __sub__ = __rsub__ = _no_arith
    __mul__ = __rmul__ = __truediv__ = __rtruediv__ = __float__ = _no_arith

    def as_dict(self) -> dict[str, Any]:
        return {"status": self.reason, "detail": thaw_json(self.detail)}


# --------------------------------------------------------------------------------------------------
# 2c. the branch-point state handle (section 1-ii; the state to RESTORE to)
# --------------------------------------------------------------------------------------------------
@dataclass(frozen=True)
class StateHandle:
    """The branch-point state handle.  ``kind`` in ``("full", "digest")``; ``full`` the literal saved
    strict-JSON state when ``kind == "full"`` (None/absent when ``kind == "digest"``); ``state_digest``
    the lowercase 64-hex content digest -- ALWAYS present, the handle's EQUALITY KEY.

    Invariants (section 2c): ``kind == "full"`` => ``full`` present AND ``state_digest == digest(full)``
    (else ``state_handle_uncertified``); ``kind == "digest"`` => ``full`` absent, the caller owns the
    resolver (the library carrier-retention ruling #10 shape: retain raw OR hash-point with per-load
    verification).  Two handles MATCH iff ``state_digest`` equal (D2: both kinds supported, full-state
    the founding-instance default; the [298] 15-bit states make full trivially cheap)."""

    kind: str
    full: Any
    state_digest: str

    def __post_init__(self) -> None:
        if self.kind not in ("full", "digest"):
            raise ValueError(f"schema_mismatch: StateHandle.kind must be full|digest, got {self.kind!r}")
        _hex("state_handle.state_digest", self.state_digest)
        if self.kind == "full":
            if self.full is None:
                raise ValueError("state_handle_uncertified: a full handle must carry a non-null state")
            frozen_full = freeze_json(thaw_json(self.full), path="state_handle.full")
            if self.state_digest != _state_digest(frozen_full):
                raise ValueError("state_handle_uncertified: state_digest != digest(full)")
            object.__setattr__(self, "full", frozen_full)
        else:  # "digest"
            if self.full is not None:
                raise ValueError("schema_mismatch: a digest handle must not carry a full state")

    @classmethod
    def of_full(cls, state: Any) -> "StateHandle":
        frozen = freeze_json(thaw_json(state), path="state_handle.full")
        return cls(kind="full", full=frozen, state_digest=_state_digest(frozen))

    @classmethod
    def of_digest(cls, state_digest: str) -> "StateHandle":
        return cls(kind="digest", full=None, state_digest=state_digest)

    def as_dict(self) -> dict[str, Any]:
        return {"kind": self.kind, "full": thaw_json(self.full), "state_digest": self.state_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "StateHandle":
        if type(value) is not dict or tuple(value) != ("kind", "full", "state_digest"):
            raise ValueError("schema_mismatch: StateHandle field/order mismatch")
        return cls(kind=value["kind"], full=value["full"], state_digest=value["state_digest"])


# --------------------------------------------------------------------------------------------------
# 2d. one trail element (section 1-i,ii): the decision LABEL + its branch-point handle + depth
# --------------------------------------------------------------------------------------------------
@dataclass(frozen=True)
class AssumptionRecord:
    """One trail element.  ``decision`` the DECISION LABEL -- a canonical strict-JSON payload (for [298]
    ``{"var": <str>, "value": <int>}``); STATE, NOT FM.767 identity (section 8 C-1).
    ``branch_point_handle`` the ``StateHandle`` to restore to on failure; ``depth`` the 0-based LIFO
    stack depth at which this record sits (order evidence); ``record_digest`` sealed.

    ``decision_identity`` (s58 amendment, OPTIONAL) the lowercase-64-hex identity-binding digest in
    force when this decision was PUSHED (the branch point's FM.767 identity).  ``None`` = the identity
    half is UNCERTIFIED (the pre-accretion valid-citizen state).  It is EXCLUDED from ``semantic_dict``
    (hence from ``record_digest`` and every sealed wire) -- the seal-exclusion law: identity is not
    sealed VALUE content.  It rides in ``as_dict`` (omit-when-None) for standalone round-trip only."""

    decision: Any
    branch_point_handle: StateHandle
    depth: int
    record_digest: str = _ZERO_DIGEST
    decision_identity: Optional[str] = None

    def __post_init__(self) -> None:
        decision = freeze_json(thaw_json(self.decision), path="assumption_record.decision")
        if type(self.branch_point_handle) is not StateHandle:
            raise ValueError("schema_mismatch: branch_point_handle must be a StateHandle")
        if type(self.depth) is not int or self.depth < 0:
            raise ValueError("schema_mismatch: depth must be a non-negative built-in int")
        if self.decision_identity is not None:
            _hex("assumption_record.decision_identity", self.decision_identity)  # hex-or-None (s58 amendment)
        object.__setattr__(self, "decision", decision)
        digest = tr_digest("trail_assumption_record", self.semantic_dict())
        if self.record_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("schema_mismatch: assumption_record.record_digest mismatch")
        object.__setattr__(self, "record_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        # the SEALED value content -- EXCLUDES decision_identity (the seal-exclusion law; s58 amendment).
        return {
            "decision": thaw_json(self.decision),
            "branch_point_handle": self.branch_point_handle.as_dict(),
            "depth": self.depth,
        }

    def sealed_dict(self) -> dict[str, Any]:
        """The seal view -- the pre-accretion ``as_dict`` (``semantic_dict`` + the seal), EXCLUDING the
        identity half.  This is the wire :func:`_encode_event` embeds inside a ``TrailRecord``, so every
        record's content/trail digest is identity-half-INDEPENDENT and byte-identical to pre-accretion."""
        return {**self.semantic_dict(), "record_digest": self.record_digest}

    def as_dict(self) -> dict[str, Any]:
        out = self.sealed_dict()
        if self.decision_identity is not None:      # omit-when-None: byte-identical to pre-accretion when unset
            out["decision_identity"] = self.decision_identity
        return out

    @classmethod
    def from_mapping(cls, value: Any) -> "AssumptionRecord":
        base = ("decision", "branch_point_handle", "depth", "record_digest")
        amended = base + ("decision_identity",)
        if type(value) is not dict or tuple(value) not in (base, amended):
            raise ValueError("schema_mismatch: AssumptionRecord field/order mismatch")
        record = cls(
            decision=value["decision"],
            branch_point_handle=StateHandle.from_mapping(value["branch_point_handle"]),
            depth=value["depth"],
            record_digest=value["record_digest"],
            decision_identity=value.get("decision_identity"),
        )
        if record.as_dict() != value:
            raise ValueError("schema_mismatch: AssumptionRecord digest/wire mismatch")
        return record


# --------------------------------------------------------------------------------------------------
# 2f. the up-the-lattice restore (section 1-iv); the crux type the EventReport cannot express
# --------------------------------------------------------------------------------------------------
@dataclass(frozen=True)
class RetractionEvent:
    """The RETRACTION -- the un-happening of a decision, the up-the-lattice move (design section 3c: the
    ladder's UNIQUE non-reductive operation).  ``kind`` fixed ``"RETRACTION"``; ``retracted_decision``
    the popped record's decision; ``restore_handle`` the ``StateHandle`` for the SAVED prior state --
    THE field the drawer's ``EventReport`` lacks (it is restore-to-saved-prior-state, DISTINCT from the
    drawer's ``reset_admissible`` output-RE-INJECTION, [298] cell 8); ``depth_after == depth_before - 1``
    (the pop; order evidence); ``event_digest`` sealed.

    A ``RetractionEvent`` is a DIFFERENT TYPE from ``EventReport`` and is NOT constructible from one.
    The "up the lattice" popcount-ascent (design section 3c) is a HARNESS-realization observable, NOT a
    schema field (D5: substrate neutrality -- the in-net carrier may have no popcount).

    ``restore_identity`` (s58 amendment, OPTIONAL) the lowercase-64-hex identity-binding digest the
    restore ASSERTS (should equal the popped push's ``decision_identity``); ``None`` = UNCERTIFIED.  At
    :meth:`AssumptionStack.retract` / replay, when BOTH the popped push's ``decision_identity`` and this
    ``restore_identity`` are present they MUST be equal, else ``restore_identity_mismatch`` (the
    per-event teeth).  EXCLUDED from ``semantic_dict`` (hence ``event_digest`` and every sealed wire) --
    the seal-exclusion law; it rides in ``as_dict`` (omit-when-None) for standalone round-trip only."""

    kind: str
    retracted_decision: Any
    restore_handle: StateHandle
    depth_before: int
    depth_after: int
    event_digest: str = _ZERO_DIGEST
    restore_identity: Optional[str] = None

    def __post_init__(self) -> None:
        if self.kind != "RETRACTION":
            raise ValueError("schema_mismatch: RetractionEvent.kind must be RETRACTION")
        decision = freeze_json(thaw_json(self.retracted_decision), path="retraction.retracted_decision")
        if type(self.restore_handle) is not StateHandle:
            raise ValueError("schema_mismatch: restore_handle must be a StateHandle")
        for name, value in (("depth_before", self.depth_before), ("depth_after", self.depth_after)):
            if type(value) is not int or value < 0:
                raise ValueError(f"schema_mismatch: {name} must be a non-negative built-in int")
        if self.depth_after != self.depth_before - 1:
            raise ValueError("schema_mismatch: depth_after must equal depth_before - 1 (the pop)")
        if self.restore_identity is not None:
            _hex("retraction.restore_identity", self.restore_identity)  # hex-or-None (s58 amendment)
        object.__setattr__(self, "retracted_decision", decision)
        digest = tr_digest("trail_retraction_event", self.semantic_dict())
        if self.event_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("schema_mismatch: retraction.event_digest mismatch")
        object.__setattr__(self, "event_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        # the SEALED value content -- EXCLUDES restore_identity (the seal-exclusion law; s58 amendment).
        return {
            "kind": self.kind,
            "retracted_decision": thaw_json(self.retracted_decision),
            "restore_handle": self.restore_handle.as_dict(),
            "depth_before": self.depth_before,
            "depth_after": self.depth_after,
        }

    def sealed_dict(self) -> dict[str, Any]:
        """The seal view -- the pre-accretion ``as_dict`` (``semantic_dict`` + the seal), EXCLUDING the
        identity half.  This is the wire :func:`_encode_event` embeds inside a ``TrailRecord`` (so the
        content/trail digest is identity-half-INDEPENDENT and byte-identical to pre-accretion)."""
        return {**self.semantic_dict(), "event_digest": self.event_digest}

    def as_dict(self) -> dict[str, Any]:
        out = self.sealed_dict()
        if self.restore_identity is not None:       # omit-when-None: byte-identical to pre-accretion when unset
            out["restore_identity"] = self.restore_identity
        return out

    @classmethod
    def from_mapping(cls, value: Any) -> "RetractionEvent":
        base = ("kind", "retracted_decision", "restore_handle", "depth_before", "depth_after", "event_digest")
        amended = base + ("restore_identity",)
        if type(value) is not dict or tuple(value) not in (base, amended):
            raise ValueError("schema_mismatch: RetractionEvent field/order mismatch")
        record = cls(
            kind=value["kind"],
            retracted_decision=value["retracted_decision"],
            restore_handle=StateHandle.from_mapping(value["restore_handle"]),
            depth_before=value["depth_before"],
            depth_after=value["depth_after"],
            event_digest=value["event_digest"],
            restore_identity=value.get("restore_identity"),
        )
        if record.as_dict() != value:
            raise ValueError("schema_mismatch: RetractionEvent digest/wire mismatch")
        return record


# --------------------------------------------------------------------------------------------------
# 2e. the LIVE LIFO trail (section 1-iii); push/retract PURE, the order MACHINE-ENFORCED
# --------------------------------------------------------------------------------------------------
@dataclass(frozen=True)
class AssumptionStack:
    """The LIFO assumption trail, the LIVE operational object.  ``entries`` an ordered
    ``tuple[AssumptionRecord, ...]`` (top = last, each entry's ``depth`` == its index); ``realization``
    one of :data:`REALIZATIONS`.  Frozen and PURE -- ``push`` / ``retract`` return NEW stacks, never
    mutate.  **The LIFO discipline is machine-enforced: ``retract`` only ever removes the TOP; there is
    NO API to remove a non-top element.**"""

    entries: tuple
    realization: str

    def __post_init__(self) -> None:
        if type(self.entries) is not tuple or any(type(e) is not AssumptionRecord for e in self.entries):
            raise ValueError("schema_mismatch: entries must be an AssumptionRecord tuple")
        for index, entry in enumerate(self.entries):
            if entry.depth != index:
                raise ValueError("schema_mismatch: entry depth must equal its stack index (LIFO order)")
        if self.realization not in REALIZATIONS:
            raise ValueError(f"realization_unknown: realization {self.realization!r} not in REALIZATIONS")

    @classmethod
    def empty(cls, realization: str) -> "AssumptionStack":
        return cls(entries=(), realization=realization)

    @property
    def depth(self) -> int:
        return len(self.entries)

    def push(self, decision: Any, branch_point_handle: StateHandle,
             decision_identity: Optional[str] = None) -> "AssumptionStack":
        """Return a NEW stack with a fresh ``AssumptionRecord`` at ``depth == len(entries)`` on top.
        ``decision_identity`` (s58 amendment, OPTIONAL) records the FM.767 identity in force at the push;
        ``None`` leaves the identity half UNCERTIFIED (the pre-accretion behavior, byte-identical)."""
        record = AssumptionRecord(
            decision=decision, branch_point_handle=branch_point_handle, depth=len(self.entries),
            decision_identity=decision_identity,
        )
        return AssumptionStack(entries=self.entries + (record,), realization=self.realization)

    def retract(self, expected_top: AssumptionRecord | None = None):
        """Pop the TOP; return ``(RetractionEvent, AssumptionStack)`` on success, else a typed
        :class:`TrailSchemaRefusal`.  Empty stack => ``retract_without_push``.  When ``expected_top`` is
        supplied and its decision != the actual top => ``non_lifo_retract`` (a non-top element was
        named); its handle != the actual top's handle => ``handle_mismatch``."""
        if not self.entries:
            return TrailSchemaRefusal("retract_without_push", {"realization": self.realization})
        top = self.entries[-1]
        if expected_top is not None:
            if type(expected_top) is not AssumptionRecord:
                return TrailSchemaRefusal("schema_mismatch", {"detail": "expected_top must be an AssumptionRecord"})
            if thaw_json(expected_top.decision) != thaw_json(top.decision):
                return TrailSchemaRefusal(
                    "non_lifo_retract",
                    {"named": thaw_json(expected_top.decision), "actual_top": thaw_json(top.decision)},
                )
            if expected_top.branch_point_handle.state_digest != top.branch_point_handle.state_digest:
                return TrailSchemaRefusal(
                    "handle_mismatch",
                    {"named_handle": expected_top.branch_point_handle.state_digest,
                     "actual_handle": top.branch_point_handle.state_digest},
                )
        event = RetractionEvent(
            kind="RETRACTION",
            retracted_decision=top.decision,
            restore_handle=top.branch_point_handle,
            depth_before=len(self.entries),
            depth_after=len(self.entries) - 1,
            restore_identity=top.decision_identity,   # s58 amendment: the restore ASSERTS the popped push's identity
        )
        return event, AssumptionStack(entries=self.entries[:-1], realization=self.realization)

    def as_dict(self) -> dict[str, Any]:
        return {"entries": [e.as_dict() for e in self.entries], "realization": self.realization}

    @classmethod
    def from_mapping(cls, value: Any) -> "AssumptionStack":
        if type(value) is not dict or tuple(value) != ("entries", "realization"):
            raise ValueError("schema_mismatch: AssumptionStack field/order mismatch")
        return cls(
            entries=tuple(AssumptionRecord.from_mapping(e) for e in value["entries"]),
            realization=value["realization"],
        )


# --------------------------------------------------------------------------------------------------
# the trail-event union (each element a DECISION carrying an AssumptionRecord, or a RETRACTION carrying
# a RetractionEvent) -- the ordered wire form inside TrailRecord.events (section 2g)
# --------------------------------------------------------------------------------------------------
def _encode_event(event: Any) -> dict[str, Any]:
    # embeds the SEAL VIEW (sealed_dict), NOT the amended as_dict -- so content_digest / trail_digest are
    # identity-half-INDEPENDENT and byte-identical to pre-accretion for every record (s58 seal-exclusion law).
    if type(event) is AssumptionRecord:
        return {"kind": "DECISION", "record": event.sealed_dict()}
    if type(event) is RetractionEvent:
        return {"kind": "RETRACTION", "event": event.sealed_dict()}
    raise ValueError("schema_mismatch: a trail event must be an AssumptionRecord or a RetractionEvent")


def _decode_event(value: Any) -> Any:
    if type(value) is not dict or "kind" not in value:
        raise ValueError("schema_mismatch: a trail event wire requires a kind")
    kind = value["kind"]
    if kind == "DECISION":
        if tuple(value) != ("kind", "record"):
            raise ValueError("schema_mismatch: DECISION event field/order mismatch")
        return AssumptionRecord.from_mapping(value["record"])
    if kind == "RETRACTION":
        if tuple(value) != ("kind", "event"):
            raise ValueError("schema_mismatch: RETRACTION event field/order mismatch")
        return RetractionEvent.from_mapping(value["event"])
    raise ValueError("schema_mismatch: trail event kind outside TRAIL_EVENT_KINDS")


def _replay_stats(events: tuple) -> dict[str, int]:
    """Replay an ordered event tuple through a fresh LIFO discipline: enforce that each DECISION sits at
    the current depth, each RETRACTION pops the top with matching depths AND a ``restore_handle`` equal
    to the popped push's ``branch_point_handle`` (LIFO handle-match), and return the three section-1
    census identities ``{pushes, retractions, max_depth}``.  A mis-ordered or handle-mismatched trail
    raises here -- the record self-validates its trail (contract section 2g invariants).

    s58 amendment (the per-event identity half): alongside the value-half handle-match, when BOTH the
    popped push's ``decision_identity`` and the retraction's ``restore_identity`` are present they MUST
    be equal, else ``restore_identity_mismatch`` -- the LIVE per-event teeth (seal-excluded, never a
    banked-record re-seal).  A record decoded from a ``TrailRecord`` wire carries no identity half (the
    wire embeds the seal view), so this check fires only on LIVE / standalone trails -- as designed."""
    depth = 0
    max_depth = 0
    pushes = 0
    retractions = 0
    handle_stack: list[tuple[str, Optional[str]]] = []   # (state_digest, decision_identity) per live push
    for event in events:
        if type(event) is AssumptionRecord:
            if event.depth != depth:
                raise ValueError("schema_mismatch: DECISION depth != current stack depth (LIFO order)")
            handle_stack.append((event.branch_point_handle.state_digest, event.decision_identity))
            depth += 1
            pushes += 1
            max_depth = max(max_depth, depth)
        elif type(event) is RetractionEvent:
            if depth == 0:
                raise ValueError("retract_without_push: RETRACTION on an empty replay stack")
            if event.depth_before != depth or event.depth_after != depth - 1:
                raise ValueError("schema_mismatch: RETRACTION depths do not tie the replay stack")
            top_handle, top_identity = handle_stack.pop()
            if event.restore_handle.state_digest != top_handle:
                raise ValueError("handle_mismatch: restore_handle != the matched push's branch-point handle")
            if top_identity is not None and event.restore_identity is not None \
                    and event.restore_identity != top_identity:
                raise ValueError("restore_identity_mismatch: restore_identity != the popped push's decision_identity")
            depth -= 1
            retractions += 1
        else:
            raise ValueError("schema_mismatch: a trail event must be an AssumptionRecord or a RetractionEvent")
    return {"pushes": pushes, "retractions": retractions, "max_depth": max_depth}


# --------------------------------------------------------------------------------------------------
# 3. the identity / STATE discipline (FM.767; the DPLL reasoner identity is the CONSTRUCTION identity;
#    the trail and its every element are STATE, never identity)
# --------------------------------------------------------------------------------------------------
_TRAIL_IDENTITY_PAYLOADS = {
    "source": {"source_id": "constructed.search.dpll_reasoner"},
    "frame": {"frame_id": "search.assumption_trail[decision,branch_point_handle,lifo,retraction]"},
    "consumer": {"consumer_id": "constructed_atlas.trail_schema"},
    "committee": {"NA": "an assumption trail is not committee membership"},
    "branch": {"branch_id": "search.dpll.assumption_trail"},
    "metric": {"metric_id": "exact.integer_counts_plus_content_digests"},
    "artifact": {"artifact_id": "constructed.class_extension.settle_to_search.assumption_trail"},
    "reference": {"reference_id": "SEARCH_RUNG_298+FM767_IDENTITY_STATE+TEMPORAL_RECURRENT_S53"},
    "policy": {"policy_id": "search.disable_assumptions_and_retraction"},
}


def reasoner_identity_payloads() -> dict[str, Any]:
    """The nine FM.767 identity payloads for the DPLL reasoner CONSTRUCTION.  The trail (decisions,
    handles, order/depth, realization, stats) is STATE and is deliberately ABSENT from this family
    (section 3; the drawer's cell-12 discipline extended)."""
    return {key: dict(value) for key, value in _TRAIL_IDENTITY_PAYLOADS.items()}


def reasoner_identity_binding() -> dict[str, Any]:
    """The canonical nine-member binding of :func:`reasoner_identity_payloads`."""
    return canonical_identity_binding(reasoner_identity_payloads())


def guard_identity_payloads(payloads: Any):
    """Return the canonical nine-member identity binding, OR a typed
    ``TrailSchemaRefusal("decision_in_identity_family")`` when any trail-STATE key is smuggled into the
    FM.767 identity family (section 3 / C-1).  The machine-enforced separation cell 4 rests on."""
    thawed = thaw_json(payloads)
    if type(thawed) is not dict:
        return TrailSchemaRefusal("schema_mismatch", {"detail": "identity payloads must be a mapping"})
    smuggled = sorted(_TRAIL_STATE_KEYS & set(thawed))
    if smuggled:
        return TrailSchemaRefusal("decision_in_identity_family", {"smuggled": smuggled})
    try:
        return canonical_identity_binding(thawed)
    except ValueError:
        return TrailSchemaRefusal("schema_mismatch", {"detail": "identity payload member mismatch"})


def _validate_identity(payloads: Any, binding: Any, *, path: str) -> tuple[dict, dict, str]:
    payloads = thaw_json(payloads)
    binding = thaw_json(binding)
    if type(payloads) is not dict or tuple(payloads) != IDENTITY_MEMBERS:
        raise ValueError(f"schema_mismatch: {path} identity member/order mismatch")
    expected = canonical_identity_binding(payloads)
    if identity_binding_issues(binding, expected=expected):
        raise ValueError(f"schema_mismatch: {path} identity binding mismatch")
    return payloads, binding, identity_binding_digest(binding)


def _validate_verdict(verdict: Any) -> None:
    if type(verdict) is not dict or "status" not in verdict:
        raise ValueError("verdict_outside_enum: verdict requires a status")
    status = verdict["status"]
    if status == "NA":
        if tuple(verdict) != ("status", "reason") or type(verdict["reason"]) is not str:
            raise ValueError("schema_mismatch: an NA verdict requires exactly status/reason")
    elif status in SEARCH_VERDICTS:
        if tuple(verdict) != ("status", "certificate_digest"):
            raise ValueError("schema_mismatch: a decided verdict requires exactly status/certificate_digest")
        _hex("trail_record.verdict.certificate_digest", verdict["certificate_digest"])
    else:
        raise ValueError("verdict_outside_enum: verdict status outside SEARCH_VERDICTS + NA")


# --------------------------------------------------------------------------------------------------
# 2g. the sealed citizen -- the full trail of a (sub)search
# --------------------------------------------------------------------------------------------------
@dataclass(frozen=True)
class TrailRecord:
    """The sealed trail citizen.  ``events`` the ordered ``tuple`` of trail events (each an
    ``AssumptionRecord`` DECISION or a ``RetractionEvent`` RETRACTION -- order load-bearing);
    ``verdict`` two-field (``{status in SEARCH_VERDICTS, certificate_digest}`` when decided, else
    ``{status: "NA", reason}``); ``stats`` the three section-1 census identities
    ``{pushes, retractions, max_depth}`` (tied to the replayed events); ``content_digest`` the digest of
    ``(events, verdict, stats)`` EXCLUDING ``realization`` and the identity family (the substrate-neutral
    content fingerprint -- the three-realizations equality key); the nine FM.767 members (trail-as-STATE);
    ``trail_digest`` the FULL seal INCLUDING ``realization``.

    Two ``TrailRecord``s with equal ``content_digest`` but different ``realization`` have DIFFERENT
    ``trail_digest`` (realization is content-neutral but seal-relevant -- section 5.7)."""

    search_id: str
    realization: str
    events: tuple
    verdict: Mapping[str, Any]
    stats: Mapping[str, Any]
    content_digest: str = _ZERO_DIGEST
    identity_payloads: Any = None
    identity_binding: Any = None
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    trail_digest: str = _ZERO_DIGEST

    def __post_init__(self) -> None:
        _identifier("trail_record.search_id", self.search_id)
        if self.realization not in REALIZATIONS:
            raise ValueError(f"realization_unknown: realization {self.realization!r} not in REALIZATIONS")
        if type(self.events) is not tuple or any(
            type(e) not in (AssumptionRecord, RetractionEvent) for e in self.events
        ):
            raise ValueError("schema_mismatch: events must be a tuple of AssumptionRecord|RetractionEvent")
        replay = _replay_stats(self.events)                       # enforces LIFO + handle-match + depths
        verdict = thaw_json(self.verdict)
        _validate_verdict(verdict)
        stats = thaw_json(self.stats)
        if type(stats) is not dict or tuple(stats) != ("pushes", "retractions", "max_depth"):
            raise ValueError("schema_mismatch: stats field/order mismatch")
        if stats != replay:
            raise ValueError("schema_mismatch: stats do not tie the replayed events (section 1 identities)")
        # identity: default to the DPLL reasoner; refuse any smuggled trail STATE (section 3 / C-1).
        payloads = thaw_json(self.identity_payloads) if self.identity_payloads is not None \
            else reasoner_identity_payloads()
        if type(payloads) is dict:
            smuggled = sorted(_TRAIL_STATE_KEYS & set(payloads))
            if smuggled:
                raise ValueError(f"decision_in_identity_family: {smuggled} are trail STATE, not FM.767 identity")
        binding = thaw_json(self.identity_binding) if self.identity_binding is not None \
            else canonical_identity_binding(payloads)
        payloads, binding, _ = _validate_identity(payloads, binding, path="trail_record")
        if type(self.identity_schema_version) is not str or self.identity_schema_version != IDENTITY_SCHEMA_VERSION:
            raise ValueError("schema_mismatch: identity schema version mismatch")
        object.__setattr__(self, "verdict", freeze_json(verdict, path="trail_record.verdict"))
        object.__setattr__(self, "stats", freeze_json(stats, path="trail_record.stats"))
        object.__setattr__(self, "identity_payloads", freeze_json(payloads, path="trail_record.identity_payloads"))
        object.__setattr__(self, "identity_binding", freeze_json(binding, path="trail_record.identity_binding"))
        # content_digest EXCLUDES realization + identity (the three-realizations equality key).
        content = tr_digest(
            "trail_content",
            {"events": [_encode_event(e) for e in self.events], "verdict": verdict, "stats": stats},
        )
        if self.content_digest not in (_ZERO_DIGEST, content):
            raise ValueError("content_digest_mismatch: content_digest does not seal (events, verdict, stats)")
        object.__setattr__(self, "content_digest", content)
        # trail_digest INCLUDES realization + identity + content_digest (the full seal).
        digest = tr_digest("trail_record", self.semantic_dict())
        if self.trail_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("schema_mismatch: trail_digest mismatch")
        object.__setattr__(self, "trail_digest", digest)

    def _events_wire(self) -> list[dict[str, Any]]:
        return [_encode_event(e) for e in self.events]

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "search_id": self.search_id,
            "realization": self.realization,
            "events": self._events_wire(),
            "verdict": thaw_json(self.verdict),
            "stats": thaw_json(self.stats),
            "content_digest": self.content_digest,
            "identity_payloads": thaw_json(self.identity_payloads),
            "identity_binding": thaw_json(self.identity_binding),
            "identity_schema_version": self.identity_schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "trail_digest": self.trail_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "TrailRecord":
        keys = tuple(f.name for f in fields(TrailRecord))
        if type(value) is not dict or tuple(value) != keys:
            raise ValueError("schema_mismatch: TrailRecord field/order mismatch")
        record = cls(
            search_id=value["search_id"],
            realization=value["realization"],
            events=tuple(_decode_event(e) for e in value["events"]),
            verdict=value["verdict"],
            stats=value["stats"],
            content_digest=value["content_digest"],
            identity_payloads=value["identity_payloads"],
            identity_binding=value["identity_binding"],
            identity_schema_version=value["identity_schema_version"],
            trail_digest=value["trail_digest"],
        )
        if record.as_dict() != value:
            raise ValueError("schema_mismatch: TrailRecord digest/wire mismatch")
        return record


def build_trail_record(search_id: str, realization: str, steps: list, verdict: Mapping[str, Any]):
    """Drive an :class:`AssumptionStack` through an ordered ``steps`` list (``("push", decision, handle)``
    or ``("push", decision, handle, decision_identity)`` / ``("retract",)`` / ``("retract",
    expected_top)``), collect the ordered trail events, and seal a :class:`TrailRecord`.  Returns a
    :class:`TrailSchemaRefusal` if any ``retract`` refuses.  The reusable trail builder the founding
    instance and the three-realizations cell share.  The optional 4th push element (s58 amendment) sets
    ``decision_identity``; a 3-element push leaves it ``None`` (byte-identical to pre-accretion)."""
    stack = AssumptionStack.empty(realization)
    events: list = []
    for step in steps:
        if step[0] == "push":
            decision, handle = step[1], step[2]
            decision_identity = step[3] if len(step) > 3 else None
            stack = stack.push(decision, handle, decision_identity=decision_identity)
            events.append(stack.entries[-1])
        elif step[0] == "retract":
            expected = step[1] if len(step) > 1 else None
            result = stack.retract(expected_top=expected)
            if type(result) is TrailSchemaRefusal:
                return result
            event, stack = result
            events.append(event)
        else:
            raise ValueError(f"schema_mismatch: unknown trail step {step[0]!r}")
    stats = _replay_stats(tuple(events))
    return TrailRecord(
        search_id=search_id, realization=realization, events=tuple(events), verdict=dict(verdict), stats=stats
    )


def validate_trail_record(value: Any) -> tuple[str, ...]:
    """Return a machine-readable failure tuple (``()`` is a live sealed record): ``TYPE`` / ``WIRE`` /
    ``DIGEST``.  The drawer's ``validate_temporal_recurrent_*`` genre."""
    if type(value) is not TrailRecord:
        return ("TYPE",)
    try:
        rebuilt = TrailRecord.from_mapping(value.as_dict())
    except (TypeError, ValueError):
        return ("WIRE",)
    if rebuilt.trail_digest != value.trail_digest:
        return ("DIGEST",)
    return ()

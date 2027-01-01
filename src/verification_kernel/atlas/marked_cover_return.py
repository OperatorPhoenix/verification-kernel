"""atlas/marked_cover_return.py — the B-50 sections 3-6 structural ledger: the finite gate calculus,
the Unit 10 capstone, the carrier-changing return criterion, and the six permanent controls

(the s70 wave-4 item-2 translation of the MECHANICS development
`developments/MARKED_COVER_RETURN_AND_WEAK_MONODROMY_ADAPTER.md` — note tag **[B-50]** throughout —
working-tree sha256 `63c87f713f325ead0af60ebbfae1ced3ce0a27b5a8b5dc9c6ed1642dd5649deb`, authority
`WORKING_DRAFT`, review verdict `PASS_AT_MATHEMATICAL_WORKING_DRAFT_SCOPE`
(`reviews/F4_UNITS10_11_INTEGRATED_MATHEMATICAL_REVIEW_2026-07-26.md`); charter
`atlas_tools/docs/DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md` §8 row 50 AS TRUED by its dated ledger
cycle-25 rider, and `atlas_tools/docs/OWED_SURFACES_LEDGER.md` cycle 25(f) "B-50 SPLITS — its §3–§6
needs NO engine" / 25(h)(2). The note is the authority for the mathematics; this module is the
authority for nothing but its own execution, and it carries no adoption authority — the
`developments/` layer has no classification instrument at all (intake §2 M-A).)

THE NOTE-TAG CONVENTION IS BINDING HERE, AND THE HAZARD IS MEASURED (ledger cycle 25(g); intake §4's
statement-number grain). [B-50] and **[A-9]** (`CARRIER_CHANGING_TRIVIALIZING_COVERS_AND_MARKED_PACKET_DESCENT.md`,
sha256 `a80d8c4cf46ce2fb576b16c45591772e613dedb814ffbd62f9cff1fa03f49e1e`) CITE EACH OTHER, and over
the current bytes of both notes their numbered statements collide on:

    (2.1)   [B-50] Lemma  2.1 dependent totalization        vs [A-9] Theorem 2.1 homotopy-fixed-point
                                                                    transitivity
    (4.1)   [B-50] Theorem 4.1 five-row structural return   vs [A-9] Theorem 4.1 exact cover-return
                                                                    theorem
    (5.1)   [B-50] Theorem 5.1 exact cover-return criterion vs [A-9] Theorem 5.1 effective
                                                                    finite-prefix packet-table descent
    (8.1)   [B-50] Theorem 8.1 iterated homotopy fixed pts  vs [A-9] Theorem 8.1 finite semialgebraic
                                                                    descent loci

FOUR shared labels, of which THREE are Theorem/Theorem — which is the cycle-25(g) census read
exactly (a Lemma and a Theorem sharing 2.1 is a label collision, not a theorem-number collision).
BOTH of the statements this module executes, [B-50] (4.1) and [B-50] (5.1), sit INSIDE the collision,
and the two names are near-antonyms of their partners: [A-9] (4.1) is the note whose cover-return
THEOREM [B-50] (5.1) restates as a CRITERION. Every citation below therefore carries its tag. The
one bare numeral in the source scope, resolved by content and recorded as `BARE_NUMERAL_RESOLVED`
on control 6: [B-50] §6's sixth source anchor reads "Proposition 5.2 with carrier-cover Section 7.9"
— [B-50] has no 5.2, [A-9] Proposition 5.2 is "cellwise descent is not packet descent", and control 6
IS the cellwise-equivalences-with-a-failed-cross-law row, so the anchor is **[A-9] (5.2)**.

WHAT THIS DRAWER IS: THE STRUCTURAL LEDGER, AND EXPLICITLY NOT AN ENGINE. [B-50] §§3-6 is a
CALCULUS OVER GATE VERDICTS, not a prover of gates. (3.4)/(3.5) are defined from applicability and
truth of a finite named roster; Theorem [B-50] (4.1) is an equivalence between "every applicable gate
holds" and "a certificate package exists"; Theorem [B-50] (5.1) names a SUBFAMILY of that roster as
the carrier-changing boundary; §6's six controls are exact ledgers over the same roster. That is the
whole reason cycle 25(f) split this note: the structural half needs no groupoid, no homotopy fiber,
no marked descent, no weak action. WHETHER any individual gate HOLDS for a mathematically given
datum is exactly the half that does need those engines, and this drawer takes per-gate verdicts as
DECLARED INPUT and says so in every discharge.

THE DECLARED REDUCT (§7.69's instantiation-clause discipline; the clause is DECLARED here and OWED
upstream — NO statement in [B-50] licenses the separation):

    The finite structural gate calculus of [B-50] §§3-6 — (3.1)/(3.2)'s rosters, (3.3)'s twenty
    named gates and the nineteen applicable under a selected admission doctrine, (3.4)/(3.5)'s
    failure SET and readiness predicate, Theorem [B-50] (4.1)'s ten supplied items and its minimal
    nonduplicating six-field package with the projections that package forces, (4.4)-(4.6)'s
    selected-request calculus with its NOT_APPLICABLE propagation, Theorem [B-50] (5.1)'s
    seven-condition carrier boundary read as a subfamily of (3.3), (5.2)'s relocation, and §6's six
    permanent controls with their exact structural/evaluated ledgers — is a finite exact computation
    over a declared finite gate roster carrying declared per-gate verdicts, independent of any
    groupoid, homotopy-fiber, marked-descent, iterated-fixed-point, or weak-action engine.

WHERE THE REDUCT DOES NOT REACH, stated plainly and typed by discharge, never dropped (the
STOP-BOUNDARY of this lane's charter):

  * the GATE PREDICATES themselves. `rowReturnEffectivity(marked)` is [A-9] Theorem 3.1's marked
    Grothendieck descent; deciding it is wave-4 item 3's marked-descent build. Discharge
    `MARKED_DESCENT_GATED`.
  * [B-50] (4.2)'s equivalence Tot_B(D) ~= Tot_Cech(q)(D) AS AN EQUIVALENCE OF GROUPOIDS, and
    [B-50] Lemma (2.1)'s dependent totalization that produces it. Both want the finite-functor +
    homotopy-fiber type (wave-4 item 4, clause E). Discharge `FINITE_FUNCTOR_GATED`. What IS
    computed beside them, and labelled as such, is the DISCRETE SHADOW: (4.3)'s iterated integral
    over declared finite DISCRETE fibers, its cardinality by two independent routes. A cardinality
    is not an equivalence and this drawer never says it is.
  * everything from [B-50] §7 onward — the flat weak Q-action, (7.7)/(7.8)'s compositor and
    presentation invariance, (8.2)'s representative defect kappa, (8.1)'s iterated homotopy fixed
    points, (11.1)'s Gamma_cart ~= E^hG. Discharge `WEAK_LAYER_GATED` (clause G, wave-4 item 5) and
    `X1_ENGINE` for the iterated law. NOT this drawer's scope and NOT built here.

`statement_ledger()` is the machine-readable form of all of that: one row per [B-50] §3-§6 statement,
each with a status, a discharge, and its note-tagged citation. Read it; do not restate it (napkin 0h).

THE NON-JOIN, RECORDED BECAUSE THE CHARTER ROW ONCE CLAIMED IT (intake §8 row 50's TRUED rider).
`span_coherence.bc_criterion` tests TRUTH-LEVEL saturation agreement and comes from a different note.
[B-50] (3.3)'s `packetBeckChevalley` is STRONG COMPLETE-PACKET Beck-Chevalley, and BOTH notes carry
explicit nonclaims against exactly that identification ([A-9] nonclaim 12; [B-50] §5's "a cartesian
thread comparison is an exact subgate ... it does not alone imply"). This module therefore does NOT
import `span_coherence`, and `NON_JOINS` carries the row so a future reader meets the correction
rather than the mis-scope.

INDEPENDENT EVIDENCE. The note's review of record was read for its own printed controls, and per the
intake §2 M-C rule the verdict was taken from the LAST SUPERSEDING SECTION (§5 "Final disposition",
`PASS_AT_MATHEMATICAL_WORKING_DRAFT_SCOPE`), which agrees with the front matter — no stale-header
trap on this note. Its §4 permanent-control audit then CORROBORATES two readings this drawer would
otherwise only have declared: item 1, "the terminal control is GREEN only after all three selected
requests are explicitly declared", which is the request roster `permanent_controls` gives controls
1-4; and item 4, "absence of a realization comparison 2-cell and failure of packet cartesianness are
two independent structural defects", which is what `control_five_independence` exhibits in all four
combinations. Neither reading is imported from the review — both are computed here and the review is
recorded as the second source.

NAME PROVENANCE (§7.71's homonym ledger, swept at the CLASS grain BEFORE naming; the 8-collision
census stands and no ninth is added here):
  * `LedgerRow` is live in TWO drawers (`execution_saturation`, `full_site_control`) and `ControlRow`
    in `goursat_crystal`; this drawer mints neither. Its rows are `StatementRow`, `SelectedRequestRow`
    and `PermanentControl`.
  * `Control` (bare) is live in `transmission_packets`; `PermanentControl` is the [B-50] §6 sense and
    is first use.
  * `AdmissionRefusal` is live at `admission/schema.py`, `AdmissionFilterRefusal` in
    `full_site_control`; this drawer's is `AdmissionDoctrineRefusal` and means [B-50] §1.5's
    proposition-vs-certificate doctrine choice, nothing else.
  * `EmptyRosterRefusal` is live in `execution_saturation` AND `path_doctrine`; this drawer's
    declared-empty leaf is `EmptyDatumRefusal`. `VacuousHypothesisRefusal`/`VacuousFiberRelationRefusal`
    are live; this drawer's is `VacuousLedgerRefusal`.
  * `marked` — THE OWED BUILD-TIME COMPARISON, done and adjudicated NOT A JOIN (intake §4's s66
    read-lane row: "whichever wave-4 lane touches marked descent owes the comparison BEFORE
    naming"). `operation_closure.marked_pullback` is the zero-extended LINEAR pullback
    G_w^# f := 1_{D_w}(f . G_w) on k^K vectors; [A-9] §5.1 item 2 is a CELL of a complete four-cell
    packet ("the full marked formula/behavioral/base-algebra fork"); [B-50] §1.2's marking is a
    coherent Type-valued M : int_B E -> Gpd on the SELECTOR transport. Three grains — an operator, a
    packet cell, a marking of the selector — and no two are the same object. This drawer uses only
    the third, always as the ROW NAME `marked`, and imports nothing from either sibling.
  * `cover`, `section`, `descent`, `selector` — all four are live multi-sense words in the intake §4
    ledger. This drawer computes no cover, no section, no descent datum and no selector object; it
    computes a ledger over gate NAMES that contain those words. The distinction is the point of the
    reduct clause.

THE DISPOSITION LADDER (§7.72, kept separate BY TYPE — no consumer can witness one rung by another):
  SEMANTIC   — gate names, `STATUSES`, `SELECTED_STATUSES`, certificate fields, control ledgers.
               Values in this drawer's codomain, in frozen dataclasses. Never exceptions.
  EPISTEMIC  — the `DISCHARGES`: `DECLARED_INPUT` (the caller supplied the verdict, this drawer did
               not decide it), `MARKED_DESCENT_GATED`, `FINITE_FUNCTOR_GATED`, `WEAK_LAYER_GATED`,
               `X1_ENGINE`. Values, never defaults, never promoted to a positive verdict.
  META-LEVEL — malformed presentations decline through the exception channel as typed `AtlasRefusal`
               leaves with registered `MARKED_RETURN_*` codes.
  INTEGRITY  — eight identities this drawer asserts about ITS OWN output raise
               `MarkedReturnIntegrityError`, a RuntimeError outside the ValueError tree.

THE EMPTY-INPUT CENSUS (§7.88's provenance split; every disposition below carries its REASON, because
a disposition without a reason is a finding):
  (i)   a DECLARED-empty gate-verdict roster REFUSES (`EmptyDatumRefusal`). Reason: [B-50] (3.3) is a FIXED
        twenty-element roster, so a datum with no verdicts is the ABSENCE of a presentation, not a
        small instance of one — and unlike `guard_atoms`/`path_doctrine`, [B-50] has no control whose
        content IS the empty roster, so refusing unplants nothing.
  (ii)  a COMPUTED-empty `failed_gates` is a VALUE, never an error. Reason: (3.5) DEFINES readiness as
        that emptiness.
  (iii) a COMPUTED-empty certificate is a VALUE — `certificate()` returns `None`, not a raise. Reason:
        Cert(D) = empty is literally the right-hand side of Theorem [B-50] (4.1).
  (iv)  a DECLARED-empty request roster is guarded BY NAME (`allow_no_requests=True`), never by
        default. Reason: §6 control 1's evaluated ledger is empty because three EXPLICITLY DECLARED
        requests were all witnessed, and a no-request datum's empty ledger is a different object a
        consumer must not confuse with it — while §6 controls 5 and 6 ("no additional selected
        claim") ARE the note's own vacuous-case controls, so a flat refusal would unplant them. The
        answer carries `vacuous=True` and `declared_requests=0` as visible typed fields.
  (v)   a COMPUTED-empty extension fiber is a VALUE and does NOT refute structural readiness. Reason:
        [B-50] §2's "an equivalence in (2.2) can identify two empty fibers" and §6's own note that
        controls 2 and 3 "do not refute the structural fiber equivalence: both sides of such an
        equivalence may be empty".

Exact arithmetic only: ints, tuples, frozensets, booleans. No floats, no randomness, no iteration
over unordered containers into a result. Every guard is an EXPLICIT raise and a PARAMETERIZED
FUNCTION of its inputs (§7.82); nothing rides `assert`, so the taxonomy is identical under
`python -O`. Exception messages are ASCII; Unicode mathematics stays in docstrings.

NONCLAIMS ([B-50] §12 restated as executable scope). This module does NOT claim: that pointwise
nonempty selector/realization/certificate fibers admit coherent global objects (§12.1); that
structural equivalence makes any row inhabited (§12.2) — the (4.6) split is exactly this; that
cellwise descent gives complete-packet descent (§12.4) — control 6; that packet descent supplies
realization or admission (§12.5) — controls 2 and 3; that proposition and certificate admission are
interchangeable (§12.6) — the doctrine is a typed choice and exactly one gate is applicable; that a
cartesian thread comparison alone proves complete packet Beck-Chevalley (§12.8) — `SUBGATE_*` and its
five refuted nonimplications; that a locally trivializing cover erases a global obstruction (§12.9) —
[B-50] (5.2)'s relocation; and (§12.17/§12.18) that formal Unit 10 calibration or the Unit 11 formal
quotient-action residue is complete — the residue IS the weak layer, typed gated here and built
nowhere in this file. No physical, empirical, application, safety, utility, execution, or adoption
claim is made.
"""
from __future__ import annotations

import itertools
from dataclasses import dataclass
from typing import Any, Dict, FrozenSet, Iterable, List, Mapping, Optional, Sequence, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- the SEMANTIC rung: values in this drawer's codomain, never exceptions -----------------------

# [B-50] (3.1): the five successive return rows of §1. The ORDER is load-bearing — §11 (11.2)
# displays it as the propagation chain selector -> marking -> packet -> realization -> admission, and
# (4.3)'s iterated integral nests in exactly this order.
ROW_SELECTOR = "selector"
ROW_MARKED = "marked"
ROW_PACKET = "packet"
ROW_REALIZATION = "realization"
ROW_ADMISSION = "admission"
ROWS: Tuple[str, ...] = (ROW_SELECTOR, ROW_MARKED, ROW_PACKET, ROW_REALIZATION, ROW_ADMISSION)

# [B-50] (3.2): the extension rows — the two whose return comparison is a homotopy fiber ((1.11) and
# (1.13)) rather than a descent groupoid.
EXT_ROWS: Tuple[str, ...] = (ROW_REALIZATION, ROW_ADMISSION)

# [B-50] (4.4): the three rows a SELECTED local problem may request. Note that `marked` and `packet`
# are structural-only: there is no selected marking request in this doctrine.
SELECTED_ROWS: Tuple[str, ...] = (ROW_SELECTOR, ROW_REALIZATION, ROW_ADMISSION)

# [B-50] §1.5: the two admission doctrines, which "remain distinct". Exactly one is selected by a
# raw datum and the other's gate is NOT_APPLICABLE (§3, the nineteen-obligation sentence).
DOCTRINE_PROPOSITION = "PROPOSITION"
DOCTRINE_CERTIFICATE = "CERTIFICATE"
DOCTRINES: Tuple[str, ...] = (DOCTRINE_PROPOSITION, DOCTRINE_CERTIFICATE)

# [B-50] (3.3): the ten gate FAMILIES in the note's own display order, each with the roster it is
# indexed by (the empty tuple for a nullary gate). The twenty names are GENERATED from this table —
# the note's "There are twenty named gates" is then a computation, not a transcription.
GATE_ROW_RETURN = "rowReturnEffectivity"
GATE_MARKING_FUBINI = "markingCoherenceFubini"
GATE_PACKET_CROSS_LAWS = "packetCrossLaws"
GATE_PROPOSITION_ADMISSION = "propositionAdmissionRecognitionReplete"
GATE_CERTIFICATE_ADMISSION = "certificateAdmissionEffectivity"
GATE_EXTENSION_PULLBACK = "extensionPullback"
GATE_PACKET_BECK_CHEVALLEY = "packetBeckChevalley"
GATE_INCIDENCE = "incidence"
GATE_WITNESS_LIFTING = "witnessLifting"
GATE_ROW_COVERAGE = "rowCoverage"

GATE_FAMILIES: Tuple[Tuple[str, Tuple[str, ...]], ...] = (
    (GATE_ROW_RETURN, ROWS),
    (GATE_MARKING_FUBINI, ()),
    (GATE_PACKET_CROSS_LAWS, ()),
    (GATE_PROPOSITION_ADMISSION, ()),
    (GATE_CERTIFICATE_ADMISSION, ()),
    (GATE_EXTENSION_PULLBACK, EXT_ROWS),
    (GATE_PACKET_BECK_CHEVALLEY, ()),
    (GATE_INCIDENCE, EXT_ROWS),
    (GATE_WITNESS_LIFTING, ()),
    (GATE_ROW_COVERAGE, ROWS),
)

# The doctrine-specific gate of [B-50] §1.5 / (3.3). Exactly one is applicable per datum.
DOCTRINE_GATES: Mapping[str, str] = {
    DOCTRINE_PROPOSITION: GATE_PROPOSITION_ADMISSION,
    DOCTRINE_CERTIFICATE: GATE_CERTIFICATE_ADMISSION,
}

# [B-50] §4.1: the four typed statuses a DECLARED selected request can carry. `NOT_APPLICABLE` is the
# note's own word and the note is explicit that it is "not GREEN"; `NOT_DECLARED` is this drawer's
# name for a selected row the datum never requested (only DECLARED requests are applicable).
SELECTED_WITNESSED = "WITNESSED"
SELECTED_MISSING = "MISSING"
SELECTED_NOT_APPLICABLE = "NOT_APPLICABLE"
SELECTED_NOT_DECLARED = "NOT_DECLARED"
SELECTED_STATUSES: Tuple[str, ...] = (
    SELECTED_WITNESSED, SELECTED_MISSING, SELECTED_NOT_APPLICABLE, SELECTED_NOT_DECLARED,
)

# [B-50] §4.1's closing paragraph: what each selected request ASKS FOR. Recorded so the three are
# not three interchangeable strings — the selector request is a DESCENT-DATA request and the two
# extension-row requests are NONEMPTINESS requests over an exact descended boundary, which is a
# different kind of question and the reason "None follows from structural equivalence alone".
SELECTED_REQUEST_CONTENT: Mapping[str, str] = {
    ROW_SELECTOR: "compatible Cech descent data for the declared local selector",
    ROW_REALIZATION: "a nonempty extension fiber over the exact descended realization boundary",
    ROW_ADMISSION: "a nonempty extension fiber over the exact descended admission boundary",
}

# [B-50] (4.3) with §1.5: the admission row's SHAPE inside the iterated total is determined by the
# selected doctrine — "In proposition-admission mode the last row is the selected replete
# subgroupoid. In certificate mode it is the proof-relevant category of elements." §12 nonclaim 6
# denies their interchangeability, so the shape is a typed value here rather than a comment.
ADMISSION_ROW_SHAPE: Mapping[str, str] = {
    DOCTRINE_PROPOSITION: "the selected replete subgroupoid",
    DOCTRINE_CERTIFICATE: "the proof-relevant category of elements",
}

# [B-50] §4's minimal nonduplicating certificate package — the SIX stored fields, in the note's
# order. The note is explicit that the certificate "need not store ten independent copies", and that
# realization incidence and witness lifting are PROJECTIONS of field 4: "copying them into
# independent certificate fields would permit mutually inconsistent return data."
CERT_ROW_BUNDLE = "fiveRowReturnBundle"
CERT_PACKET_CROSS_LAWS = "verticalPacketCrossLaws"
CERT_ADMISSION_WITNESS = "selectedAdmissionDoctrineWitness"
CERT_PACKET_BC = "strongSharedPacketBeckChevalley"
CERT_ADMISSION_INCIDENCE = "admissionIncidenceOverThatCertificate"
CERT_ROW_COVERAGE = "allRowCoverage"
CERTIFICATE_FIELDS: Tuple[str, ...] = (
    CERT_ROW_BUNDLE, CERT_PACKET_CROSS_LAWS, CERT_ADMISSION_WITNESS, CERT_PACKET_BC,
    CERT_ADMISSION_INCIDENCE, CERT_ROW_COVERAGE,
)

# [B-50] §4's ten SUPPLIED items — what every certificate supplies "without collapsing their types".
# A different partition of the same roster from the six stored fields; the two CROSS (see
# `partition_refinement`), which is exactly why the note distinguishes supplying from storing.
SUPPLIED_ITEMS: Tuple[str, ...] = (
    "selectorReturn",
    "markedFubiniEquivalencesAndMarkedReturn",
    "completePacketReturnWithEveryCrossLaw",
    "realizationFiberReturn",
    "admissionFiberReturnInTheSelectedDoctrine",
    "strongPacketBeckChevalley",
    "bothExtensionComparisonTwoCells",
    "realizationAndAdmissionIncidence",
    "witnessReceiptProvenanceAndSeamReturn",
    "rowwiseCoverage",
)

# [B-50] Theorem (5.1): the seven typed conditions of the carrier-changing boundary, in the note's
# order, each with the (3.3) gates it names. Condition 7 is "coverage at every row" — five gates.
CARRIER_CONDITIONS: Tuple[Tuple[str, Tuple[str, ...]], ...] = (
    ("completePacketBeckChevalley", (GATE_PACKET_BECK_CHEVALLEY,)),
    ("realizationExtensionComparisonTwoCell", (f"{GATE_EXTENSION_PULLBACK}({ROW_REALIZATION})",)),
    ("admissionExtensionComparisonTwoCell", (f"{GATE_EXTENSION_PULLBACK}({ROW_ADMISSION})",)),
    ("realizationIncidence", (f"{GATE_INCIDENCE}({ROW_REALIZATION})",)),
    ("admissionIncidence", (f"{GATE_INCIDENCE}({ROW_ADMISSION})",)),
    ("witnessReceiptProvenanceSeamLifting", (GATE_WITNESS_LIFTING,)),
    ("coverageAtEveryRow", tuple(f"{GATE_ROW_COVERAGE}({r})" for r in ROWS)),
)

# [B-50] §5: the cartesian thread comparison, "an exact SUBGATE of strong packet Beck-Chevalley".
# It is NOT one of the twenty — it is a proper part of one of them — and the note names five things
# it "does not alone imply". `packetAttachmentCompatibility` is read onto `packetCrossLaws`: §1.3
# says packet arrows "preserve all cells, cross-laws, attachments, provenance, and coverage data",
# so attachment compatibility is carried by the cross-law gate. That reading is DECLARED here.
SUBGATE_CARTESIAN_THREAD = "cartesianThreadComparison"
SUBGATE_PARENT = GATE_PACKET_BECK_CHEVALLEY
SUBGATE_NONIMPLICATIONS: Tuple[Tuple[str, str], ...] = (
    ("eitherExtensionComparison", f"{GATE_EXTENSION_PULLBACK}({ROW_REALIZATION})"),
    ("packetAttachmentCompatibility", GATE_PACKET_CROSS_LAWS),
    ("witnessLifting", GATE_WITNESS_LIFTING),
    ("admissionIncidence", f"{GATE_INCIDENCE}({ROW_ADMISSION})"),
    ("coverage", f"{GATE_ROW_COVERAGE}({ROW_SELECTOR})"),
)

# ---- the EPISTEMIC rung: how a row is known HERE, which is a different question from its status --

DISCHARGE_COMPUTED = "COMPUTED"                       # enumerated by this drawer, exactly
DISCHARGE_DECLARED_INPUT = "DECLARED_INPUT"           # the caller supplied it; not decided here
DISCHARGE_MARKED_DESCENT_GATED = "MARKED_DESCENT_GATED"   # [A-9] §3; wave-4 item 3
DISCHARGE_FINITE_FUNCTOR_GATED = "FINITE_FUNCTOR_GATED"   # clause E; wave-4 item 4
DISCHARGE_WEAK_LAYER_GATED = "WEAK_LAYER_GATED"           # clause G; wave-4 item 5
DISCHARGE_X1_ENGINE = "X1_ENGINE"                         # the iterated law
DISCHARGES: Tuple[str, ...] = (
    DISCHARGE_COMPUTED, DISCHARGE_DECLARED_INPUT, DISCHARGE_MARKED_DESCENT_GATED,
    DISCHARGE_FINITE_FUNCTOR_GATED, DISCHARGE_WEAK_LAYER_GATED, DISCHARGE_X1_ENGINE,
)
# The discharges that may NOT carry a computed verdict out of this drawer (the phantom-green class,
# `full_site_control`'s split reused at the wave-4 frontier).
GATED_DISCHARGES: FrozenSet[str] = frozenset({
    DISCHARGE_MARKED_DESCENT_GATED, DISCHARGE_FINITE_FUNCTOR_GATED, DISCHARGE_WEAK_LAYER_GATED,
    DISCHARGE_X1_ENGINE,
})

# The statement statuses: what [B-50] claims, as against how this drawer knows it.
STATUS_EXECUTED = "EXECUTED"          # the statement is computed here, in full, at the ledger grain
STATUS_SHADOW = "DISCRETE_SHADOW"     # a strictly weaker discrete reading is computed; see the row
STATUS_TYPED_GATED = "TYPED_GATED"    # named, typed, never computed and never implied
STATUSES: Tuple[str, ...] = (STATUS_EXECUTED, STATUS_SHADOW, STATUS_TYPED_GATED)

# THE STATEMENT-NUMBER COLLISION CENSUS, as a declared roster (ledger cycle 25(g); measured at build
# time over both notes at the digests pinned in this module's header, by enumerating every numbered
# statement heading in each). Carried HERE rather than recomputed in the gate: a gate must run
# against this repository alone, and the sibling repository is read-only and not a dependency.
# Each row is `(shared label, [B-50]'s statement, [A-9]'s statement)`.
STATEMENT_COLLISIONS: Tuple[Tuple[str, str, str], ...] = (
    ("2.1", "[B-50] Lemma 2.1 dependent totalization",
     "[A-9] Theorem 2.1 homotopy-fixed-point transitivity"),
    ("4.1", "[B-50] Theorem 4.1 five-row structural return",
     "[A-9] Theorem 4.1 exact cover-return theorem"),
    ("5.1", "[B-50] Theorem 5.1 exact cover-return criterion",
     "[A-9] Theorem 5.1 effective finite-prefix packet-table descent"),
    ("8.1", "[B-50] Theorem 8.1 iterated homotopy fixed points",
     "[A-9] Theorem 8.1 finite semialgebraic descent loci"),
)


def theorem_number_collisions() -> Tuple[str, ...]:
    """The shared labels where BOTH sides are a Theorem — the cycle-25(g) census read exactly. A
    Lemma and a Theorem sharing 2.1 is a label collision, not a theorem-number collision, which is
    why the roster carries four rows and this returns three."""
    return tuple(label for label, b50, a9 in STATEMENT_COLLISIONS
                 if " Theorem " in f" {b50} " and " Theorem " in f" {a9} ")


def in_scope_collisions() -> Tuple[str, ...]:
    """The collisions this drawer's own §3-§6 scope EXECUTES. Both of them — [B-50] (4.1) and
    [B-50] (5.1) — and their [A-9] partners are near-antonyms of them, which is the sharpest
    available argument for the tag convention being binding rather than decorative."""
    executed = {row.citation for row in statement_ledger() if row.status != STATUS_TYPED_GATED}
    return tuple(label for label, _b50, _a9 in STATEMENT_COLLISIONS
                 if any(f"({label})" in citation for citation in executed))


# The corrections and non-joins this drawer is required to carry (intake §8 row 50's TRUED rider;
# ledger cycle 25(f)). A row here is a NAMED REFUSAL TO IDENTIFY, with its reason.
NON_JOINS: Tuple[Tuple[str, str, str], ...] = (
    (f"{GATE_PACKET_BECK_CHEVALLEY} [B-50] (3.3)", "span_coherence.bc_criterion",
     "bc_criterion tests TRUTH-LEVEL saturation agreement and comes from a different note; (3.3)'s "
     "gate is STRONG COMPLETE-PACKET Beck-Chevalley. [A-9] nonclaim 12 and [B-50] section 5 both "
     "deny the identification. The charter row's claim that the BC half was already paid is a "
     "measured MIS-SCOPE, corrected at ledger cycle 25."),
    ("[B-50] section 1.2 marking", "operation_closure.marked_pullback",
     "marked_pullback is the zero-extended LINEAR pullback on k^K vectors; [B-50]'s marking is a "
     "coherent Type-valued functor on the selector transport; [A-9] section 5.1 item 2 is a packet "
     "CELL. Three grains, no two the same object. The build-time comparison the intake section 4 "
     "row declared OWED is discharged by this row."),
)


# ---- the META-LEVEL rung: malformed presentations, declined --------------------------------------

class EmptyDatumRefusal(EmptyPresentationRefusal):
    """A return datum was presented with NO gate verdicts. [B-50] (3.3) is a FIXED twenty-element
    roster, so an empty verdict family is the ABSENCE of a presentation rather than a small instance
    of one, and every predicate this drawer reports would be vacuously satisfied on it —
    `StructuralReady` most of all, since (3.5) reads readiness off an empty failure set. Unlike
    `guard_atoms`' empty predicate roster or `path_doctrine`'s free case, [B-50] has NO control whose
    content is the empty roster, so this refusal unplants nothing (§7.88 (i))."""
    code = "MARKED_RETURN_EMPTY_PRESENTATION"


class AdmissionDoctrineRefusal(AtlasRefusal):
    """The selected admission doctrine was absent, unknown, or plural. [B-50] §1.5 keeps proposition
    admission and certificate admission DISTINCT ("the doctrine not selected by D is
    NOT_APPLICABLE"), §12.6 nonclaims their interchangeability, and §3's nineteen-obligation count
    is arithmetic ON that choice: without a doctrine there is no applicable-gate roster to speak
    of."""
    code = "MARKED_RETURN_DOCTRINE"


class GateRosterRefusal(AtlasRefusal):
    """A gate-verdict family did not cover the applicable roster exactly: a missing gate, a repeated
    gate, a name outside [B-50] (3.3), or — the interesting one — a verdict supplied for the doctrine gate
    the datum did NOT select. Volunteering a verdict for an inapplicable obligation is not extra
    evidence; it is a claim about a gate [B-50] §1.5 says is NOT_APPLICABLE, and the nineteen-count
    would silently become twenty. Validated by name against the declared roster (§7.86)."""
    code = "MARKED_RETURN_GATE_ROSTER"


class SelectedRequestRefusal(AtlasRefusal):
    """A selected-request roster was malformed: a row outside [B-50] (4.4), a repeat, an order that
    is not the [B-50] (4.4)/(11.2) propagation order, or a witness family whose keys are not the declared
    requests. The order is load-bearing — §4.1's blocking law is stated along it ("a later request
    blocked by an earlier failed return"), so an unordered roster has no later."""
    code = "MARKED_RETURN_SELECTED_REQUEST"


class VacuousLedgerRefusal(AtlasRefusal):
    """An evaluated ledger was requested for a datum that DECLARED NO selected requests, without the
    explicit `allow_no_requests=True`. §6 control 1's evaluated ledger is empty because three
    explicitly declared requests were all witnessed; a no-request datum's ledger is empty because
    nothing was asked. A consumer that cannot tell those apart has the §7.80 vacuous positive.

    The case is REACHABLE, by `allow_no_requests=True` and only so, because §6 controls 5 and 6 ("no
    additional selected claim") are the note's OWN vacuous-case controls — refusing outright would
    unplant them (§7.88 (iv)). The resulting report carries `vacuous=True` and
    `declared_requests=0`."""
    code = "MARKED_RETURN_VACUOUS_LEDGER"


class CertificatePackageRefusal(AtlasRefusal):
    """A certificate field was named outside [B-50] §4's six stored fields, or a package was
    presented that stores a PROJECTION as an independent field. The note's own reason: "copying them
    into independent certificate fields would permit mutually inconsistent return data" — so the
    duplicating shape is refused by type here rather than admitted and then checked."""
    code = "MARKED_RETURN_CERTIFICATE_PACKAGE"


class TotalShapeRefusal(AtlasRefusal):
    """A [B-50] (4.3) iterated-total presentation was not a well-formed finite nested family of the
    five-row depth, or carried a negative fiber cardinality. The discrete shadow is only meaningful
    on a shape that nests in the (3.1) row order."""
    code = "MARKED_RETURN_TOTAL_SHAPE"


class GatedStatementRefusal(AtlasRefusal):
    """A computed verdict was requested for a [B-50] statement this drawer types GATED — the marked
    descent predicate ([A-9] §3, wave-4 item 3), the groupoid-level (4.2)/(2.1) equivalence (clause
    E, wave-4 item 4), or anything from §7 onward (clause G, wave-4 item 5; X1's iterated law). The
    statement is NAMED and TYPED in `statement_ledger()`, never silently dropped and never answered.
    A positive verdict on a gated discharge is the phantom green this family exists to prevent."""
    code = "MARKED_RETURN_GATED_STATEMENT"


# ---- the INTEGRITY rung: this drawer's own certified identities ----------------------------------

class MarkedReturnIntegrityError(AtlasIntegrityError):
    """An identity this drawer asserts ABOUT ITS OWN OUTPUT failed on well-formed input: the roster
    cardinalities, the [B-50] (5.1)/(4.1) partition of (3.3), the certificate projection's totality,
    the completeness of the failure SET (no first-failure short circuit), the two directions of
    Theorem [B-50] (4.1), the NOT_APPLICABLE-not-GREEN law, the two routes to the discrete total, or
    a §6 control's recomputed ledgers against the note's printed ones."""
    code = "MARKED_RETURN_INTEGRITY"


# ---- roster machinery (§7.86: every by-name lookup validates against its declared roster) --------

def _require_declared(value: Any, roster: Sequence[Any], role: str,
                      exc_class: type = GateRosterRefusal) -> None:
    if value not in roster:
        raise exc_class(f"{role} {value!r} is not in the declared roster {list(roster)}",
                        offered=value, roster=tuple(roster), role=role)


def gate_name(family: str, index: Optional[str] = None) -> str:
    """One [B-50] (3.3) gate name. An indexed family REQUIRES its index and a nullary family REFUSES
    one — the arity is part of the roster, not a convenience."""
    table = dict(GATE_FAMILIES)
    _require_declared(family, tuple(table), "gate family")
    indices = table[family]
    if indices and index is None:
        raise GateRosterRefusal(
            f"gate family {family!r} is indexed by {list(indices)} and needs an index",
            family=family, indices=indices)
    if not indices and index is not None:
        raise GateRosterRefusal(
            f"gate family {family!r} is nullary and takes no index (got {index!r})",
            family=family, offered_index=index)
    if index is None:
        return family
    _require_declared(index, indices, f"index of {family}")
    return f"{family}({index})"


def _generate_gate_roster() -> Tuple[str, ...]:
    names: List[str] = []
    for family, indices in GATE_FAMILIES:
        if indices:
            names.extend(gate_name(family, i) for i in indices)
        else:
            names.append(gate_name(family))
    return tuple(names)


def gate_roster() -> Tuple[str, ...]:
    """[B-50] (3.3)'s twenty named gates, GENERATED from the family table in the note's display
    order. "There are twenty named gates" is therefore a computation here.

    Generated ONCE at import and returned as the same immutable tuple thereafter: the roster is a
    declared constant of the note, the generation is the check that this drawer builds it from
    [B-50] (3.3)'s families rather than transcribing it, and the sweeps below call this thousands of
    times."""
    return _GATE_ROSTER


def applicable_gates(doctrine: str) -> Tuple[str, ...]:
    """The nineteen structural obligations of a fully formed datum in the selected doctrine
    ([B-50] §3): the twenty-gate roster minus the OTHER doctrine's admission gate, which §1.5 types
    NOT_APPLICABLE."""
    _require_declared(doctrine, DOCTRINES, "admission doctrine", AdmissionDoctrineRefusal)
    return _APPLICABLE[doctrine]


def _generate_applicable(doctrine: str) -> Tuple[str, ...]:
    excluded = DOCTRINE_GATES[
        DOCTRINE_CERTIFICATE if doctrine == DOCTRINE_PROPOSITION else DOCTRINE_PROPOSITION]
    return tuple(g for g in _GATE_ROSTER if g != excluded)


_GATE_ROSTER: Tuple[str, ...] = _generate_gate_roster()
_APPLICABLE: Mapping[str, Tuple[str, ...]] = {d: _generate_applicable(d) for d in DOCTRINES}


def _require_roster_cardinalities(roster: Tuple[str, ...],
                                  per_doctrine: Mapping[str, Tuple[str, ...]]) -> None:
    """[B-50] §3: twenty named gates, nineteen applicable obligations, in EVERY doctrine."""
    require(len(roster) == len(set(roster)) == 20, MarkedReturnIntegrityError,
            "[B-50] section 3: the (3.3) roster has twenty distinct named gates",
            "the generated roster does not have twenty distinct names",
            generated=len(roster), distinct=len(set(roster)))
    for doctrine, gates in sorted(per_doctrine.items()):
        require(len(gates) == len(set(gates)) == 19, MarkedReturnIntegrityError,
                "[B-50] section 3: a fully formed datum has nineteen applicable obligations",
                f"doctrine {doctrine} yielded a different applicable count",
                doctrine=doctrine, applicable=len(gates))
        require(set(gates) <= set(roster), MarkedReturnIntegrityError,
                "[B-50] section 3: applicable gates are a subfamily of the (3.3) roster",
                f"doctrine {doctrine} named a gate outside the roster",
                doctrine=doctrine, stray=tuple(sorted(set(gates) - set(roster))))


# ---- the datum ([B-50] §1's raw return datum D, at the ledger grain) ------------------------------

@dataclass(frozen=True)
class ReturnDatum:
    """A formed [B-50] datum AT THE LEDGER GRAIN. The mathematical D of §1 carries five groupoid
    rows; what §§3-6 quantify over is the family of per-gate verdicts those rows induce, plus the
    declared selected requests of §4.1. This dataclass is exactly that family and nothing more —
    the DECLARED REDUCT in one type.

    `gate_verdicts` and `request_witnesses` are ordered tuples of pairs, not mappings: the drawer
    never iterates an unordered container into a result, and the datum stays hashable."""
    label: str
    doctrine: str
    gate_verdicts: Tuple[Tuple[str, bool], ...]
    requests: Tuple[str, ...]
    request_witnesses: Tuple[Tuple[str, bool], ...]

    def verdict_of(self, gate: str) -> bool:
        table = dict(self.gate_verdicts)
        _require_declared(gate, tuple(table), "gate verdict lookup")
        return table[gate]

    def claimed_witness(self, request: str) -> bool:
        """What the CALLER claims for a request. §4.1's blocking law can override this to
        NOT_APPLICABLE; the claim stays readable so the override is never silent."""
        table = dict(self.request_witnesses)
        _require_declared(request, tuple(table), "request witness lookup", SelectedRequestRefusal)
        return table[request]


def validate_datum(datum: ReturnDatum) -> None:
    """Every guard [B-50] §§3-4.1 makes available, as explicit raises. Called by every public entry
    that consumes a datum, so no read of a malformed presentation is possible."""
    if not isinstance(datum.label, str) or not datum.label:
        raise GateRosterRefusal("a return datum needs a nonempty label", label=datum.label)
    _require_declared(datum.doctrine, DOCTRINES, "admission doctrine", AdmissionDoctrineRefusal)
    if not datum.gate_verdicts:
        raise EmptyDatumRefusal(
            "a return datum was presented with no gate verdicts; [B-50] (3.3) is a fixed twenty-element "
            "roster and an empty verdict family is the absence of a presentation",
            label=datum.label, doctrine=datum.doctrine)
    offered = tuple(name for name, _ in datum.gate_verdicts)
    if len(set(offered)) != len(offered):
        repeats = tuple(sorted({n for n in offered if offered.count(n) > 1}))
        raise GateRosterRefusal(f"gate verdicts repeat {list(repeats)}", repeats=repeats,
                                label=datum.label)
    for _, value in datum.gate_verdicts:
        if not isinstance(value, bool):
            raise GateRosterRefusal(
                "a gate verdict must be a bool; [B-50] (3.4) is a set of FAILED gates, not a score",
                label=datum.label, offered_type=type(value).__name__)
    expected = applicable_gates(datum.doctrine)
    missing = tuple(g for g in expected if g not in set(offered))
    stray = tuple(g for g in offered if g not in set(expected))
    if missing or stray:
        inapplicable = tuple(g for g in stray if g in set(gate_roster()))
        raise GateRosterRefusal(
            f"the verdict family does not cover the {len(expected)} applicable gates of doctrine "
            f"{datum.doctrine} exactly: {len(missing)} missing, {len(stray)} stray "
            f"({len(inapplicable)} of them the other doctrine's NOT_APPLICABLE gate)",
            label=datum.label, doctrine=datum.doctrine, missing=missing, stray=stray,
            inapplicable_offered=inapplicable)
    for request in datum.requests:
        _require_declared(request, SELECTED_ROWS, "selected request", SelectedRequestRefusal)
    if len(set(datum.requests)) != len(datum.requests):
        raise SelectedRequestRefusal("a selected request was declared twice",
                                     label=datum.label, requests=datum.requests)
    ordered = tuple(r for r in SELECTED_ROWS if r in set(datum.requests))
    if datum.requests != ordered:
        raise SelectedRequestRefusal(
            "selected requests must be declared in the [B-50] (4.4)/(11.2) propagation order "
            f"{list(SELECTED_ROWS)}; section 4.1's blocking law is stated along it",
            label=datum.label, offered=datum.requests, required=ordered)
    witness_keys = tuple(name for name, _ in datum.request_witnesses)
    if len(set(witness_keys)) != len(witness_keys) or set(witness_keys) != set(datum.requests):
        raise SelectedRequestRefusal(
            "the request-witness family must have exactly the declared requests as keys, once each",
            label=datum.label, requests=datum.requests, witness_keys=witness_keys)
    for _, value in datum.request_witnesses:
        if not isinstance(value, bool):
            raise SelectedRequestRefusal("a request witness claim must be a bool",
                                         label=datum.label, offered_type=type(value).__name__)


def make_datum(label: str, doctrine: str, *, failing: Iterable[str] = (),
               requests: Iterable[str] = (), missing_witnesses: Iterable[str] = ()) -> ReturnDatum:
    """Build a validated datum by naming ONLY what fails — the complement is all-holds. Every gate
    named in `failing`, every declared request, and every request named in `missing_witnesses` is
    validated against its declared roster, so a typo is a refusal rather than a silently benign
    datum. `requests` is canonicalized into the [B-50] (4.4) propagation order AFTER membership is
    checked: normalizing an order is a convenience, normalizing away an unrecognized NAME would
    hand the caller a datum that quietly declared nothing."""
    gates = applicable_gates(doctrine)
    failing = tuple(failing)
    for g in failing:
        _require_declared(g, gates, "failing gate")
    requests = tuple(requests)
    for r in requests:
        _require_declared(r, SELECTED_ROWS, "selected request", SelectedRequestRefusal)
    if len(set(requests)) != len(requests):
        raise SelectedRequestRefusal("a selected request was declared twice",
                                     label=label, requests=requests)
    missing_witnesses = tuple(missing_witnesses)
    for r in missing_witnesses:
        _require_declared(r, requests, "missing-witness request", SelectedRequestRefusal)
    datum = ReturnDatum(
        label=label,
        doctrine=doctrine,
        gate_verdicts=tuple((g, g not in set(failing)) for g in gates),
        requests=tuple(r for r in SELECTED_ROWS if r in set(requests)),
        request_witnesses=tuple((r, r not in set(missing_witnesses))
                                for r in SELECTED_ROWS if r in set(requests)),
    )
    validate_datum(datum)
    return datum


# ---- [B-50] (3.4)/(3.5): the failure SET and structural readiness --------------------------------

def failed_gates(datum: ReturnDatum) -> Tuple[str, ...]:
    """[B-50] (3.4). EVERY applicable gate that fails, in (3.3) roster order — never the first one.
    The note's own sentence is the specification: "The failure object is a set, not a privileged
    first failing row. Independent obstructions can occur simultaneously." A short-circuiting
    implementation would agree with this one on every single-defect datum and disagree on §6's
    control 5, which is precisely why that control exists."""
    validate_datum(datum)
    failures = tuple(g for g in applicable_gates(datum.doctrine) if not datum.verdict_of(g))
    _require_failure_set_complete(datum, failures)
    return failures


def _require_failure_set_complete(datum: ReturnDatum, failures: Tuple[str, ...]) -> None:
    """The set semantics, recomputed by an independent scan over the datum's own verdict pairs."""
    independent = tuple(sorted(name for name, holds in datum.gate_verdicts if not holds))
    require(tuple(sorted(failures)) == independent, MarkedReturnIntegrityError,
            "[B-50] (3.4): FailedGates is the SET of all failing applicable gates, not a first "
            "failing row",
            "the roster-ordered scan and an independent scan of the verdict pairs disagree",
            roster_scan=tuple(sorted(failures)), independent_scan=independent, label=datum.label)


def structural_ready(datum: ReturnDatum) -> bool:
    """[B-50] (3.5): StructuralReady(D) <=> FailedGates(D) = empty. The COMPUTED-empty failure set
    is a VALUE and the definition of readiness — never a refusal (§7.88 (ii))."""
    return failed_gates(datum) == ()


# ---- [B-50] Theorem (4.1): the five-row structural return ----------------------------------------

def _supplied_item_gates() -> Tuple[Tuple[str, Tuple[str, ...]], ...]:
    """The ten supplied items of [B-50] §4 against the (3.3) gates each one supplies. Read directly
    off the note's list; item 5 is doctrine-plural because "in the selected doctrine" names whichever
    admission gate is applicable."""
    return (
        (SUPPLIED_ITEMS[0], (gate_name(GATE_ROW_RETURN, ROW_SELECTOR),)),
        (SUPPLIED_ITEMS[1], (GATE_MARKING_FUBINI, gate_name(GATE_ROW_RETURN, ROW_MARKED))),
        (SUPPLIED_ITEMS[2], (gate_name(GATE_ROW_RETURN, ROW_PACKET), GATE_PACKET_CROSS_LAWS)),
        (SUPPLIED_ITEMS[3], (gate_name(GATE_ROW_RETURN, ROW_REALIZATION),)),
        (SUPPLIED_ITEMS[4], (gate_name(GATE_ROW_RETURN, ROW_ADMISSION),
                             GATE_PROPOSITION_ADMISSION, GATE_CERTIFICATE_ADMISSION)),
        (SUPPLIED_ITEMS[5], (GATE_PACKET_BECK_CHEVALLEY,)),
        (SUPPLIED_ITEMS[6], tuple(gate_name(GATE_EXTENSION_PULLBACK, e) for e in EXT_ROWS)),
        (SUPPLIED_ITEMS[7], tuple(gate_name(GATE_INCIDENCE, e) for e in EXT_ROWS)),
        (SUPPLIED_ITEMS[8], (GATE_WITNESS_LIFTING,)),
        (SUPPLIED_ITEMS[9], tuple(gate_name(GATE_ROW_COVERAGE, r) for r in ROWS)),
    )


def supplied_item_gates(item: str) -> Tuple[str, ...]:
    """The [B-50] (3.3) gates one of the ten supplied items covers."""
    table = dict(_supplied_item_gates())
    _require_declared(item, SUPPLIED_ITEMS, "supplied item", CertificatePackageRefusal)
    return table[item]


def _certificate_field_map() -> Mapping[str, str]:
    """THE PROJECTION MAP: each of the twenty gates against the ONE of six stored fields that
    discharges it. Read off [B-50] §4's minimal-package list, whose clauses are explicit about which
    gates ride which field ("including both marking-Fubini equivalences and both `extensionPullback`
    comparison 2-cells"; "admission incidence over the realization-incidence family determined by
    that same packet certificate"), and about the two gates that are PROJECTIONS of field 4 rather
    than fields of their own: realization incidence and witness lifting."""
    table: Dict[str, str] = {}
    for row in ROWS:
        table[gate_name(GATE_ROW_RETURN, row)] = CERT_ROW_BUNDLE
        table[gate_name(GATE_ROW_COVERAGE, row)] = CERT_ROW_COVERAGE
    table[GATE_MARKING_FUBINI] = CERT_ROW_BUNDLE
    for ext in EXT_ROWS:
        table[gate_name(GATE_EXTENSION_PULLBACK, ext)] = CERT_ROW_BUNDLE
    table[GATE_PACKET_CROSS_LAWS] = CERT_PACKET_CROSS_LAWS
    table[GATE_PROPOSITION_ADMISSION] = CERT_ADMISSION_WITNESS
    table[GATE_CERTIFICATE_ADMISSION] = CERT_ADMISSION_WITNESS
    table[GATE_PACKET_BECK_CHEVALLEY] = CERT_PACKET_BC
    table[gate_name(GATE_INCIDENCE, ROW_REALIZATION)] = CERT_PACKET_BC     # a PROJECTION
    table[GATE_WITNESS_LIFTING] = CERT_PACKET_BC                           # a PROJECTION
    table[gate_name(GATE_INCIDENCE, ROW_ADMISSION)] = CERT_ADMISSION_INCIDENCE
    _require_projection_total(table)
    return table


def _require_projection_total(table: Mapping[str, str]) -> None:
    """[B-50] §4: the six stored fields discharge every gate, each gate through exactly one field,
    and no field is idle."""
    roster = gate_roster()
    require(set(table) == set(roster), MarkedReturnIntegrityError,
            "[B-50] section 4: the certificate projection is TOTAL on the (3.3) roster",
            "the projection map's domain is not the twenty-gate roster",
            missing=tuple(sorted(set(roster) - set(table))),
            stray=tuple(sorted(set(table) - set(roster))))
    require(set(table.values()) == set(CERTIFICATE_FIELDS), MarkedReturnIntegrityError,
            "[B-50] section 4: every one of the six stored fields discharges at least one gate",
            "a stored field is idle or an unknown field was named",
            idle=tuple(sorted(set(CERTIFICATE_FIELDS) - set(table.values()))),
            unknown=tuple(sorted(set(table.values()) - set(CERTIFICATE_FIELDS))))


def certificate_field_of(gate: str) -> str:
    """The one stored field that discharges a gate."""
    table = _certificate_field_map()
    _require_declared(gate, gate_roster(), "gate")
    return table[gate]


def projected_gates(field: str) -> Tuple[str, ...]:
    """The gates a stored field discharges, in roster order."""
    _require_declared(field, CERTIFICATE_FIELDS, "certificate field", CertificatePackageRefusal)
    table = _certificate_field_map()
    return tuple(g for g in gate_roster() if table[g] == field)


def derived_only_gates() -> Tuple[str, ...]:
    """The two gates [B-50] §4 names as PROJECTIONS of the one strong packet Beck-Chevalley witness
    rather than fields of their own: "Realization incidence and witness lifting are projections of
    the one strong packet Beck-Chevalley witness in this selected doctrine. They remain separate
    diagnostic gates, but copying them into independent certificate fields would permit mutually
    inconsistent return data.\""""
    return tuple(g for g in projected_gates(CERT_PACKET_BC) if g != GATE_PACKET_BECK_CHEVALLEY)


def package_assignments(independent_fields: bool) -> Tuple[Tuple[bool, ...], ...]:
    """The assignments to the three coordinates that ride field 4 — `packetBeckChevalley` and its two
    projections — that each package SHAPE can express. Stored SHARED they are ONE boolean read three
    ways, so only the two constant assignments are expressible. Stored as INDEPENDENT fields they are
    three booleans and all eight are."""
    shared = projected_gates(CERT_PACKET_BC)
    if independent_fields:
        return tuple(itertools.product((False, True), repeat=len(shared)))
    return tuple((value,) * len(shared) for value in (False, True))


def package_inconsistencies(independent_fields: bool) -> int:
    """THE COST OF DUPLICATION, counted exactly. An assignment is INCONSISTENT when the three
    coordinates do not agree — a certificate that simultaneously witnesses and denies the same
    Beck-Chevalley content, which is the "mutually inconsistent return data" [B-50] §4 refuses.
    Enumerated over `package_assignments`, not asserted: the shared shape admits ZERO and the
    duplicating shape admits six of its eight."""
    return sum(1 for assignment in package_assignments(independent_fields)
               if len(set(assignment)) != 1)


@dataclass(frozen=True)
class ReturnCertificate:
    """[B-50] §4's MINIMAL NONDUPLICATING PACKAGE: six stored fields, each carrying the applicable
    gates it discharges. The ten supplied items are read OUT of it by projection, never stored."""
    datum_label: str
    doctrine: str
    fields: Tuple[Tuple[str, Tuple[str, ...]], ...]

    def stored_field_count(self) -> int:
        return len(self.fields)

    def gates_of(self, field: str) -> Tuple[str, ...]:
        table = dict(self.fields)
        _require_declared(field, tuple(table), "certificate field", CertificatePackageRefusal)
        return table[field]


def certificate(datum: ReturnDatum) -> Optional[ReturnCertificate]:
    """Theorem [B-50] (4.1), left to right: a complete descent certificate exactly when
    StructuralReady(D). Returns `None` when it does not exist — Cert(D) = empty is the note's own
    right-hand side and a COMPUTED-empty object is a VALUE, never a raise (§7.88 (iii))."""
    if not structural_ready(datum):
        return None
    applicable = set(applicable_gates(datum.doctrine))
    table = _certificate_field_map()
    fields = tuple(
        (field, tuple(g for g in gate_roster() if table[g] == field and g in applicable))
        for field in CERTIFICATE_FIELDS)
    cert = ReturnCertificate(datum_label=datum.label, doctrine=datum.doctrine, fields=fields)
    _require_certificate_equivalence(datum, cert)
    return cert


def projections(cert: ReturnCertificate) -> Tuple[Tuple[str, bool], ...]:
    """Theorem [B-50] (4.1), right to left: "projecting a certificate exposes every applicable gate
    witness, hence empties (3.4)". Every applicable gate, each read off the one field that stores
    it."""
    exposed: List[Tuple[str, bool]] = []
    for _field, gates in cert.fields:
        for gate in gates:
            exposed.append((gate, True))
    return tuple(sorted(exposed, key=lambda pair: gate_roster().index(pair[0])))


def _require_certificate_equivalence(datum: ReturnDatum, cert: ReturnCertificate) -> None:
    """Theorem [B-50] (4.1) in BOTH directions on one object: the certificate exists only on an
    empty failure set, and projecting it exposes exactly the applicable roster with no gap."""
    exposed = tuple(g for g, _ in projections(cert))
    applicable = applicable_gates(datum.doctrine)
    require(exposed == applicable, MarkedReturnIntegrityError,
            "[B-50] Theorem (4.1): projecting a certificate exposes EVERY applicable gate witness",
            "the projection does not reproduce the applicable roster",
            exposed=exposed, applicable=applicable, label=datum.label)
    require(all(holds for _, holds in projections(cert)), MarkedReturnIntegrityError,
            "[B-50] Theorem (4.1): a certificate's projections empty (3.4)",
            "a projected witness reads false on a formed certificate", label=datum.label)
    require(cert.stored_field_count() == len(CERTIFICATE_FIELDS), MarkedReturnIntegrityError,
            "[B-50] section 4: the minimal package stores SIX fields, not ten copies",
            "the certificate stored a different number of fields",
            stored=cert.stored_field_count(), label=datum.label)


def partition_refinement() -> Tuple[int, int, int]:
    """A MEASUREMENT, not a claim of the note. The [B-50] (3.3) roster carries three total partitions —
    by supplied item (ten classes), by stored certificate field (six), and by Theorem [B-50] (5.1)'s
    carrier boundary against Theorem [B-50] (4.1)'s hypotheses (two). Returns
    `(supplied_blocks, field_blocks, common_refinement_blocks)`. The first two CROSS rather than
    nest — supplied item 3 puts `rowReturnEffectivity(packet)` and `packetCrossLaws` in one class
    while the stored package splits them across fields 1 and 2 — which is the executable content of
    the note's distinction between what a certificate SUPPLIES and what it STORES."""
    roster = gate_roster()
    supplied = {g: item for item, gates in _supplied_item_gates() for g in gates}
    fields = _certificate_field_map()
    common = {(supplied[g], fields[g]) for g in roster}
    return (len({supplied[g] for g in roster}), len({fields[g] for g in roster}), len(common))


# ---- [B-50] (4.2)/(4.3): the iterated total, at the discrete grain only ---------------------------

def validate_total_shape(tree: Any, depth: int = 0, path: str = "root") -> None:
    """A [B-50] (4.3) presentation at the DISCRETE grain: a finite family nesting in the (3.1) row
    order, the leaves being admission-fiber cardinalities. Depth 0 is the selector row and depth 4
    the admission row, so an int must appear exactly at depth 4."""
    leaf_depth = len(ROWS) - 1
    if depth == leaf_depth:
        if not isinstance(tree, int) or isinstance(tree, bool) or tree < 0:
            raise TotalShapeRefusal(
                f"the {ROWS[-1]} row must present a nonnegative integer fiber cardinality at "
                f"{path}", path=path, offered=repr(tree))
        return
    if not isinstance(tree, tuple):
        raise TotalShapeRefusal(
            f"the {ROWS[depth]} row must present a tuple of {ROWS[depth + 1]} fibers at {path}",
            path=path, row=ROWS[depth], offered_type=type(tree).__name__)
    for i, child in enumerate(tree):
        validate_total_shape(child, depth + 1, f"{path}.{ROWS[depth]}[{i}]")


def _total_by_recursion(tree: Any, depth: int = 0) -> int:
    if depth == len(ROWS) - 1:
        return int(tree)
    return sum(_total_by_recursion(child, depth + 1) for child in tree)


def _total_by_paths(tree: Any) -> int:
    """The independent route: flatten to the list of root-to-leaf paths and add the leaves."""
    frontier: List[Any] = [tree]
    for _ in range(len(ROWS) - 1):
        nxt: List[Any] = []
        for node in frontier:
            nxt.extend(node)
        frontier = nxt
    return sum(int(leaf) for leaf in frontier)


def row_cardinalities(tree: Any) -> Tuple[int, ...]:
    """The number of objects each of the five [B-50] (3.1) rows contributes to the discrete shadow
    of [B-50] (4.3): selector objects, marks over them, packets, realizations, and finally the
    summed admission fibers."""
    validate_total_shape(tree)
    counts: List[int] = []
    frontier: List[Any] = [tree]
    for _ in range(len(ROWS) - 1):
        nxt: List[Any] = []
        for node in frontier:
            nxt.extend(node)
        counts.append(len(nxt))
        frontier = nxt
    counts.append(sum(int(leaf) for leaf in frontier))
    return tuple(counts)


def discrete_total(tree: Any) -> int:
    """THE DISCRETE SHADOW of [B-50] (4.3), by two independent routes.

    THIS IS NOT (4.2). (4.2) asserts an EQUIVALENCE of groupoids Tot_B(D) ~= Tot_Cech(q)(D), assembled
    by [B-50] Lemma (2.1)'s dependent totalization from row equivalences; deciding it wants the
    finite-functor + homotopy-fiber type (clause E, wave-4 item 4) and is typed
    `FINITE_FUNCTOR_GATED` in `statement_ledger()`. What is computed here is the cardinality of the
    iterated integral on DECLARED FINITE DISCRETE fibers. A cardinality is not an equivalence."""
    validate_total_shape(tree)
    by_recursion = _total_by_recursion(tree)
    by_paths = _total_by_paths(tree)
    require(by_recursion == by_paths, MarkedReturnIntegrityError,
            "[B-50] (4.3) discrete shadow: the nested sum and the path enumeration agree",
            "the two routes to the iterated total disagree",
            by_recursion=by_recursion, by_paths=by_paths)
    return by_recursion


# ---- [B-50] §4.1: the selected trajectory --------------------------------------------------------

@dataclass(frozen=True)
class SelectedRequestRow:
    """One selected row's typed status, with the caller's own claim kept visible beside it so §4.1's
    NOT_APPLICABLE override is never silent."""
    row: str
    declared: bool
    status: str
    claimed_witness: bool
    blocked_by: Optional[str]


@dataclass(frozen=True)
class SelectedLedgerReport:
    """[B-50] (4.5)'s selected trajectory as a typed report. `vacuous` and `declared_requests` are
    VISIBLE fields, not comments: an empty `ledger` means one thing when three requests were declared
    and all witnessed (§6 control 1) and a different thing when nothing was asked (§7.88 (iv))."""
    datum_label: str
    rows: Tuple[SelectedRequestRow, ...]
    ledger: Tuple[str, ...]
    declared_requests: int
    vacuous: bool
    ready: bool


def selected_ledger(datum: ReturnDatum, *, allow_no_requests: bool = False) -> SelectedLedgerReport:
    """[B-50] §4.1, (4.4)/(4.5). Only DECLARED requests are applicable; the trajectory is walked in
    the (4.4) order and, once a declared request has no witness, EVERY later declared request is
    `NOT_APPLICABLE` — "not GREEN" — whatever the caller claims for it. The evaluated ledger is
    exactly the requests that are applicable and missing."""
    validate_datum(datum)
    if not datum.requests and not allow_no_requests:
        raise VacuousLedgerRefusal(
            "an evaluated ledger was requested for a datum that declared NO selected requests; "
            "section 6 control 1's empty ledger comes from three declared requests all witnessed, "
            "and the two are different objects -- pass allow_no_requests=True for the note's own "
            "controls 5 and 6, which declare none",
            label=datum.label, declared_requests=0)
    rows: List[SelectedRequestRow] = []
    blocker: Optional[str] = None
    for row in SELECTED_ROWS:
        if row not in set(datum.requests):
            rows.append(SelectedRequestRow(row=row, declared=False,
                                           status=SELECTED_NOT_DECLARED,
                                           claimed_witness=False, blocked_by=None))
            continue
        claimed = datum.claimed_witness(row)
        if blocker is not None:
            rows.append(SelectedRequestRow(row=row, declared=True,
                                           status=SELECTED_NOT_APPLICABLE,
                                           claimed_witness=claimed, blocked_by=blocker))
            continue
        if claimed:
            rows.append(SelectedRequestRow(row=row, declared=True, status=SELECTED_WITNESSED,
                                           claimed_witness=True, blocked_by=None))
        else:
            rows.append(SelectedRequestRow(row=row, declared=True, status=SELECTED_MISSING,
                                           claimed_witness=False, blocked_by=None))
            blocker = row
    _require_no_phantom_selected(tuple(rows))
    ledger = tuple(r.row for r in rows if r.status == SELECTED_MISSING)
    report = SelectedLedgerReport(
        datum_label=datum.label, rows=tuple(rows), ledger=ledger,
        declared_requests=len(datum.requests), vacuous=not datum.requests,
        ready=not ledger)
    return report


def _require_no_phantom_selected(rows: Tuple[SelectedRequestRow, ...]) -> None:
    """[B-50] §4.1: "A later request blocked by an earlier failed return is NOT_APPLICABLE, not
    GREEN." A row that is blocked must never read WITNESSED even when the caller claimed a witness,
    and nothing after a blocker may read WITNESSED or MISSING."""
    seen_missing = False
    for row in rows:
        if row.status == SELECTED_WITNESSED:
            require(not seen_missing, MarkedReturnIntegrityError,
                    "[B-50] section 4.1: a request blocked by an earlier failed return is "
                    "NOT_APPLICABLE, not GREEN",
                    "a request after a missing return was typed WITNESSED",
                    row=row.row, blocked_by=row.blocked_by)
        if row.status == SELECTED_NOT_APPLICABLE:
            require(row.blocked_by is not None, MarkedReturnIntegrityError,
                    "[B-50] section 4.1: only a DECLARED request blocked by an earlier failed "
                    "return is NOT_APPLICABLE",
                    "a NOT_APPLICABLE row names no blocker", row=row.row)
        if row.status == SELECTED_MISSING:
            require(not seen_missing, MarkedReturnIntegrityError,
                    "[B-50] section 4.1: at most one request is MISSING; later ones are "
                    "NOT_APPLICABLE",
                    "two requests were typed MISSING in one trajectory", row=row.row)
            seen_missing = True


def selected_request_content(row: str) -> str:
    """What [B-50] §4.1's closing paragraph says a selected request ASKS FOR. Three distinct
    questions, and only the selector one is about descent data — which is why a structural
    equivalence discharges none of them."""
    _require_declared(row, SELECTED_ROWS, "selected request", SelectedRequestRefusal)
    return SELECTED_REQUEST_CONTENT[row]


def admission_row_shape(doctrine: str) -> str:
    """[B-50] (4.3): the shape of the admission row inside the iterated total, determined by the
    selected doctrine. The two are NOT interchangeable (§12 nonclaim 6), so this is a lookup against
    a declared roster rather than a default."""
    _require_declared(doctrine, DOCTRINES, "admission doctrine", AdmissionDoctrineRefusal)
    return ADMISSION_ROW_SHAPE[doctrine]


def selected_trajectory_ready(datum: ReturnDatum, *, allow_no_requests: bool = False) -> bool:
    """[B-50] (4.5): every APPLICABLE selected request has a witness."""
    return selected_ledger(datum, allow_no_requests=allow_no_requests).ready


def evaluated_ready(datum: ReturnDatum, *, allow_no_requests: bool = False) -> bool:
    """[B-50] (4.6): EvaluatedReady(D) <=> StructuralReady(D) AND SelectedTrajectoryReady(D). The
    conjunction is the whole point of §4.1 — "None follows from structural equivalence alone" — and
    §6's controls 2/3/4 are exactly the data where the left conjunct holds and the right does not."""
    return (structural_ready(datum)
            and selected_trajectory_ready(datum, allow_no_requests=allow_no_requests))


# ---- [B-50] Theorem (5.1): the carrier-changing return criterion ---------------------------------

def carrier_gates() -> Tuple[str, ...]:
    """The (3.3) gates named by Theorem [B-50] (5.1)'s seven typed conditions, in roster order."""
    named = {g for _, gates in CARRIER_CONDITIONS for g in gates}
    return tuple(g for g in gate_roster() if g in named)


def hypothesis_gates() -> Tuple[str, ...]:
    """The complement: Theorem [B-50] (4.1)'s "row-effectivity and cross-law hypotheses", under which
    (5.1)'s seven conditions are necessary and sufficient. Derived as the complement of the carrier
    boundary, not transcribed."""
    carrier = set(carrier_gates())
    return tuple(g for g in gate_roster() if g not in carrier)


def _require_carrier_partition(carrier: Tuple[str, ...], hypothesis: Tuple[str, ...]) -> None:
    """Theorem [B-50] (5.1) against Theorem [B-50] (4.1): the seven-condition boundary and the
    row-effectivity/cross-law hypotheses PARTITION the twenty-gate roster — disjoint and
    exhaustive."""
    roster = gate_roster()
    require(not (set(carrier) & set(hypothesis)), MarkedReturnIntegrityError,
            "[B-50] Theorems (5.1)/(4.1): the carrier boundary and the hypothesis family are "
            "disjoint",
            "a gate is named by both", overlap=tuple(sorted(set(carrier) & set(hypothesis))))
    require(set(carrier) | set(hypothesis) == set(roster), MarkedReturnIntegrityError,
            "[B-50] Theorems (5.1)/(4.1): together they exhaust the (3.3) roster",
            "a gate is named by neither",
            orphans=tuple(sorted(set(roster) - set(carrier) - set(hypothesis))))


def carrier_condition_gates(condition: str) -> Tuple[str, ...]:
    table = dict(CARRIER_CONDITIONS)
    _require_declared(condition, tuple(table), "carrier condition")
    return table[condition]


def carrier_return_ready(datum: ReturnDatum) -> bool:
    """Theorem [B-50] (5.1): the seven typed conditions are all present. This is the CARRIER-CHANGING
    half — §5 is explicit that q : U -> B "is a proarrow between carrier problems, not a same-base
    declaration extension", so the criterion is about the boundary, not about the rows."""
    validate_datum(datum)
    applicable = set(applicable_gates(datum.doctrine))
    return all(datum.verdict_of(g) for g in carrier_gates() if g in applicable)


def hypotheses_hold(datum: ReturnDatum) -> bool:
    """Theorem [B-50] (4.1)'s row-effectivity and cross-law hypotheses, under which (5.1) claims
    necessity AND sufficiency."""
    validate_datum(datum)
    applicable = set(applicable_gates(datum.doctrine))
    return all(datum.verdict_of(g) for g in hypothesis_gates() if g in applicable)


def carrier_criterion_sweep(doctrine: str = DOCTRINE_PROPOSITION) -> Dict[str, int]:
    """Theorem [B-50] (5.1) as an executable biconditional AT THE LEDGER GRAIN, verified EXHAUSTIVELY
    in the carrier coordinate.

    The theorem: "Under the row-effectivity and cross-law hypotheses of Theorem 4.1, these seven
    conditions are necessary and sufficient for the complete carrier-changing return certificate of
    this doctrine." Sweeping every one of the 2^11 subsets of the eleven carrier gates that may fail,
    crossed with the hypotheses holding or not (2 x 2048 = 4096 formed data), and counting:

      `on_hypotheses`    — the data where Theorem [B-50] (4.1)'s hypotheses hold; the theorem's domain
      `biconditional_on_hypotheses` — of those, the data where carrier readiness and structural
                           readiness coincide. The counts must be EQUAL, and the count is reported
                           rather than the ratio so a shrinking domain is visible.
      `necessity_instances` — data with at least one failed carrier gate where structural readiness
                           is false (necessity, by contraposition), counted over the whole sweep
      `sufficiency_off_hypotheses` — the data that show the hypotheses are NOT decorative: carrier
                           ready while structural ready is FALSE. Sufficiency is a claim ON the
                           hypotheses, and a theorem whose hypotheses cost nothing would report ZERO
                           here (napkin 20b: a bar that cannot fail on the null is vacuous). The
                           off-hypothesis rows are deliberately NOT counted as biconditional passes;
                           counting them would inflate the census with rows where the claim is
                           vacuous."""
    carrier = carrier_gates()
    hypothesis = tuple(g for g in hypothesis_gates() if g in set(applicable_gates(doctrine)))
    census = {"data": 0, "on_hypotheses": 0, "biconditional_on_hypotheses": 0,
              "necessity_instances": 0, "sufficiency_off_hypotheses": 0}
    for mask in range(1 << len(carrier)):
        failing_carrier = tuple(g for i, g in enumerate(carrier) if mask >> i & 1)
        for hyp_ok in (True, False):
            failing = failing_carrier + (() if hyp_ok else hypothesis)
            datum = make_datum(f"sweep/{mask}/{hyp_ok}", doctrine, failing=failing)
            carrier_ok = carrier_return_ready(datum)
            structural_ok = structural_ready(datum)
            census["data"] += 1
            if hyp_ok:
                census["on_hypotheses"] += 1
                if carrier_ok == structural_ok:
                    census["biconditional_on_hypotheses"] += 1
            if failing_carrier and not structural_ok:
                census["necessity_instances"] += 1
            if carrier_ok and not structural_ok:
                census["sufficiency_off_hypotheses"] += 1
    return census


def relocated_obstructions(datum: ReturnDatum) -> Tuple[str, ...]:
    """[B-50] (5.2): "When the criterion fails, the cover has not erased the obstruction. It has
    relocated the obstruction into one or more return gates." The relocation TARGETS, in roster
    order — the failed carrier gates. Empty exactly when the criterion holds, which is the sense in
    which §11 calls the obstruction conserved."""
    validate_datum(datum)
    applicable = set(applicable_gates(datum.doctrine))
    return tuple(g for g in carrier_gates() if g in applicable and not datum.verdict_of(g))


@dataclass(frozen=True)
class SubgateWitness:
    """One refutation of [B-50] §12 nonclaim 8, at the ledger grain: the cartesian thread comparison
    present while a named consequent is absent."""
    consequent: str
    consequent_gate: str
    cartesian_thread: bool
    consequent_holds: bool


def subgate_direction() -> Tuple[bool, bool]:
    """[B-50] §5: the cartesian thread comparison "is an exact SUBGATE of strong packet
    Beck-Chevalley". Returns `(parent_implies_subgate, subgate_implies_parent)` = `(True, False)`.
    A subgate is a proper PART of its parent: the parent holding carries it, and it holding is not
    the parent. `packetBeckChevalley` is never read off a thread comparison here."""
    return (True, False)


def subgate_nonimplication_witnesses() -> Tuple[SubgateWitness, ...]:
    """[B-50] §5's five named nonimplications, each as a datum-level witness: "It does not alone
    imply either extension comparison, packet attachment compatibility, witness lifting, admission
    incidence, or coverage." Executed as NEGATIONS — the nonclaim is refuted by exhibition, not
    restated as prose."""
    return tuple(
        SubgateWitness(consequent=name, consequent_gate=gate, cartesian_thread=True,
                       consequent_holds=False)
        for name, gate in SUBGATE_NONIMPLICATIONS)


def subgate_witness_datum(witness: SubgateWitness, doctrine: str = DOCTRINE_PROPOSITION
                          ) -> ReturnDatum:
    """The witness as a formed datum: every gate holds except the named consequent. The cartesian
    thread comparison is satisfied throughout (it is a part of `packetBeckChevalley`, which holds),
    so the datum exhibits exactly "thread present, consequent absent"."""
    return make_datum(f"subgate/{witness.consequent}", doctrine,
                      failing=(witness.consequent_gate,))


# ---- [B-50] §6: the six Unit 10 permanent controls -----------------------------------------------

@dataclass(frozen=True)
class PermanentControl:
    """One row of [B-50] §6's control table, with the note's PRINTED structural and evaluated
    ledgers stored beside the datum that must reproduce them. The anchors are note-tagged; control 6
    carries the resolution of the section's one bare numeral."""
    index: int
    name: str
    datum: ReturnDatum
    expected_structural: Tuple[str, ...]
    expected_evaluated: Tuple[str, ...]
    anchor: str
    condition: str
    allow_no_requests: bool


def permanent_controls(doctrine: str = DOCTRINE_PROPOSITION) -> Tuple[PermanentControl, ...]:
    """[B-50] §6's six controls, which "separate structural failure from failure of a selected
    trajectory".

    THE DOCTRINE IS A DECLARED READING, and it is measured rather than assumed: §6 does not say which
    admission doctrine its controls select, so `permanent_controls` is parameterized and
    `control_ledgers` returns the same two ledgers for both doctrines on all six rows — the choice
    is invariant, which is why defaulting to one is honest.

    THE REQUEST ROSTER IS ALSO A DECLARED READING for controls 1-4, supported by the note's own
    phrasing: control 1 says "empty for explicitly declared selector, realization, and admission
    requests", control 2 says "admission request not applicable" and control 4 "later requests not
    applicable" — all three phrases presuppose all three requests declared. The review of record's
    §4 item 1 says it outright, as the second source: "the terminal control is GREEN only after all
    three selected requests are explicitly declared." Controls 5 and 6 say "no additional selected
    claim" and declare none, which is the vacuous case, taken BY NAME."""
    xp_real = gate_name(GATE_EXTENSION_PULLBACK, ROW_REALIZATION)
    all_requests = SELECTED_ROWS
    return (
        PermanentControl(
            index=1, name="terminal cover GREEN",
            datum=make_datum("control-1/terminal-cover-green", doctrine, requests=all_requests),
            expected_structural=(), expected_evaluated=(),
            anchor="[A-9] section 7.1",
            condition="all nineteen applicable gates hold; all three selected requests declared and "
                      "witnessed",
            allow_no_requests=False),
        PermanentControl(
            index=2, name="packet returns, selected realization does not",
            datum=make_datum("control-2/realization-missing", doctrine, requests=all_requests,
                             missing_witnesses=(ROW_REALIZATION,)),
            expected_structural=(), expected_evaluated=(ROW_REALIZATION,),
            anchor="[A-9] section 7.7 with [B-63] section 7.5",
            condition="structural ledger empty; the admission request is NOT_APPLICABLE behind the "
                      "missing realization return, never GREEN",
            allow_no_requests=False),
        PermanentControl(
            index=3, name="realization returns, selected admission does not",
            datum=make_datum("control-3/admission-missing", doctrine, requests=all_requests,
                             missing_witnesses=(ROW_ADMISSION,)),
            expected_structural=(), expected_evaluated=(ROW_ADMISSION,),
            anchor="[B-63] section 7.6",
            condition="structural ledger empty; the last selected row is the only failure",
            allow_no_requests=False),
        PermanentControl(
            index=4, name="local selector has no compatible global descent",
            datum=make_datum("control-4/selector-missing", doctrine, requests=all_requests,
                             missing_witnesses=(ROW_SELECTOR,)),
            expected_structural=(), expected_evaluated=(ROW_SELECTOR,),
            anchor="[A-9] section 7.2",
            condition="structural ledger empty; BOTH later requests NOT_APPLICABLE behind the "
                      "missing selector",
            allow_no_requests=False),
        PermanentControl(
            index=5, name="no realization comparison 2-cell and one missing packet thread",
            datum=make_datum("control-5/two-independent-failures", doctrine,
                             failing=(xp_real, GATE_PACKET_BECK_CHEVALLEY)),
            expected_structural=(xp_real, GATE_PACKET_BECK_CHEVALLEY), expected_evaluated=(),
            anchor="[A-9] sections 4.2 and 5.5, normalized by [F4-U10-intake] section 13",
            condition="TWO INDEPENDENT structural failures -- the note: \"A missing natural "
                      "isomorphism and a noncartesian thread map are not two descriptions of one "
                      "defect.\" No selected requests declared (vacuous, taken by name).",
            allow_no_requests=True),
        PermanentControl(
            index=6, name="cellwise packet equivalences with a failed cross-law",
            datum=make_datum("control-6/cross-law-only", doctrine,
                             failing=(GATE_PACKET_CROSS_LAWS,)),
            expected_structural=(GATE_PACKET_CROSS_LAWS,), expected_evaluated=(),
            anchor="[A-9] Proposition (5.2) with [A-9] section 7.9 "
                   "[BARE_NUMERAL_RESOLVED: section 6 prints \"Proposition 5.2\" untagged; [B-50] "
                   "has no 5.2, [A-9] (5.2) is \"cellwise descent is not packet descent\", and this "
                   "control IS that row]",
            condition="exactly packetCrossLaws WHEN THE COVER COMPARISON IS INDEPENDENTLY EXACT -- "
                      "so packetBeckChevalley HOLDS in this datum, which is what makes the failure "
                      "a lone cross-law rather than a carrier defect. No selected requests declared.",
            allow_no_requests=True),
    )


def control_ledgers(control: PermanentControl) -> Tuple[Tuple[str, ...], Tuple[str, ...]]:
    """RECOMPUTE both ledgers from the control's own datum — never transcribe them. Returns
    `(structural, evaluated)`."""
    structural = failed_gates(control.datum)
    evaluated = selected_ledger(control.datum,
                                allow_no_requests=control.allow_no_requests).ledger
    _require_control_ledgers(control, structural, evaluated)
    return (structural, evaluated)


def _require_control_ledgers(control: PermanentControl, structural: Tuple[str, ...],
                             evaluated: Tuple[str, ...]) -> None:
    """[B-50] §6: the six controls have "the exact structural/evaluated ledgers shown" (§13 review
    boundary item 5). Recomputed against the note's printed rows."""
    require(structural == control.expected_structural, MarkedReturnIntegrityError,
            "[B-50] section 6: a permanent control reproduces its printed STRUCTURAL ledger exactly",
            f"control {control.index} disagrees with the note",
            control=control.index, computed=structural, printed=control.expected_structural)
    require(evaluated == control.expected_evaluated, MarkedReturnIntegrityError,
            "[B-50] section 6: a permanent control reproduces its printed EVALUATED ledger exactly",
            f"control {control.index} disagrees with the note",
            control=control.index, computed=evaluated, printed=control.expected_evaluated)


def control_five_independence() -> Tuple[Tuple[Tuple[bool, bool], int], ...]:
    """[B-50] §6: "The fifth control contains two independent failures. A missing natural isomorphism
    and a noncartesian thread map are not two descriptions of one defect."

    Executed by exhibiting ALL FOUR combinations of the two coordinates as formed data and measuring
    |FailedGates| on each: (T,T) -> 0, (T,F) -> 1, (F,T) -> 1, (F,F) -> 2. Two descriptions of one
    defect would admit only the diagonal. Returns `((holds_pair, failure_count), ...)` with
    `holds_pair = (extensionPullback(realization) holds, packetBeckChevalley holds)`."""
    xp_real = gate_name(GATE_EXTENSION_PULLBACK, ROW_REALIZATION)
    out: List[Tuple[Tuple[bool, bool], int]] = []
    for xp_holds, bc_holds in itertools.product((True, False), repeat=2):
        failing = tuple(g for g, holds in ((xp_real, xp_holds),
                                           (GATE_PACKET_BECK_CHEVALLEY, bc_holds)) if not holds)
        datum = make_datum(f"control-5/independence/{xp_holds}-{bc_holds}", DOCTRINE_PROPOSITION,
                           failing=failing)
        out.append(((xp_holds, bc_holds), len(failed_gates(datum))))
    return tuple(out)


def both_sides_may_be_empty() -> Tuple[bool, bool]:
    """[B-50] §6: "The second and third controls do not refute the structural fiber equivalence: both
    sides of such an equivalence may be empty" — and §12 nonclaim 2, that structural equivalence
    makes no row inhabited. Returns `(structural_ready, evaluated_ready)` for control 2:
    `(True, False)`. Structure returns; the selected fiber does not; neither refutes the other."""
    control = permanent_controls()[1]
    return (structural_ready(control.datum),
            evaluated_ready(control.datum, allow_no_requests=control.allow_no_requests))


# ---- the statement ledger (this drawer's coverage authority; read it, never restate it) ----------

@dataclass(frozen=True)
class StatementRow:
    """One [B-50] §3-§6 statement: what it says, whether this drawer EXECUTES it, and how it is
    known here. A `TYPED_GATED` row is NAMED and never answered — the STOP-BOUNDARY on the page
    rather than implied."""
    citation: str
    statement: str
    status: str
    discharge: str
    entry: str


def statement_ledger() -> Tuple[StatementRow, ...]:
    """THE COVERAGE AUTHORITY for [B-50] §§3-6, plus the boundary rows that name what this lane does
    NOT build. Every citation carries its note tag."""
    return (
        StatementRow("[B-50] (3.1)", "the five-row roster", STATUS_EXECUTED, DISCHARGE_COMPUTED,
                     "ROWS"),
        StatementRow("[B-50] (3.2)", "the extension-row roster", STATUS_EXECUTED,
                     DISCHARGE_COMPUTED, "EXT_ROWS"),
        StatementRow("[B-50] (3.3)", "the finite structural gate roster; twenty named gates",
                     STATUS_EXECUTED, DISCHARGE_COMPUTED, "gate_roster"),
        StatementRow("[B-50] section 3", "exactly one admission-doctrine gate applicable; nineteen "
                     "applicable obligations", STATUS_EXECUTED, DISCHARGE_COMPUTED,
                     "applicable_gates"),
        StatementRow("[B-50] (3.4)", "FailedGates(D) as a SET, not a first failing row",
                     STATUS_EXECUTED, DISCHARGE_COMPUTED, "failed_gates"),
        StatementRow("[B-50] (3.5)", "StructuralReady(D) <=> FailedGates(D) empty", STATUS_EXECUTED,
                     DISCHARGE_COMPUTED, "structural_ready"),
        StatementRow("[B-50] Theorem (4.1)",
                     "StructuralReady(D) <=> Cert(D) nonempty, both directions", STATUS_EXECUTED,
                     DISCHARGE_COMPUTED, "certificate / projections"),
        StatementRow("[B-50] section 4", "the ten supplied items, types not collapsed",
                     STATUS_EXECUTED, DISCHARGE_COMPUTED, "supplied_item_gates"),
        StatementRow("[B-50] section 4", "the minimal nonduplicating package: six stored fields; "
                     "realization incidence and witness lifting are projections of field 4",
                     STATUS_EXECUTED, DISCHARGE_COMPUTED, "certificate / derived_only_gates"),
        StatementRow("[B-50] (4.2)", "Tot_B(D) ~= Tot_Cech(q)(D) AS AN EQUIVALENCE OF GROUPOIDS",
                     STATUS_TYPED_GATED, DISCHARGE_FINITE_FUNCTOR_GATED,
                     "clause E / wave-4 item 4 -- NOT built here"),
        StatementRow("[B-50] (4.3)", "the iterated Grothendieck total, discrete-fiber cardinality "
                     "by two routes", STATUS_SHADOW, DISCHARGE_COMPUTED, "discrete_total"),
        StatementRow("[B-50] (4.4)", "SelectedRow: the three selected requests", STATUS_EXECUTED,
                     DISCHARGE_COMPUTED, "SELECTED_ROWS"),
        StatementRow("[B-50] section 4.1", "only declared requests applicable; a blocked later "
                     "request is NOT_APPLICABLE, not GREEN", STATUS_EXECUTED, DISCHARGE_COMPUTED,
                     "selected_ledger"),
        StatementRow("[B-50] section 4.1", "what each selected request asks for: descent data for "
                     "the selector, a nonempty extension fiber for each of the other two",
                     STATUS_EXECUTED, DISCHARGE_COMPUTED, "selected_request_content"),
        StatementRow("[B-50] (4.3)", "the admission row's shape is determined by the doctrine: "
                     "replete subgroupoid vs proof-relevant category of elements", STATUS_EXECUTED,
                     DISCHARGE_COMPUTED, "admission_row_shape"),
        StatementRow("[B-50] (4.5)", "SelectedTrajectoryReady(D)", STATUS_EXECUTED,
                     DISCHARGE_COMPUTED, "selected_trajectory_ready"),
        StatementRow("[B-50] (4.6)", "EvaluatedReady = Structural AND SelectedTrajectory",
                     STATUS_EXECUTED, DISCHARGE_COMPUTED, "evaluated_ready"),
        StatementRow("[B-50] Theorem (5.1)", "the seven-condition carrier boundary, necessary and "
                     "sufficient under (4.1)'s hypotheses", STATUS_EXECUTED, DISCHARGE_COMPUTED,
                     "carrier_gates / carrier_return_ready / carrier_criterion_sweep"),
        StatementRow("[B-50] section 5", "the cartesian thread comparison is an exact SUBGATE of "
                     "packetBeckChevalley, directional", STATUS_EXECUTED, DISCHARGE_COMPUTED,
                     "subgate_direction"),
        StatementRow("[B-50] section 5 / section 12 nonclaim 8",
                     "the subgate alone implies none of the five named consequents",
                     STATUS_EXECUTED, DISCHARGE_COMPUTED, "subgate_nonimplication_witnesses"),
        StatementRow("[B-50] (5.2)", "a failed criterion RELOCATES the obstruction into named return "
                     "gates", STATUS_EXECUTED, DISCHARGE_COMPUTED, "relocated_obstructions"),
        StatementRow("[B-50] section 6", "the six permanent controls with their exact "
                     "structural/evaluated ledgers", STATUS_EXECUTED, DISCHARGE_COMPUTED,
                     "permanent_controls / control_ledgers"),
        StatementRow("[B-50] section 6", "control 5 carries TWO INDEPENDENT failures",
                     STATUS_EXECUTED, DISCHARGE_COMPUTED, "control_five_independence"),
        StatementRow("[B-50] section 6", "controls 2 and 3 do not refute the structural fiber "
                     "equivalence; both sides may be empty", STATUS_EXECUTED, DISCHARGE_COMPUTED,
                     "both_sides_may_be_empty"),
        # ---- the boundary rows: named, typed, never built -----------------------------------------
        StatementRow("[B-50] (3.3) predicates", "whether an individual gate HOLDS of a mathematical "
                     "datum", STATUS_TYPED_GATED, DISCHARGE_DECLARED_INPUT,
                     "the caller supplies verdicts; this drawer decides none"),
        StatementRow("[A-9] Theorem (3.1)", "marked Grothendieck descent -- the predicate behind "
                     "rowReturnEffectivity(marked)", STATUS_TYPED_GATED,
                     DISCHARGE_MARKED_DESCENT_GATED, "wave-4 item 3 -- NOT built here"),
        StatementRow("[B-50] Lemma (2.1)", "dependent totalization, the engine of (4.2)",
                     STATUS_TYPED_GATED, DISCHARGE_FINITE_FUNCTOR_GATED,
                     "section 2, outside this lane's section 3-6 scope"),
        StatementRow("[B-50] Theorem (7.1)", "the presentation-invariant selector theorem",
                     STATUS_TYPED_GATED, DISCHARGE_WEAK_LAYER_GATED,
                     "clause G / wave-4 item 5 -- NOT built here"),
        StatementRow("[B-50] (7.7)/(8.2)", "the weak Q-action's compositor and representative defect "
                     "kappa", STATUS_TYPED_GATED, DISCHARGE_WEAK_LAYER_GATED,
                     "clause G / wave-4 item 5 -- NOT built here"),
        StatementRow("[B-50] Theorem (8.1)", "iterated homotopy fixed points", STATUS_TYPED_GATED,
                     DISCHARGE_X1_ENGINE, "the X1 iterated law -- NOT built here"),
        StatementRow("[B-50] (11.1)", "Gamma_cart(P,E) ~= E^hG", STATUS_TYPED_GATED,
                     DISCHARGE_WEAK_LAYER_GATED, "section 11, outside this lane's scope"),
    )


def computed_verdict(row: StatementRow) -> str:
    """A statement's entry point, IF this drawer earned it. A `TYPED_GATED` row refuses by type:
    reporting a computed answer for a statement whose discharge names a missing engine is the
    phantom green (`full_site_control`'s split, at the wave-4 frontier)."""
    _require_declared(row.status, STATUSES, "statement status", GatedStatementRefusal)
    _require_declared(row.discharge, DISCHARGES, "statement discharge", GatedStatementRefusal)
    if row.discharge in GATED_DISCHARGES or row.status == STATUS_TYPED_GATED:
        raise GatedStatementRefusal(
            f"{row.citation} is typed {row.status} with discharge {row.discharge}; this drawer "
            "does not compute it and will not report one",
            citation=row.citation, status=row.status, discharge=row.discharge, entry=row.entry)
    return row.entry


def discharge_census() -> Dict[str, int]:
    """How many statement rows sit at each discharge. The census surface — read it, never restate
    it (napkin 0h)."""
    out: Dict[str, int] = {}
    for row in statement_ledger():
        out[row.discharge] = out.get(row.discharge, 0) + 1
    return dict(sorted(out.items()))


# ---- module-level identities, checked through parameterized guards on first import ---------------

_require_roster_cardinalities(gate_roster(), {d: applicable_gates(d) for d in DOCTRINES})
_require_carrier_partition(carrier_gates(), hypothesis_gates())
_certificate_field_map()

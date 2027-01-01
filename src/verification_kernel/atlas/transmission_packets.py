"""atlas/transmission_packets.py — the complete groupoid transmission packet and the interchange cube

(the s66 wave-3 translation of the MECHANICS development
`developments/COMPLETE_GROUPOID_TRANSMISSION_PACKETS_AND_BEHAVIORAL_INTERCHANGE_CUBES.md`,
working-tree sha256 prefix `fd71c61b` (recomputed at build; no drift against the brief's expected
prefix), authority `WORKING_DRAFT`, review verdict `PASS_AT_MATHEMATICAL_WORKING_DRAFT_SCOPE`
(the review's LAST superseding section, §8, per the intake page's M-C rule; charter row [A-15] at
atlas_tools/docs/DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §7). Every statement below is cited AT
ITS NUMBER in the note at that digest. The note is the authority for the mathematics; this module
is the authority for nothing but its own execution, and its §12 nonclaim 14 refuses "any
source-admission, application, implementation, gate, or formalization result" in as many words —
that is a statement about what the NOTE claims, not a prohibition on this drawer, and the intake
page is the build authority.)

WHAT THIS DRAWER IS. The note proves two things about one picture, and this drawer executes both on
a declared finite reduct:

  THE PACKET (§2). A selected two-sided internal groupoid action object P — a bibundle with
  commuting left G- and right H-actions and anchors a, b — has a canonical strict transmission
  packet (0.3) with eight cells. The interesting cell is (2.10): the fiberwise Goursat quotient
  Q_P = A_P/N_P^G ≅ B_P/N_P^H of the stabilizer relation S_P = {(g,x,h) : g·x = x·h}. The note says
  in as many words that "no new group-level proof is needed: (2.10)–(2.12) are the exact internal
  Goursat construction already established", so THIS DRAWER DOES NOT REPROVE IT — it calls
  `atlas/goursat_crystal.py`, which shipped that construction, on the span it forms at each witness.

  THE INTERCHANGE (§§4–7). Behavioral quotienting and relational determinization do NOT commute.
  The exact obstruction is an ABSORPTION question, and it has the same shape twice: on the state
  side (0.9) `R°E_X R ⊆ K_0 ∨ E_Y`, and on the symmetry side (0.14) `M_A ⊆ M_B`. §11.1 says these
  are one lattice fact — a first route produces C_0, a second adjoins a generator D, and the
  canonical comparison is invertible exactly when D ⊆ C_0 — and this drawer computes BOTH sides
  through the generic route as well as through their own, and requires the two to agree.

THE X1 ENGINE, AND WHERE ITS BOUNDARY FALLS (the reason this note was `REALIZABLE-AFTER-X`). The
finite-groupoid engine `atlas/groupoid.py` is the X that unblocked row 15, and it is IMPORTED, not
reinvented: `groupoid`, `discrete_groupoid`, `deloop`, `terminal_groupoid`, `components`,
`vertex_group`, `inertia_groupoid`, `is_discrete`, `is_contractible`, `invariant`, `action`,
`homotopy_fixed_points`, `cech_datum`, `descent_verdict` and `holonomy` all carry cells below.

The engine is STRICT — no 2-categorical layer, no weak or pseudo actions, and its own NONCLAIMS say
so. That boundary is exactly where this note's content splits, and the split is TYPED rather than
narrated (the `full_site_control.py` status/discharge pattern):

  * (2.14)'s BAND 𝒬_P : 𝒲_P → Grp_conj is a functor into a 2-category with inner-conjugacy 2-cells.
    The strict engine has no type for it. What IS computable, and what control 10.2 actually turns
    on, is the MEASUREMENT: the framing ambiguity between two parallel transports is an inner
    automorphism, at every parallel pair. `conjugacy_framing` computes that; the band as a
    pseudofunctor is graded `BICATEGORICAL_GATED` and `computed_status` refuses it BY TYPE.
  * §7.3's bicategorical cube and control 10.8's B²C₂ separation are likewise out of reduct. A
    positive status carried on a gated grade is a PHANTOM GREEN, and the guard is structural.
  * §3.1 items 4 and 6 (cleavage cocycles, bicategorical descent cells) are gated for the same
    reason; §3.1 items 1, 2, 3 and 5 are computed, and controls 10.1, 10.3, 10.4 and 10.9 are the
    executable half of that boundary.

THE DECLARED REDUCT — A CANDIDATE CLAUSE, NOTHING ADOPTED (§7.69's instantiation-clause discipline;
the note quantifies over Grothendieck-topos slices, and no statement in it licenses this
restriction, so the clause is DECLARED here and OWED upstream):

    "Theorems 2.1, 3.1, 3.2, 5.1, 6.1, 7.1, 8.1, 8.2 and 11.1, together with Sections 4, 5.1, 6.1,
    6.2, 7.2, 9, 10.1–10.7 and 10.9 and the whole of §11.1, survive verbatim on the declared reduct
    in which E = Set (a Grothendieck topos, so the reduct is an INSTANCE of the stated hypothesis
    rather than a weakening of it), U is a declared finite set, and every object over U is a finite
    set with a declared structure map. On that reduct: internal groupoids are finite groupoids by
    explicit object/arrow/source/target/identity/inverse/composition tables; the two-sided action
    object P is a finite set with declared total anchor maps and declared partial action tables;
    effective equivalence relations are finite equivalence relations; regular images are set images;
    EqCl and normal closure are finite closures reached in at most |carrier| and |group| rounds;
    every effective quotient is the finite quotient by the corresponding relation; and exact slice
    pullback along f : V → U is the finite fibre product. Every displayed comparison map is then a
    map of finite sets or finite groups, and every displayed criterion is decided by exhaustive
    enumeration over exactly those objects."

  The clause deliberately does NOT cover: (2.14)'s band as a pseudofunctor, §3.1 items 4 and 6,
  §7.3, control 10.8, and §13's next boundary. Those are the strict engine's measured ceiling and
  are carried as graded ledger rows, never as verdicts.

  THE CLAUSE'S SCOPE IS NOT THIS DRAWER'S EXECUTION SCOPE, and the two must not be read as one. The
  clause says what survives ON the reduct; the two ledgers below say what this drawer COMPUTES, and
  they are strictly smaller. Theorem 3.1's packet-side Beck-Chevalley and Theorem 3.2's gluing of
  complete strict bibundle data survive on the reduct and are NOT executed here — only Theorem
  8.1's receipt-side base change and §3.1's band-versus-bibundle separation are. Read the ledger,
  not the clause, for what has been earned.

  NOTE-INTERNAL NOTATION HAZARD, RESOLVED BY NAMING. The note uses `A_P` for TWO different objects:
  the replete support subgroupoid 𝒜_P (2.2) and the projection image A_P = im p_P (2.7), a group.
  This drawer never repeats that: the subgroupoids are `left_support`/`right_support` and the
  projection images live inside the imported `GoursatCrystal` as `left_image`/`right_image`.

THE LAWS IMPLEMENTED (each cites the note's own numbering):

  (0.4)/(0.5)   the carrier span X ←s– S –t→ Y with X_0 = im s, Y_0 = im t, R = im(s,t), and
                (7.1)'s kernel pair KP(s,t) RETAINED — "the relation R alone forgets KP(s,t) and
                therefore forgets witness multiplicity and pure span gauge".
  (4.2)–(4.6)   D_0 = R°R, K_0 = EqCl(D_0), and the determinized total map on the realized support.
  (4.7)–(4.10)  the behavioral quotients, D_1 = R°E_X R, K_1 = EqCl(E_Y ∪ D_1).
  (5.1)–(5.6)   K_0 ∨ E_Y ⊆ K_1 always; κ_st; Theorem 5.1's FOUR equivalent conditions, all four
                computed independently and required to agree; the defect 𝔡_st = K_1/(K_0 ∨ E_Y).
  (6.2)/(6.3)   N_A, N_B and the Goursat crystal Q = A/N_A ≅ B/N_B — IMPORTED from
                `goursat_crystal.goursat_crystal`, never re-derived.
  (6.4)–(6.11)  the full behavioral kernels L_A, L_B; M_A, M_B by normal closure in Q; κ_sym;
                Theorem 6.1's equivalent conditions; 𝔡_sym = (M_A ∨ M_B)/M_B; the common-Q receipt
                (6.10); and (6.11)'s equality condition for a SHARED FAITHFUL effective symmetry.
  (7.3)–(7.6)   R^sat and the saturation law E_X R E_Y = R, kept strictly separate from quotient
                formation ("condition (7.5) is not needed to form R̄ or to prove Theorem 5.1").
  Thm 7.1       the six hypotheses and the common output (7.2), as a typed ledger.
  (8.1)         receipt Beck–Chevalley: exact slice pullback along f : V → U preserves every listed
                cell and carries κ_st and κ_sym to the comparisons formed after pullback.
  (9.1)–(9.7)   the graph specialization: K_0 = Δ, (9.3) x E_X x' ⟹ h(x) E_Y h(x'), and (9.7).
  §10           the nine sharp controls, eight computed and one graded.
  (11.2)/(11.3) the ONE absorption calculus, as the generic critical-pair route both sides tie to.
  §12           the fifteen exact nonclaims as a typed roster, with an executable flag.

DISPOSITION DISCIPLINE (§7.72's ladder, kept separate BY TYPE — no consumer can witness one rung by
another):
  SEMANTIC   — `STATE_VERDICTS`, `SYMMETRY_VERDICTS`, `SATURATION_VERDICTS`, `COMMON_Q_VERDICTS`
               and the ledger grades. Values in this drawer's own codomain, from declared constant
               tuples, in frozen dataclasses. NEVER exceptions: a span whose interchange fails is
               well-formed input with a mathematical property, and control 10.5 is the note's own
               printed instance of exactly that.
  EPISTEMIC  — `BICATEGORICAL_GATED` and `UNDEFINED_DOWNSTREAM`: "not known HERE" and "not
               evaluated because an upstream cell is not formed". Values, never defaults, never
               promoted.
  META-LEVEL — malformed presentations decline through the exception channel as typed
               `AtlasRefusal` leaves with registered `INTERCHANGE_*` codes.
  INTEGRITY  — theorem identities about THIS drawer's own output raise
               `InterchangeIntegrityError`, a RuntimeError outside the ValueError tree.

Every guard is an EXPLICIT raise and a PARAMETERIZED FUNCTION of its inputs (§7.82), so a gate can
feed it poison; nothing rides `assert`, so the taxonomy is identical under `python -O` (§4 ruling
5). Enumeration budgets refuse ABOVE the budget and never truncate (§7.83). By-name lookups
validate against a declared roster at entry (§7.86). Exception messages are ASCII; Unicode
mathematics lives in docstrings only. Exact arithmetic only: ints, tuples and frozensets — no
floats, no rationals, nothing approximate anywhere.

INHABITATION (§7.80, with the s66 refinements). Every public entry that takes a presentation is
guarded, and the DECLARED-vs-COMPUTED split is honored:
  empty carrier / apex / witness set / group   REFUSED. An empty X_0 makes (0.9) hold for want of a
      counterexample, an empty Y_0 makes every quotient comparison an isomorphism of empty sets, and
      an empty P makes every packet cell vacuous. These are the ABSENCE of a presentation.
  empty relation R with nonempty supports      IMPOSSIBLE by construction (R = im(s,t) over a
      nonempty apex), and the guard says so rather than testing for it.
  empty defect / trivial crystal / trivial M   DATA. A trivial 𝔡_st is the note's own success case,
      and a trivial crystal is control 10.1's whole point.
  the vacuous-positive trap                    `STATE_ABSORBED` on a one-point Y_0 is TRUE and
      says nothing; `state_absorption` therefore publishes `n_target_classes` and
      `separates_targets` beside the verdict, so a consumer cannot read transport off a verdict
      that had nothing to separate.

HOMONYMS SWEPT BEFORE NAMING (§7.71's instrument; the intake page §4 and its s66 block are the
register, and the CLASS-NAME grain proposed there is honored here). Findings, all avoided:

  * `StateInterchange`, `state_interchange`, `InterchangeCertificate`, `interchange` and `Packet`
    are ALL LIVE in `atlas/operation_closure.py` — the translation of
    `COMPLETE_PACKET_OPERATION_CLOSURE_AND_DESCENT_INTERCHANGE.md`, which is one of THIS note's own
    four primary dependencies. Their "state interchange" is Corollary 4.2's state cell of the
    operation-closure/descent comparison; ours is Theorem 5.1's behavioral/determinization
    comparison. Adjacent notes, different theorems, one word. This module therefore says
    ABSORPTION, never `interchange`, in every public name: `StateAbsorption`, `SymmetryAbsorption`,
    `AbsorptionComparison`.
  * `transmission` is owned on the executable side by `goursat_crystal.py`
    (`TRANSMISSION_STATUSES`, `FULLY_TRANSMITTED`, …) and on the formal side by [A-45]
    `INTERNAL_GOURSAT_BASE_CHANGE_AND_GROUPOID_TRANSMISSION_BANDS.md`, a sibling build. No
    `TRANSMISSION_*` constant and no `*_band` name is minted here; the join surface with [A-45] is
    §2.14's band and §3's base change, and it is named as a join rather than claimed.
  * `packet` is five objects in the ledger already (`tower_cert.PacketStage`,
    `operation_closure.Packet`, the four-cell object, the 3-stack, and now (0.3)). This module's is
    `TransmissionPacket`, always at full length, never bare `Packet`.
  * `PacketRefusal` (×2), `CarrierRefusal` (×4), `SpanRefusal` (×2), `QuotientRefusal` (×2),
    `PresentationRefusal` (×2, one of them in the X1 engine itself), `ActionRefusal` (×2, likewise),
    `SubgroupRefusal`, `RelationRefusal`, `RosterNameRefusal` (×2) and `EnumerationBudgetRefusal`
    (×6) are all live. This module adds NONE of them: its nine leaves are
    `EmptyInterchangeRefusal`, `CarrierSpanRefusal`, `BehavioralCongruenceRefusal`,
    `BibundleShapeRefusal`, `IncidenceSymmetryRefusal`, `CoherenceGradeRefusal`,
    `CellRosterRefusal`, `InterchangeBudgetRefusal` and `InterchangeIntegrityError`.
  * `FiniteGroup` is ITSELF a live intra-repo class-name homonym: `groupoid.FiniteGroup` (elements +
    a `multiply` mapping) and `goursat_crystal.FiniteGroup` (a name + an indexed table). This module
    imports BOTH modules under qualified aliases (`x1`, `gc`) and re-exports NEITHER name, so no
    consumer can pick up the wrong one from here. `_as_gc_group` is the one declared bridge.
  * `discharge_census` and `nonclaims` are live as functions in `full_site_control.py`; this
    module's are `grade_census` and `exact_nonclaims`. `saturation` is a house concept word with a
    fair-saturation sense elsewhere; here it is (7.5)'s relational sense ONLY, and the object is
    named `RelationSaturation`.
  * `support` is an intra-repo homonym already rowed; here it is (2.1)/(0.5)'s REALIZED support
    (`im a`, `im s`) and nothing else, and the accessors say `left_support`/`x_support` rather than
    bare `support`.

NONCLAIMS (§12's fifteen, carried as permanent scope ceilings, plus this drawer's own). This module
does NOT claim: that a fiberwise family of Goursat groups determines a cartesian band (§12.1 —
control 10.7 is the executable refutation of the negation); that a band determines the
incidence-inertia correspondence (§12.2 — control 10.1); that a descended band determines an
effectively descended bibundle (§12.3 — control 10.9); that an honest bibundle has a nontrivial
intrinsic common hidden kernel (§12.4 — (2.17), computed); that pointwise functional isotropy
supplies a global cleavage (§12.5 — control 10.4); that strict presentation invariance proves
arbitrary Morita invariance (§12.6); that a quotient relation reconstructs its span apex (§12.7 —
computed via the retained kernel pair); that formation of a quotient relation implies saturation
(§12.8 — (7.5)); that behavioral quotienting always commutes with relational determinization
(§12.9 — control 10.5); that legwise quotient actions construct one common transmitted action
(§12.10 — control 10.6); that bicartesian faces alone supply a coherent bicategorical cube (§12.11 —
control 10.8, GRADED not computed); that a merely left-exact change of base preserves the packet
(§12.12 — §8.1); that the Scratchpad discussion input is authority (§12.13); any source-admission,
application, implementation or formalization result (§12.14); or any Section 43, theorem-spine or
adoption claim (§12.15).

AND BEYOND THE NOTE'S OWN LIST, this drawer additionally does not claim: any stack-level or
Morita-invariant packet (§13's next boundary is explicitly NOT attempted); any 2-cell, 3-cell, or
pseudofunctorial transport; that its finite reduct is licensed by the note (the clause above is
OWED upstream); or that the imported `goursat_crystal` and `groupoid` results are re-proved here —
they are CALLED, and the standing-witness ties in the gate are agreement checks, not reproofs.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Tuple

from . import goursat_crystal as gc
from . import groupoid as x1
from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- the SEMANTIC rung: values in this drawer's codomain, never exceptions ----------------------

# Theorem 5.1's two outcomes. `STATE_ABSORBED` is (0.9) holding, i.e. kappa_st invertible.
STATE_ABSORBED = "STATE_ABSORBED"
STATE_OBSTRUCTED = "STATE_OBSTRUCTED"
STATE_VERDICTS: Tuple[str, ...] = (STATE_ABSORBED, STATE_OBSTRUCTED)

# Theorem 6.1 together with (6.11). Three verdicts rather than two, because section 11.1 says in as
# many words that "oriented transport needs an inclusion, whereas a shared faithful symmetry object
# needs equality" -- collapsing them would lose the note's own final distinction.
SYMMETRY_SHARED = "SYMMETRY_SHARED"          # M_A = M_B (6.11): a shared FAITHFUL effective group
SYMMETRY_ORIENTED = "SYMMETRY_ORIENTED"      # M_A strictly inside M_B: (0.14) holds, oriented only
SYMMETRY_OBSTRUCTED = "SYMMETRY_OBSTRUCTED"  # M_A not inside M_B: kappa_sym is a proper quotient
SYMMETRY_VERDICTS: Tuple[str, ...] = (SYMMETRY_SHARED, SYMMETRY_ORIENTED, SYMMETRY_OBSTRUCTED)

# (7.5): E_X R E_Y = R. Separate from quotient formation by design.
SATURATED = "SATURATED"
UNSATURATED = "UNSATURATED"
SATURATION_VERDICTS: Tuple[str, ...] = (SATURATED, UNSATURATED)

# (6.10): N_A subset L_A and N_B subset L_B. The receipt that lets Q act at all.
COMMON_Q_FORMED = "COMMON_Q_FORMED"
COMMON_Q_UNFORMED = "COMMON_Q_UNFORMED"
COMMON_Q_VERDICTS: Tuple[str, ...] = (COMMON_Q_FORMED, COMMON_Q_UNFORMED)

# ---- the EPISTEMIC rung: how THIS drawer knows a cell, kept separate from what the NOTE claims ---

GRADE_COMPUTED = "COMPUTED"                    # enumerated here, from declared finite objects
GRADE_X1 = "COMPUTED_VIA_X1"                   # computed here THROUGH the finite-groupoid engine
GRADE_IMPORTED = "IMPORTED"                    # a theorem called from a shipped drawer, not reproved
GRADE_BICATEGORICAL = "BICATEGORICAL_GATED"    # needs the weak/coherent layer the engine lacks
GRADE_DOWNSTREAM = "UNDEFINED_DOWNSTREAM"      # an upstream cell is not formed
GRADES: Tuple[str, ...] = (GRADE_COMPUTED, GRADE_X1, GRADE_IMPORTED, GRADE_BICATEGORICAL,
                           GRADE_DOWNSTREAM)
# The two grades that are NOT a claim this drawer earned. `computed_status` refuses on both.
NON_COMPUTED_GRADES: FrozenSet[str] = frozenset({GRADE_BICATEGORICAL, GRADE_DOWNSTREAM})

# ---- section 7.86's by-name rosters: the accepted cell names, declared as module constants ------

# (0.3)'s eight packet cells, in the order the boxed display lists them.
PACKET_CELLS: Tuple[str, ...] = (
    "replete_supports", "witness_transport", "stabilizer_relation", "goursat_quotient",
    "incidence_inertia", "inertia_projections", "conjugacy_band", "hidden_gauge")

# Section 7.1's three quotient directions plus the comparison and coherence cells of the cube.
CUBE_CELLS: Tuple[str, ...] = (
    "behavioral_quotient", "target_determinization", "goursat_determinization",
    "state_comparison", "symmetry_comparison", "action_faces", "apex_receipt",
    "relation_saturation", "base_change", "effective_descent", "bicategorical_pasting")

# ---- enumeration budgets (section 7.83: refuse ABOVE the budget, never truncate) ----------------

MAX_CARRIER = 64        # |X_0|, |Y_0|: the relational closures are O(|carrier|^3)
MAX_APEX = 256          # |S|: the span apex, whose kernel pair is O(|S|^2)
MAX_WITNESS = 32        # |P|: the transport groupoid has O(|P|^2 * |G| * |H|) arrows


# ---- the META-LEVEL rung: malformed presentations, declined --------------------------------------

class EmptyInterchangeRefusal(EmptyPresentationRefusal):
    """A declared carrier, span apex, witness set, congruence carrier or group roster is empty.
    Section 7.80's inhabitation at this drawer's grain, and the reason is sharp on BOTH sides of
    the note: the state absorption law (0.9) is an INCLUSION, so it holds on an empty relation for
    want of a counterexample; the symmetry law (0.14) is an inclusion of normal subgroups, so it
    holds when both are trivial for the same reason; and every packet cell over an empty witness
    object is the empty groupoid, on which the note's own controls say nothing at all. A consumer
    reading STATE_ABSORBED or SYMMETRY_SHARED off nothing has read the empty quantifier."""
    code = "INTERCHANGE_EMPTY_PRESENTATION"


class CarrierSpanRefusal(AtlasRefusal):
    """The declared carrier span (0.4) is malformed: a repeated or unhashable apex element, a
    source or target map that is partial on the apex, a declared support that is not the realized
    image (the note's section 1 is explicit that "all supports are realized supports"), or a
    carrier above the declared budget. Refused before any closure is formed, so a malformed span
    fails as a malformed span rather than surfacing inside an equivalence closure."""
    code = "INTERCHANGE_CARRIER_SPAN"


class BehavioralCongruenceRefusal(AtlasRefusal):
    """A declared behavioral equivalence E_X or E_Y is not an effective equivalence relation on its
    declared carrier: a pair outside the carrier square, or a failure of reflexivity, symmetry or
    transitivity. Checked rather than closed silently, because Theorem 5.1 quantifies over
    EFFECTIVE equivalence relations and silently closing a caller's relation would answer a
    different question than the one asked -- the join K_0 v E_Y and the closure K_1 would both
    move, and the verdict with them."""
    code = "INTERCHANGE_BEHAVIORAL_CONGRUENCE"


class BibundleShapeRefusal(AtlasRefusal):
    """The declared two-sided action object (0.1)/(0.2) is malformed: an anchor landing outside the
    endpoint object set, an action table that is partial where the anchors make it composable or
    total where they do not, an action that does not respect the anchors, a failure of the action
    unit or composition law, or a failure of the COMMUTATION law between the two sides. The
    commutation law is checked and not assumed because it is the entire reason (2.5) defines a
    subGROUP object: without it the stabilizer relation is a subset with no multiplication."""
    code = "INTERCHANGE_BIBUNDLE_SHAPE"


class IncidenceSymmetryRefusal(AtlasRefusal):
    """The declared incidence symmetry (6.1) is malformed: J is not a subgroup of A x B, is not
    SUBDIRECT (section 6 says "subdirect internal group relation", and the Goursat construction is
    false without surjectivity of both legs), an endpoint action is not an action by permutations,
    an action does not preserve its behavioral congruence, or the J-action does not preserve R.
    Each of these is a hypothesis of Theorem 6.1 rather than a property of its conclusion, so each
    is refused at entry rather than reported as a negative verdict."""
    code = "INTERCHANGE_INCIDENCE_SYMMETRY"


class CoherenceGradeRefusal(AtlasRefusal):
    """A caller asked this drawer for the STATUS of a cell whose grade is not computed here --
    section 7.3's bicategorical pasting, (2.14)'s band as a pseudofunctor, control 10.8, or a cell
    that is undefined downstream of an unformed one.

    THE PHANTOM-GREEN GUARD. The note proves those cells; this drawer does not compute them, and
    the two facts must never be reported as one. A positive status carried on a gated grade is
    exactly section 7.80's disease at the ENGINE boundary rather than at the empty domain: a
    verdict read off something that was never evaluated. The refusal names the residue the missing
    layer would supply."""
    code = "INTERCHANGE_COHERENCE_GRADE"


class CellRosterRefusal(AtlasRefusal):
    """A by-name cell lookup asked for a name outside PACKET_CELLS or CUBE_CELLS, or a ledger row
    was built with a grade outside GRADES or with no citation (section 7.86). The rosters are
    module constants and the refusal fires at entry, returning the roster."""
    code = "INTERCHANGE_CELL_ROSTER"


class InterchangeBudgetRefusal(AtlasRefusal):
    """A declared object exceeds its enumeration budget (section 7.83 at the cardinality that
    selects the computation). Three constructions here grow fast -- the transitive closure over a
    carrier, the kernel pair over the span apex, and the transport groupoid over witness pairs --
    and each refuses ABOVE its budget rather than truncating. A truncated closure is the worst
    outcome available: EqCl computed to a bounded path length is a SUBrelation of the real one, so
    the containment (0.9) would be tested against something too small and would come back POSITIVE
    without having earned it. Raise the budget deliberately."""
    code = "INTERCHANGE_ENUMERATION_BUDGET"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime ----------------

class InterchangeIntegrityError(AtlasIntegrityError):
    """A theorem invariant about THIS drawer's own output failed on well-formed input (section
    7.75): (5.3)'s always-true containment K_0 v E_Y subset K_1 did not hold; Theorem 5.1's four
    equivalent conditions did not agree; the generic absorption route of (11.2)/(11.3) disagreed
    with the specific route on either side; the stabilizer pair set was not closed under
    multiplication (section 2.2's subgroup claim); an imported Goursat crystal disagreed with the
    subdirect data it was built from; the transported stabilizer did not land in the target fiber;
    the framing ambiguity between two parallel transports was not inner (2.13); or an exact
    pullback did not preserve a cell that (8.1) says it preserves.

    Every one is an identity about output this drawer built itself, so a breach is the instrument
    reading wrong -- not a property of the caller's declaration, and not a mathematical no-go."""
    code = "INTERCHANGE_INTEGRITY"


# ---- relational algebra in DIAGRAMMATIC order (section 0: "write relational composites in
#      diagrammatic order"; getting this backwards silently swaps (4.2) with its converse) --------

def converse(relation: Any) -> FrozenSet[Tuple[Any, Any]]:
    """R-converse: {(y, x) : (x, y) in R}."""
    return frozenset((y, x) for x, y in relation)


def relational_compose(left: Any, right: Any) -> FrozenSet[Tuple[Any, Any]]:
    """The DIAGRAMMATIC composite: a(LR)c iff there is b with a L b and b R c.

    Isolated as its own callable, and stated in this direction, because (4.3) reads D_0 = R-converse
    R and (4.10) reads D_1 = R-converse E_X R. Under the applicative convention those expressions
    would name the SOURCE-side ambiguity instead of the target-side one, and every verdict below
    would answer the mirror question."""
    index: Dict[Any, List[Any]] = {}
    for a, b in left:
        index.setdefault(b, []).append(a)
    return frozenset((a, c) for b, c in right for a in index.get(b, ()))


def is_equivalence(relation: Any, carrier: Sequence[Any]) -> bool:
    """A PARAMETERIZED PREDICATE (section 7.82) a gate can feed a broken relation directly: is the
    supplied relation reflexive, symmetric and transitive ON the declared carrier?"""
    items = tuple(carrier)
    item_set = set(items)
    pairs = frozenset(relation)
    if any(x not in item_set or y not in item_set for x, y in pairs):
        return False
    if any((x, x) not in pairs for x in items):
        return False
    if any((y, x) not in pairs for x, y in pairs):
        return False
    # Transitivity by an index on the first coordinate rather than a pairwise product: the naive
    # double loop is quadratic in |pairs| and therefore quartic in the carrier, which would make a
    # carrier at the declared budget cost seconds inside a guard.
    successors: Dict[Any, Tuple[Any, ...]] = {}
    for x, y in pairs:
        successors[x] = successors.get(x, ()) + (y,)
    return all((x, z) in pairs
               for x, ys in successors.items() for y in ys for z in successors.get(y, ()))


def equivalence_closure(pairs: Any, carrier: Sequence[Any]) -> FrozenSet[Tuple[Any, Any]]:
    """EqCl: the least effective equivalence relation on `carrier` containing `pairs` (4.4)/(4.10).

    Computed by union-find, which is EXACT and terminating rather than iterated to a bounded path
    length -- the truncation `InterchangeBudgetRefusal` warns about. Every pair must already lie in
    the carrier square; a stray pair is a malformed presentation, not a silent carrier extension."""
    items = tuple(carrier)
    _require_carrier(items, "equivalence-closure carrier")
    item_set = set(items)
    for x, y in pairs:
        if x not in item_set or y not in item_set:
            raise CarrierSpanRefusal(
                "a pair to be closed names an element outside the declared carrier",
                pair=(repr(x), repr(y)), carrier_size=len(items))
    parent = {x: x for x in items}

    def find(x: Any) -> Any:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x, y in pairs:
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry
    return frozenset((x, y) for x in items for y in items if find(x) == find(y))


def join_congruence(left: Any, right: Any, carrier: Sequence[Any]) -> FrozenSet[Tuple[Any, Any]]:
    """The join in the lattice of effective equivalence relations: EqCl(left union right). This is
    the `v` of (5.1) and of (6.7)'s normal analogue."""
    return equivalence_closure(frozenset(left) | frozenset(right), carrier)


def classes_of(relation: Any, carrier: Sequence[Any]) -> Tuple[Tuple[Any, ...], ...]:
    """The quotient carrier/relation as its blocks, each in declared order, blocks ordered by least
    declared position. The effective quotient of the reduct."""
    items = tuple(carrier)
    rank = {x: i for i, x in enumerate(items)}
    pairs = frozenset(relation)
    seen: List[List[Any]] = []
    placed: Dict[Any, int] = {}
    for x in items:
        if x in placed:
            continue
        block = [y for y in items if (x, y) in pairs]
        for y in block:
            placed[y] = len(seen)
        seen.append(block)
    return tuple(tuple(b) for b in sorted(seen, key=lambda b: rank[b[0]]))


# ---- the carrier span (0.4)/(0.5) and its retained kernel pair (7.1) ----------------------------

@dataclass(frozen=True)
class CarrierSpan:
    """(0.4): X <-s- S -t-> Y, with the realized data (0.5) formed and the (7.1) receipt retained.

      apex             S, the declared witness carrier
      x_support        X_0 = im s, in declared order
      y_support        Y_0 = im t, in declared order
      relation         R = im(s, t), the REALIZED relation
      kernel_pair      KP(s, t) = S x_{X_0 x Y_0} S, as ordered apex pairs

    `kernel_pair` is here because section 7.1 says exactly why: "the relation R alone forgets
    KP(s,t) and therefore forgets witness multiplicity and pure span gauge". Two spans with the same
    R and different apexes are the executable form of nonclaim 7, and they are distinguished HERE
    and nowhere else in this module."""
    apex: Tuple[Any, ...]
    source_map: Mapping[Any, Any]
    target_map: Mapping[Any, Any]
    x_support: Tuple[Any, ...]
    y_support: Tuple[Any, ...]
    relation: FrozenSet[Tuple[Any, Any]]
    kernel_pair: FrozenSet[Tuple[Any, Any]]

    @property
    def witness_multiplicity(self) -> Dict[Tuple[Any, Any], int]:
        """How many apex points realize each pair of R -- the number R alone forgets."""
        out: Dict[Tuple[Any, Any], int] = {}
        for w in self.apex:
            key = (self.source_map[w], self.target_map[w])
            out[key] = out.get(key, 0) + 1
        return out


def carrier_span(apex: Sequence[Any], source_map: Mapping[Any, Any],
                 target_map: Mapping[Any, Any]) -> CarrierSpan:
    """Build and VALIDATE the carrier span, forming (0.5)'s realized supports and relation.

    Deliberately the GENERAL surface, so a gate can feed it an adversary. The supports are FORMED
    here rather than accepted from the caller, which is section 1's rule made structural: "ambient
    carrier points not reached by the selected span or bibundle do not enter the quotient". A
    caller cannot smuggle an unreached target point into Y_0 and thereby change K_0."""
    items = tuple(apex)
    _require_carrier(items, "carrier span apex")
    _require_budget(len(items), MAX_APEX, "carrier span apex")
    for role, table in (("source", source_map), ("target", target_map)):
        for w in items:
            if w not in table:
                raise CarrierSpanRefusal(f"the {role} map is partial on the declared apex",
                                         role=role, apex_element=repr(w), apex_size=len(items))
    x_support = _ordered_image(items, source_map)
    y_support = _ordered_image(items, target_map)
    _require_budget(len(x_support), MAX_CARRIER, "realized source support X_0")
    _require_budget(len(y_support), MAX_CARRIER, "realized target support Y_0")
    relation = frozenset((source_map[w], target_map[w]) for w in items)
    kernel_pair = frozenset(
        (v, w) for v in items for w in items
        if source_map[v] == source_map[w] and target_map[v] == target_map[w])
    return CarrierSpan(apex=items, source_map=dict(source_map), target_map=dict(target_map),
                       x_support=x_support, y_support=y_support,
                       relation=relation, kernel_pair=kernel_pair)


def graph_span(x_support: Sequence[Any], h: Mapping[Any, Any]) -> CarrierSpan:
    """Section 9's specialization (9.1): R = Gamma_h for a map h with Y_0 = im h. The apex is X_0
    itself with s the identity, so every witness multiplicity is 1 and K_0 = Delta (9.2)."""
    items = tuple(x_support)
    _require_carrier(items, "graph span source support")
    for x in items:
        if x not in h:
            raise CarrierSpanRefusal("the declared map is partial on its source support",
                                     role="graph", apex_element=repr(x), apex_size=len(items))
    return carrier_span(items, {x: x for x in items}, dict(h))


# ---- section 4: raw ambiguity, behavioral ambiguity, and the two determinizing congruences -------

def raw_ambiguity(span: CarrierSpan) -> FrozenSet[Tuple[Any, Any]]:
    """(4.2)/(4.3): D_0 = R-converse R, the pairs of targets attached to one common source."""
    return relational_compose(converse(span.relation), span.relation)


def determinizing_congruence(span: CarrierSpan) -> FrozenSet[Tuple[Any, Any]]:
    """(4.4): K_0 = EqCl(D_0), the FINEST target quotient that determinizes the realized
    correspondence -- "every quotient on which R becomes functional must identify each pair in
    D_0, hence must contain K_0"."""
    return equivalence_closure(raw_ambiguity(span), span.y_support)


def behavioral_ambiguity(span: CarrierSpan, e_x: Any) -> FrozenSet[Tuple[Any, Any]]:
    """(4.9)/(4.10): D_1 = R-converse E_X R -- two targets are ambiguous once their source
    witnesses are merely E_X-equivalent."""
    _require_congruence(e_x, span.x_support, "E_X")
    return relational_compose(relational_compose(converse(span.relation), frozenset(e_x)),
                              span.relation)


def quotient_congruence(span: CarrierSpan, e_x: Any, e_y: Any) -> FrozenSet[Tuple[Any, Any]]:
    """(4.10): K_1 = EqCl(E_Y union D_1) -- the target obtained by first taking BOTH behavioral
    quotients and then determinizing the quotient relation."""
    _require_congruence(e_y, span.y_support, "E_Y")
    return equivalence_closure(frozenset(e_y) | behavioral_ambiguity(span, e_x), span.y_support)


def quotient_relation(span: CarrierSpan, e_x: Any, e_y: Any) -> FrozenSet[Tuple[Any, Any]]:
    """(4.8): R-bar, the image of R in X_0/E_X x Y_0/E_Y, blocks named by their declared-order
    representative. "The quotient relation (4.8) always exists" -- saturation is a separate law."""
    _require_congruence(e_x, span.x_support, "E_X")
    _require_congruence(e_y, span.y_support, "E_Y")
    rep_x = _representatives(e_x, span.x_support)
    rep_y = _representatives(e_y, span.y_support)
    return frozenset((rep_x[x], rep_y[y]) for x, y in span.relation)


def determinized_target(span: CarrierSpan) -> Dict[Any, Any]:
    """(4.5)/(4.6): the total map X_0 -> Y_0/K_0 whose graph is R-bar_0. Its totality on the
    REALIZED source support is the content of "the finest target quotient that determinizes the
    realized correspondence"."""
    k0 = determinizing_congruence(span)
    rep = _representatives(k0, span.y_support)
    out: Dict[Any, Any] = {}
    for x, y in span.relation:
        out[x] = rep[y]
    _require_total_determinization(span.x_support, out)
    return out


# ---- section 5: the state absorption theorem -----------------------------------------------------

@dataclass(frozen=True)
class StateAbsorption:
    """Theorem 5.1 in full, with all four equivalent conditions computed independently.

      k0, k1              (4.4) and (4.10)
      first_route         C_0 = K_0 v E_Y (5.1): determinize first, then impose target behavior
      generator           D = R-converse E_X R (11.4): the generator the SECOND route adjoins
      verdict             STATE_ABSORBED / STATE_OBSTRUCTED
      by_containment      condition 3: D subset C_0 -- (0.9) directly
      by_kernel_equality  condition 2: K_1 = C_0
      by_comparison       condition 1: kappa_st injective on classes
      by_elementwise      condition 4: expanded over quadruples (5.4), quantified not derived
      defect_classes      (5.6) 𝔡_st as the C_0-blocks fused by K_1, only the nontrivial ones
      n_target_classes    |Y_0/C_0|, published so a positive verdict on a one-class target is
                          visibly vacuous
      separates_targets   whether the finer side had more than one class at all

    `by_elementwise` is not derived from `by_containment`: it is the quadruple quantifier of (5.4)
    run directly. Two routes to one bit is the cheapest possible net against a transcription error
    in the relational algebra, and the integrity rung requires all four to agree."""
    k0: FrozenSet[Tuple[Any, Any]]
    k1: FrozenSet[Tuple[Any, Any]]
    first_route: FrozenSet[Tuple[Any, Any]]
    generator: FrozenSet[Tuple[Any, Any]]
    verdict: str
    by_containment: bool
    by_kernel_equality: bool
    by_comparison: bool
    by_elementwise: bool
    defect_classes: Tuple[Tuple[Tuple[Any, ...], ...], ...]
    n_target_classes: int
    n_coarse_classes: int
    separates_targets: bool


def state_absorption(span: CarrierSpan, e_x: Any, e_y: Any) -> StateAbsorption:
    """Theorem 5.1: is kappa_st (0.8) an isomorphism?

    (5.3)'s containment K_0 v E_Y subset K_1 is ALWAYS true -- it follows from Delta_{X_0} subset
    E_X via (5.2) -- so it is checked on the integrity rung rather than reported. Its failure would
    mean the relational algebra above is wrong, not that the caller's data is unusual."""
    _require_congruence(e_x, span.x_support, "E_X")
    _require_congruence(e_y, span.y_support, "E_Y")
    k0 = determinizing_congruence(span)
    k1 = quotient_congruence(span, e_x, e_y)
    first = join_congruence(k0, e_y, span.y_support)
    generator = behavioral_ambiguity(span, e_x)
    _require_lax_direction(first, k1)

    by_containment = generator <= first
    by_kernel_equality = first == k1
    fine = classes_of(first, span.y_support)
    coarse = classes_of(k1, span.y_support)
    by_comparison = len(fine) == len(coarse)
    relation = span.relation
    e_x_pairs = frozenset(e_x)
    by_elementwise = all(
        (y, y2) in first
        for x, y in relation for x2, y2 in relation if (x, x2) in e_x_pairs)

    _require_theorem_51(by_containment, by_kernel_equality, by_comparison, by_elementwise)
    verdict = STATE_ABSORBED if by_containment else STATE_OBSTRUCTED

    fused: List[Tuple[Tuple[Any, ...], ...]] = []
    for block in coarse:
        parts = tuple(f for f in fine if f[0] in set(block))
        if len(parts) > 1:
            fused.append(parts)
    return StateAbsorption(
        k0=k0, k1=k1, first_route=first, generator=generator, verdict=verdict,
        by_containment=by_containment, by_kernel_equality=by_kernel_equality,
        by_comparison=by_comparison, by_elementwise=by_elementwise,
        defect_classes=tuple(fused), n_target_classes=len(fine), n_coarse_classes=len(coarse),
        separates_targets=len(fine) > 1)


# ---- section 7.2: relation saturation, kept strictly apart from quotient formation ---------------

@dataclass(frozen=True)
class RelationSaturation:
    """(7.3)–(7.6). `saturated_relation` is R^sat = (q_X x q_Y)^{-1}(R-bar); `verdict` is (7.5).

    Section 7.2 is explicit that this is a STRONGER assertion than anything Theorem 5.1 needs:
    "condition (7.5) is not needed to form R-bar or to prove Theorem 5.1. It is needed only for the
    stronger assertion that the relation face (7.6) is a pullback." The two are therefore separate
    entry points here, and `state_absorption` never consults this one."""
    relation: FrozenSet[Tuple[Any, Any]]
    saturated_relation: FrozenSet[Tuple[Any, Any]]
    verdict: str
    added_pairs: Tuple[Tuple[Any, Any], ...]


def relation_saturation(span: CarrierSpan, e_x: Any, e_y: Any) -> RelationSaturation:
    """(7.3)/(7.5): form R^sat and decide E_X R E_Y = R. The containment R subset R^sat (7.4) is
    an identity of this construction and is checked on the integrity rung."""
    _require_congruence(e_x, span.x_support, "E_X")
    _require_congruence(e_y, span.y_support, "E_Y")
    saturated = relational_compose(relational_compose(frozenset(e_x), span.relation), frozenset(e_y))
    _require_saturation_direction(span.relation, saturated)
    added = tuple(sorted(saturated - span.relation, key=repr))
    return RelationSaturation(
        relation=span.relation, saturated_relation=saturated,
        verdict=SATURATED if not added else UNSATURATED, added_pairs=added)


# ---- section 11.1: THE ONE ABSORPTION CALCULUS, as the generic route both sides tie to ----------

@dataclass(frozen=True)
class AbsorptionComparison:
    """(11.2)/(11.3) as a standalone object: given a first-route closure C_0, a new generator D,
    and a closure operator Cl, the comparison C_0 -> Cl(C_0 union D) is invertible exactly when
    D subset C_0.

    Section 11.1 says the state and symmetry laws "are two realizations of the same closure
    pattern", and that "the interchange problem is a critical-pair problem for closure operators:
    did the first route already absorb every generator introduced by the second?" This drawer takes
    that literally: BOTH sides are computed through here as well as through their own route, and a
    disagreement is an integrity halt. That is the note's own unification used as a two-route tie
    rather than restated as prose."""
    absorbed: bool
    second_route_equals_first: bool
    n_first: int
    n_second: int


def absorption_comparison(first_route: Any, generator: Any, closure) -> AbsorptionComparison:
    """The generic critical-pair test. `closure` is any callable taking a set of generators to its
    closure; the state side passes EqCl on Y_0 and the symmetry side passes normal closure in Q."""
    first = frozenset(first_route)
    gen = frozenset(generator)
    second = frozenset(closure(first | gen))
    return AbsorptionComparison(
        absorbed=gen <= first, second_route_equals_first=second == first,
        n_first=len(first), n_second=len(second))


# ---- section 6: the symmetry side. The Goursat crystal is IMPORTED, never re-derived ------------

@dataclass(frozen=True)
class IncidenceSymmetry:
    """(6.1): a subdirect internal group relation J <= A x B acting on the two carriers.

      a_group, b_group   the endpoint symmetry groups, as goursat_crystal FiniteGroups
      j_group            J itself, presented as a group on the declared pairs
      left_leg/right_leg the two projections, as validated homomorphisms
      x_action/y_action  (element, point) -> point, total, by permutations
      x_support/y_support  the carriers those actions act on, carried explicitly rather than
                         recovered from the action table's key order
      span               the goursat_crystal span A <-p- J -q-> B (their (0.3), our (6.1))

    Every hypothesis of Theorem 6.1 is validated at construction: J subdirect, both actions by
    permutations, both congruences preserved, and R preserved."""
    a_group: Any
    b_group: Any
    j_group: Any
    left_leg: Any
    right_leg: Any
    x_action: Mapping[Tuple[Any, Any], Any]
    y_action: Mapping[Tuple[Any, Any], Any]
    x_support: Tuple[Any, ...]
    y_support: Tuple[Any, ...]
    span: Any


def incidence_symmetry(a_group: Any, b_group: Any, j_pairs: Sequence[Tuple[Any, Any]],
                       span: CarrierSpan, e_x: Any, e_y: Any,
                       x_action: Mapping[Tuple[Any, Any], Any],
                       y_action: Mapping[Tuple[Any, Any], Any]) -> IncidenceSymmetry:
    """Build and VALIDATE the incidence symmetry (6.1) together with its endpoint actions.

    The subdirectness check is not decorative: Theorem 2.1 of the imported Goursat drawer takes
    A = p(J) and B = q(J), so a J that fails to surject would silently redefine the endpoint groups
    and every M below with them."""
    pairs = tuple(j_pairs)
    _require_carrier(pairs, "incidence relation J")
    a_set, b_set = set(a_group.elements), set(b_group.elements)
    for pair in pairs:
        if not isinstance(pair, tuple) or len(pair) != 2:
            raise IncidenceSymmetryRefusal("an element of J is not an ordered pair",
                                           element=repr(pair))
        if pair[0] not in a_set or pair[1] not in b_set:
            raise IncidenceSymmetryRefusal("an element of J lies outside A x B",
                                           element=repr(pair))
    pos = {p: i for i, p in enumerate(pairs)}
    rows: List[List[int]] = []
    for (a1, b1) in pairs:
        row: List[int] = []
        for (a2, b2) in pairs:
            product = (a_group.mul(a1, a2), b_group.mul(b1, b2))
            if product not in pos:
                raise IncidenceSymmetryRefusal(
                    "the declared J is not closed under multiplication, so it is not a subgroup "
                    "of A x B", left=repr((a1, b1)), right=repr((a2, b2)),
                    product=repr(product))
            row.append(pos[product])
        rows.append(row)
    j_group = gc.group("J", pairs, tuple(tuple(r) for r in rows))
    left_leg = gc.hom("piA", j_group, a_group, tuple(a for a, _ in pairs))
    right_leg = gc.hom("piB", j_group, b_group, tuple(b for _, b in pairs))
    if set(left_leg.image) != a_set or set(right_leg.image) != b_set:
        raise IncidenceSymmetryRefusal(
            "the declared J is not SUBDIRECT: section 6 requires both projections to be onto, and "
            "the imported Goursat construction takes A = p(J) and B = q(J)",
            a_covered=len(set(left_leg.image)), a_order=len(a_set),
            b_covered=len(set(right_leg.image)), b_order=len(b_set))
    _require_permutation_action(a_group, span.x_support, x_action, "A on X_0")
    _require_permutation_action(b_group, span.y_support, y_action, "B on Y_0")
    _require_congruence(e_x, span.x_support, "E_X")
    _require_congruence(e_y, span.y_support, "E_Y")
    _require_invariance(a_group, span.x_support, x_action, e_x, "E_X under A")
    _require_invariance(b_group, span.y_support, y_action, e_y, "E_Y under B")
    for (a, b) in pairs:
        for x, y in span.relation:
            if (x_action[(a, x)], y_action[(b, y)]) not in span.relation:
                raise IncidenceSymmetryRefusal(
                    "the declared J does not preserve R, which is hypothesis 2 of Theorem 7.1 and "
                    "the standing assumption of section 6",
                    incidence=repr((a, b)), pair=repr((x, y)))
    return IncidenceSymmetry(
        a_group=a_group, b_group=b_group, j_group=j_group,
        left_leg=left_leg, right_leg=right_leg,
        x_action=dict(x_action), y_action=dict(y_action),
        x_support=span.x_support, y_support=span.y_support,
        span=gc.span("incidence", left_leg, right_leg))


def invisible_kernel(group: Any, carrier: Sequence[Any],
                     act: Mapping[Tuple[Any, Any], Any], congruence: Any) -> Tuple[Any, ...]:
    """(6.4): the FULL kernel of the action on the behavioral quotient --
    L = {a : a . x is congruent to x for every x}.

    Section 6 is explicit about why the full kernel and not an arbitrary invisible subgroup:
    "using the full kernels, rather than arbitrary invisible subgroups, makes the factorization and
    interchange conditions below necessary as well as sufficient." A drawer that accepted a
    declared invisible subgroup would report SUFFICIENT conditions as exact ones."""
    pairs = frozenset(congruence)
    items = tuple(carrier)
    out = tuple(g for g in group.elements
                if all((act[(g, x)], x) in pairs for x in items))
    _require_normal_kernel(group, out)
    return out


def normal_closure(group: Any, subset: Sequence[Any]) -> Tuple[Any, ...]:
    """The normal closure <subset>^nor: the least normal subgroup containing it, by closing under
    conjugation and multiplication. Exact and terminating -- the closure stabilizes in at most
    |group| rounds because each round either grows the set or stops."""
    idx = set()
    for x in subset:
        idx.add(group.index_of(x))
    idx.add(group.identity_index)
    changed = True
    while changed:
        changed = False
        for g in range(group.order):
            gi = group.inverses[g]
            for a in tuple(idx):
                c = group.table[group.table[g][a]][gi]
                if c not in idx:
                    idx.add(c)
                    changed = True
        for a in tuple(idx):
            for b in tuple(idx):
                p = group.table[a][b]
                if p not in idx:
                    idx.add(p)
                    changed = True
            if group.inverses[a] not in idx:
                idx.add(group.inverses[a])
                changed = True
    return tuple(group.elements[i] for i in sorted(idx))


@dataclass(frozen=True)
class SymmetryAbsorption:
    """Theorem 6.1 with (6.5)–(6.11), on top of the IMPORTED Goursat crystal.

      crystal          the goursat_crystal.GoursatCrystal for the span A <-p- J -q-> B (6.3)
      q_group          Q, presented as a group on the cosets of N_A in A
      l_a, l_b         (6.4)'s full behavioral kernels
      m_a, m_b         (0.12)'s normal closures of their images in Q
      m_join           M_A v M_B, the kernel of the second route (6.7)
      verdict          SYMMETRY_SHARED / SYMMETRY_ORIENTED / SYMMETRY_OBSTRUCTED
      common_q         (6.10)'s receipt: N_A subset L_A and N_B subset L_B
      defect           𝔡_sym = (M_A v M_B)/M_B (6.8), as its coset count
      effective_orders (|Q/M_A|, |Q/M_B|): the two effective endpoint symmetry groups (6.5)

    `common_q` is published as a SEPARATE verdict rather than folded into the main one, because
    section 6.2 is emphatic that it is a different condition: "separate descended actions are not
    enough: they must arise from this one identified Goursat object"."""
    crystal: Any
    q_group: Any
    l_a: Tuple[Any, ...]
    l_b: Tuple[Any, ...]
    m_a: Tuple[Any, ...]
    m_b: Tuple[Any, ...]
    m_join: Tuple[Any, ...]
    verdict: str
    common_q: str
    defect: int
    effective_orders: Tuple[int, int]
    by_containment: bool
    by_join_equality: bool


def symmetry_absorption(sym: IncidenceSymmetry, e_x: Any, e_y: Any) -> SymmetryAbsorption:
    """Theorem 6.1: is kappa_sym (0.13) an isomorphism?

    The Goursat crystal itself is not computed here. `goursat_crystal.goursat_crystal` already
    proves and builds (0.6)'s Theta -- well-definedness, bijectivity, the homomorphism law, and the
    inverse by the symmetric formula -- which is verbatim this note's (2.10)/(6.3), and the note
    says so ("no new group-level proof is needed"). This function forms Q from that crystal's own
    N_A, transports B's cosets across Theta, and does the section 6 work that is genuinely new:
    the full behavioral kernels, their normal closures, and the absorption test."""
    crystal = gc.goursat_crystal(sym.span)
    a_group, b_group = sym.a_group, sym.b_group
    q_group, coset_of_a = _quotient_group(a_group, crystal.left_kernel, "Q")
    _require_crystal_agreement(crystal, q_group)

    theta_inverse = {tuple(right): tuple(left) for left, right in crystal.crystal}
    _, coset_of_b = _quotient_group(b_group, crystal.right_kernel, "QB")

    l_a = invisible_kernel(a_group, sym.x_support, sym.x_action, e_x)
    l_b = invisible_kernel(b_group, sym.y_support, sym.y_action, e_y)

    image_a = tuple({coset_of_a[a] for a in l_a})
    image_b = tuple({theta_inverse[coset_of_b[b]] for b in l_b})
    m_a = normal_closure(q_group, image_a)
    m_b = normal_closure(q_group, image_b)
    m_join = normal_closure(q_group, tuple(m_a) + tuple(m_b))

    by_containment = set(m_a) <= set(m_b)
    by_join_equality = set(m_join) == set(m_b)
    _require_theorem_61(by_containment, by_join_equality)

    if by_containment:
        verdict = SYMMETRY_SHARED if set(m_a) == set(m_b) else SYMMETRY_ORIENTED
    else:
        verdict = SYMMETRY_OBSTRUCTED
    common = (COMMON_Q_FORMED
              if set(crystal.left_kernel) <= set(l_a) and set(crystal.right_kernel) <= set(l_b)
              else COMMON_Q_UNFORMED)
    return SymmetryAbsorption(
        crystal=crystal, q_group=q_group, l_a=l_a, l_b=l_b, m_a=m_a, m_b=m_b, m_join=m_join,
        verdict=verdict, common_q=common,
        defect=len(m_join) // len(m_b),
        effective_orders=(q_group.order // len(m_a), q_group.order // len(m_b)),
        by_containment=by_containment, by_join_equality=by_join_equality)


def graph_symmetry_law(sym: IncidenceSymmetry, e_x: Any, e_y: Any) -> bool:
    """(9.7): when J = Gamma_phi is the graph of a homomorphism, the symmetry absorption law reduces
    to phi(L_A) subset L_B. Computed DIRECTLY from the legs, so section 9's reduction is a checked
    agreement with `symmetry_absorption` rather than an assertion."""
    l_a = invisible_kernel(sym.a_group, sym.x_support, sym.x_action, e_x)
    l_b = frozenset(invisible_kernel(sym.b_group, sym.y_support, sym.y_action, e_y))
    partners: Dict[Any, List[Any]] = {}
    for a, b in sym.j_group.elements:
        partners.setdefault(a, []).append(b)
    return all(all(b in l_b for b in partners[a]) for a in l_a)


# ---- section 2: the packet, on the X1 finite-groupoid engine ------------------------------------

@dataclass(frozen=True)
class Bibundle:
    """(0.1)/(0.2): a selected two-sided internal action object on the finite reduct.

      left, right          the endpoint groupoids G and H (X1 FiniteGroupoids)
      witness              P, the declared witness carrier
      anchor_left/right    a : P -> G_0 and b : P -> H_0 (0.2), total
      left_action          (arrow of G, point) -> point, defined when source(arrow) = a(point)
      right_action         (arrow of H, point) -> point, defined when source(arrow) = b(point)

    THE RIGHT ACTION IS STORED AS A LEFT H-ACTION, deliberately and with the note's own reason. A
    right H-action is exactly a left H^op-action, and the note writes the transport groupoid as
    𝒜_P ⋉ P ⋊ 𝔅_P^op (2.13) precisely because of it: with both sides stored as left actions the
    stabilizer relation (2.5) is a subgroup of Isot_G x Isot_H^op, which is what makes it a group
    at all. Storing a genuine right action and silently reading it left-handed would make (2.5)
    fail to be closed, and `_require_stabilizer_closed` would fire on well-formed input."""
    left: Any
    right: Any
    witness: Tuple[Any, ...]
    anchor_left: Mapping[Any, Any]
    anchor_right: Mapping[Any, Any]
    left_action: Mapping[Tuple[Any, Any], Any]
    right_action: Mapping[Tuple[Any, Any], Any]


def bibundle(left: Any, right: Any, witness: Sequence[Any],
             anchor_left: Mapping[Any, Any], anchor_right: Mapping[Any, Any],
             left_action: Mapping[Tuple[Any, Any], Any],
             right_action: Mapping[Tuple[Any, Any], Any]) -> Bibundle:
    """Build and VALIDATE the two-sided action object: anchors total and landing in the endpoint
    object sets, both action tables total exactly where the anchors make them composable, anchor
    equivariance, both unit and composition laws, and the COMMUTATION law."""
    points = tuple(witness)
    _require_carrier(points, "bibundle witness object P")
    _require_budget(len(points), MAX_WITNESS, "bibundle witness object P")
    for role, gpd, anchor in (("left", left, anchor_left), ("right", right, anchor_right)):
        obj = set(gpd.objects)
        for p in points:
            if p not in anchor:
                raise BibundleShapeRefusal(f"the {role} anchor is partial on P",
                                           role=role, point=repr(p))
            if anchor[p] not in obj:
                raise BibundleShapeRefusal(
                    f"the {role} anchor lands outside the endpoint object set",
                    role=role, point=repr(p), value=repr(anchor[p]))
    _require_action_table(left, points, anchor_left, left_action, "left")
    _require_action_table(right, points, anchor_right, right_action, "right")
    # anchor equivariance: the OTHER anchor is untouched by each side's action.
    for arrow in left.arrows:
        for p in points:
            if left.source[arrow] == anchor_left[p] \
                    and anchor_right[left_action[(arrow, p)]] != anchor_right[p]:
                raise BibundleShapeRefusal(
                    "the left action moved the right anchor; the two anchors are independent",
                    role="left", arrow=repr(arrow), point=repr(p))
    for arrow in right.arrows:
        for p in points:
            if right.source[arrow] == anchor_right[p] \
                    and anchor_left[right_action[(arrow, p)]] != anchor_left[p]:
                raise BibundleShapeRefusal(
                    "the right action moved the left anchor; the two anchors are independent",
                    role="right", arrow=repr(arrow), point=repr(p))
    for arrow in left.arrows:
        for other in right.arrows:
            for p in points:
                if left.source[arrow] != anchor_left[p] or right.source[other] != anchor_right[p]:
                    continue
                if left_action[(arrow, right_action[(other, p)])] \
                        != right_action[(other, left_action[(arrow, p)])]:
                    raise BibundleShapeRefusal(
                        "the two actions do not COMMUTE; commutation is what makes the stabilizer "
                        "relation (2.5) a subgroup object rather than a bare subset",
                        left_arrow=repr(arrow), right_arrow=repr(other), point=repr(p))
    return Bibundle(left=left, right=right, witness=points,
                    anchor_left=dict(anchor_left), anchor_right=dict(anchor_right),
                    left_action=dict(left_action), right_action=dict(right_action))


def replete_supports(bib: Bibundle) -> Tuple[Any, Any]:
    """(2.1)/(2.2): A_0 = im a and B_0 = im b, and the FULL internal subgroupoids on them.

    "The action axioms make A_0 and B_0 invariant under every endpoint arrow incident to a reached
    object", so the full subgroupoid on the realized image is replete in the reachable part. This
    support cell is necessary in the note's own words: "isotropy alone cannot distinguish two
    discrete reached objects from one" -- which is control 10.1."""
    return (_full_subgroupoid(bib.left, _ordered_image(bib.witness, bib.anchor_left)),
            _full_subgroupoid(bib.right, _ordered_image(bib.witness, bib.anchor_right)))


def stabilizer_span(bib: Bibundle, point: Any) -> Any:
    """(2.4)–(2.7) at one witness: the stabilizer relation S_x = {(g,h) : g.x = x.h} together with
    its two projections, returned as a goursat_crystal SPAN.

    S_x is a subgroup of Isot_G(a(x)) x Isot_H(b(x))^op -- note the op, and see the `Bibundle`
    docstring for why the multiplication is (g,h)(g',h') = (g.g', h'.h). Closure is a THEOREM
    (section 2.2: "commutation of the two actions makes S_P a subgroup object"), so a product that
    escapes is an integrity halt about this drawer's own construction, not a caller error."""
    _require_witness(bib, point)
    left_iso = _as_gc_group(x1.vertex_group(bib.left, bib.anchor_left[point]), "IsotG")
    right_iso_op = _opposite_group(_as_gc_group(x1.vertex_group(bib.right,
                                                                bib.anchor_right[point]), "IsotH"))
    elements = tuple(
        (g, h) for g in left_iso.elements for h in right_iso_op.elements
        if bib.left_action[(g, point)] == bib.right_action[(h, point)])
    _require_stabilizer_closed(elements, left_iso, right_iso_op, point)
    pos = {e: i for i, e in enumerate(elements)}
    rows = tuple(
        tuple(pos[(left_iso.mul(g1, g2), right_iso_op.mul(h1, h2))] for (g2, h2) in elements)
        for (g1, h1) in elements)
    s_group = gc.group("S", elements, rows)
    p_leg = gc.hom("p", s_group, left_iso, tuple(g for g, _ in elements))
    q_leg = gc.hom("q", s_group, right_iso_op, tuple(h for _, h in elements))
    return gc.span("stabilizer", p_leg, q_leg)


def fiber_crystal(bib: Bibundle, point: Any) -> Any:
    """(2.10)–(2.12): Q_P = A_P/N_P^G -> B_P/N_P^H at one witness, and the bicartesian diamond.

    IMPORTED WHOLE. The note itself says "no new group-level proof is needed: (2.10)-(2.12) are the
    exact internal Goursat construction already established, now applied to the stabilizer relation
    formed over the witness object". This drawer forms the stabilizer relation and calls the
    shipped construction; it reproves nothing."""
    return gc.goursat_crystal(stabilizer_span(bib, point))


def transport_arrows(bib: Bibundle) -> Tuple[Tuple[Any, Any, Any, Any], ...]:
    """The arrows of (2.13)'s simultaneous-transport groupoid, as (source, gamma, eta, target)
    quadruples: gamma : a(x) -> a(x'), eta : b(x) -> b(x'), and eta . (gamma . x) = x'.

    Enumerated as plain data as well as assembled into a groupoid, because `conjugacy_framing`
    needs the arrows and not the tables, and the note's bitorsor control (10.2) is the one plant
    where the arrow count is large while the framing computation is small."""
    out: List[Tuple[Any, Any, Any, Any]] = []
    for x in bib.witness:
        for gamma in bib.left.arrows:
            if bib.left.source[gamma] != bib.anchor_left[x]:
                continue
            moved = bib.left_action[(gamma, x)]
            for eta in bib.right.arrows:
                if bib.right.source[eta] != bib.anchor_right[x]:
                    continue
                out.append((x, gamma, eta, bib.right_action[(eta, moved)]))
    return tuple(out)


def transport_groupoid(bib: Bibundle) -> Any:
    """(2.13)'s 𝒲_P = 𝒜_P ⋉ P ⋊ 𝔅_P^op, built and validated THROUGH the X1 engine.

    Objects are the points of P; an arrow x -> x' is a compatible triple, encoded as (x, gamma,
    eta) since the target is then determined. Composition is componentwise in the endpoint
    groupoids, which is exactly why the engine's associativity and inverse validation is the right
    check to run: if the encoding were wrong the composite would land on the wrong target and
    `groupoid(...)` would refuse it."""
    quadruples = transport_arrows(bib)
    arrows = tuple((x, gamma, eta) for x, gamma, eta, _ in quadruples)
    _require_budget(len(arrows), MAX_WITNESS * MAX_WITNESS, "transport groupoid arrows")
    target = {(x, gamma, eta): tgt for x, gamma, eta, tgt in quadruples}
    source = {a: a[0] for a in arrows}
    identity = {x: (x, bib.left.identity[bib.anchor_left[x]],
                    bib.right.identity[bib.anchor_right[x]]) for x in bib.witness}
    inverse = {(x, gamma, eta): (target[(x, gamma, eta)], bib.left.inverse[gamma],
                                 bib.right.inverse[eta]) for (x, gamma, eta) in arrows}
    arrow_set = set(arrows)
    compose: Dict[Tuple[Any, Any], Any] = {}
    for second in arrows:
        for first in arrows:
            if target[first] != source[second]:
                continue
            composite = (first[0], bib.left.compose[(second[1], first[1])],
                         bib.right.compose[(second[2], first[2])])
            _require_transport_closed(composite, arrow_set, first, second)
            compose[(second, first)] = composite
    return x1.groupoid(bib.witness, arrows, source, target, identity, inverse, compose)


def incidence_inertia(bib: Bibundle) -> Any:
    """(2.15)/(2.16): I(P) = 𝒲_P ⋉ S_P, the Grothendieck construction, built through the X1 engine.

    Objects are pairs (x, s) with s in S_x; an arrow (x, s) -> (x', s') is a transport arrow w with
    w . s = s' by (2.13)'s conjugation formula. "The groupoid (2.15) additionally remembers witness
    objects, their transport, and their incidence with endpoint inertia" -- which is exactly what
    control 10.1 measures and the band alone loses."""
    fibers = {x: tuple(stabilizer_span(bib, x).apex.elements) for x in bib.witness}
    objects = tuple((x, s) for x in bib.witness for s in fibers[x])
    object_set = set(objects)
    arrows: List[Any] = []
    target_of: Dict[Any, Any] = {}
    for x, gamma, eta, x2 in transport_arrows(bib):
        for s in fibers[x]:
            moved = _transport_stabilizer(bib, gamma, eta, s)
            _require_transport_lands(moved, fibers[x2], x, x2)
            key = ((x, s), (x, gamma, eta), (x2, moved))
            arrows.append(key)
            target_of[key] = (x2, moved)
    arrows = tuple(arrows)
    source = {a: a[0] for a in arrows}
    identity = {(x, s): ((x, s), (x, bib.left.identity[bib.anchor_left[x]],
                                  bib.right.identity[bib.anchor_right[x]]), (x, s))
                for (x, s) in objects}
    inverse = {a: (a[2], (a[2][0], bib.left.inverse[a[1][1]], bib.right.inverse[a[1][2]]), a[0])
               for a in arrows}
    arrow_set = set(arrows)
    compose: Dict[Tuple[Any, Any], Any] = {}
    for second in arrows:
        for first in arrows:
            if target_of[first] != source[second]:
                continue
            composite = (first[0], (first[0][0], bib.left.compose[(second[1][1], first[1][1])],
                                    bib.right.compose[(second[1][2], first[1][2])]),
                         target_of[second])
            _require_transport_closed(composite, arrow_set, first, second)
            compose[(second, first)] = composite
    _require_object_roster(objects, object_set)
    return x1.groupoid(objects, arrows, source, target_of, identity, inverse, compose)


def inertia_projection(bib: Bibundle, side: str) -> Dict[Any, Any]:
    """(2.16): the object map of I(P) -> I𝒜_P or I(P) -> I𝔅_P.

    The targets are the engine's own `inertia_groupoid` of the replete supports, so "the incidence
    inertia correspondence" is a pair of maps into objects this module did not invent."""
    if side not in ("left", "right"):
        raise CellRosterRefusal("an inertia projection side must be 'left' or 'right'",
                                requested=repr(side), roster=("left", "right"))
    out: Dict[Any, Any] = {}
    for x in bib.witness:
        for (g, h) in stabilizer_span(bib, x).apex.elements:
            out[(x, (g, h))] = ((bib.anchor_left[x], g) if side == "left"
                                else (bib.anchor_right[x], h))
    return out


@dataclass(frozen=True)
class ConjugacyFraming:
    """The COMPUTED half of (2.14): "changing a witness frame changes the displayed fiber group by
    inner conjugacy. The unframed invariant is consequently the band."

    THIS IS NOT THE BAND. The band 𝒬_P : 𝒲_P -> Grp_conj is a functor into a 2-category and is
    graded BICATEGORICAL_GATED in the packet ledger. What is computed here is the measurement that
    makes the band the right object: over every pair of PARALLEL transport arrows x -> x', the two
    induced identifications of S_x with S_{x'} differ by an inner automorphism of S_x.

      n_parallel_pairs   how many parallel pairs were tested
      all_inner          every one differed by an inner automorphism (2.13)
      nontrivial_pairs   how many differed by a NON-IDENTITY inner automorphism

    `nontrivial_pairs` is the non-vacuity witness and it is load-bearing: on an abelian bitorsor
    every inner automorphism is the identity, so `all_inner` would be True for want of anything to
    conjugate. Control 10.2 is stated for a general group and only bites on a nonabelian one."""
    n_parallel_pairs: int
    all_inner: bool
    nontrivial_pairs: int


def conjugacy_framing(bib: Bibundle) -> ConjugacyFraming:
    """(2.13)/(2.14) measured: is the framing ambiguity exactly inner, and is it nontrivial?"""
    by_endpoints: Dict[Tuple[Any, Any], List[Tuple[Any, Any]]] = {}
    for x, gamma, eta, x2 in transport_arrows(bib):
        by_endpoints.setdefault((x, x2), []).append((gamma, eta))
    n_pairs = 0
    nontrivial = 0
    all_inner = True
    for (x, _x2), transports in by_endpoints.items():
        fiber = tuple(stabilizer_span(bib, x).apex.elements)
        if len(transports) < 2 or not fiber:
            continue
        base_gamma, base_eta = transports[0]
        base = {s: _transport_stabilizer(bib, base_gamma, base_eta, s) for s in fiber}
        inverse_base = {v: k for k, v in base.items()}
        _require_transport_bijective(inverse_base, fiber, x)
        inner = _inner_automorphisms(bib, x, fiber)
        for gamma, eta in transports[1:]:
            n_pairs += 1
            moved = tuple(_transport_stabilizer(bib, gamma, eta, s) for s in fiber)
            _require_transport_lands_all(moved, tuple(inverse_base), x)
            sigma = tuple(inverse_base[m] for m in moved)
            if sigma not in inner:
                all_inner = False
            elif sigma != fiber:
                nontrivial += 1
    _require_framing_inner(all_inner, n_pairs)
    return ConjugacyFraming(n_parallel_pairs=n_pairs, all_inner=all_inner,
                            nontrivial_pairs=nontrivial)


def honest_joint_kernel(bib: Bibundle, point: Any) -> Tuple[Any, ...]:
    """(2.17): S_P is a subobject of G_P x_P H_P, so the kernel of the joint endpoint map is
    TRIVIAL. Section 12 nonclaim 4 in executable form -- "an honest bibundle has no further
    intrinsic common kernel beyond the one-sided invisible subgroups"."""
    crystal = fiber_crystal(bib, point)
    return crystal.gauge


def witness_gauge(presented_span: Any) -> Tuple[Any, ...]:
    """(2.19)/(2.20): the hidden gauge K_{0,P} of a RETAINED nonfaithful witness presentation.

    Reads the imported crystal's own K_0 = ker p intersect ker q (their (2.8)), which is the same
    object: "a nontrivial pure witness gauge appears only when an additional, possibly nonfaithful,
    witness-groupoid presentation is retained", and "it cannot be recovered from P, I(P), or 𝒬_P".
    Control 10.3 is exactly this, and it is the reason the extension (2.20) is a separate packet
    cell rather than a derived one."""
    return gc.goursat_crystal(presented_span).gauge


# ---- section 8: exact base change of the receipt --------------------------------------------------

def pullback_span(span: CarrierSpan, index: Mapping[Any, Any],
                  fibre: Mapping[Any, Sequence[Any]]) -> CarrierSpan:
    """(8.1): exact slice pullback of the carrier span along f : V -> U.

    On the reduct, `index` is the structure map of the apex to U and `fibre` gives f^{-1}(u) for
    each u in U; the pullback apex is {(w, v) : v in f^{-1}(index(w))} with the maps transported.
    Theorem 8.1 says pullback preserves X_0, Y_0, R, E_X, E_Y, K_0, K_1 and carries kappa_st to
    the comparison formed after pullback; the preservation is CHECKED in the gate against the
    congruences pulled back alongside."""
    pairs: List[Tuple[Any, Any]] = []
    for w in span.apex:
        if w not in index:
            raise CarrierSpanRefusal("the apex structure map to U is partial",
                                     role="index", apex_element=repr(w),
                                     apex_size=len(span.apex))
        for v in fibre.get(index[w], ()):
            pairs.append((w, v))
    apex = tuple(pairs)
    _require_carrier(apex, "pullback apex")
    return carrier_span(apex, {(w, v): (span.source_map[w], v) for w, v in apex},
                        {(w, v): (span.target_map[w], v) for w, v in apex})


def pullback_congruence(congruence: Any, support: Sequence[Any],
                        fibre_of: Mapping[Any, Sequence[Any]]) -> FrozenSet[Tuple[Any, Any]]:
    """The companion pullback of an effective equivalence relation. Pullback preserves effective
    equivalence relations, which is why (8.1) can list E_X and E_Y beside the images."""
    items = set(support)
    return frozenset(((x, v), (y, v))
                     for x, y in congruence if x in items and y in items
                     for v in fibre_of.get(x, ()) if v in set(fibre_of.get(y, ())))


# ---- the typed ledgers: what the NOTE claims, beside how THIS DRAWER knows it --------------------

@dataclass(frozen=True)
class CellRow:
    """One packet or cube cell, with its note citation, its status, and -- separately -- the grade
    at which this drawer knows it.

      cell      the name, validated against its declared roster (section 7.86)
      status    what the NOTE proves for that cell
      grade     how THIS DRAWER knows it (GRADES)
      citation  the note's own equation or theorem reference
      residue   what the grade does NOT cover, required whenever the grade is not computed

    The two middle fields must never merge. A cell may be proved in the note and gated here; that
    is not a contradiction, it is the honest report."""
    cell: str
    status: str
    grade: str
    citation: str
    residue: Optional[str] = None


def validate_cell_row(row: CellRow, roster: Tuple[str, ...]) -> None:
    """Every field of a ledger row against its declared vocabulary (section 7.86)."""
    if row.cell not in roster:
        raise CellRosterRefusal("the requested cell is not in its declared roster",
                                requested=row.cell, roster=roster)
    if row.grade not in GRADES:
        raise CellRosterRefusal("the requested grade is not in its declared roster",
                                requested=row.grade, roster=GRADES)
    if not row.citation:
        raise CellRosterRefusal(
            "a ledger row carries no citation; the whole value of a translated ledger is that "
            "every row names where in the note it comes from", requested=row.cell, roster=roster)
    if row.grade in NON_COMPUTED_GRADES and not row.residue:
        raise CellRosterRefusal(
            "a gated row must name the residue the missing layer would supply; an unexplained "
            "gate is indistinguishable from an omission", requested=row.cell, roster=roster)


def computed_status(row: CellRow) -> str:
    """The status of a cell THIS DRAWER computed. Refuses by type on any non-computed grade.

    The phantom-green guard at the consumer's entry point. A caller that wants a verdict gets one
    only where the drawer earned it, and gets a typed refusal naming the missing layer otherwise."""
    validate_cell_row(row, PACKET_CELLS + CUBE_CELLS)
    if row.grade in NON_COMPUTED_GRADES:
        raise CoherenceGradeRefusal(
            "the requested cell's status is not computed by this drawer; the strict finite-groupoid "
            "engine has no type for the layer it needs. Read the row's status and grade together",
            cell=row.cell, grade=row.grade, residue=row.residue, note_status=row.status)
    return row.status


def packet_ledger() -> Tuple[CellRow, ...]:
    """(0.3)'s eight packet cells with this drawer's grade beside each status.

    Seven are computed -- five of them THROUGH the X1 engine -- and one, the band, parts company:
    the note proves it, and this drawer grades it BICATEGORICAL_GATED because 𝐆𝐫𝐩_conj is a
    2-category with inner-conjugacy 2-cells that a strict engine cannot represent."""
    rows = (
        CellRow("replete_supports", "replete in the reachable parts of G and H", GRADE_X1,
                "(2.1)/(2.2): A_0 = im a, B_0 = im b, full subgroupoids on them"),
        CellRow("witness_transport", "an action groupoid on the points of P", GRADE_X1,
                "(2.13): W_P = A_P x P x B_P^op, transport by simultaneous conjugation"),
        CellRow("stabilizer_relation", "a subgroup object of G_P x_P H_P", GRADE_COMPUTED,
                "(2.5)/(2.6)/(2.17): S_P = {(g,x,h) : g.x = x.h}, with trivial joint kernel"),
        CellRow("goursat_quotient", "Q_P = A_P/N_P^G isomorphic to B_P/N_P^H", GRADE_IMPORTED,
                "(2.10)-(2.12): the exact internal Goursat construction, applied to S_P",
                residue="the construction and its bicartesian diamond are goursat_crystal's "
                        "Theorem 2.1, called rather than reproved here"),
        CellRow("incidence_inertia", "remembers witnesses, transport and endpoint incidence",
                GRADE_X1, "(2.15): I(P) = W_P x S_P, the Grothendieck construction"),
        CellRow("inertia_projections", "the incidence-inertia correspondence", GRADE_X1,
                "(2.16): I A_P <- I(P) -> I B_P over the engine's own inertia groupoids"),
        CellRow("conjugacy_band", "the unframed invariant is a band, not a framed group",
                GRADE_BICATEGORICAL,
                "(2.14): Q_P : W_P -> Grp_conj, retaining inner-conjugacy 2-cells",
                residue="the strict engine has NO 2-categorical layer; what is computed instead "
                        "is conjugacy_framing, the measurement that the framing ambiguity between "
                        "two parallel transports is exactly inner (2.13) and is nontrivial on a "
                        "nonabelian bitorsor -- control 10.2's content, not the band object"),
        CellRow("hidden_gauge", "extra presentation data, not intrinsic to P", GRADE_IMPORTED,
                "(2.18)-(2.20): K_{0,P} = ker(S~_P -> A_P x_P B_P) and its extension",
                residue="read as goursat_crystal's K_0 = ker p intersect ker q; the EXTENSION "
                        "(2.20) as a classified object is not formed here"),
    )
    for row in rows:
        validate_cell_row(row, PACKET_CELLS)
    _require_no_phantom_green(rows)
    return rows


def cube_ledger() -> Tuple[CellRow, ...]:
    """Section 7's cube: three quotient directions, two comparison edges, the action faces, the
    retained apex receipt, saturation, base change, descent, and the bicategorical pasting."""
    rows = (
        CellRow("behavioral_quotient", "effective quotients by E_X and E_Y", GRADE_COMPUTED,
                "(4.7)/(4.8): q_X, q_Y and the quotient relation R-bar"),
        CellRow("target_determinization", "K_0 is the finest determinizing congruence",
                GRADE_COMPUTED, "(4.4)-(4.6): K_0 = EqCl(R-converse R) and the total map"),
        CellRow("goursat_determinization", "Q is the finest common symmetry on the seam",
                GRADE_IMPORTED, "(6.2)/(6.3): N_A, N_B and Q = A/N_A iso B/N_B",
                residue="the crystal is goursat_crystal's Theorem 2.1, called not reproved"),
        CellRow("state_comparison", "kappa_st invertible exactly under (0.9)", GRADE_COMPUTED,
                "Theorem 5.1, all four equivalent conditions computed independently"),
        CellRow("symmetry_comparison", "kappa_sym invertible exactly under (0.14)", GRADE_COMPUTED,
                "Theorem 6.1, with (6.11)'s equality condition kept separate"),
        CellRow("action_faces", "the relation and its apex lift are incidence-equivariant",
                GRADE_COMPUTED, "section 7.1: J preserves R and the lift is validated at entry"),
        CellRow("apex_receipt", "the lifted J-action need not factor through the quotient",
                GRADE_COMPUTED,
                "(7.1): KP(s,t) retained; section 7.1's closing E_S conditions NOT assumed"),
        CellRow("relation_saturation", "necessary and sufficient for exact recovery (7.6)",
                GRADE_COMPUTED, "(7.3)-(7.5): R^sat and E_X R E_Y = R"),
        CellRow("base_change", "every listed cell commutes with exact slice pullback",
                GRADE_COMPUTED, "Theorem 8.1 (8.1), on the finite fibre product"),
        CellRow("effective_descent", "complete strict data glue; a band alone does not",
                GRADE_X1, "Theorems 3.2/8.2 and section 3.1, via the engine's Cech datum",
                residue="this drawer forms NO descent object of its own: the Cech layer is the "
                        "engine's (cech_datum, descent_verdict, holonomy) and what is computed is "
                        "section 3.1's separation -- a datum whose band closes while its bibundle "
                        "cocycle does not -- rather than Theorem 3.2's gluing of complete strict "
                        "bibundle data, which is not constructed here"),
        CellRow("bicategorical_pasting", "invertible faces do not determine a coherent cube",
                GRADE_BICATEGORICAL,
                "section 7.3 and control 10.8: a B^2C_2 label leaves every face bicartesian",
                residue="needs cartesian pseudofunctorial transport, normalized unit and "
                        "composition cells, Beck-Chevalley cells for the packet faces, coherent "
                        "incidence lifts, and equality of two three-dimensional pastings -- none "
                        "of which the strict engine can express"),
    )
    for row in rows:
        validate_cell_row(row, CUBE_CELLS)
    _require_no_phantom_green(rows)
    return rows


def cell_row(rows: Tuple[CellRow, ...], name: str) -> CellRow:
    """A by-name lookup into a ledger, validated at entry against the rows present (section 7.86)."""
    index = {row.cell: row for row in rows}
    if name not in index:
        raise CellRosterRefusal("the requested ledger row is not present",
                                requested=name, roster=tuple(index))
    return index[name]


def grade_census(rows: Tuple[CellRow, ...]) -> Dict[str, int]:
    """How many rows this drawer computed, imported, or gated -- the census a consumer reads
    instead of restating (napkin 0h)."""
    out = {name: 0 for name in GRADES}
    for row in rows:
        out[row.grade] += 1
    return out


# ---- section 10: the nine sharp controls, and section 12's fifteen exact nonclaims ---------------

@dataclass(frozen=True)
class Control:
    """One of section 10's printed controls, with what it separates and whether this drawer can
    execute it on the declared reduct."""
    index: str
    separates: str
    executable: bool


def controls() -> Tuple[Control, ...]:
    """Section 10's nine, in the note's order. Eight are executable on the reduct; 10.8 is not, and
    that is the boundary the packet ledger's `bicategorical_pasting` row names."""
    return (
        Control("10.1", "witness multiplicity from the band: trivial fiber groups, two components "
                        "of I(P)", True),
        Control("10.2", "framing from conjugacy-invariant transport: Q_P is G, the identification "
                        "is not canonical", True),
        Control("10.3", "hidden presentation gauge from the faithful relation: BC_2 <- "
                        "B(C_2 x C_3) -> BC_2 transmits C_2 and hides C_3", True),
        Control("10.4", "local cleavage from a global one: an effectively descended bundle with "
                        "nonidentity holonomy", True),
        Control("10.5", "behavioral quotienting from relational determinization: K_0 = Delta while "
                        "K_1 is everything", True),
        Control("10.6", "legwise actions from an incidence-compatible action law: swap on one leg, "
                        "trivial on the other", True),
        Control("10.7", "fiber groups from cartesian band transport: constant fiber C_3, trivial "
                        "versus inverting loop", True),
        Control("10.8", "bicartesian faces from a coherent 3-cell: a B^2C_2 label leaves every "
                        "face bicartesian", False),
        Control("10.9", "band descent from effective bibundle descent: a central triple-overlap "
                        "residual closes the band and not the bibundle", True),
    )


@dataclass(frozen=True)
class Nonclaim:
    """One of section 12's fifteen exact nonclaims, with a flag saying whether this drawer can
    execute its refutation rather than restate it."""
    index: int
    statement: str
    executable: bool


def exact_nonclaims() -> Tuple[Nonclaim, ...]:
    """Section 12's fifteen, verbatim in substance. Ten are executable here; the gate refutes their
    negations rather than printing them back."""
    return (
        Nonclaim(1, "a fiberwise family of Goursat groups determines a cartesian band", True),
        Nonclaim(2, "a band determines the incidence-inertia correspondence", True),
        Nonclaim(3, "a descended band determines an effectively descended bibundle", True),
        Nonclaim(4, "an honest bibundle has a nontrivial intrinsic common hidden kernel", True),
        Nonclaim(5, "pointwise functional isotropy supplies a global cleavage", True),
        Nonclaim(6, "strict presentation invariance proves arbitrary Morita invariance", False),
        Nonclaim(7, "a quotient relation reconstructs its span apex", True),
        Nonclaim(8, "formation of a quotient relation implies saturation", True),
        Nonclaim(9, "behavioral quotienting always commutes with relational determinization", True),
        Nonclaim(10, "legwise quotient actions construct one common transmitted action", True),
        Nonclaim(11, "bicartesian faces alone supply a coherent bicategorical cube", False),
        Nonclaim(12, "a merely left-exact change of base preserves the packet", False),
        Nonclaim(13, "the Scratchpad discussion input is authority, evidence, or an adopted "
                     "result", False),
        Nonclaim(14, "any source-admission, application, implementation, gate, or formalization "
                     "result is claimed", False),
        Nonclaim(15, "any Section 43, theorem-spine, or adoption claim is made", False),
    )


# ---- helpers (private; every load-bearing guard below is a parameterized function) ---------------

def _ordered_image(domain: Sequence[Any], table: Mapping[Any, Any]) -> Tuple[Any, ...]:
    """The realized image, first-occurrence ordered. Section 1: "all supports are realized
    supports"."""
    out: List[Any] = []
    seen = set()
    for item in domain:
        value = table[item]
        if value not in seen:
            seen.add(value)
            out.append(value)
    return tuple(out)


def _representatives(congruence: Any, carrier: Sequence[Any]) -> Dict[Any, Any]:
    """Each element mapped to its block's declared-order representative."""
    out: Dict[Any, Any] = {}
    for block in classes_of(congruence, carrier):
        for item in block:
            out[item] = block[0]
    return out


def _as_gc_group(engine_group: Any, name: str) -> Any:
    """THE ONE DECLARED BRIDGE between the two live `FiniteGroup` types (see the module docstring's
    homonym section): the X1 engine's isotropy group, re-presented as a goursat_crystal group so
    the imported Goursat construction can consume it. Re-validated by `gc.group`, so the bridge is
    a checked translation and not a cast."""
    return gc.group(name, engine_group.elements, dict(engine_group.multiply))


def _opposite_group(grp: Any) -> Any:
    """G^op: the same carrier with x *op y = y * x. Needed because (2.5)'s stabilizer relation is a
    subgroup of Isot_G x Isot_H^op -- the op the note writes into (2.13) itself."""
    return gc.group(f"{grp.name}op", grp.elements,
                    tuple(tuple(grp.index_of(grp.mul(b, a)) for b in grp.elements)
                          for a in grp.elements))


def _quotient_group(grp: Any, normal: Sequence[Any], name: str) -> Tuple[Any, Dict[Any, Any]]:
    """The effective quotient grp/normal as a group on its cosets, with the projection table.

    A coset is represented as its elements in DECLARED ENUMERATION ORDER, which is not a cosmetic
    choice: `goursat_crystal` publishes its own cosets the same way, so the blocks this function
    produces are equal AS KEYS to the ones inside the imported crystal's Theta table. That is what
    lets `symmetry_absorption` transport B's cosets across Theta by dictionary lookup instead of
    re-deriving the isomorphism -- and a repr-ordered block would silently miss every time."""
    normal_idx = frozenset(grp.index_of(x) for x in normal)
    coset_of: Dict[Any, Any] = {}
    cosets: List[Tuple[Any, ...]] = []
    for a in range(grp.order):
        block = tuple(grp.elements[i] for i in sorted({grp.table[a][n] for n in normal_idx}))
        if block not in cosets:
            cosets.append(block)
        coset_of[grp.elements[a]] = block
    ordered = tuple(cosets)
    pos = {c: i for i, c in enumerate(ordered)}
    rows = tuple(tuple(pos[coset_of[grp.mul(c[0], d[0])]] for d in ordered) for c in ordered)
    return gc.group(name, ordered, rows), coset_of


def _inner_automorphisms(bib: Bibundle, point: Any, fiber: Tuple[Any, ...]) -> FrozenSet[Any]:
    """Every inner automorphism of S_x, as a tuple of images aligned to `fiber`. The comparison set
    for (2.13)'s claim that a change of witness frame is an inner change."""
    span = stabilizer_span(bib, point)
    grp = span.apex
    out = set()
    for g in grp.elements:
        gi = grp.inv(g)
        out.add(tuple(grp.mul(grp.mul(g, s), gi) for s in fiber))
    return frozenset(out)


def _transport_stabilizer(bib: Bibundle, gamma: Any, eta: Any, s: Any) -> Any:
    """(2.13): (g, h) transported along (gamma, eta) is (gamma g gamma^{-1}, eta h eta^{-1})."""
    g, h = s
    left, right = bib.left, bib.right
    return (left.compose[(left.compose[(gamma, g)], left.inverse[gamma])],
            right.compose[(right.compose[(eta, h)], right.inverse[eta])])


def _full_subgroupoid(gpd: Any, objects: Sequence[Any]) -> Any:
    """(2.2): the FULL internal subgroupoid on a subobject of the object set, rebuilt and
    revalidated through the engine so it is the same KIND of object as what it restricts."""
    keep = set(objects)
    arrows = tuple(a for a in gpd.arrows if gpd.source[a] in keep and gpd.target[a] in keep)
    arrow_set = set(arrows)
    return x1.groupoid(
        tuple(objects), arrows,
        {a: gpd.source[a] for a in arrows}, {a: gpd.target[a] for a in arrows},
        {x: gpd.identity[x] for x in objects}, {a: gpd.inverse[a] for a in arrows},
        {(g, f): gpd.compose[(g, f)] for (g, f) in gpd.compose
         if g in arrow_set and f in arrow_set})


# ---- the META-LEVEL guards, each a parameterized function a gate can poison (section 7.82) -------

def _require_carrier(items: Tuple[Any, ...], role: str) -> None:
    if not items:
        raise EmptyInterchangeRefusal(
            f"the declared {role} is empty; every containment criterion in this note holds "
            "vacuously on it, so a positive verdict read off nothing is the failure section 7.80 "
            "exists to prevent", role=role)
    try:
        distinct = len(set(items))
    except TypeError:
        raise CarrierSpanRefusal(f"the declared {role} contains an unhashable element", role=role)
    if distinct != len(items):
        raise CarrierSpanRefusal(f"the declared {role} lists an element twice; it is a finite SET",
                                 role=role, declared=len(items), distinct=distinct)


def _require_budget(size: int, budget: int, role: str) -> None:
    if size > budget:
        raise InterchangeBudgetRefusal(
            f"the declared {role} exceeds its enumeration budget; refusing above the budget rather "
            "than truncating, because a truncated closure is a SUBrelation and would make the "
            "absorption containment come back positive without earning it",
            role=role, size=size, budget=budget)


def _require_congruence(relation: Any, carrier: Sequence[Any], role: str) -> None:
    if not is_equivalence(relation, carrier):
        raise BehavioralCongruenceRefusal(
            f"the declared {role} is not an effective equivalence relation on its carrier; "
            "Theorem 5.1 quantifies over effective equivalence relations, and silently closing a "
            "caller's relation would move both the join and the verdict",
            role=role, carrier_size=len(tuple(carrier)), n_pairs=len(frozenset(relation)))


def _require_witness(bib: Bibundle, point: Any) -> None:
    if point not in set(bib.witness):
        raise BibundleShapeRefusal("the named witness is not a point of the declared P",
                                   point=repr(point), witness_size=len(bib.witness))


def _require_action_table(gpd: Any, points: Tuple[Any, ...], anchor: Mapping[Any, Any],
                          act: Mapping[Tuple[Any, Any], Any], role: str) -> None:
    """Totality exactly where the anchors make an action composable, the anchor law, the unit law
    and the composition law. A table total where the anchors forbid it is refused as loudly as a
    partial one: a defined-everywhere action table is a different (and wrong) object."""
    for arrow in gpd.arrows:
        for p in points:
            composable = gpd.source[arrow] == anchor[p]
            present = (arrow, p) in act
            if composable and not present:
                raise BibundleShapeRefusal(
                    f"the {role} action table is partial where the anchors make it composable",
                    role=role, arrow=repr(arrow), point=repr(p))
            if not composable and present:
                raise BibundleShapeRefusal(
                    f"the {role} action table is defined where the anchors forbid it",
                    role=role, arrow=repr(arrow), point=repr(p))
            if not composable:
                continue
            image = act[(arrow, p)]
            if image not in set(points):
                raise BibundleShapeRefusal(f"the {role} action lands outside P",
                                           role=role, arrow=repr(arrow), point=repr(p))
            if anchor[image] != gpd.target[arrow]:
                raise BibundleShapeRefusal(
                    f"the {role} action does not respect its anchor: a(g.x) must be target(g)",
                    role=role, arrow=repr(arrow), point=repr(p))
    for p in points:
        if act[(gpd.identity[anchor[p]], p)] != p:
            raise BibundleShapeRefusal(f"the {role} action unit law fails at a point",
                                       role=role, point=repr(p))
    for (g, f), h in gpd.compose.items():
        for p in points:
            if gpd.source[f] != anchor[p]:
                continue
            if act[(h, p)] != act[(g, act[(f, p)])]:
                raise BibundleShapeRefusal(
                    f"the {role} action composition law fails: (g.f).x must equal g.(f.x)",
                    role=role, arrow=repr((g, f)), point=repr(p))


def _require_permutation_action(group: Any, carrier: Sequence[Any],
                                act: Mapping[Tuple[Any, Any], Any], role: str) -> None:
    items = tuple(carrier)
    item_set = set(items)
    for g in group.elements:
        for x in items:
            if (g, x) not in act:
                raise IncidenceSymmetryRefusal(f"the action of {role} is partial",
                                               role=role, element=repr(g), point=repr(x))
            if act[(g, x)] not in item_set:
                raise IncidenceSymmetryRefusal(f"the action of {role} lands outside its carrier",
                                               role=role, element=repr(g), point=repr(x))
        if len({act[(g, x)] for x in items}) != len(items):
            raise IncidenceSymmetryRefusal(f"an element of {role} does not act by a permutation",
                                           role=role, element=repr(g))
    unit = group.elements[group.identity_index]
    for x in items:
        if act[(unit, x)] != x:
            raise IncidenceSymmetryRefusal(f"the unit of {role} does not act as the identity",
                                           role=role, point=repr(x))
    for g in group.elements:
        for h in group.elements:
            for x in items:
                if act[(group.mul(g, h), x)] != act[(g, act[(h, x)])]:
                    raise IncidenceSymmetryRefusal(f"the action of {role} is not associative",
                                                   role=role, element=repr((g, h)), point=repr(x))


def _require_invariance(group: Any, carrier: Sequence[Any],
                        act: Mapping[Tuple[Any, Any], Any], congruence: Any, role: str) -> None:
    pairs = frozenset(congruence)
    for g in group.elements:
        for x, y in pairs:
            if (act[(g, x)], act[(g, y)]) not in pairs:
                raise IncidenceSymmetryRefusal(
                    f"{role} fails: hypothesis 1 of Theorem 7.1 requires the behavioral "
                    "congruences to be invariant under the endpoint actions",
                    role=role, element=repr(g), pair=repr((x, y)))


def _require_normal_kernel(group: Any, elements: Tuple[Any, ...]) -> None:
    """(6.4)'s L is a kernel and therefore normal. If a computed L is not normal the action table
    that produced it is not an action, so this is an input-side refusal and not an integrity halt."""
    if not gc.is_normal(group, elements):
        raise IncidenceSymmetryRefusal(
            "the computed behavioral kernel is not normal, so the declared table is not an action "
            "on the behavioral quotient", role="L", n_elements=len(elements))


# ---- the INTEGRITY identities (parameterized functions, poisonable by a gate; section 7.82) ------

def _require_lax_direction(first: FrozenSet[Any], k1: FrozenSet[Any]) -> None:
    """(5.2)/(5.3): Delta_{X_0} subset E_X gives R-converse R subset R-converse E_X R and hence
    K_0 v E_Y subset K_1, ALWAYS. "The comparison is always lax in one direction"."""
    require(first <= k1, InterchangeIntegrityError,
            "(5.3) holds unconditionally: K_0 v E_Y is contained in K_1, because the diagonal sits "
            "inside E_X and relational composition is monotone",
            "the comparison (0.8) does not run in the direction the theorem proves",
            n_first=len(first), n_k1=len(k1), n_escaping=len(first - k1))


def _require_theorem_51(containment: bool, kernels: bool, comparison: bool,
                        elementwise: bool) -> None:
    """Theorem 5.1's four conditions are EQUIVALENT. Computed by four independent routes; a
    disagreement means the relational algebra above is wrong, not that the input is unusual."""
    require(containment == kernels == comparison == elementwise, InterchangeIntegrityError,
            "Theorem 5.1's four conditions are equivalent: kappa_st invertible, K_1 = K_0 v E_Y, "
            "the containment (0.9), and the elementwise expansion (5.4)",
            "four independent routes to one bit disagree",
            by_containment=containment, by_kernel_equality=kernels,
            by_comparison=comparison, by_elementwise=elementwise)


def _require_theorem_61(containment: bool, join_equality: bool) -> None:
    """Theorem 6.1's conditions 2 and 3: M_A v M_B = M_B if and only if M_A subset M_B."""
    require(containment == join_equality, InterchangeIntegrityError,
            "Theorem 6.1's conditions 2 and 3 agree: M_A v M_B = M_B exactly when M_A is contained "
            "in M_B",
            "the join route and the containment route to kappa_sym disagree",
            by_containment=containment, by_join_equality=join_equality)


def _require_saturation_direction(relation: FrozenSet[Any], saturated: FrozenSet[Any]) -> None:
    """(7.4): R subset R^sat, always, because both congruences are reflexive."""
    require(relation <= saturated, InterchangeIntegrityError,
            "(7.4) holds unconditionally: R is contained in E_X R E_Y because both behavioral "
            "congruences are reflexive",
            "the saturation of a relation does not contain it",
            n_relation=len(relation), n_saturated=len(saturated))


def _require_total_determinization(support: Tuple[Any, ...], table: Mapping[Any, Any]) -> None:
    """(4.6): R-bar_0 "is the graph of a TOTAL map on the realized source support"."""
    missing = tuple(x for x in support if x not in table)
    require(not missing, InterchangeIntegrityError,
            "(4.6): the determinized relation is the graph of a total map on the REALIZED source "
            "support, which is exactly why the support is formed as an image and not declared",
            "the determinized map is partial on its own realized support",
            n_support=len(support), n_missing=len(missing))


def _require_stabilizer_closed(elements: Tuple[Any, ...], left: Any, right_op: Any,
                               point: Any) -> None:
    """Section 2.2: "commutation of the two actions makes S_P a subgroup object". A product that
    escapes means this drawer built the wrong set, on input the bibundle builder already validated."""
    present = set(elements)
    escaping = tuple(
        ((g1, h1), (g2, h2)) for (g1, h1) in elements for (g2, h2) in elements
        if (left.mul(g1, g2), right_op.mul(h1, h2)) not in present)
    require(not escaping and bool(elements), InterchangeIntegrityError,
            "(2.5) is a SUBGROUP object of Isot_G x Isot_H^op: commutation of the two validated "
            "actions closes the stabilizer pair set under multiplication",
            "the stabilizer relation is not closed at a witness",
            point=repr(point), n_elements=len(elements), n_escaping=len(escaping))


def _require_transport_closed(composite: Any, arrows: Any, first: Any, second: Any) -> None:
    """The composite of two transport arrows is a transport arrow. If it is not, the encoding of
    (2.13) in this drawer is wrong."""
    require(composite in arrows, InterchangeIntegrityError,
            "(2.13): the simultaneous-transport arrows are closed under composition, componentwise "
            "in the two endpoint groupoids",
            "a composite of two transport arrows is not a transport arrow",
            first=repr(first)[:80], second=repr(second)[:80], composite=repr(composite)[:80])


def _require_transport_lands(moved: Any, fiber: Tuple[Any, ...], source: Any, target: Any) -> None:
    """(2.13): "W_P acts by group isomorphisms on S_P". The transported pair must lie in the TARGET
    fiber; that it does is a consequence of the commutation law, proved in section 2.4."""
    require(moved in set(fiber), InterchangeIntegrityError,
            "(2.13): simultaneous transport carries the stabilizer relation at one witness into "
            "the stabilizer relation at the transported witness",
            "a transported stabilizer element left its target fiber",
            source=repr(source), target=repr(target), moved=repr(moved))


def _require_transport_bijective(inverse_base: Mapping[Any, Any], fiber: Tuple[Any, ...],
                                 point: Any) -> None:
    """(2.13): "W_P acts by group ISOMORPHISMS on S_P" -- so a transport is injective on the fiber
    it starts from, and its inverse table has one entry per element."""
    require(len(inverse_base) == len(fiber), InterchangeIntegrityError,
            "(2.13): simultaneous transport acts by group isomorphisms, so it is injective on the "
            "stabilizer relation at the witness it starts from",
            "a transport collapsed two stabilizer elements",
            point=repr(point), n_fiber=len(fiber), n_images=len(inverse_base))


def _require_transport_lands_all(moved: Tuple[Any, ...], reachable: Tuple[Any, ...],
                                 point: Any) -> None:
    """Every parallel transport out of one witness has the SAME image fiber; comparing two of them
    is only meaningful because of it."""
    stray = tuple(m for m in moved if m not in set(reachable))
    require(not stray, InterchangeIntegrityError,
            "(2.13): two parallel transports out of one witness carry the stabilizer relation onto "
            "the SAME fiber, which is what makes their comparison an automorphism at all",
            "two parallel transports produced different image fibers",
            point=repr(point), n_stray=len(stray))


def _require_framing_inner(all_inner: bool, n_pairs: int) -> None:
    """(2.13)/(2.14): "changing a witness frame changes the displayed fiber group by inner
    conjugacy". A non-inner ambiguity would mean the band is not the right unframed invariant."""
    require(all_inner, InterchangeIntegrityError,
            "(2.13): the framing ambiguity between two parallel transports is an INNER "
            "automorphism of the stabilizer relation, which is why (2.14)'s unframed invariant is "
            "a band rather than a framed group",
            "a change of witness frame acted by a non-inner automorphism",
            n_parallel_pairs=n_pairs)


def _require_crystal_agreement(crystal: Any, q_group: Any) -> None:
    """The Q built here from the imported crystal's own N_A has the crystal's own order. The two
    routes to |Q| are the coset construction and the imported `crystal_order`."""
    require(q_group.order == crystal.crystal_order, InterchangeIntegrityError,
            "(6.3): the quotient A/N_A built here has the order the imported Goursat crystal "
            "reports for A/N_A iso B/N_B",
            "the locally built quotient disagrees with the imported crystal order",
            built=q_group.order, imported=crystal.crystal_order)


def _require_object_roster(objects: Tuple[Any, ...], object_set: Any) -> None:
    """The Grothendieck construction's object set has one entry per (witness, stabilizer) pair."""
    require(len(objects) == len(object_set), InterchangeIntegrityError,
            "(2.15): the Grothendieck construction has exactly one object per pair of a witness "
            "and an element of its stabilizer relation",
            "the incidence-inertia object roster repeats an entry",
            n_objects=len(objects), n_distinct=len(object_set))


def _require_no_phantom_green(rows: Tuple[CellRow, ...]) -> None:
    """THE SIGNATURE CHECK. No row may present a status this drawer did not earn as though it had.

    Any row whose grade is BICATEGORICAL_GATED or UNDEFINED_DOWNSTREAM must name a residue, and
    `computed_status` must refuse it. This is section 7.80's inhabitation discipline moved from the
    empty domain to the missing LAYER -- the same disease at a different boundary."""
    offenders = tuple(row.cell for row in rows
                      if row.grade in NON_COMPUTED_GRADES and not row.residue)
    require(not offenders, InterchangeIntegrityError,
            "every gated row names the residue the missing layer would supply, so no positive "
            "status can be read as computed (the phantom-green guard)",
            "a gated row carries a status with no stated residue",
            n_offenders=len(offenders), offenders=offenders)

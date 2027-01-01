"""atlas/linear_packets.py — supported extension fibers on a declared finite exact-Q packet plant

(the s66 wave-2 translation of TWO MECHANICS developments read as one drawer, per the intake
work order's tier-2 line:

  [B-60] developments/NONPRODUCT_LINEAR_PACKETS_AND_FIXED_DATA_SUPPORT_WALLS.md
         working-tree digest f7e65f584558747a, SS8 row 60
  [B-84] developments/SUPPORTED_EXTENSION_FIBER_DENSITY_AND_FORCEDNESS_CALCULUS.md
         working-tree digest 22fb0d9932cdbbe8, SS8 row 84

both WORKING_DRAFT, both self-declared "repository-native mathematics; not adopted theorem
authority" — so NOTHING here carries adoption authority. Charter
DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md SS3 tier-2 line, which names them as ONE drawer. The
pairing is structural and not editorial: [B-84] SS11 lists as its own next obligations "instantiate
packet forcedness in one genuinely nonproduct complete packet doctrine" and "construct a parameter
family whose support topology changes while all common formed local packet cells remain fixed, and
compute the empty/singleton/multiple extension walls" — and [B-60] IS that instantiation. One is
the classification theory; the other is its worked witness. Translating either alone would ship
half a theorem.

CITATION DISCIPLINE, BINDING IN THIS MODULE (the intake SS4 s66 accretion proposed STATEMENT
NUMBERS as a governed homonym grain; two notes in one drawer is exactly where that grain fires).
"Thm 1.1", "Thm 3.1", "Thm 5.1" and "Prop 5.1" ALL name different statements across these two
notes. Every citation below therefore carries its note tag — [B-60] Thm 3.1 is the fixed-data
multiple/empty/singleton wall; [B-84] Thm 3.1 is the codensity factorization criterion, which this
drawer does not implement. A bare statement number in this module is a defect.

WHAT THIS DRAWER IS. The exact extension object of [B-84] (0.5),

    Ext_s(alpha) := rho_s^{-1}(alpha),

computed on a declared finite plant over Q, and classified by [B-84] Thm 6.1's rank walls into the
three statuses the notes agree on. The one sentence both notes are organised around ([B-84]
(11.1)):

    image controls existence,  kernel pair controls forcedness,  selector controls choice.

This drawer computes the first two exactly and REFUSES the third by type. That refusal is the
point, not an omission: [B-84] SS1.6 says a multiple extension fiber "is formed mathematics, not an
undefined fiber; only the undeclared selector is undefined", and its nonclaim 17 refuses "that a
norm, pseudoinverse, least-energy rule, or resource criterion is part of deterministic forcedness".
So `forced_extension` returns the unique global transformation when the fiber is a singleton and
raises `SelectorRefusal` when it is not — it will not quietly hand back a least-norm solution.

THE DECLARED REDUCT (SS7.69's instantiation-clause discipline — both notes work over
Vect_R with semialgebraic parameter spaces; the executable works over Q on a declared finite
plant, and NO statement in either note licenses that restriction, so the clause is declared here
and owed upstream):

  "[B-84] Thm 1.1, Thm 5.1 and Thm 6.1, and [B-60] Prop 1.1, Prop 2.1, Thm 3.1, Prop 5.1 and the
   SS7 affine-arrangement calculus, survive restriction of Vect_R to finite-dimensional Q-vector
   spaces presented by exact rational matrices, of the index categories A and B to declared FINITE
   POSETS, and of the support family to a DECLARED FINITE ROSTER of support-cell patterns. On that
   reduct Nat_{A x B}(X, Y) is the exact solution space of a finite rational linear system, the
   restriction operator rho_Omega is an exact rational matrix, and (6.5)/(6.6)'s rank conditions
   and dimension count are exact integer facts about it."

  WHAT THE REDUCT DROPS, stated here rather than left to be discovered. [B-60] SS6 and [B-84] SS6
  present their walls as strata of a SEMIALGEBRAIC parameter space: [B-60] (6.1)'s incidence set
  E subset R^3, its (6.12) four chambers over (u,v) in R^2, and [B-84] Thm 6.1's closing claim
  that "All three loci, and every fixed fiber-dimension locus, are semialgebraic". NONE of that is
  in scope. This drawer takes a declared FINITE roster of support patterns and classifies each one
  exactly; it never varies a real parameter, never computes a stratification, and never invokes
  Tarski--Seidenberg. What survives is precisely the content the notes call exact: the rank
  conditions themselves, which [B-60] SS6.1 says "independently reproduce the multiple, singleton,
  and empty classification" — and reproducing them independently is exactly what the gate does.
  Also dropped: [B-84] SS2/SS3's density and codensity criteria (Thm 2.1, Thm 3.1, Thm 3.4) and
  SS5.1's abelian Ext^1 resolution (Prop 5.2). Those are universal criteria about Kan units and
  counits in an arbitrary or abelian ambient; the finite rational lens does not need them to decide
  a fiber, and implementing them would be claiming a lens neither note declares finite.

THE LAWS IMPLEMENTED (each citation note-tagged):

  [B-60] (0.3)/(1.1)  the four-field commutative-square doctrine K_pkt = [square, Vect]: four
                      vertex spaces and four edge maps obeying ONE cross-law v1 h0 = h1 v0. The
                      cross-law is validated at construction, never assumed.
  [B-60] (1.5)        packet morphisms are four-tuples satisfying four intertwining equations --
                      "The equations (1.5), not merely the existence of four fields, define packet
                      assembly." Validated, and the whole nonproduct result rides on it.
  [B-60] (1.10)/      Delta V, the constant square; Hom(Delta V, Delta W) = Hom(V, W) though the
        (1.12)/(1.13) fieldwise hom is four times as big -- so U_pkt is faithful but NOT full, and
                      the doctrine is genuinely nonproduct relative to its field decomposition.
  [B-60] Prop 2.1     the global transformation space of the fixed plant, here computed for ANY
                      declared finite plant as the solution space of the packet laws plus
                      naturality in both index coordinates.
  [B-60] Thm 3.1      the fixed-data multiple/empty/singleton wall: three support patterns over
                      ONE unchanged body of packet objects, edges, transitions, local comparison
                      values and cross-laws (SS3.1's five-item list), giving freedom, obstruction
                      and forcedness through support topology alone.
  [B-60] (3.10)/      the wall is NOT `UNFORMED(LOCAL_PACKET)`: both local packet maps form. It is
        (3.11)        `UNDEFINED(SUPPORTED_EXTENSION)` -- a formed local assignment with no global
                      extension. Kept as two different things by type (see DISPOSITION below).
  [B-60] Prop 5.1     the strict nonproduct forcedness theorem: Ext^pkt is a PROPER subset of the
                      product of the fieldwise fibers, the inclusion being the diagonal. (5.6)'s
                      explicit non-assembling family is planted as the adversary.
  [B-60] (7.5)/(7.7)  the affine-arrangement calculus: Ext_Omega = intersection of the affine
                      slices H_o, and the single-cell birth classifier -- exactly one of redundant,
                      crystallizing, obstructing.
  [B-60] (6.14)       support monotonicity: a larger roster's fiber is contained in a smaller
                      roster's, so adding support can leave the fiber alone, cut it, or empty it,
                      and can never create a candidate.
  [B-60] (8.4)        freedom and obstruction as the homogeneous and inhomogeneous defects of ONE
                      restriction operator: ker Q_Omega against rank[Q | r] > rank Q.
  [B-84] Thm 1.1      the set-level classification, including consequence 3 -- singleton forcedness
                      of one alpha does NOT imply global injectivity of rho_s (a permanent RED).
  [B-84] (1.6)        the status ledger, including the FORMED_CANDIDATES / UNDEFINED(SELECTOR)
                      split that this drawer's `SelectorRefusal` enforces.
  [B-84] Thm 4.2 /    the supported-exchange bridge theorem: nonempty bridge coverage makes
        Lem 4.1 /     restriction injective, agreement of every bridge composite decides existence,
        Cor 4.3       and nonempty connected bridges force a unique exchange. Lemma 4.1's
                      bridge-morphism invariance is checked, not assumed.
  [B-84] Thm 5.1      the additive obstruction/torsor classification: Ext is nonempty exactly when
                      the obstruction class vanishes, and is then a torsor under the freedom module
                      ker rho_s. "Vanishing obstruction does not imply vanishing freedom."
  [B-84] Thm 6.1      the exact linear wall classification (6.5)/(6.6)/(6.7) -- the drawer's spine.
  [B-84] Prop 8.1     fieldwise-to-packet forcedness and its failure mode
                      `UNDEFINED(PACKET_ASSEMBLY)`.

THE PERMANENT REDS (each a natural wrong inference that a consumer would otherwise make, each
refuted by an executable witness rather than by a paragraph):

  1. THE PACKET FIBER IS NOT THE PRODUCT OF THE FIELDWISE FIBERS ([B-60] Prop 5.1; [B-84]
     nonclaim 15; [B-84] Prop 8.1's closing sentence). On the freedom chamber of the note's own
     plant the four fieldwise fibers have product of dimension four while the packet fiber has
     dimension one, and [B-60] (5.6)'s family (eta_00, eta_10, eta_01, eta_11) = (0,1,0,0) is four
     individually valid fieldwise extensions that assemble into nothing. `fieldwise_comparison`
     computes both sides and returns that witness.
  2. FREEDOM AND OBSTRUCTION ARE DIFFERENT CELLS ([B-84] Thm 5.1's closing line). Vanishing
     obstruction does not imply vanishing freedom, and the plant exhibits a chamber with zero
     obstruction and nonzero freedom.
  3. CONNECTEDNESS IS SUFFICIENT, NOT NECESSARY ([B-84] nonclaim 10; SS7.6 verbatim: "If the two
     composites are equal, the disconnectedness is harmless and the extension is still forced").
     `bridge_report` therefore reports coverage, connectivity and composite AGREEMENT as three
     separate measured fields and never collapses them.
  4. AN EMPTY BRIDGE CATEGORY PROVES NOTHING ([B-84] SS4.3 and nonclaim 11: "Empty bridge support
     is a failure of this criterion, not a proof of multiplicity"). Under failed coverage the
     bridge route returns an explicitly INCONCLUSIVE verdict and the rank route decides alone.
  5. ONE SINGLETON FIBER IS NOT GLOBAL INJECTIVITY ([B-84] Thm 1.1 consequence 3; nonclaim 4) --
     AND THIS ONE IS NOT EXHIBITABLE AT THIS REDUCT, which is recorded here rather than papered
     over with a fake witness. Consequence 3 is a SET-LEVEL statement, and it is true in general.
     But [B-84] Thm 5.1's own torsor description closes the gap in the additive lens: a nonempty
     fiber is `lambda_0 + ker rho_s`, so it is a singleton exactly when ker rho_s = 0, which is
     exactly injectivity of rho_s. So on any plant this drawer can express, singleton forcedness
     and global injectivity are EQUIVALENT, and no witness separating them exists. The gate
     asserts the collapse across every declared pattern (it is (5.6) restated) instead of claiming
     a RED it cannot produce. A consumer carrying consequence 3 forward into a non-additive lens
     still needs it; a consumer reasoning inside this drawer does not.
  6. LINEAR DEPENDENCE IS NOT AFFINE COMPATIBILITY ([B-60] (8.5)). Two support rosters can present
     the same coefficient rank -- the same matroid data -- and still differ in existence, because
     the augmented rank is a separate invariant. "The matroid controls dimension refinement. The
     augmented arrangement controls obstruction."

HOMONYM CARE (intake SS4, run before build; `support` is THE flagged intra-repo homonym).
`support` here is the [B-80/84/89] FORMED-MATRIX-CELL sense and nothing else: a support cell is a
CORNER of the index product A x B at which a local comparison value has been DECLARED, and the
support roster Omega is the set of such corners. [B-60] SS7.1's own words fix it -- "For every
potential support cell o, evaluation at that cell is a linear map" -- and [B-60] SS8.1 sharpens it
against the reading this drawer must not invite: "support does not act like fuel. It acts like a
roster of equalities that a global completion must satisfy." It is NOT [B-46]'s compact resolver
support and NOT [B-70/87]'s Green-ring transport support. Every public name is qualified
accordingly: `SupportCellRoster`, `support_cells`, `SupportCellRefusal`, `supported_corner` -- no
bare `support` is exported. NOTE ALSO: `SupportRefusal` is ALREADY TAKEN, live at
`safety_kernel.py:231` for its direction/admission masks, which is a third sense again and exactly
the CLASS-NAME grain the intake's s66 accretion proposed; this module uses `SupportCellRefusal`.
`packet` is a confirmed homonym (four-cell object vs 3-stack vs `tower_cert.PacketStage`); the
object here is the FOUR-CELL one, so the class is `SquarePacket` and never a bare `Packet`, and
`PacketRefusal`, `PacketShapeRefusal` and `PacketDictionaryRefusal` are all already taken by other
drawers. `FieldRefusal` is live at `span_coherence.py:101` and is NOT reused here even though this
drawer is about four fields -- the shape guard is `SquareShapeRefusal` and the law guard is
`CrossLawRefusal`. `extension` in these notes is the Kan-extension/restriction-fiber sense, NOT
`grammar_recovery`'s conservative grammar extension. `crystallization` appears in [B-60] (7.9) and
[B-84] SS9.2 as INVERSE crystallization on coherence cells, a further sense beside the five the
ledger already carries.

DISPOSITION DISCIPLINE (SS7.72's ladder, kept separate by construction; the notes' own status
vocabulary maps onto it as follows, and the mapping is a translation DECISION recorded here):
  SEMANTIC   — `UNDEFINED_SUPPORTED_EXTENSION` / `FORCED_EXTENSION` / `FORMED_AFFINE_FAMILY`, the
               three rows of [B-84] (6.7), as VALUES in frozen dataclasses. Note that the notes
               spell the empty case `UNDEFINED(SUPPORTED_EXTENSION)`, and it is NOT an exception
               here: an empty fiber is a fully formed, fully certified mathematical answer with a
               rank witness. Likewise the birth trichotomy and the packet-assembly verdict.
  EPISTEMIC  — `BRIDGE_INCONCLUSIVE`: bridge coverage failed, so [B-84] Thm 4.2's criterion does
               not apply and the bridge route declines to speak. A value, never promoted, and
               never read as multiplicity (RED 4).
  META-LEVEL — malformed plants, floats, broken cross-laws, and a selector demanded on a
               multiple fiber are declined through the exception channel as typed `AtlasRefusal`
               leaves with registered `LINEAR_PACKETS_*` codes. [B-84] (1.6)'s first row,
               `UNDEFINED(EXTENSION_PROBLEM)` for unformed X, Y or alpha, lands HERE and not in the
               value channel — an unformed problem is malformed input, and the notes' own
               (3.10)/(3.11) insistence that the WALL is not an unformed local packet is exactly
               the distinction this split preserves.
  INTEGRITY  — the two independent solution routes disagreeing, a rank identity failing, a
               returned basis not spanning, a bridge composite not constant on a connected
               component, or a returned extension not restricting to its own declaration, raise
               `LinearPacketsIntegrityError` (a RuntimeError, outside the ValueError tree).

Every guard is an EXPLICIT raise; nothing rides `assert`, so the taxonomy is identical under
`python -O`. Every load-bearing guard is a PARAMETERIZED FUNCTION of its inputs (SS7.82). Roster
lookups are by name and DECLARE their required subset (SS7.86). Exact arithmetic only — int,
Fraction, tuple, frozenset; a float anywhere is a typed refusal.

NONCLAIMS (both notes' own, restated as executable scope; [B-60] SS9 lists twenty and [B-84] SS10
lists twenty-six, and the ones that bind an executable consumer are these):
  - No selector on a multiple fiber, and no norm, pseudoinverse, least-energy or resource rule
    ([B-60] nonclaim 8; [B-84] nonclaims 16/17). Enforced by `SelectorRefusal`.
  - No claim that a fieldwise extension family assembles into a complete packet, and none that the
    packet fiber is the product of the fieldwise fibers ([B-84] nonclaims 14/15). RED 1.
  - No claim that nonempty bridge categories alone supply existence, that connectedness is
    necessary, or that an empty bridge category proves multiplicity ([B-84] nonclaims 9/10/11;
    [B-60] nonclaims 9/10). REDs 3 and 4.
  - No semialgebraic content of any kind: no parameter family, no stratification, no claim that
    any locus is semialgebraic ([B-60] nonclaims 12/14; the reduct above). The declared roster is
    finite and each pattern is classified on its own.
  - No density or codensity criterion, no Kan unit or counit, no abelian Ext^1 obstruction
    ([B-84] nonclaim 19 and the reduct above). This drawer decides fibers arithmetically.
  - No closure, descent, quotient or realization interchange ([B-60] nonclaims 15/16/17 and its
    (10.1): "support constraints INTERSECT packet cross-laws IS NOT actual realization"). Nothing
    here is a realized read of any network; it is a finite algebraic control.
  - No claim that the four vertex spaces instantiate the native state, algebra, module and path
    cells of any Forward Mechanics system ([B-60] nonclaim 2 and its SS1.1 caveat). [B-60] (1.2)'s
    naming table is a declared coefficient lens and is carried as a LABEL only.
  - No infinite-dimensional, infinitary or non-Noetherian wall theorem ([B-60] nonclaim 12), and
    no claim that finite rank strata decide an unpresented problem ([B-84] nonclaim 21).
  - No adoption, certificate, or empirical claim; neither note is adopted theorem authority.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, FrozenSet, Iterable, List, Mapping, Optional, Sequence, Tuple

from ..refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- the SEMANTIC and EPISTEMIC rungs: values in this drawer's codomain, never exceptions ------

# [B-84] (6.7) / (1.6), and [B-60] (3.12). The notes spell the first `UNDEFINED(SUPPORTED_
# EXTENSION)`; it is a fully formed answer with a rank witness, so it is a VALUE here.
UNDEFINED_SUPPORTED_EXTENSION = "UNDEFINED_SUPPORTED_EXTENSION"   # rank[Q|r] > rank Q
FORCED_EXTENSION = "FORCED_EXTENSION"                             # rank[Q|r] = rank Q = n
FORMED_AFFINE_FAMILY = "FORMED_AFFINE_FAMILY"                     # rank[Q|r] = rank Q < n
EXTENSION_STATUSES: Tuple[str, ...] = (
    UNDEFINED_SUPPORTED_EXTENSION, FORCED_EXTENSION, FORMED_AFFINE_FAMILY)

# [B-84] (1.6)'s fourth row split: a multiple fiber is FORMED mathematics; the SELECTOR is what is
# undefined. Carried as its own field so a consumer never reads "undefined" off the fiber itself.
SELECTOR_NOT_REQUIRED = "SELECTOR_NOT_REQUIRED"       # empty or singleton: nothing to choose
SELECTOR_UNDEFINED = "SELECTOR_UNDEFINED"             # positive-dimensional: choice is owed
SELECTOR_STATUSES: Tuple[str, ...] = (SELECTOR_NOT_REQUIRED, SELECTOR_UNDEFINED)

# [B-60] (7.7): the single-cell birth classifier. Exactly one occurs.
REDUNDANT_BIRTH = "REDUNDANT_BIRTH"                   # F unchanged
CRYSTALLIZING_BIRTH = "CRYSTALLIZING_BIRTH"           # empty != F' proper subset of F
OBSTRUCTING_BIRTH = "OBSTRUCTING_BIRTH"               # F' empty
BIRTH_CASES: Tuple[str, ...] = (REDUNDANT_BIRTH, CRYSTALLIZING_BIRTH, OBSTRUCTING_BIRTH)

# [B-84] Prop 8.1's two outcomes for the fieldwise-to-packet lift.
PACKET_ASSEMBLED = "PACKET_ASSEMBLED"
UNDEFINED_PACKET_ASSEMBLY = "UNDEFINED_PACKET_ASSEMBLY"
ASSEMBLY_VERDICTS: Tuple[str, ...] = (PACKET_ASSEMBLED, UNDEFINED_PACKET_ASSEMBLY)

# [B-84] Thm 4.2 / Cor 4.3, and the epistemic rung SS4.3 forces.
BRIDGE_FORCED = "BRIDGE_FORCED"                       # covered, composites agree: exactly one
BRIDGE_OBSTRUCTED = "BRIDGE_OBSTRUCTED"               # covered, composites disagree: empty
BRIDGE_INCONCLUSIVE = "BRIDGE_INCONCLUSIVE"           # coverage failed: the criterion is silent
BRIDGE_VERDICTS: Tuple[str, ...] = (BRIDGE_FORCED, BRIDGE_OBSTRUCTED, BRIDGE_INCONCLUSIVE)

# [B-60] (0.3): the four vertices of the commutative square, in a fixed order.
VERTICES: Tuple[str, ...] = ("00", "10", "01", "11")
# [B-60] (1.2)'s declared coefficient lens, carried as a LABEL only (its nonclaim 2 refuses the
# identification with native Forward-Mechanics cells, and this drawer makes no such claim).
VERTEX_LENS: Tuple[Tuple[str, str], ...] = (
    ("00", "realized-state/support field"), ("10", "future-algebra field"),
    ("01", "future-module field"), ("11", "realized-path/thread field"))


# ---- the META-LEVEL rung: malformed plants and undeclared choices, declined --------------------

class EmptyPacketPresentationRefusal(EmptyPresentationRefusal):
    """Nothing was presented: an empty index poset, a packet with a vertex of dimension zero
    offered where a presentation was required, or an empty declared roster of support patterns.
    Not a small instance of the problem -- the ABSENCE of one. [B-84] Thm 6.1's classification is
    universally quantified over the rows of a restriction operator, so on an empty presentation
    every rank condition holds for the reason that there is nothing to check, and a consumer would
    read FORCED_EXTENSION off a system with no equations (SS7.80)."""
    code = "LINEAR_PACKETS_EMPTY_PRESENTATION"


class RationalEntryRefusal(AtlasRefusal):
    """A float, a bool, or any other inexact value was offered as a matrix entry or a dimension.
    [B-84] Thm 6.1 decides existence by comparing rank Q with rank[Q | a], and a rank is exactly
    the quantity floating-point arithmetic cannot be trusted to report: a pivot that should be
    zero and is 1e-17 instead turns UNDEFINED_SUPPORTED_EXTENSION into FORCED_EXTENSION silently.
    The declared reduct is Q, every entry is int or Fraction, and every comparison in this module
    is exact."""
    code = "LINEAR_PACKETS_RATIONAL_ENTRY"


class SquareShapeRefusal(AtlasRefusal):
    """A matrix does not have the shape its position demands: an edge map whose row or column
    count disagrees with the vertex dimensions it connects, a packet-morphism component of the
    wrong shape, ragged rows, or a declared dimension that is not a natural number. Deliberately
    NOT named `FieldRefusal`, which is live at `span_coherence.py:101` for a different object."""
    code = "LINEAR_PACKETS_SQUARE_SHAPE"


class CrossLawRefusal(AtlasRefusal):
    """The load-bearing law failed on the caller's data: a square whose cross-law v1 h0 = h1 v0
    ([B-60] (0.3)) does not hold, or a four-tuple offered as a packet morphism that violates one
    of [B-60] (1.5)'s four intertwining equations. The note is explicit that this is the whole
    content of the doctrine -- "The equations (1.5), not merely the existence of four fields,
    define packet assembly" -- so a violated cross-law is malformed input and not a small defect.
    The refusal names WHICH law broke and at which vertex."""
    code = "LINEAR_PACKETS_CROSS_LAW"


class PosetRefusal(AtlasRefusal):
    """A declared index order is not a finite poset: a relation that is not reflexive, not
    transitive, or not antisymmetric, or a repeated object. The reduct declares A and B to be
    finite POSETS so that the bridge conditions of [B-84] (4.6) are decidable by order comparison
    and every hom-set has at most one arrow; a relation failing those laws would make bridge
    composites depend on a choice of arrow that the reduct does not carry."""
    code = "LINEAR_PACKETS_POSET"


class DiagramRefusal(AtlasRefusal):
    """A declared diagram is not functorial on its poset: an identity that is not sent to an
    identity, a composite that is not sent to the composite, a missing arrow image, or a component
    that is not a packet morphism between the packets it connects. [B-84] (0.2) requires X and Y
    to be FORMED diagrams before the extension problem exists at all; an unformed diagram is
    [B-84] (1.6)'s `UNDEFINED(EXTENSION_PROBLEM)`, which this drawer routes to the exception
    channel because it is malformed input rather than a computed answer."""
    code = "LINEAR_PACKETS_DIAGRAM"


class SupportCellRefusal(AtlasRefusal):
    """The declared support-cell roster is malformed: a corner outside A x B, a repeated corner, a
    local declaration whose shape does not match the corner it sits at, a corner with no declared
    value, or a by-name pattern lookup naming a pattern outside the declared roster (SS7.86 -- the
    refusal carries both the missing names and the roster it required them to lie in).

    Named `SupportCellRefusal` and not `SupportRefusal` deliberately: `SupportRefusal` is LIVE at
    `safety_kernel.py:231` for direction/admission masks, a different sense of the word, and
    `support` is the flagged intra-repo homonym (see the module docstring's HOMONYM CARE)."""
    code = "LINEAR_PACKETS_SUPPORT_CELL"


class SelectorRefusal(AtlasRefusal):
    """A UNIQUE extension was demanded from a fiber that has more than one element. [B-84] SS1.6:
    a multiple extension fiber "is formed mathematics, not an undefined fiber; only the undeclared
    selector is undefined"; SS9.3: "A selector is a gauge fixing. It is not supplied by
    deterministic semantics unless the doctrine declares one"; and nonclaim 17 refuses any norm,
    pseudoinverse, least-energy rule, or resource criterion as part of deterministic forcedness.
    So this drawer will not return a representative. The refusal carries the fiber's exact
    dimension and its freedom-module basis, which is the honest answer to what was asked: not one
    extension, but a torsor, and the caller owes the gauge fixing."""
    code = "LINEAR_PACKETS_SELECTOR"


class ScopeRefusal(AtlasRefusal):
    """A declared bound was exceeded or a declared selection was malformed: an unknown count above
    the declared cap, or a pattern roster read outside its declared range. The cap is DECLARED,
    never a silent truncation -- a truncated linear system would report a rank too small and hence
    a fiber too large."""
    code = "LINEAR_PACKETS_SCOPE"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime ---------------

class LinearPacketsIntegrityError(AtlasIntegrityError):
    """A theorem invariant about THIS drawer's own output failed on well-formed input (SS7.75): the
    two independent solution routes disagreed on a fiber's dimension or emptiness; [B-84] (6.6)'s
    dimension identity dim = n - rank Q failed against the directly computed kernel; a returned
    basis of the global transformation space did not span its own solution set or was not
    independent; [B-84] Lem 4.1's bridge-morphism invariance failed on a connected component; or a
    returned extension did not restrict to the declaration it was built from. Each is an identity
    whose residual IS the verification, so a breach is the instrument reading wrong -- not a
    disposition of the caller's plant."""
    code = "LINEAR_PACKETS_INTEGRITY"


# ---- exact Q matrices (Fraction throughout; no float ever enters) ------------------------------

def _exact(value: Any, what: str) -> Fraction:
    """Coerce an int or Fraction to an exact Fraction; refuse everything else by type."""
    if isinstance(value, bool):
        raise RationalEntryRefusal(
            f"{what} was given the boolean {value!r}; the exact Q reduct takes int or Fraction, "
            "and a bool arriving as 0/1 is a coincidence of Python's type tree rather than a "
            "declared rational", offered=repr(value), offered_type=type(value).__name__, role=what)
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, float):
        raise RationalEntryRefusal(
            f"a float entered the exact Q reduct as {what}; [B-84] Thm 6.1 decides existence by "
            "comparing rank Q with rank[Q | a], and a near-zero pivot would turn an obstruction "
            "into a forced extension without anything reporting it (use int or fractions.Fraction)",
            offered=repr(value), offered_type=type(value).__name__, role=what)
    raise RationalEntryRefusal(
        f"{what} must be an int or a fractions.Fraction; the declared reduct is Q",
        offered=repr(value), offered_type=type(value).__name__, role=what)


def _exact_count(value: Any, what: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < 0:
        raise SquareShapeRefusal(f"{what} must be a natural number",
                                 offered=repr(value), role=what)
    return value


@dataclass(frozen=True)
class QMatrix:
    """An exact rational matrix, as a tuple of row tuples with its shape carried explicitly so
    that the zero-row and zero-column cases stay well typed (a 0 x 3 map is a real map between
    real spaces and is not the same object as a 3 x 0 map)."""
    n_rows: int
    n_cols: int
    rows: Tuple[Tuple[Fraction, ...], ...]

    def __post_init__(self) -> None:
        if len(self.rows) != self.n_rows:
            raise SquareShapeRefusal("a matrix carries a row count that disagrees with its rows",
                                     declared_rows=self.n_rows, actual_rows=len(self.rows))
        for row in self.rows:
            if len(row) != self.n_cols:
                raise SquareShapeRefusal("a matrix has a ragged row",
                                         declared_cols=self.n_cols, actual_cols=len(row))

    def entry(self, i: int, j: int) -> Fraction:
        return self.rows[i][j]

    def transpose(self) -> "QMatrix":
        return QMatrix(self.n_cols, self.n_rows,
                       tuple(tuple(self.rows[i][j] for i in range(self.n_rows))
                             for j in range(self.n_cols)))


def qmatrix(rows: Sequence[Sequence[Any]], *, n_rows: Optional[int] = None,
            n_cols: Optional[int] = None) -> QMatrix:
    """Build an exact rational matrix, validating and coercing every entry. `n_rows`/`n_cols` are
    only needed for a degenerate shape with no entries to read them from."""
    body = tuple(tuple(_exact(v, "a matrix entry") for v in row) for row in rows)
    r = len(body) if n_rows is None else _exact_count(n_rows, "n_rows")
    if body:
        c = len(body[0]) if n_cols is None else _exact_count(n_cols, "n_cols")
    else:
        c = 0 if n_cols is None else _exact_count(n_cols, "n_cols")
    return QMatrix(r, c, body)


def zero_matrix(n_rows: int, n_cols: int) -> QMatrix:
    r, c = _exact_count(n_rows, "n_rows"), _exact_count(n_cols, "n_cols")
    return QMatrix(r, c, tuple(tuple(Fraction(0) for _ in range(c)) for _ in range(r)))


def identity_matrix(n: int) -> QMatrix:
    size = _exact_count(n, "n")
    return QMatrix(size, size,
                   tuple(tuple(Fraction(1 if i == j else 0) for j in range(size))
                         for i in range(size)))


def matrix_mul(left: QMatrix, right: QMatrix) -> QMatrix:
    if left.n_cols != right.n_rows:
        raise SquareShapeRefusal("matrix product shapes do not meet",
                                 left_shape=(left.n_rows, left.n_cols),
                                 right_shape=(right.n_rows, right.n_cols))
    return QMatrix(left.n_rows, right.n_cols, tuple(
        tuple(sum((left.rows[i][k] * right.rows[k][j] for k in range(left.n_cols)), Fraction(0))
              for j in range(right.n_cols))
        for i in range(left.n_rows)))


def matrix_sub(left: QMatrix, right: QMatrix) -> QMatrix:
    if (left.n_rows, left.n_cols) != (right.n_rows, right.n_cols):
        raise SquareShapeRefusal("matrix difference shapes disagree",
                                 left_shape=(left.n_rows, left.n_cols),
                                 right_shape=(right.n_rows, right.n_cols))
    return QMatrix(left.n_rows, left.n_cols, tuple(
        tuple(left.rows[i][j] - right.rows[i][j] for j in range(left.n_cols))
        for i in range(left.n_rows)))


def matrix_is_zero(m: QMatrix) -> bool:
    return all(v == 0 for row in m.rows for v in row)


def _rref(rows: List[List[Fraction]], n_cols: int) -> Tuple[List[List[Fraction]], List[int]]:
    """Reduced row echelon form over Q, exact. Returns the reduced rows and the pivot columns."""
    matrix = [list(r) for r in rows]
    pivot_row = 0
    pivots: List[int] = []
    for col in range(n_cols):
        pivot = None
        for r in range(pivot_row, len(matrix)):
            if matrix[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        matrix[pivot_row], matrix[pivot] = matrix[pivot], matrix[pivot_row]
        lead = matrix[pivot_row][col]
        matrix[pivot_row] = [v / lead for v in matrix[pivot_row]]
        for r in range(len(matrix)):
            if r != pivot_row and matrix[r][col] != 0:
                factor = matrix[r][col]
                matrix[r] = [a - factor * b for a, b in zip(matrix[r], matrix[pivot_row])]
        pivots.append(col)
        pivot_row += 1
        if pivot_row == len(matrix):
            break
    return matrix, pivots


def matrix_rank(m: QMatrix) -> int:
    """The exact rank over Q."""
    _reduced, pivots = _rref([list(r) for r in m.rows], m.n_cols)
    return len(pivots)


# ---- the finite linear system (the one engine every read below rides) --------------------------

@dataclass(frozen=True)
class SolutionSet:
    """The exact solution set of a finite rational linear system: empty, or the affine set
    `particular + span(kernel_basis)`.

      solvable        whether the system has any solution at all
      n_unknowns      the ambient dimension
      coefficient_rank    rank Q            ([B-84] (6.5) left side)
      augmented_rank      rank [Q | a]      ([B-84] (6.5) right side)
      particular      one solution, or None when unsolvable
      kernel_basis    an exact basis of ker Q -- [B-84] (5.3)'s freedom module and [B-60] (8.4)'s
                      homogeneous defect. Its length is [B-84] (6.6)'s dimension n - rank Q.
    """
    solvable: bool
    n_unknowns: int
    coefficient_rank: int
    augmented_rank: int
    particular: Optional[Tuple[Fraction, ...]]
    kernel_basis: Tuple[Tuple[Fraction, ...], ...]

    @property
    def dimension(self) -> int:
        """[B-84] (6.6): dim Ext = n - rank Q on the existence locus. -1 marks the empty set, which
        is NOT a dimension: the note assigns dimensions only on the existence locus, so a consumer
        that sorts on this field must read `solvable` first."""
        return len(self.kernel_basis) if self.solvable else -1


class LinearSystem:
    """A finite rational linear system accumulated row by row over a flat unknown vector.

    Every read in this drawer is one of these. Constraints arrive as MATRIX equations of the shape
    `sum_i sign_i * (P_i U_i S_i) = C` where each `U_i` is an unknown block and `P_i`, `S_i`, `C`
    are known; `add_matrix_equation` expands one into its scalar rows exactly."""

    def __init__(self, n_unknowns: int, *, max_unknowns: int = 20000) -> None:
        self.n_unknowns = _exact_count(n_unknowns, "n_unknowns")
        cap = _exact_count(max_unknowns, "max_unknowns")
        if self.n_unknowns > cap:
            raise ScopeRefusal(
                "the declared plant presents more unknowns than the declared cap allows; a "
                "truncated system would report a rank too small and hence a fiber too large",
                n_unknowns=self.n_unknowns, max_unknowns=cap)
        self.rows: List[List[Fraction]] = []
        self.rhs: List[Fraction] = []

    def add_row(self, coefficients: Mapping[int, Fraction], rhs: Fraction) -> None:
        row = [Fraction(0)] * self.n_unknowns
        for index, value in coefficients.items():
            if not 0 <= index < self.n_unknowns:
                raise ScopeRefusal("a constraint names an unknown outside the declared vector",
                                   index=index, n_unknowns=self.n_unknowns)
            row[index] += value
        self.rows.append(row)
        self.rhs.append(rhs)

    def add_matrix_equation(self, terms: Sequence[Tuple[QMatrix, "UnknownBlock", QMatrix, int]],
                            constant: QMatrix) -> None:
        """One matrix equation, expanded exactly into `constant.n_rows * constant.n_cols` rows.

        (P U S)[i][j] = sum_{k,l} P[i][k] * U[k][l] * S[l][j], so the coefficient on the unknown
        entry U[k][l] is P[i][k] * S[l][j] -- which is the whole of the expansion."""
        for i in range(constant.n_rows):
            for j in range(constant.n_cols):
                coefficients: Dict[int, Fraction] = {}
                for prefix, block, suffix, sign in terms:
                    if prefix.n_rows != constant.n_rows or suffix.n_cols != constant.n_cols:
                        raise SquareShapeRefusal(
                            "a constraint term does not have the shape of its equation",
                            term_shape=(prefix.n_rows, suffix.n_cols),
                            equation_shape=(constant.n_rows, constant.n_cols))
                    for k in range(block.n_rows):
                        left = prefix.rows[i][k]
                        if left == 0:
                            continue
                        for l in range(block.n_cols):
                            right = suffix.rows[l][j]
                            if right == 0:
                                continue
                            index = block.index(k, l)
                            coefficients[index] = (coefficients.get(index, Fraction(0))
                                                   + Fraction(sign) * left * right)
                self.add_row(coefficients, constant.rows[i][j])

    def solve(self) -> SolutionSet:
        """Solve exactly, returning ranks, one particular solution, and a kernel basis."""
        n = self.n_unknowns
        augmented = [row + [b] for row, b in zip(self.rows, self.rhs)]
        reduced, pivots = _rref(augmented, n + 1)
        coefficient_rank = len([p for p in pivots if p < n])
        augmented_rank = len(pivots)
        solvable = n not in pivots
        particular: Optional[Tuple[Fraction, ...]] = None
        if solvable:
            values = [Fraction(0)] * n
            for r, col in enumerate(p for p in pivots if p < n):
                values[col] = reduced[r][n]
            particular = tuple(values)
        pivot_columns = [p for p in pivots if p < n]
        free_columns = [c for c in range(n) if c not in set(pivot_columns)]
        basis: List[Tuple[Fraction, ...]] = []
        for free in free_columns:
            vector = [Fraction(0)] * n
            vector[free] = Fraction(1)
            for r, col in enumerate(pivot_columns):
                vector[col] = -reduced[r][free]
            basis.append(tuple(vector))
        return SolutionSet(solvable=solvable, n_unknowns=n, coefficient_rank=coefficient_rank,
                           augmented_rank=augmented_rank, particular=particular,
                           kernel_basis=tuple(basis))


@dataclass(frozen=True)
class UnknownBlock:
    """A rectangular block of unknowns inside the flat vector: entry (k, l) lives at
    `base + k * n_cols + l`."""
    base: int
    n_rows: int
    n_cols: int

    def index(self, k: int, l: int) -> int:
        return self.base + k * self.n_cols + l

    @property
    def size(self) -> int:
        return self.n_rows * self.n_cols


# ---- [B-60] SS1: the commutative-square packet doctrine ----------------------------------------

@dataclass(frozen=True)
class SquarePacket:
    """[B-60] (1.1): an object of K_pkt -- four vector-space fields and one load-bearing cross-law.

      dims   (d00, d10, d01, d11), the dimensions of P_00, P_10, P_01, P_11
      h0     P_00 -> P_10      v0  P_00 -> P_01
      v1     P_10 -> P_11      h1  P_01 -> P_11

    with v1 h0 = h1 v0, [B-60] (0.3). Named `SquarePacket` and never a bare `Packet`: `packet` is a
    confirmed homonym and `PacketStage`, `GraphPacket`, `PacketDeclaration` are already live in
    other drawers for other objects. Build through `square_packet`, which validates the cross-law;
    the dataclass is a plain record so a gate can hand-build a broken one and feed it to a guard."""
    dims: Tuple[int, int, int, int]
    h0: QMatrix
    v0: QMatrix
    v1: QMatrix
    h1: QMatrix

    def dim(self, vertex: str) -> int:
        return self.dims[VERTICES.index(vertex)]

    @property
    def diagonal(self) -> QMatrix:
        """The single map P_00 -> P_11 that the cross-law makes unambiguous."""
        return matrix_mul(self.v1, self.h0)


def square_packet(dims: Sequence[int], h0: QMatrix, v0: QMatrix, v1: QMatrix,
                  h1: QMatrix) -> SquarePacket:
    """Build a commutative-square packet, validating every shape and the cross-law (0.3)."""
    shape = tuple(_exact_count(d, "a vertex dimension") for d in dims)
    if len(shape) != 4:
        raise SquareShapeRefusal("a square packet declares exactly four vertex dimensions",
                                 n_declared=len(shape))
    packet = SquarePacket(dims=shape, h0=h0, v0=v0, v1=v1, h1=h1)
    validate_square_packet(packet)
    return packet


def validate_square_packet(packet: SquarePacket) -> None:
    """[B-60] (0.3): the four edge shapes and the one cross-law, checked explicitly."""
    d00, d10, d01, d11 = packet.dims
    for name, matrix, want in (("h0", packet.h0, (d10, d00)), ("v0", packet.v0, (d01, d00)),
                               ("v1", packet.v1, (d11, d10)), ("h1", packet.h1, (d11, d01))):
        if not isinstance(matrix, QMatrix):
            raise SquareShapeRefusal(f"the edge {name} is not an exact rational matrix",
                                     edge=name, offered_type=type(matrix).__name__)
        if (matrix.n_rows, matrix.n_cols) != want:
            raise SquareShapeRefusal(
                f"the edge {name} does not have the shape its vertices demand",
                edge=name, declared_shape=(matrix.n_rows, matrix.n_cols), required_shape=want)
    left = matrix_mul(packet.v1, packet.h0)
    right = matrix_mul(packet.h1, packet.v0)
    if not matrix_is_zero(matrix_sub(left, right)):
        raise CrossLawRefusal(
            "the packet cross-law v1 h0 = h1 v0 fails ([B-60] (0.3)); the four fields alone are "
            "not a packet, and every result in these notes is about the objects that satisfy it",
            law="v1 h0 = h1 v0", shape=(left.n_rows, left.n_cols))


def constant_square(dim: int) -> SquarePacket:
    """[B-60] (1.9): Delta V, the constant square on a space with every edge the identity. E of
    (1.11) is `constant_square(1)` and E^2 of (2.1) is `constant_square(2)`."""
    size = _exact_count(dim, "dim")
    identity = identity_matrix(size)
    return square_packet((size, size, size, size), identity, identity, identity, identity)


def constant_square_map(matrix: QMatrix) -> Tuple[QMatrix, QMatrix, QMatrix, QMatrix]:
    """[B-60] (1.10): a packet map between constant squares is ONE linear map repeated four times.
    This is the whole reason `End(E) = R` while the fieldwise hom is `R^4` -- (1.12)/(1.13)."""
    return (matrix, matrix, matrix, matrix)


def validate_packet_map(source: SquarePacket, target: SquarePacket,
                        fields: Sequence[QMatrix]) -> None:
    """[B-60] (1.5): the four intertwining equations that define packet assembly.

    The note is emphatic that these equations, not the presence of four fields, ARE the doctrine,
    and the nonproduct theorem is exactly the statement that they cut the fieldwise product down.
    Each failure names which of the four laws broke."""
    if len(fields) != 4:
        raise SquareShapeRefusal("a packet morphism has exactly four field components",
                                 n_declared=len(fields))
    f00, f10, f01, f11 = fields
    for name, matrix, want in (("f00", f00, (target.dim("00"), source.dim("00"))),
                               ("f10", f10, (target.dim("10"), source.dim("10"))),
                               ("f01", f01, (target.dim("01"), source.dim("01"))),
                               ("f11", f11, (target.dim("11"), source.dim("11")))):
        if not isinstance(matrix, QMatrix):
            raise SquareShapeRefusal(f"the packet-morphism component {name} is not a matrix",
                                     component=name, offered_type=type(matrix).__name__)
        if (matrix.n_rows, matrix.n_cols) != want:
            raise SquareShapeRefusal(
                f"the packet-morphism component {name} has the wrong shape",
                component=name, declared_shape=(matrix.n_rows, matrix.n_cols),
                required_shape=want)
    laws = (("f10 h0 = h0 f00", matrix_mul(f10, source.h0), matrix_mul(target.h0, f00)),
            ("f01 v0 = v0 f00", matrix_mul(f01, source.v0), matrix_mul(target.v0, f00)),
            ("f11 v1 = v1 f10", matrix_mul(f11, source.v1), matrix_mul(target.v1, f10)),
            ("f11 h1 = h1 f01", matrix_mul(f11, source.h1), matrix_mul(target.h1, f01)))
    for law, left, right in laws:
        if not matrix_is_zero(matrix_sub(left, right)):
            raise CrossLawRefusal(
                "a four-tuple was offered as a packet morphism but violates one of [B-60] (1.5)'s "
                "intertwining equations; the equations define packet assembly, so a four-tuple "
                "that fails one is four maps and not a morphism", law=law)


# ---- the declared finite index posets and diagrams ---------------------------------------------

@dataclass(frozen=True)
class FinitePoset:
    """A declared finite index poset. Arrows are order relations, so every hom-set has at most one
    element -- which is what makes [B-84] (4.6)'s bridge conditions decidable by comparison and a
    bridge composite independent of any choice of arrow."""
    objects: Tuple[Any, ...]
    leq: FrozenSet[Tuple[Any, Any]]

    def below(self, x: Any, y: Any) -> bool:
        return (x, y) in self.leq


def poset(objects: Iterable[Any], leq: Iterable[Tuple[Any, Any]]) -> FinitePoset:
    """Build and validate a finite poset (reflexive, transitive, antisymmetric)."""
    items = tuple(objects)
    if not items:
        raise EmptyPacketPresentationRefusal(
            "an empty index poset was declared; A x B is then empty, every quantification over "
            "corners is vacuous, and the extension problem has no content at all",
            part="objects", size=0)
    if len(set(items)) != len(items):
        raise PosetRefusal("the declared poset repeats an object", n_objects=len(items))
    relation = frozenset(tuple(pair) for pair in leq)
    for x in items:
        if (x, x) not in relation:
            raise PosetRefusal("the declared order is not reflexive", missing_identity=x)
    for x, y in relation:
        if x not in items or y not in items:
            raise PosetRefusal("the declared order names an object outside the poset",
                               offending_pair=(x, y))
        if (y, x) in relation and x != y:
            raise PosetRefusal("the declared order is not antisymmetric", offending_pair=(x, y))
    for x, y in relation:
        for y2, z in relation:
            if y == y2 and (x, z) not in relation:
                raise PosetRefusal("the declared order is not transitive",
                                   offending_pair=(x, y), second_pair=(y2, z))
    return FinitePoset(objects=items, leq=relation)


def chain_poset(n: int) -> FinitePoset:
    """The chain [n-1] = {0 <= 1 <= ... }. `chain_poset(2)` is the [1] of [B-60] (0.5)/(2.5)."""
    size = _exact_count(n, "n")
    return poset(tuple(range(size)),
                 tuple((i, j) for i in range(size) for j in range(size) if i <= j))


@dataclass(frozen=True)
class PacketDiagram:
    """A functor from a declared finite poset into K_pkt: one `SquarePacket` per object and one
    packet morphism (a four-tuple of matrices) per order relation. This is [B-84] (4.2)'s R or L."""
    index: FinitePoset
    objects: Mapping[Any, SquarePacket]
    arrows: Mapping[Tuple[Any, Any], Tuple[QMatrix, QMatrix, QMatrix, QMatrix]]

    def at(self, x: Any) -> SquarePacket:
        return self.objects[x]

    def arrow(self, x: Any, y: Any) -> Tuple[QMatrix, QMatrix, QMatrix, QMatrix]:
        return self.arrows[(x, y)]

    def field(self, x: Any, y: Any, vertex: str) -> QMatrix:
        return self.arrows[(x, y)][VERTICES.index(vertex)]


def packet_diagram(index: FinitePoset, objects: Mapping[Any, SquarePacket],
                   arrows: Mapping[Tuple[Any, Any], Sequence[QMatrix]]) -> PacketDiagram:
    """Build and validate a diagram: every object a packet, every relation a packet morphism, and
    functoriality (identities to identities, composites to composites) checked explicitly."""
    diagram = PacketDiagram(
        index=index, objects=dict(objects),
        arrows={k: tuple(v) for k, v in arrows.items()})
    validate_diagram(diagram)
    return diagram


def validate_diagram(diagram: PacketDiagram) -> None:
    """[B-84] (0.2)'s FORMED diagram, checked. An unformed diagram is (1.6)'s
    `UNDEFINED(EXTENSION_PROBLEM)` and is routed to the exception channel."""
    index = diagram.index
    for x in index.objects:
        if x not in diagram.objects:
            raise DiagramRefusal("a declared index object carries no packet", missing_object=x)
        validate_square_packet(diagram.objects[x])
    for x, y in index.leq:
        if (x, y) not in diagram.arrows:
            raise DiagramRefusal("a declared order relation carries no packet morphism",
                                 missing_arrow=(x, y))
        validate_packet_map(diagram.objects[x], diagram.objects[y], diagram.arrows[(x, y)])
    for x in index.objects:
        components = diagram.arrows[(x, x)]
        for vertex, component in zip(VERTICES, components):
            if not matrix_is_zero(matrix_sub(
                    component, identity_matrix(diagram.objects[x].dim(vertex)))):
                raise DiagramRefusal(
                    "a declared diagram does not send an identity to an identity, so it is not a "
                    "functor and [B-84] (0.2)'s formed-diagram hypothesis fails",
                    object=x, vertex=vertex)
    for x, y in index.leq:
        for y2, z in index.leq:
            if y != y2:
                continue
            first, second, direct = diagram.arrows[(x, y)], diagram.arrows[(y, z)], \
                diagram.arrows[(x, z)]
            for k, vertex in enumerate(VERTICES):
                composite = matrix_mul(second[k], first[k])
                if not matrix_is_zero(matrix_sub(composite, direct[k])):
                    raise DiagramRefusal(
                        "a declared diagram does not preserve composition, so it is not a functor",
                        first_arrow=(x, y), second_arrow=(y, z), vertex=vertex)


# ---- the supported-exchange plant ([B-84] (4.1)-(4.3)) -----------------------------------------

@dataclass(frozen=True)
class ExchangePlant:
    """[B-84] (4.1)-(4.3): the index product P = A x B with X = pi_B^* R and Y = pi_A^* L.

    X_{a,b} = R_b and Y_{a,b} = L_a, so X ignores the A-coordinate and Y ignores the B-coordinate.
    A global transformation is a family lambda_{a,b}: R_b -> L_a of PACKET morphisms, natural in
    both coordinates -- and the whole subject is how a declaration on a few corners constrains it."""
    a_index: FinitePoset
    b_index: FinitePoset
    left: PacketDiagram        # L on A
    right: PacketDiagram       # R on B

    @property
    def corners(self) -> Tuple[Tuple[Any, Any], ...]:
        return tuple((a, b) for a in self.a_index.objects for b in self.b_index.objects)


def exchange_plant(left: PacketDiagram, right: PacketDiagram) -> ExchangePlant:
    """Build the plant from a validated L on A and R on B."""
    validate_diagram(left)
    validate_diagram(right)
    return ExchangePlant(a_index=left.index, b_index=right.index, left=left, right=right)


@dataclass(frozen=True)
class SupportCellRoster:
    """[B-60] SS7.1's support cells and their fixed local declarations -- Omega together with alpha.

    `cells` is the roster of DECLARED corners of A x B; `values` gives each one its local packet
    map R_b -> L_a as a four-tuple of exact matrices. THE HOMONYM: `support` here is the
    [B-80/84/89] formed-matrix-cell sense (a declared corner), not [B-46]'s resolver support and
    not [B-70/87]'s Green-ring transport support. [B-60] SS8.1: "support does not act like fuel. It
    acts like a roster of equalities that a global completion must satisfy." """
    name: str
    cells: Tuple[Tuple[Any, Any], ...]
    values: Mapping[Tuple[Any, Any], Tuple[QMatrix, QMatrix, QMatrix, QMatrix]]


def support_cell_roster(name: str, cells: Iterable[Tuple[Any, Any]],
                        values: Mapping[Tuple[Any, Any], Sequence[QMatrix]]
                        ) -> SupportCellRoster:
    """Build a named support-cell roster. The EMPTY roster is legal and meaningful -- it is
    [B-60] SS6.2's u<0, v<0 chamber, where nothing is declared and the fiber is all of N -- so it is
    not refused here; what is refused is a malformed one."""
    if not isinstance(name, str) or not name:
        raise SupportCellRefusal("a support-cell roster needs a non-empty name; patterns are "
                                 "looked up BY NAME (SS7.86)", offered=repr(name))
    roster = tuple(tuple(c) for c in cells)
    if len(set(roster)) != len(roster):
        raise SupportCellRefusal("the declared support-cell roster repeats a corner",
                                 roster_name=name, n_cells=len(roster))
    table = {tuple(k): tuple(v) for k, v in values.items()}
    missing = tuple(c for c in roster if c not in table)
    if missing:
        raise SupportCellRefusal(
            "a declared support cell carries no local value; [B-84] (0.3) needs a FORMED "
            "support-local transformation before the extension problem exists",
            roster_name=name, missing_cells=missing)
    return SupportCellRoster(name=name, cells=roster, values=table)


def validate_roster(plant: ExchangePlant, roster: SupportCellRoster) -> None:
    """Every declared corner lies in A x B and carries a local value of the right shape that is a
    genuine PACKET morphism R_b -> L_a. [B-60] (3.11) turns on this: the wall is not an unformed
    local packet, so the drawer must be able to certify that each local value FORMS."""
    corners = set(plant.corners)
    for cell in roster.cells:
        if cell not in corners:
            raise SupportCellRefusal(
                "a declared support cell is not a corner of the declared index product A x B",
                roster_name=roster.name, cell=cell, n_corners=len(corners))
        a, b = cell
        validate_packet_map(plant.right.at(b), plant.left.at(a), roster.values[cell])


def roster_by_name(rosters: Sequence[SupportCellRoster], names: Sequence[str]
                   ) -> Tuple[SupportCellRoster, ...]:
    """Look up declared support patterns BY NAME, declaring the roster they must lie in (SS7.86)."""
    requested = tuple(names)
    if not requested:
        raise EmptyPacketPresentationRefusal(
            "an empty name list was offered to a by-name pattern lookup", part="names", size=0)
    declared = tuple(r.name for r in rosters)
    missing = tuple(n for n in requested if n not in declared)
    if missing:
        raise SupportCellRefusal(
            "a by-name pattern lookup named support patterns outside the declared roster",
            missing=missing, declared=declared)
    table = {r.name: r for r in rosters}
    return tuple(table[n] for n in requested)


# ---- the global transformation space ([B-60] Prop 2.1, for any declared finite plant) ----------

@dataclass(frozen=True)
class TransformationSpace:
    """Nat_{A x B}(X, Y): the exact solution space of the packet laws plus naturality in both
    index coordinates. [B-60] Prop 2.1 computes it by hand for the fixed plant and gets R^2; this
    computes it for any declared finite plant and the gate ties the two.

      dimension     n, the number of global degrees of freedom
      basis         an exact basis, each element a full flat coordinate vector
      blocks        where each corner's four field matrices live inside a flat vector
      n_unknowns    the ambient flat dimension before the laws are imposed
    """
    dimension: int
    basis: Tuple[Tuple[Fraction, ...], ...]
    blocks: Mapping[Tuple[Any, Any, str], UnknownBlock]
    n_unknowns: int


def _blocks_for(plant: ExchangePlant) -> Tuple[Dict[Tuple[Any, Any, str], UnknownBlock], int]:
    """Lay out the unknowns: for every corner (a,b) and vertex q, a block of shape
    dim (L_a)_q x dim (R_b)_q -- the entries of lambda^q_{a,b}: (R_b)_q -> (L_a)_q."""
    blocks: Dict[Tuple[Any, Any, str], UnknownBlock] = {}
    base = 0
    for a, b in plant.corners:
        for vertex in VERTICES:
            n_rows = plant.left.at(a).dim(vertex)
            n_cols = plant.right.at(b).dim(vertex)
            blocks[(a, b, vertex)] = UnknownBlock(base=base, n_rows=n_rows, n_cols=n_cols)
            base += n_rows * n_cols
    return blocks, base


def _add_structural_rows(system: LinearSystem, plant: ExchangePlant,
                         blocks: Mapping[Tuple[Any, Any, str], UnknownBlock]) -> None:
    """The homogeneous laws defining Nat_{A x B}(X, Y):

      (a) [B-60] (1.5) at every corner -- each lambda_{a,b} is a PACKET morphism R_b -> L_a;
      (b) naturality in A -- X ignores A, so lambda_{a',b} = L(a<=a') lambda_{a,b};
      (c) naturality in B -- Y ignores B, so lambda_{a,b} = lambda_{a,b'} R(b<=b').

    (b) and (c) are exactly [B-60] (2.14) and (2.15) for the note's own plant."""
    for a, b in plant.corners:
        source, target = plant.right.at(b), plant.left.at(a)
        f00 = blocks[(a, b, "00")]
        f10 = blocks[(a, b, "10")]
        f01 = blocks[(a, b, "01")]
        f11 = blocks[(a, b, "11")]
        for block_left, source_edge, target_edge, block_right, rows, cols in (
                (f10, source.h0, target.h0, f00, target.dim("10"), source.dim("00")),
                (f01, source.v0, target.v0, f00, target.dim("01"), source.dim("00")),
                (f11, source.v1, target.v1, f10, target.dim("11"), source.dim("10")),
                (f11, source.h1, target.h1, f01, target.dim("11"), source.dim("01"))):
            system.add_matrix_equation(
                ((identity_matrix(rows), block_left, source_edge, 1),
                 (target_edge, block_right, identity_matrix(cols), -1)),
                zero_matrix(rows, cols))
    for a, a2 in plant.a_index.leq:
        if a == a2:
            continue
        for b in plant.b_index.objects:
            for vertex in VERTICES:
                rows = plant.left.at(a2).dim(vertex)
                cols = plant.right.at(b).dim(vertex)
                system.add_matrix_equation(
                    ((identity_matrix(rows), blocks[(a2, b, vertex)], identity_matrix(cols), 1),
                     (plant.left.field(a, a2, vertex), blocks[(a, b, vertex)],
                      identity_matrix(cols), -1)),
                    zero_matrix(rows, cols))
    for b, b2 in plant.b_index.leq:
        if b == b2:
            continue
        for a in plant.a_index.objects:
            for vertex in VERTICES:
                rows = plant.left.at(a).dim(vertex)
                cols = plant.right.at(b).dim(vertex)
                system.add_matrix_equation(
                    ((identity_matrix(rows), blocks[(a, b, vertex)], identity_matrix(cols), 1),
                     (identity_matrix(rows), blocks[(a, b2, vertex)],
                      plant.right.field(b, b2, vertex), -1)),
                    zero_matrix(rows, cols))


def global_transformation_space(plant: ExchangePlant) -> TransformationSpace:
    """Nat_{A x B}(X, Y), exactly. For [B-60]'s fixed plant this returns dimension 2, which is that
    note's Prop 2.1 (2.13) recomputed rather than restated."""
    blocks, n_unknowns = _blocks_for(plant)
    if n_unknowns == 0:
        raise EmptyPacketPresentationRefusal(
            "the declared plant has no unknowns at all (every vertex dimension is zero), so every "
            "extension verdict would be positive for the reason that there is nothing to solve",
            part="unknowns", size=0)
    system = LinearSystem(n_unknowns)
    _add_structural_rows(system, plant, blocks)
    solution = system.solve()
    _require_homogeneous_solvable(solution)
    _require_basis_independent(solution.kernel_basis, n_unknowns)
    return TransformationSpace(dimension=len(solution.kernel_basis),
                               basis=solution.kernel_basis, blocks=blocks, n_unknowns=n_unknowns)


# ---- the restriction presentation ([B-60] SS7.1/(8.1); [B-84] (6.3)) ---------------------------

@dataclass(frozen=True)
class RestrictionPresentation:
    """The exact matrix presentation of rho_Omega: N -> product of H_o, in a basis of N.

      coefficient   Q_Omega of [B-60] (8.2): how many global directions the roster SEES
      target        r_Omega of (8.3): where the fixed local values sit
      coefficient_rank / augmented_rank    the two ranks [B-84] (6.5) compares
      n             dim N, the ambient global dimension
      freedom_dimension   dim ker Q_Omega -- [B-60] (8.4)'s HOMOGENEOUS defect
      obstructed          rank[Q | r] > rank Q -- (8.4)'s INHOMOGENEOUS defect

    [B-60] SS8.2 is the sentence this object exists to make executable: freedom and obstruction
    "are not unrelated pathologies. They are the homogeneous and inhomogeneous defects of one
    restriction operator." """
    roster_name: str
    coefficient: QMatrix
    target: Tuple[Fraction, ...]
    coefficient_rank: int
    augmented_rank: int
    n: int
    freedom_dimension: int
    obstructed: bool


def restriction_presentation(plant: ExchangePlant, roster: SupportCellRoster,
                             space: Optional[TransformationSpace] = None
                             ) -> RestrictionPresentation:
    """Present rho_Omega as an exact rational matrix in a basis of N.

    Row block per declared cell and vertex: evaluating a global transformation at a supported
    corner reads off that corner's field entries, so the column for basis element j is just that
    element's coordinates there. This is [B-60] (7.2)'s evaluation map e_o made a matrix."""
    validate_roster(plant, roster)
    space = space if space is not None else global_transformation_space(plant)
    rows: List[List[Fraction]] = []
    target: List[Fraction] = []
    for cell in roster.cells:
        a, b = cell
        for k, vertex in enumerate(VERTICES):
            block = space.blocks[(a, b, vertex)]
            declared = roster.values[cell][k]
            for i in range(block.n_rows):
                for j in range(block.n_cols):
                    rows.append([basis[block.index(i, j)] for basis in space.basis])
                    target.append(declared.rows[i][j])
    coefficient = QMatrix(len(rows), space.dimension, tuple(tuple(r) for r in rows))
    system = LinearSystem(space.dimension)
    for row, rhs in zip(rows, target):
        system.add_row({j: v for j, v in enumerate(row) if v != 0}, rhs)
    solution = system.solve()
    coefficient_rank = matrix_rank(coefficient) if rows else 0
    _require_rank_agreement(coefficient_rank, solution.coefficient_rank, roster.name)
    return RestrictionPresentation(
        roster_name=roster.name, coefficient=coefficient, target=tuple(target),
        coefficient_rank=coefficient_rank, augmented_rank=solution.augmented_rank,
        n=space.dimension, freedom_dimension=space.dimension - coefficient_rank,
        obstructed=solution.augmented_rank > solution.coefficient_rank)


# ---- the extension fiber ([B-84] Thm 6.1 / Thm 5.1; [B-60] Thm 3.1) ----------------------------

@dataclass(frozen=True)
class ExtensionFiber:
    """[B-84] (0.5)'s Ext_s(alpha), classified.

      roster_name       which declared support pattern this is
      status            one of EXTENSION_STATUSES -- [B-84] (6.7)'s three rows
      selector_status   [B-84] (1.6)'s fourth-row split: a multiple fiber is FORMED mathematics
                        and only the SELECTOR is undefined
      dimension         [B-84] (6.6)'s n - rank Q on the existence locus; -1 when empty
      n                 dim N
      coefficient_rank / augmented_rank    the two ranks of (6.5)
      obstruction_vanishes   [B-84] (5.4): Ext nonempty exactly when the obstruction class is zero
      freedom_dimension      dim of the freedom module ker rho_s ([B-84] (5.3))
      particular        one element of the fiber as a flat coordinate vector, or None when empty.
                        [B-84] (5.5) makes the fiber `particular + freedom_basis`; this is
                        lambda_0, NOT a canonical choice, and nothing here calls it one.
      freedom_basis     an exact basis of ker rho_s
      local_values_form whether every declared local value is itself a formed packet morphism --
                        [B-60] (3.10)/(3.11)'s distinction, carried so that an empty fiber is never
                        confused with an unformed local packet
    """
    roster_name: str
    status: str
    selector_status: str
    dimension: int
    n: int
    coefficient_rank: int
    augmented_rank: int
    obstruction_vanishes: bool
    freedom_dimension: int
    particular: Optional[Tuple[Fraction, ...]]
    freedom_basis: Tuple[Tuple[Fraction, ...], ...]
    local_values_form: bool

    @property
    def is_empty(self) -> bool:
        return self.status == UNDEFINED_SUPPORTED_EXTENSION


def extension_fiber(plant: ExchangePlant, roster: SupportCellRoster,
                    space: Optional[TransformationSpace] = None) -> ExtensionFiber:
    """Classify Ext_Omega(alpha) exactly, by [B-84] Thm 6.1's rank walls.

    The three statuses are (6.7) verbatim: an augmented rank above the coefficient rank is
    `UNDEFINED_SUPPORTED_EXTENSION`; equal ranks reaching n is `FORCED_EXTENSION`; equal ranks
    below n is `FORMED_AFFINE_FAMILY`. [B-84] (6.6)'s dimension identity is CHECKED against a
    directly computed kernel rather than assumed, and [B-84] Thm 5.1's torsor description
    `lambda_0 + ker rho_s` is returned as the particular solution plus the freedom basis."""
    validate_roster(plant, roster)
    space = space if space is not None else global_transformation_space(plant)
    presentation = restriction_presentation(plant, roster, space)
    system = LinearSystem(space.dimension)
    row_index = 0
    for cell in roster.cells:
        a, b = cell
        for k, vertex in enumerate(VERTICES):
            block = space.blocks[(a, b, vertex)]
            declared = roster.values[cell][k]
            for i in range(block.n_rows):
                for j in range(block.n_cols):
                    coefficients = {c: basis[block.index(i, j)]
                                    for c, basis in enumerate(space.basis)
                                    if basis[block.index(i, j)] != 0}
                    system.add_row(coefficients, declared.rows[i][j])
                    row_index += 1
    solution = system.solve()
    _require_dimension_identity(solution, space.dimension, presentation.coefficient_rank,
                                roster.name)
    if not solution.solvable:
        status, selector = UNDEFINED_SUPPORTED_EXTENSION, SELECTOR_NOT_REQUIRED
    elif len(solution.kernel_basis) == 0:
        status, selector = FORCED_EXTENSION, SELECTOR_NOT_REQUIRED
    else:
        status, selector = FORMED_AFFINE_FAMILY, SELECTOR_UNDEFINED
    return ExtensionFiber(
        roster_name=roster.name, status=status, selector_status=selector,
        dimension=(len(solution.kernel_basis) if solution.solvable else -1),
        n=space.dimension, coefficient_rank=presentation.coefficient_rank,
        augmented_rank=presentation.augmented_rank,
        obstruction_vanishes=solution.solvable,
        freedom_dimension=presentation.freedom_dimension,
        particular=solution.particular, freedom_basis=solution.kernel_basis,
        local_values_form=True)


def forced_extension(plant: ExchangePlant, roster: SupportCellRoster,
                     space: Optional[TransformationSpace] = None
                     ) -> Dict[Tuple[Any, Any], Tuple[QMatrix, QMatrix, QMatrix, QMatrix]]:
    """THE unique global transformation, when the fiber is a singleton -- and a typed refusal when
    it is not.

    This is where [B-84]'s selector discipline becomes executable. On a multiple fiber the honest
    answer is not a representative; it is that the caller owes a gauge fixing (SS9.3), and nonclaim
    17 refuses any norm, pseudoinverse, or least-energy rule as part of deterministic forcedness.
    On an empty fiber there is nothing to return either. The returned family is re-checked against
    the declaration it came from before being handed back (the integrity rung)."""
    space = space if space is not None else global_transformation_space(plant)
    fiber = extension_fiber(plant, roster, space)
    if fiber.is_empty:
        raise SelectorRefusal(
            "the extension fiber is empty, so there is no global transformation to return; the "
            "rank certificate says the fixed local declarations are jointly unsatisfiable "
            "([B-84] (6.5)), which is a formed answer and not a missing computation",
            roster_name=roster.name, status=fiber.status,
            coefficient_rank=fiber.coefficient_rank, augmented_rank=fiber.augmented_rank)
    if fiber.selector_status == SELECTOR_UNDEFINED:
        raise SelectorRefusal(
            "the extension fiber has more than one element, so no unique extension exists to "
            "return. [B-84] SS1.6: a multiple fiber is FORMED mathematics and only the undeclared "
            "SELECTOR is undefined; SS9.3: a selector is a gauge fixing, not supplied by "
            "deterministic semantics; nonclaim 17 refuses a norm, pseudoinverse, or least-energy "
            "rule as part of forcedness. Declare a selector, or read the torsor",
            roster_name=roster.name, status=fiber.status, fiber_dimension=fiber.dimension,
            freedom_dimension=fiber.freedom_dimension,
            n_freedom_generators=len(fiber.freedom_basis))
    flat = _combine(space.basis, fiber.particular)
    family = _family_from_flat(plant, space, flat)
    _require_restricts_to(plant, roster, family)
    return family


def _combine(basis: Sequence[Tuple[Fraction, ...]],
             coordinates: Sequence[Fraction]) -> Tuple[Fraction, ...]:
    """A point of N from its coordinates in the returned basis."""
    if not basis:
        return ()
    total = [Fraction(0)] * len(basis[0])
    for vector, weight in zip(basis, coordinates):
        if weight == 0:
            continue
        for i, value in enumerate(vector):
            total[i] += weight * value
    return tuple(total)


def _family_from_flat(plant: ExchangePlant, space: TransformationSpace,
                      flat: Sequence[Fraction]
                      ) -> Dict[Tuple[Any, Any], Tuple[QMatrix, QMatrix, QMatrix, QMatrix]]:
    """Read a flat coordinate vector back as a family of four-tuples, one per corner."""
    family: Dict[Tuple[Any, Any], Tuple[QMatrix, QMatrix, QMatrix, QMatrix]] = {}
    for a, b in plant.corners:
        components: List[QMatrix] = []
        for vertex in VERTICES:
            block = space.blocks[(a, b, vertex)]
            components.append(QMatrix(block.n_rows, block.n_cols, tuple(
                tuple(flat[block.index(i, j)] for j in range(block.n_cols))
                for i in range(block.n_rows))))
        family[(a, b)] = (components[0], components[1], components[2], components[3])
    return family


# ---- [B-84] SS4: the bridge route (an independent decision procedure) --------------------------

@dataclass(frozen=True)
class BridgeReport:
    """[B-84] Thm 4.2 / Cor 4.3, computed as THREE separately measured facts.

      covered            every corner has a nonempty bridge category ((4.13))
      connected          every bridge category is connected
      composites_agree   every corner's bridge composites are equal ((4.15))
      verdict            BRIDGE_FORCED / BRIDGE_OBSTRUCTED / BRIDGE_INCONCLUSIVE
      disagreeing_corner the corner and the two unequal composites, when obstructed -- [B-60]
                         (4.10)'s "finite exact obstruction certificate"
      bridge_counts      how many bridge objects each corner has

    The three facts are kept apart ON PURPOSE. [B-84] nonclaim 10 and SS7.6: "If the two composites
    are equal, the disconnectedness is harmless and the extension is still forced. Connectedness
    is sufficient for existence, not necessary." Collapsing `connected` into the verdict would
    assert exactly the converse the note refuses. And when coverage fails the verdict is
    INCONCLUSIVE, never multiplicity -- SS4.3: "Empty bridge support is a failure of this criterion,
    not a proof of multiplicity." """
    roster_name: str
    covered: bool
    connected: bool
    composites_agree: bool
    verdict: str
    disagreeing_corner: Optional[Tuple[Any, Any]]
    bridge_counts: Mapping[Tuple[Any, Any], int]


def _bridge_objects(plant: ExchangePlant, roster: SupportCellRoster,
                    corner: Tuple[Any, Any]) -> Tuple[Tuple[Any, Any], ...]:
    """[B-84] (4.6): the support cells o with b <= p_B(o) and p_A(o) <= a. In a poset the arrows v
    and u are unique when they exist, so a bridge object IS the cell."""
    a, b = corner
    return tuple(o for o in roster.cells
                 if plant.b_index.below(b, o[1]) and plant.a_index.below(o[0], a))


def _bridge_composite(plant: ExchangePlant, roster: SupportCellRoster,
                      corner: Tuple[Any, Any], cell: Tuple[Any, Any]
                      ) -> Tuple[QMatrix, QMatrix, QMatrix, QMatrix]:
    """[B-84] (4.9): c_z = L(u) alpha_o R(v), fieldwise."""
    a, b = corner
    oa, ob = cell
    alpha = roster.values[cell]
    out: List[QMatrix] = []
    for k, vertex in enumerate(VERTICES):
        left = plant.left.field(oa, a, vertex)
        right = plant.right.field(b, ob, vertex)
        out.append(matrix_mul(matrix_mul(left, alpha[k]), right))
    return (out[0], out[1], out[2], out[3])


def bridge_report(plant: ExchangePlant, roster: SupportCellRoster) -> BridgeReport:
    """The bridge route: an independent decision procedure that never forms a linear system.

    Where the rank route solves for the global transformation, this one transports the declared
    local values along the index order and asks whether the transports agree. [B-84] Lem 4.1's
    bridge-morphism invariance is CHECKED (composites must be constant along order relations
    inside the roster) rather than assumed."""
    validate_roster(plant, roster)
    counts: Dict[Tuple[Any, Any], int] = {}
    covered = True
    agree = True
    disagreeing: Optional[Tuple[Any, Any]] = None
    for corner in plant.corners:
        bridges = _bridge_objects(plant, roster, corner)
        counts[corner] = len(bridges)
        if not bridges:
            covered = False
            continue
        composites = [_bridge_composite(plant, roster, corner, cell) for cell in bridges]
        first = composites[0]
        for other in composites[1:]:
            if any(not matrix_is_zero(matrix_sub(first[k], other[k])) for k in range(4)):
                if disagreeing is None:
                    disagreeing = corner
                agree = False
    connected = _roster_connected(plant, roster)
    _require_bridge_invariance(plant, roster)
    if not covered:
        verdict = BRIDGE_INCONCLUSIVE
    elif agree:
        verdict = BRIDGE_FORCED
    else:
        verdict = BRIDGE_OBSTRUCTED
    return BridgeReport(roster_name=roster.name, covered=covered, connected=connected,
                        composites_agree=agree, verdict=verdict,
                        disagreeing_corner=disagreeing, bridge_counts=counts)


def _roster_connected(plant: ExchangePlant, roster: SupportCellRoster) -> bool:
    """Is the support subposet connected in its underlying undirected graph? [B-84] Cor 4.3's
    hypothesis at the reduct: the full subcategory O on the declared cells, with the product order
    inherited from A x B."""
    cells = roster.cells
    if not cells:
        return False
    adjacency: Dict[Tuple[Any, Any], List[Tuple[Any, Any]]] = {c: [] for c in cells}
    for x in cells:
        for y in cells:
            if x == y:
                continue
            if plant.a_index.below(x[0], y[0]) and plant.b_index.below(x[1], y[1]):
                adjacency[x].append(y)
                adjacency[y].append(x)
    seen = {cells[0]}
    stack = [cells[0]]
    while stack:
        current = stack.pop()
        for neighbour in adjacency[current]:
            if neighbour not in seen:
                seen.add(neighbour)
                stack.append(neighbour)
    return len(seen) == len(cells)


# ---- [B-60] Prop 5.1 / [B-84] Prop 8.1: the fieldwise comparison (PERMANENT RED 1) -------------

@dataclass(frozen=True)
class FieldwiseComparison:
    """[B-60] Prop 5.1: the packet fiber against the product of the four fieldwise fibers.

      packet_dimension       dim Ext^pkt_Omega
      field_dimensions       the four dim Ext^q_Omega, cross-law forgotten
      product_dimension      their sum -- the dimension of the Cartesian product
      strictly_contained     product_dimension > packet_dimension: the inclusion is PROPER
      assembly               PACKET_ASSEMBLED / UNDEFINED_PACKET_ASSEMBLY for the witness below
      non_assembling_witness a family of four individually valid fieldwise extensions that does
                             NOT satisfy the packet laws -- [B-60] (5.6)'s (0,1,0,0), found by
                             construction rather than quoted, or None when none exists

    THE PERMANENT RED. [B-84] nonclaim 15 refuses "that a packet extension is the product of
    fieldwise extension fibers" and Prop 8.1 closes "singleton fieldwise maps can fail to
    assemble". A consumer that computed four fieldwise fibers and multiplied them would be wrong
    by three dimensions on the note's own plant."""
    roster_name: str
    packet_dimension: int
    field_dimensions: Tuple[int, int, int, int]
    product_dimension: int
    strictly_contained: bool
    assembly: str
    non_assembling_witness: Optional[Tuple[Fraction, ...]]


def _fieldwise_system(plant: ExchangePlant, roster: SupportCellRoster, vertex: str,
                      blocks: Mapping[Tuple[Any, Any, str], UnknownBlock],
                      n_unknowns: int) -> LinearSystem:
    """The extension problem at ONE vertex with the cross-law forgotten -- [B-60] SS5.1's
    "Forget the cross-law temporarily and inspect the four vector-space fields separately." """
    system = LinearSystem(n_unknowns)
    for a, a2 in plant.a_index.leq:
        if a == a2:
            continue
        for b in plant.b_index.objects:
            rows = plant.left.at(a2).dim(vertex)
            cols = plant.right.at(b).dim(vertex)
            system.add_matrix_equation(
                ((identity_matrix(rows), blocks[(a2, b, vertex)], identity_matrix(cols), 1),
                 (plant.left.field(a, a2, vertex), blocks[(a, b, vertex)],
                  identity_matrix(cols), -1)),
                zero_matrix(rows, cols))
    for b, b2 in plant.b_index.leq:
        if b == b2:
            continue
        for a in plant.a_index.objects:
            rows = plant.left.at(a).dim(vertex)
            cols = plant.right.at(b).dim(vertex)
            system.add_matrix_equation(
                ((identity_matrix(rows), blocks[(a, b, vertex)], identity_matrix(cols), 1),
                 (identity_matrix(rows), blocks[(a, b2, vertex)],
                  plant.right.field(b, b2, vertex), -1)),
                zero_matrix(rows, cols))
    k = VERTICES.index(vertex)
    for cell in roster.cells:
        a, b = cell
        block = blocks[(a, b, vertex)]
        declared = roster.values[cell][k]
        system.add_matrix_equation(
            ((identity_matrix(block.n_rows), block, identity_matrix(block.n_cols), 1),),
            declared)
    # The flat vector carries every vertex, but THIS system is about one of them; the other three
    # are pinned to zero so that the returned kernel counts only this field's freedom. Without the
    # pin, [B-60] (5.3)'s product would be inflated by the unconstrained vertices and Prop 5.1's
    # comparison would be measuring the layout instead of the mathematics.
    for other in VERTICES:
        if other == vertex:
            continue
        for a, b in plant.corners:
            block = blocks[(a, b, other)]
            system.add_matrix_equation(
                ((identity_matrix(block.n_rows), block, identity_matrix(block.n_cols), 1),),
                zero_matrix(block.n_rows, block.n_cols))
    return system


def fieldwise_comparison(plant: ExchangePlant, roster: SupportCellRoster,
                         space: Optional[TransformationSpace] = None) -> FieldwiseComparison:
    """Compute both sides of [B-60] Prop 5.1 (5.7) and search for a non-assembling witness.

    The witness search is constructive and exact: take one fieldwise solution per vertex, assemble
    the four into a single flat vector, and test it against the packet laws (1.5). On the note's
    freedom chamber the four fieldwise fibers are one-dimensional each while the packet fiber is
    the diagonal, so perturbing exactly one field's free coordinate produces (5.6)'s witness."""
    validate_roster(plant, roster)
    space = space if space is not None else global_transformation_space(plant)
    blocks, n_unknowns = _blocks_for(plant)
    packet_fiber = extension_fiber(plant, roster, space)
    dimensions: List[int] = []
    solutions: List[SolutionSet] = []
    for vertex in VERTICES:
        solution = _fieldwise_system(plant, roster, vertex, blocks, n_unknowns).solve()
        solutions.append(solution)
        dimensions.append(len(solution.kernel_basis) if solution.solvable else -1)
    if any(d < 0 for d in dimensions):
        product = -1
    else:
        product = sum(dimensions)
    witness = _non_assembling_witness(plant, blocks, n_unknowns, solutions)
    assembly = UNDEFINED_PACKET_ASSEMBLY if witness is not None else PACKET_ASSEMBLED
    return FieldwiseComparison(
        roster_name=roster.name, packet_dimension=packet_fiber.dimension,
        field_dimensions=(dimensions[0], dimensions[1], dimensions[2], dimensions[3]),
        product_dimension=product,
        strictly_contained=(product > packet_fiber.dimension >= 0),
        assembly=assembly, non_assembling_witness=witness)


def _non_assembling_witness(plant: ExchangePlant,
                            blocks: Mapping[Tuple[Any, Any, str], UnknownBlock], n_unknowns: int,
                            solutions: Sequence[SolutionSet]) -> Optional[Tuple[Fraction, ...]]:
    """Assemble one fieldwise solution per vertex, perturbing a single vertex's free direction, and
    return the first assembled family that FAILS the packet laws -- [B-60] (5.6) constructed."""
    if any(not s.solvable or s.particular is None for s in solutions):
        return None
    base = [Fraction(0)] * n_unknowns
    for k, vertex in enumerate(VERTICES):
        for a, b in plant.corners:
            block = blocks[(a, b, vertex)]
            for i in range(block.n_rows):
                for j in range(block.n_cols):
                    index = block.index(i, j)
                    base[index] = solutions[k].particular[index]
    for k, vertex in enumerate(VERTICES):
        for direction in solutions[k].kernel_basis:
            candidate = list(base)
            for a, b in plant.corners:
                block = blocks[(a, b, vertex)]
                for i in range(block.n_rows):
                    for j in range(block.n_cols):
                        index = block.index(i, j)
                        candidate[index] += direction[index]
            if not _satisfies_packet_laws(plant, blocks, candidate):
                return tuple(candidate)
    return None


def _satisfies_packet_laws(plant: ExchangePlant,
                           blocks: Mapping[Tuple[Any, Any, str], UnknownBlock],
                           flat: Sequence[Fraction]) -> bool:
    """Does a flat family satisfy [B-60] (1.5) at every corner? The cross-law test alone -- this is
    the exact predicate the fieldwise product cannot see."""
    for a, b in plant.corners:
        source, target = plant.right.at(b), plant.left.at(a)
        components = []
        for vertex in VERTICES:
            block = blocks[(a, b, vertex)]
            components.append(QMatrix(block.n_rows, block.n_cols, tuple(
                tuple(flat[block.index(i, j)] for j in range(block.n_cols))
                for i in range(block.n_rows))))
        f00, f10, f01, f11 = components
        checks = ((matrix_mul(f10, source.h0), matrix_mul(target.h0, f00)),
                  (matrix_mul(f01, source.v0), matrix_mul(target.v0, f00)),
                  (matrix_mul(f11, source.v1), matrix_mul(target.v1, f10)),
                  (matrix_mul(f11, source.h1), matrix_mul(target.h1, f01)))
        for left, right in checks:
            if not matrix_is_zero(matrix_sub(left, right)):
                return False
    return True


# ---- [B-60] SS7.2/(6.14): the birth classifier and support monotonicity ------------------------

@dataclass(frozen=True)
class BirthReport:
    """[B-60] (7.7)'s single-cell birth classifier: adding one support cell to a nonempty fiber
    does exactly one of three things.

      case              one of BIRTH_CASES
      before/after      the two fiber dimensions (-1 for empty)
      rank_increment    how much the new cell raised the coefficient rank -- "a crystallizing
                        birth drops affine dimension by the rank increment contributed by the new
                        constraint"
      augmented_increment  how much it raised the augmented rank -- "An obstructing birth raises
                        the augmented rank beyond the coefficient rank"
    """
    added_cell: Tuple[Any, Any]
    case: str
    before_dimension: int
    after_dimension: int
    rank_increment: int
    augmented_increment: int


def cell_birth(plant: ExchangePlant, roster: SupportCellRoster, new_cell: Tuple[Any, Any],
               value: Sequence[QMatrix],
               space: Optional[TransformationSpace] = None) -> BirthReport:
    """[B-60] (7.7): classify the birth of one new support cell on a NONEMPTY fiber.

    The classifier's hypothesis (7.6) is that the prior fiber is nonempty, and it is enforced
    rather than assumed: on an already-empty fiber all three cases would read the same and the
    trichotomy would be reported off a vacuous premise (SS7.80)."""
    space = space if space is not None else global_transformation_space(plant)
    before = extension_fiber(plant, roster, space)
    if before.is_empty:
        raise SupportCellRefusal(
            "the birth classifier's hypothesis (7.6) is that the prior fiber is NONEMPTY; on an "
            "empty fiber every birth leaves it empty and the trichotomy would be reported off a "
            "vacuous premise. Classify the prior roster first",
            roster_name=roster.name, prior_status=before.status)
    if new_cell in roster.cells:
        raise SupportCellRefusal(
            "the cell being born is already in the declared roster; [B-60] SS8.1 is explicit that "
            "reusing a supported cell reuses the same equation and consumes nothing, so a repeat "
            "is not a birth", roster_name=roster.name, cell=new_cell)
    grown_values = dict(roster.values)
    grown_values[tuple(new_cell)] = tuple(value)
    grown = support_cell_roster(
        f"{roster.name}+{new_cell}", roster.cells + (tuple(new_cell),), grown_values)
    after = extension_fiber(plant, grown, space)
    if after.is_empty:
        case = OBSTRUCTING_BIRTH
    elif after.dimension == before.dimension:
        case = REDUNDANT_BIRTH
    else:
        case = CRYSTALLIZING_BIRTH
    _require_birth_monotone(before, after, new_cell)
    return BirthReport(
        added_cell=new_cell, case=case, before_dimension=before.dimension,
        after_dimension=after.dimension,
        rank_increment=after.coefficient_rank - before.coefficient_rank,
        augmented_increment=after.augmented_rank - before.augmented_rank)


@dataclass(frozen=True)
class MonotonicityReport:
    """[B-60] (6.14): for nested rosters agreeing on the smaller one, every larger-roster extension
    restricts to a smaller-roster extension, so the fiber can only stay, shrink, or empty.

      contained    every element of the larger fiber lies in the smaller fiber (checked exactly on
                   the affine sets, not sampled)
      effect       which of (6.14)'s three effects occurred
    """
    smaller_name: str
    larger_name: str
    contained: bool
    smaller_dimension: int
    larger_dimension: int
    effect: str


def monotonicity_report(plant: ExchangePlant, smaller: SupportCellRoster,
                        larger: SupportCellRoster,
                        space: Optional[TransformationSpace] = None) -> MonotonicityReport:
    """[B-60] SS6.3, checked on the actual affine sets. The nesting hypothesis (6.13) and the
    agreement hypothesis are both enforced: without them (6.14) is simply false."""
    space = space if space is not None else global_transformation_space(plant)
    missing = tuple(c for c in smaller.cells if c not in larger.cells)
    if missing:
        raise SupportCellRefusal(
            "monotonicity (6.14) needs the smaller roster CONTAINED in the larger one",
            smaller=smaller.name, larger=larger.name, missing_cells=missing)
    for cell in smaller.cells:
        for k in range(4):
            if not matrix_is_zero(matrix_sub(smaller.values[cell][k], larger.values[cell][k])):
                raise SupportCellRefusal(
                    "monotonicity (6.14) needs the two rosters to AGREE on the smaller one; "
                    "different declarations at a shared cell are two different problems",
                    smaller=smaller.name, larger=larger.name, disagreeing_cell=cell)
    small_fiber = extension_fiber(plant, smaller, space)
    large_fiber = extension_fiber(plant, larger, space)
    contained = _affine_contained(large_fiber, small_fiber)
    if large_fiber.is_empty and not small_fiber.is_empty:
        effect = "EMPTIED"
    elif large_fiber.dimension == small_fiber.dimension:
        effect = "UNCHANGED"
    else:
        effect = "CUT"
    _require_monotone(contained, smaller.name, larger.name)
    return MonotonicityReport(
        smaller_name=smaller.name, larger_name=larger.name, contained=contained,
        smaller_dimension=small_fiber.dimension, larger_dimension=large_fiber.dimension,
        effect=effect)


def _affine_contained(inner: ExtensionFiber, outer: ExtensionFiber) -> bool:
    """Is the affine set `inner` contained in `outer`? Exact: the empty set is contained in
    everything; otherwise the particular solution must lie in outer and every inner freedom
    direction must lie in outer's freedom space."""
    if inner.is_empty:
        return True
    if outer.is_empty:
        return False
    if not _in_affine(inner.particular, outer):
        return False
    return all(_in_span(direction, outer.freedom_basis) for direction in inner.freedom_basis)


def _in_affine(point: Sequence[Fraction], fiber: ExtensionFiber) -> bool:
    difference = tuple(p - q for p, q in zip(point, fiber.particular))
    return _in_span(difference, fiber.freedom_basis)


def _in_span(vector: Sequence[Fraction],
             basis: Sequence[Tuple[Fraction, ...]]) -> bool:
    """Exact membership of a vector in the span of a basis."""
    if all(v == 0 for v in vector):
        return True
    if not basis:
        return False
    n = len(vector)
    rows = [[b[i] for b in basis] + [vector[i]] for i in range(n)]
    _reduced, pivots = _rref(rows, len(basis) + 1)
    return len(basis) not in pivots


# ---- the guards (parameterized functions, poisonable by a gate; SS7.82) -------------------------

def _require_homogeneous_solvable(solution: SolutionSet) -> None:
    """A homogeneous system always has the zero solution; unsolvability means the solver is wrong."""
    require(solution.solvable, LinearPacketsIntegrityError,
            "a homogeneous system is always solvable (the zero vector solves it), so the "
            "structural laws defining Nat(X, Y) can never be inconsistent",
            "the structural system reported itself unsolvable",
            coefficient_rank=solution.coefficient_rank, augmented_rank=solution.augmented_rank)


def _require_basis_independent(basis: Sequence[Tuple[Fraction, ...]], n_unknowns: int) -> None:
    """A returned basis must be linearly independent -- otherwise every dimension this drawer
    reports is too large and every fiber looks freer than it is."""
    if not basis:
        return
    rows = [[b[i] for b in basis] for i in range(n_unknowns)]
    _reduced, pivots = _rref(rows, len(basis))
    require(len(pivots) == len(basis), LinearPacketsIntegrityError,
            "the returned basis of the global transformation space is linearly independent, so "
            "its length IS the dimension [B-84] (6.6) counts",
            "the returned basis is dependent, so every reported dimension would be too large",
            n_basis=len(basis), rank=len(pivots))


def _require_rank_agreement(matrix_route: int, solver_route: int, roster_name: str) -> None:
    """rank Q computed from the matrix and from the solver's echelon form must agree."""
    require(matrix_route == solver_route, LinearPacketsIntegrityError,
            "the coefficient rank of the restriction presentation agrees between a direct matrix "
            "rank and the solver's own echelon form -- two routes to [B-84] (6.5)'s left side",
            "the two rank computations disagree",
            roster_name=roster_name, matrix_rank=matrix_route, solver_rank=solver_route)


def _require_dimension_identity(solution: SolutionSet, n: int, coefficient_rank: int,
                                roster_name: str) -> None:
    """[B-84] (6.6): dim Ext = n - rank Q on the existence locus, checked against the kernel the
    solver actually produced rather than asserted from the rank."""
    if not solution.solvable:
        return
    require(len(solution.kernel_basis) == n - coefficient_rank, LinearPacketsIntegrityError,
            "[B-84] (6.6)'s dimension identity dim Ext = n - rank Q holds against the directly "
            "computed kernel basis",
            "the computed fiber dimension and the rank-nullity prediction disagree",
            roster_name=roster_name, kernel_size=len(solution.kernel_basis), n=n,
            coefficient_rank=coefficient_rank)


def _require_restricts_to(plant: ExchangePlant, roster: SupportCellRoster,
                          family: Mapping[Tuple[Any, Any],
                                          Tuple[QMatrix, QMatrix, QMatrix, QMatrix]]) -> None:
    """A returned extension must actually restrict to the declaration it was built from -- the
    defining property of [B-84] (0.5)'s inverse image, re-checked on the way out."""
    offending = None
    for cell in roster.cells:
        for k in range(4):
            if not matrix_is_zero(matrix_sub(family[cell][k], roster.values[cell][k])):
                offending = cell
                break
        if offending is not None:
            break
    require(offending is None, LinearPacketsIntegrityError,
            "a returned global extension restricts to the support-local declaration it was built "
            "from ([B-84] (0.5): Ext is the inverse image of alpha under restriction)",
            "the returned extension does not restrict to its own declaration",
            roster_name=roster.name, offending_cell=offending)


def _require_bridge_invariance(plant: ExchangePlant, roster: SupportCellRoster) -> None:
    """[B-84] Lem 4.1: the bridge composite is constant along a morphism of bridge objects. At the
    reduct a bridge morphism is an order relation inside the roster, so for cells o <= o' bridging
    one corner the two composites must agree."""
    offending = None
    for corner in plant.corners:
        bridges = _bridge_objects(plant, roster, corner)
        for x in bridges:
            for y in bridges:
                if x == y:
                    continue
                if not (plant.a_index.below(x[0], y[0]) and plant.b_index.below(x[1], y[1])):
                    continue
                left = _bridge_composite(plant, roster, corner, x)
                right = _bridge_composite(plant, roster, corner, y)
                if any(not matrix_is_zero(matrix_sub(left[k], right[k])) for k in range(4)):
                    offending = (corner, x, y)
                    break
            if offending is not None:
                break
        if offending is not None:
            break
    require(offending is None, LinearPacketsIntegrityError,
            "[B-84] Lem 4.1: the bridge composite c_z is constant along every morphism of bridge "
            "objects, so two order-related support cells bridging one corner give equal composites",
            "two order-related bridge objects gave different composites",
            offending_triple=offending)


def _require_birth_monotone(before: ExtensionFiber, after: ExtensionFiber,
                            cell: Tuple[Any, Any]) -> None:
    """[B-60] (7.8): F' = F intersect H_o, so a birth can never RAISE the dimension."""
    require(after.is_empty or after.dimension <= before.dimension,
            LinearPacketsIntegrityError,
            "[B-60] (7.8): a support birth intersects the prior fiber with one affine slice, so it "
            "can never raise the fiber's dimension",
            "a support birth reported a larger fiber than it started with",
            cell=cell, before_dimension=before.dimension, after_dimension=after.dimension)


def _require_monotone(contained: bool, smaller_name: str, larger_name: str) -> None:
    """[B-60] (6.14): the larger roster's fiber is contained in the smaller roster's."""
    require(contained, LinearPacketsIntegrityError,
            "[B-60] (6.14): for nested rosters agreeing on the smaller one, every larger-roster "
            "extension restricts to a smaller-roster extension, so the larger fiber is contained "
            "in the smaller one",
            "the larger roster's fiber is not contained in the smaller roster's",
            smaller=smaller_name, larger=larger_name)


# ---- [B-60] SS2-SS3: the note's own fixed plant, built exactly ---------------------------------

def nonproduct_wall_plant() -> ExchangePlant:
    """[B-60] SS2.1's fixed packet exchange plant, built to the note's own equations.

    A = B = [1] ((0.5)/(2.5)); E = Delta R and E^2 = Delta R^2 ((1.11)/(2.1)); R_0 = E, R_1 = E^2,
    R(b) = i_1 of (2.2); L_0 = L_1 = E, L(a) = 1_E ((2.6)). Every packet here is a CONSTANT square,
    so [B-60] (1.10) applies and a packet map is one matrix repeated four times -- which is exactly
    why End(E) = R while the fieldwise hom is R^4."""
    index = chain_poset(2)
    e_packet = constant_square(1)
    e2_packet = constant_square(2)
    i1 = qmatrix([[1], [0]])
    id1 = identity_matrix(1)
    id2 = identity_matrix(2)
    right = packet_diagram(
        index, {0: e_packet, 1: e2_packet},
        {(0, 0): constant_square_map(id1), (1, 1): constant_square_map(id2),
         (0, 1): constant_square_map(i1)})
    left = packet_diagram(
        index, {0: e_packet, 1: e_packet},
        {(0, 0): constant_square_map(id1), (1, 1): constant_square_map(id1),
         (0, 1): constant_square_map(id1)})
    return exchange_plant(left, right)


# [B-60] (3.1): the two incomparable support corners of the fixed plant.
CORNER_MINUS: Tuple[int, int] = (1, 0)
CORNER_PLUS: Tuple[int, int] = (0, 1)


def wall_rosters() -> Tuple[SupportCellRoster, ...]:
    """[B-60] (0.10)/(3.2)/(3.3): the three support patterns of the fixed-data wall, as a DECLARED
    FINITE roster rather than a real-parameter family (see the reduct).

    alpha_- = 0 at c_- = (1,0) and alpha_+ = p_1 at c_+ = (0,1) ((0.9)), and NEITHER depends on any
    parameter -- [B-60] SS3.1's five-item list says the family changes no packet object, edge,
    transition, local comparison value or cross-law. Only which corners are declared changes, which
    is the whole point: freedom, obstruction and forcedness through support topology alone."""
    alpha_minus = constant_square_map(zero_matrix(1, 1))
    alpha_plus = constant_square_map(qmatrix([[1, 0]]))
    values = {CORNER_MINUS: alpha_minus, CORNER_PLUS: alpha_plus}
    return (
        support_cell_roster("negative", (CORNER_MINUS,), values),
        support_cell_roster("wall", (CORNER_MINUS, CORNER_PLUS), values),
        support_cell_roster("positive", (CORNER_PLUS,), values),
        support_cell_roster("unsupported", (), values),
    )

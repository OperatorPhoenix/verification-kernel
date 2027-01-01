"""atlas/normal_forms.py — guarded order-independent normal forms for the operators we ship

(the s66 tier-1 translation of the MECHANICS development
`developments/GUARDED_ORDER_INDEPENDENT_CRYSTALLIZATION_NORMAL_FORMS.md`, working-tree sha256
`14a856fbb3ad947d6759327ce057bbb853577858144206146af0a6137bdc04f8`, authority WORKING_DRAFT,
review three-lane PASS 2026-07-22; charter row [A-40] at
atlas_tools/docs/DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §3 item 7. Every statement below is
cited AT ITS NUMBER in the note at THAT digest; the note is the authority for the mathematics
and this module is the authority for nothing but its own execution.)

WHAT THIS DRAWER IS. The COMPOSITION LAW for the closure and interior operators the toolbox
already ships. Given a finite lattice and a finite same-polarity family of operators on it, it
decides — exactly, by finite computation — whether the family has ONE order-independent one-pass
composite per syntactic support, or only a selected idempotent order, or only an eventual fair
saturation, or no defined comparison at all. "These two closure classes compose" stops being a
modelling choice and becomes a certified fact with a named verdict.

  `compose_word`        the Fix algebra: Fix(W) = ⋂_{i∈supp(w)} Fix(c_i) for ANY word, idempotent
                        or not (Lemma 2.1 (2.1), Prop 3.2 (3.4)), with Prop 3.2's three equivalent
                        idempotence tests (3.5) computed independently and required to agree.
  `ordered_idempotence` Lemma 2.2 (2.4): (cd)² = cd ⟺ dcd = cd ⟺ c(Fix(d)) ⊆ Fix(d). THE
                        DIRECTION MATTERS — the OUTER operator must preserve the INNER one's
                        fixed locus; preservation the other way proves idempotence of dc.
  `commutation`         Thm 2.4: mutual preservation ⟺ both composites idempotent ⟺ cd = dc.
  `route_criterion`     Prop 3.1 (3.2)/(3.3): the one-sided, route-relative suffix test, applied
                        inductively, and the sharp warning of §5.3 — a final word can be
                        idempotent while its proper suffixes are not.
  `order_independence`  Thm 3.3, THE CENTRAL EQUIVALENCE, by THREE independent routes: pairwise
                        commutation (1)/(2), hereditary one-pass independence over EVERY subfamily
                        and EVERY permutation (4), and bounded support-determinacy of words (3).
                        A disagreement is an integrity halt, not a report.
  `support_action`      (3.6)–(3.8): A ↦ c_A, c_A c_B = c_{A∪B}, Fix(c_A) = ⋂_{i∈A} Fix(c_i) —
                        the finite join semilattice (P(I), ∪, ∅) acting on the carrier, with Cor
                        3.4's adjunction and Cor 3.5's Boolean indexing on a NONDISTRIBUTIVE
                        lattice. Nonfaithfulness is reported as data (§13.4), never repaired.
  `fair_saturation`     Thm 4.1: on a finite lattice every FAIR schedule stabilizes at the least
                        common fixed point above the seed, with NO commutation hypothesis —
                        cross-checked against that fixed point computed directly.
  `saturation_separation` (4.3): schedule-independent limit ⇏ one-pass commutation. The strict
                        weakness is returned as an object with its witness, because "It must not
                        be reported as one-pass order independence" (§0).
  `normalize_word`      §8's rewrite system ii → i, ji → ij (j>i): termination by (|w|, inv(w))
                        (Lemma 8.1 (8.3)), the increasing duplicate-free normal form (Thm 8.3
                        (8.4)) reached by ACTUAL rewriting and tied to the sorted-support route.
  `critical_peaks`      Lemma 8.2's complete overlapping-peak census — iii, jii, jji, kji — by
                        exhaustive enumeration, with the claim "There are no other overlapping
                        peaks" CHECKED rather than restated.
  `holonomy_census`     §10.5 / §12.1: the two actual normalization paths of the decreasing word
                        determine swap-POSITION sequences; declared position permutations compose
                        along them. All paths agreeing is the flat branch; a disagreement is the
                        curvature branch, with Z[−] permutation matrices as the faithful detector
                        and the zero shadow shown NOT to be one.
  `domain_ledger`       §12.2: chronological i;j DEFINED_ORDERED_PARTIAL while j;i is
                        UNDEFINED_DOMAIN is neither noncommutation nor support birth — it is
                        UNDEFINED_NO_COMMON_DOMAIN, and no commutator is formed.
  `mobius_coefficients` §13.2 (13.3)/(13.4): the discrete differential of a declared observable
                        over P(I), with Prop 13.1's inversion verified both ways and the mixed
                        differences (13.5) recomputed as a second route.
  `classify_family`     Cor 15.2's SEVEN-STEP DECISION LADDER as a typed verdict, evaluated in the
                        note's order and STOPPING at the first block — "do not form a commutator"
                        made executable.

NAME PROVENANCE (§7.71's homonym ledger; the intake page §4 records `crystallization` as THREE
objects in one span, and this note is one of them). The sense realized here is the LATTICE
FIXED-POINT sense: a "crystal" in the note's §0/§10 is a support-indexed common fixed locus of a
family of closure or interior operators on one lattice. It is NOT:

  * the AXIS-RELATIVE QUOTIENT sense of [A-6], shipped as `atlas/axis_congruence.py` — there
    crystallization is Core_S(E), the greatest exact congruence inside a declared ceiling, and the
    objects are congruences on a many-sorted partial algebra, not fixed points of a lattice map;
  * the TOWER-STABILIZATION sense of [A-10]/F5, shipped as `atlas/tower_cert.py` — there
    crystallization is a four-cell stabilization verdict on a handed tower of realized packets;
  * `atlas/crystallize.py`'s NERODE fixed point — the coarsest future-sufficient state partition
    of a declared transition system.

Nothing here imports or delegates to those three, and no name below repeats their vocabulary
(`core`, `beta`, `descend`, `Presentation`, `PacketStage`, `crystallize`, `discrete`,
`indiscrete`). The one word this module does take verbatim from the note is the ladder verdict
`FLAT_CRYSTAL`, which is Cor 15.2(7)'s own label for its final branch.

THE DECLARED REDUCT — TRANSCRIBED CANDIDATE, NOTHING ADOPTED (§7.69's instantiation-clause
discipline; no MECHANICS statement licenses this reduction, so the clause is OWED by the formal
side and stated here as a candidate only):

    "Theorems 2.4, 3.3, and 4.1, Lemmas 2.1–2.3, Propositions 3.1/3.2/13.1, and Corollaries
    3.4/3.5 survive verbatim on the declared reduct in which L is a finite explicitly enumerated
    lattice given by its complete order relation, and {c_i}_{i∈I} is a finite roster of
    same-polarity operators each supplied as a TOTAL value table on that enumeration. Every
    displayed set is finite and computed by enumeration; no set is represented by a predicate.
    The thin proofs of §§2–5 are order arguments over the same objects and use no property of L
    beyond the existence of the named operators; Theorem 4.1 already assumes finiteness of L, and
    on this reduct its ascending-chain argument is the executed iteration itself. §8's rewrite
    system is reduced to its WORD layer: termination, the increasing duplicate-free normal form,
    and the complete critical-peak census are decided by enumeration over the free monoid on a
    finite totally ordered I, with the coherence 2-cells of (8.5)/(8.6) NOT constructed."

THE DISPOSITION LADDER (§7.72, enforced BY TYPE — no consumer can witness one rung by another):

  SEMANTIC (values in this drawer's own codomain, NEVER exceptions)
    LADDER_VERDICTS         Cor 15.2's nine branch outcomes, one per blocking rung plus the
                            positive FLAT_CRYSTAL — the verdict of `classify_family`
    ROUTE_DISPOSITIONS      §12.2's exact per-route ledger: DEFINED_TOTAL,
                            DEFINED_ORDERED_PARTIAL, UNDEFINED_DOMAIN
    DOMAIN_STATUSES         §12.2's family line: COMMON_DOMAIN, UNDEFINED_NO_COMMON_DOMAIN,
                            SUPPORT_BIRTH — "Returning NONCOMMUTING would invent a missing edge,
                            while calling this support birth would invent a declaration change"
  META-LEVEL refusal (malformed input declined; `AtlasRefusal` leaves, registered codes)
    the presentation is not the declared reduct at all: a relation that is not a lattice order, a
    table that is not a same-polarity operator on it, a mixed-polarity roster, a word letter
    outside the roster, an unfair schedule, a declared packet field or weak obligation outside its
    vocabulary, a coherence cell that is not a map of the declared fiber, an enumeration outside
    the declared budget — and `support_action` called on a family Thm 3.3's hypothesis fails for.
  INTEGRITY halt (`NormalFormsIntegrityError` via `refusal.require`; §7.75)
    a theorem this drawer asserts ABOUT ITS OWN OUTPUT failed on well-formed input: the two
    composition routes disagreeing, Lemma 2.1 (2.1)/(3.4) failing, Prop 3.2's three (3.5) tests
    disagreeing, Lemma 2.2's three (2.4) conditions disagreeing, Thm 2.4's three routes
    disagreeing, Thm 3.3's three routes disagreeing, Lemma 2.3's least-fixed-point-above identity
    failing, (3.7)/(3.8) failing on a family that passed the guard, Thm 4.1's limit disagreeing
    with the directly computed least common fixed point or its schedules disagreeing with each
    other, the rewrite normal form disagreeing with the sorted support, the critical-peak census
    finding an overlapping peak outside Lemma 8.2's four forms, or Prop 13.1's inversion failing.

INHABITATION — the §7.80/§7.83 census (every universally quantified verdict, every cardinality):

  |L| = 0        REFUSED (`EmptyLatticeRefusal`). There is no bottom, no top, no fixed locus, and
                 every displayed identity holds vacuously.
  |I| = 0        REFUSED (`EmptyFamilyRefusal`). AN EMPTY OPERATOR FAMILY IS VACUOUSLY ORDER-
                 INDEPENDENT: every pair commutes, every subfamily has a one-pass composite, and
                 Thm 3.3's four conditions are all true of nothing. Printing FLAT_CRYSTAL there is
                 exactly the failure §7.80 exists to prevent, so the roster is refused and the
                 verdict is never reached.
  |I| = 1        DATA, with the vacuity PUBLISHED. Thm 3.3 is genuinely true of a singleton (its
                 subfamilies ∅ and {i} both have one-pass composites), but the PAIR-quantified
                 route is vacuous: `OrderIndependenceReport.pairwise_vacuous` is True and
                 `pair_count` is 0, so no consumer reads "every pair commutes" off no pairs.
  |I| < 3        The TRIPLE-quantified Yang–Baxter obligation is vacuous: there is no `kji` peak.
                 `LadderClassification.volume_vacuous` is True beside a FLAT_CRYSTAL verdict.
  |H| = 0        REFUSED (`CoherenceRefusal`). On an empty comparison fiber every cell is
                 trivially invertible and every normalization path composes to the same empty map,
                 so rungs 4 and 5 would report an invertible flat family off no comparison data.
                 Found by the gate's own empty-input census over every public entry, which is why
                 that census is a cell and not a formality.
  max_length < 2 REFUSED (`WordRefusal`) for the confluence census: below two letters no redex
                 exists, so "confluent" would be certified over words that cannot diverge.
  A = ∅          DATA. c_∅ = id_L (3.6) with Fix(c_∅) = L, the empty intersection taken over the
                 whole carrier rather than the empty set. It is a vertex of the action, not a hole.
  supp(w) ⊊ w    DATA, and load-bearing: THE SUPPORT IS SYNTACTIC (§3 after Thm 3.3, §12.4). A
                 direction that acts as the identity, or whose effect is later cancelled, REMAINS
                 in the support. `Composite.support` is the syntactic support and
                 `SupportAction.faithful` reports the resulting redundancy as data.

NONCLAIMS (the note's §16, carried; each is a permanent scope ceiling of this drawer). This
drawer does not claim: that arbitrary grammar extensions, carrier changes, coverage changes,
declaration writes, or resets are endomorphisms of one operator object; that a one-sided
absorption law has an invertible reverse; that the action P(I) → End(L) is faithful, preserves
complements, or makes L distributive; that equality on one seed, one full-support endpoint, or
all maximal routes implies hereditary operator equality; that pairwise domains give a common
cubical domain; that structural absence is an identity, zero effect, empty relation, refusal, or
below-threshold observation; that state-neutrality implies algebra-, module-, path-, gauge-,
trace-, or source-neutrality; that pairwise packet cells imply Yang–Baxter; that a noninvertible
distributive cell gives order-independent equivalence rather than directed lax normalization;
that endpoint-equal packet routes have an identity higher cell; that a nonzero Möbius coefficient
is holonomy or that zero coefficients prove path coherence; that finite commuting rectangles
imply global Fubini or convergence on an infinite-height carrier; that sequential permutation
coherence supplies concurrency semantics; that the Π₄ calibration is source-grounded,
operationally nonthin, or a neural-network read; or that the theorem chooses an application
grammar. THIS DRAWER ADDITIONALLY DOES NOT CLAIM, beyond the note's own list, the parts of the
note it does not implement: it does NOT construct the strict 2-category of §7, the monad and
distributive 2-cells of Def 7.1, the normalization 2-cells ν_w or comparisons θ_{w,w'} of (8.5)/
(8.6), the composite-monad structure of Thm 8.4, the reflective intersection of Thm 9.3, or the
complete four-field packet of §10.4. §8 is realized at the WORD layer only, so its confluence
census is set-level and is NOT the coherent Newman argument; the nonthin layer enters ONLY as
§10.5/§12.1's declared finite POSITION-permutation detector, which is a detector and not the
doctrine; and §11's packet fields enter ONLY as a declared by-name roster, so rung 3 reports what
was declared absent and never verifies what was declared present.

Exact arithmetic only: ints, tuples, frozensets, and Fraction. No floats anywhere.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations
from typing import Any, Callable, Dict, FrozenSet, List, Optional, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- the SEMANTIC disposition vocabularies (§7.72's first rung: values, never exceptions) -------

POLARITY_CLOSURE = "closure"      # monotone, EXTENSIVE, idempotent (§1.2)
POLARITY_INTERIOR = "interior"    # monotone, CONTRACTIVE, idempotent (§1.2)
POLARITIES: Tuple[str, ...] = (POLARITY_CLOSURE, POLARITY_INTERIOR)

# §1.2: "All operators compared in one thin family have the same polarity. Mixing an extensive and
# a contractive operator requires a different doctrine and is not covered by the lattice theorem."
ORIENTATIONS: Dict[str, str] = {POLARITY_CLOSURE: "reflective", POLARITY_INTERIOR: "coreflective"}

# §12.2's exact per-route ledger. A route is DEFINED_TOTAL when every step is a total map, and
# DEFINED_ORDERED_PARTIAL when it runs but some step is partial: "The direction j and its domain
# were predeclared; only its availability changed along the state path."
DEFINED_TOTAL = "DEFINED_TOTAL"
DEFINED_ORDERED_PARTIAL = "DEFINED_ORDERED_PARTIAL"
UNDEFINED_DOMAIN = "UNDEFINED_DOMAIN"
ROUTE_DISPOSITIONS: Tuple[str, ...] = (
    DEFINED_TOTAL, DEFINED_ORDERED_PARTIAL, UNDEFINED_DOMAIN)

# §12.2's family line, and Cor 15.2(1)'s three named cases. SUPPORT_BIRTH is DECLARED, never
# inferred: "calling this support birth would invent a declaration change" (§12.2; §14's third
# retained design constraint).
COMMON_DOMAIN = "COMMON_DOMAIN"
UNDEFINED_NO_COMMON_DOMAIN = "UNDEFINED_NO_COMMON_DOMAIN"
SUPPORT_BIRTH = "SUPPORT_BIRTH"
DOMAIN_STATUSES: Tuple[str, ...] = (
    COMMON_DOMAIN, UNDEFINED_NO_COMMON_DOMAIN, SUPPORT_BIRTH)

# Cor 15.2's seven steps, in the note's classification order.
LADDER_RUNGS: Tuple[str, ...] = (
    "base_domain",        # 1: endomorphisms of one fixed base on D_A^□, or a typed UNDEFINED
    "thin_state_law",     # 2: mutual / one-sided / failed fixed-locus preservation
    "packet_existence",   # 3: s, alpha, beta, chi all supplied on every route
    "direction",          # 4: invertible distributive cells, or only lax normalization
    "volume_coherence",   # 5: Yang-Baxter, or the curvature/holonomy branch
    "weak_coherence",     # 6: associator/unitor/pseudonaturality/next-dimensional
    "flat_crystal",       # 7: the support-indexed coherent semilattice action
)

# The verdicts. Each names the branch Cor 15.2 sends the family to; exactly one is positive.
FLAT_CRYSTAL = "FLAT_CRYSTAL"                                   # 15.2(7)
ONE_SIDED_SELECTED_ORDER = "ONE_SIDED_SELECTED_ORDER"           # 15.2(2), first clause
FAIR_SATURATION_ONLY = "FAIR_SATURATION_ONLY"                   # 15.2(2), second clause
UNDEFINED_MISSING_PACKET_FIELD = "UNDEFINED_MISSING_PACKET_FIELD"   # 15.2(3), (12.6)
LAX_NORMALIZATION_ONLY = "LAX_NORMALIZATION_ONLY"               # 15.2(4)
CURVATURE_RETAINING = "CURVATURE_RETAINING"                     # 15.2(5)
WEAK_LIFT_BLOCKED = "WEAK_LIFT_BLOCKED"                         # 15.2(6)
LADDER_VERDICTS: Tuple[str, ...] = (
    UNDEFINED_NO_COMMON_DOMAIN, SUPPORT_BIRTH,
    ONE_SIDED_SELECTED_ORDER, FAIR_SATURATION_ONLY,
    UNDEFINED_MISSING_PACKET_FIELD, LAX_NORMALIZATION_ONLY, CURVATURE_RETAINING,
    WEAK_LIFT_BLOCKED, FLAT_CRYSTAL)

# the rung (1-based, indexing LADDER_RUNGS) each verdict is decided at.
VERDICT_RUNG: Dict[str, int] = {
    UNDEFINED_NO_COMMON_DOMAIN: 1, SUPPORT_BIRTH: 1,
    ONE_SIDED_SELECTED_ORDER: 2, FAIR_SATURATION_ONLY: 2,
    UNDEFINED_MISSING_PACKET_FIELD: 3, LAX_NORMALIZATION_ONLY: 4, CURVATURE_RETAINING: 5,
    WEAK_LIFT_BLOCKED: 6, FLAT_CRYSTAL: 7}

# Def 11.3(1)-(4): the four INDEPENDENTLY TYPED mathematical fields every direction and every
# distributive comparison must supply. §7.86: the required subset is an OBJECT, so a consumer can
# be hardened against it by name; a route's roster is looked up against this tuple and nothing
# else. "Equality or invertibility of s does not construct alpha, beta, or chi."
PACKET_FIELDS: Tuple[str, ...] = ("state", "algebra", "future_module", "transport")
PACKET_FIELD_SYMBOLS: Dict[str, str] = {
    "state": "s", "algebra": "alpha", "future_module": "beta", "transport": "chi"}
# §10.4: "The first field is covariant and the middle two are contravariant. Their formulas agree
# in this complete calibration, but their roles are not identified."
PACKET_VARIANCE: Dict[str, str] = {
    "state": "covariant", "algebra": "contravariant",
    "future_module": "contravariant", "transport": "typed"}
# Def 11.3(5): the provenance a packet cell carries beside its four mathematical fields.
PACKET_PROVENANCE: Tuple[str, ...] = (
    "base", "domain", "outcome_tag", "raw_word", "normalization")

# §11.5 / Remark 7.2: in the STRICT doctrine no independent pentagon is assumed — the action
# pentagon is derived from coherent normalization — so the weak obligations are discharged by
# strictness. In a WEAK doctrine each must be supplied, and "pairwise invertible modifications do
# not close those obligations by themselves".
DOCTRINE_STRICT = "strict"
DOCTRINE_WEAK = "weak"
DOCTRINES: Tuple[str, ...] = (DOCTRINE_STRICT, DOCTRINE_WEAK)
WEAK_OBLIGATIONS: Tuple[str, ...] = (
    "associator", "unitor", "pseudonaturality", "next_dimensional")

# §12.4: "Structural absence, active identity, active nonidentity, nontrivial composite
# cancellation, and an effect below a chosen observation threshold are distinct. They may share an
# immediate numeric value." Declared as a vocabulary so a caller can TAG a redundant direction
# rather than delete it from the support.
NULL_SPECIES: Tuple[str, ...] = (
    "structural_absence", "active_identity", "active_nonidentity",
    "composite_cancellation", "below_threshold")

# §8.2's two rewrite rules, named so a census can report which one fired.
RULE_CONTRACT = "contract"      # ii -> i, by mu_i
RULE_SWAP = "swap"              # ji -> ij (j>i), by lambda_ji
REWRITE_RULES: Tuple[str, ...] = (RULE_CONTRACT, RULE_SWAP)

# Lemma 8.2's complete census of OVERLAPPING critical peaks, plus the disjoint case.
PEAK_FORMS: Tuple[str, ...] = ("iii", "jii", "jji", "kji", "disjoint")
PEAK_CLOSING_EQUATION: Dict[str, str] = {
    "iii": "associativity of mu_i",
    "jii": "(7.5)",
    "jji": "(7.4)",
    "kji": "(7.6) Yang-Baxter",
    "disjoint": "strict 2-categorical interchange",
}

# §1.1: fg := f o g, "so the rightmost letter acts first". The convention is a typed constant AND
# a callable (see `chronological_order` / `_apply_order`) rather than an unwritten habit (§7.74).
WORD_CONVENTION = "algebraic"

# declared enumeration budgets (§7.83: guard the cardinality-consuming route selection, never
# quietly start a computation whose size the caller did not declare).
MAX_LATTICE = 32               # |L|; the distributivity sweep is |L|^3
MAX_DIRECTIONS = 5             # |I|; Perm(A) is |A|! and the subset lattice is 2^|I|
MAX_WORD_LENGTH = 8            # a single composed word
MAX_CENSUS_WORDS = 4096        # the bounded support-determinacy and confluence censuses
MAX_FIBER = 12                 # the declared coherence fiber H
MAX_PATHS = 4096               # reduction paths of one word

MIN_SUPPORT_BOUND = 2          # the bounded (3) route is uninformative below length 2


# ---- the META-LEVEL rung: malformed input, declined (§7.72; atlas/refusal.py owns the base) -----

class LatticeRefusal(AtlasRefusal):
    """The declared carrier and order are not a finite lattice given by its COMPLETE enumerated
    relation: a duplicated or unhashable element, a pair naming a non-element, a relation that is
    not reflexive / antisymmetric / transitive, or a pair of elements with no least upper bound or
    no greatest lower bound. The reduct's core requirement is that no set is represented by a
    predicate, so the order arrives enumerated and is validated as such."""
    code = "NORMAL_FORMS_LATTICE"


class OperatorRefusal(AtlasRefusal):
    """A supplied table is not an operator of its declared polarity on the declared lattice: not
    total on the enumeration, a value outside L, a polarity outside POLARITIES, or a violation of
    monotonicity, extensivity/contractivity, or idempotence (§1.2). This is NOT a semantic verdict
    about a legitimate operator — it is the statement that the object handed in is not one of the
    objects §2's theorems quantify over."""
    code = "NORMAL_FORMS_OPERATOR"


class FamilyRefusal(AtlasRefusal):
    """The roster is not a finite same-polarity family on ONE lattice: a MIXED-POLARITY roster
    (§1.2 — "Mixing an extensive and a contractive operator requires a different doctrine and is
    not covered by the lattice theorem below"), a name declared twice, or an operator built on a
    different lattice. The direction names remain part of the data even when two tables agree."""
    code = "NORMAL_FORMS_FAMILY"


class WordRefusal(AtlasRefusal):
    """The shape of a WORD or SUPPORT request is wrong: a letter naming no operator in the roster
    (§7.86 — the by-name lookup declares its required subset and refuses outside it), a support
    that repeats a name, a word longer than MAX_WORD_LENGTH, or a support-determinacy bound below
    MIN_SUPPORT_BOUND, at which the bounded route certifies nothing."""
    code = "NORMAL_FORMS_WORD"


class BudgetRefusal(AtlasRefusal):
    """An enumeration outside the declared budget: a carrier above MAX_LATTICE, a roster above
    MAX_DIRECTIONS (|I|! permutation words and 2^|I| subsets), a census above MAX_CENSUS_WORDS, a
    coherence fiber above MAX_FIBER, or a word with more reduction paths than MAX_PATHS. The
    theorems are finite, not cheap (§7.83)."""
    code = "NORMAL_FORMS_BUDGET"


class ScheduleRefusal(AtlasRefusal):
    """A supplied schedule cycle is not FAIR: §4 defines a schedule as fair when "every i ∈ I
    occurs infinitely often", so a repeating cycle is fair exactly when it names every direction.
    Theorem 4.1's conclusion is asserted for nothing else, and an unfair cycle would stabilize
    somewhere that is not the least common fixed point while looking like a converged run."""
    code = "NORMAL_FORMS_SCHEDULE"


class CoherenceRefusal(AtlasRefusal):
    """The declared nonthin layer is malformed: an empty fiber, a fiber above MAX_FIBER, a
    position cell that is not a TOTAL map of the declared fiber into itself, the wrong number of
    position cells for the roster (a swap acts at one of |I|-1 adjacent positions), a doctrine
    outside DOCTRINES, or a discharged obligation outside WEAK_OBLIGATIONS. NONINVERTIBILITY is
    NOT refused here — a noninvertible cell is a legitimate declaration whose consequence is the
    lax branch, Cor 15.2(4), returned as a VERDICT."""
    code = "NORMAL_FORMS_COHERENCE"


class PacketRefusal(AtlasRefusal):
    """The declared packet roster is malformed: a route named twice, or a field name outside
    PACKET_FIELDS (§7.86). An ABSENT field is not refused — Def 11.3 and (12.6) make a missing
    field the UNDEFINED verdict naming the field and the exact route, which is a value a consumer
    reads, not an exception it catches."""
    code = "NORMAL_FORMS_PACKET"


class LadderRefusal(AtlasRefusal):
    """The classification input is not built by this module's builders, or a declared status lies
    outside its vocabulary. Cor 15.2's ladder consumes typed objects only: `domain_status(...)` or
    `domain_ledger(...)`, `packet_declaration(...)`, `coherence_declaration(...)` — because §7.86's
    rule is that a consumer can be hardened only if its requirements are objects."""
    code = "NORMAL_FORMS_LADDER"


class ObservableRefusal(AtlasRefusal):
    """A declared G-valued observable is not callable or returned a value outside the exact ring:
    (13.2) fixes an ABELIAN GROUP G, and a float is neither exact nor a declared group element.
    The Möbius inversion of (13.3)/(13.4) is an exact alternating sum; computing it on floats
    would print a reconstruction residual that is a rounding artefact."""
    code = "NORMAL_FORMS_OBSERVABLE"


class OrderDependenceRefusal(AtlasRefusal):
    """`support_action` (or a consumer of it) was called on a family for which Theorem 3.3's
    hypothesis FAILS. The semilattice action (3.6)–(3.8) is asserted only under hereditary order
    independence; on an order-dependent family c_A is not well defined, and returning "some
    order's composite" would be exactly the conflation §0 separates. The order-dependence itself
    is a VERDICT (`classify_family` returns it); this refusal fires only when that verdict is used
    as though it were the flat branch."""
    code = "NORMAL_FORMS_ORDER_DEPENDENCE"


class EmptyLatticeRefusal(EmptyPresentationRefusal):
    """The declared carrier L is empty. There is no bottom, no top, no fixed locus, and every
    identity this drawer reports would hold vacuously — the absence of a presentation, not a small
    instance of one (§7.80)."""
    code = "NORMAL_FORMS_EMPTY_LATTICE"


class EmptyFamilyRefusal(EmptyPresentationRefusal):
    """The declared operator roster I is empty. AN EMPTY FAMILY IS VACUOUSLY ORDER-INDEPENDENT:
    every pair commutes, every subfamily has a one-pass composite, Theorem 3.3's four conditions
    are all true of nothing, and `classify_family` would print FLAT_CRYSTAL off no operators. This
    is the §7.80 guard this drawer most needs: the universally quantified verdict at the heart of
    the note owes an inhabitation check, and the check is a REFUSAL rather than a caveat."""
    code = "NORMAL_FORMS_EMPTY_FAMILY"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime (§7.75) -------

class NormalFormsIntegrityError(AtlasIntegrityError):
    """A theorem this drawer asserts about ITS OWN OUTPUT failed on well-formed input: the two
    composition routes disagreeing (§1.1), Lemma 2.1 (2.1) / Prop 3.2 (3.4), Prop 3.2's three
    (3.5) tests disagreeing, Lemma 2.2's three (2.4) conditions disagreeing, Lemma 2.3's
    least-fixed-point-above identity, Thm 2.4's three routes disagreeing, Thm 3.3's three routes
    disagreeing, (3.7)/(3.8) or Cor 3.4 failing under the guard, Thm 4.1's schedules disagreeing
    with each other or with the directly computed least common fixed point, the rewrite normal
    form disagreeing with the sorted support (Thm 8.3 (8.4)), an overlapping critical peak outside
    Lemma 8.2's four forms, or Prop 13.1's inversion failing. A RuntimeError outside the
    ValueError tree: a caller's malformed-input handler must not swallow the instrument reading
    wrong."""
    code = "NORMAL_FORMS_INTEGRITY"


# ---- the finite lattice (the declared reduct's first object) -----------------------------------

@dataclass(frozen=True)
class FiniteLattice:
    """A finite lattice given by its COMPLETE enumerated order relation. Build with `lattice(...)`,
    `chain_lattice(...)`, `subset_lattice(...)`, or `partition_lattice(...)`; do not hand-construct.

    `elements` is the canonical enumeration — the declared order, used for every printed set, so
    no repr-sort is needed (which would also be wrong for heterogeneous carriers). `up[a]` and
    `down[a]` are the principal filter and ideal as index sets, `join_table`/`meet_table` are the
    total binary operations as index tables, and `height` is the length of the longest strict
    chain, which Theorem 4.1's ascending-chain argument bounds the strict increases by.

    `distributive` is published because Cor 3.5 is exactly the statement that Boolean indexing of
    the support action does NOT need it: "The finite GREEN in Section 10 acts on the
    nondistributive partition lattice Pi_4"."""
    name: str
    elements: Tuple[Any, ...]
    up: Tuple[FrozenSet[int], ...]
    down: Tuple[FrozenSet[int], ...]
    join_table: Tuple[Tuple[int, ...], ...]
    meet_table: Tuple[Tuple[int, ...], ...]
    bottom: Any
    top: Any
    height: int
    distributive: bool

    def index_of(self, x: Any) -> int:
        """The position of an element in the canonical enumeration; refuses a non-element."""
        try:
            return self.elements.index(x)
        except ValueError:
            raise LatticeRefusal("value is not an element of the declared lattice",
                                 lattice=self.name, value=repr(x))

    def le(self, x: Any, y: Any) -> bool:
        """x <= y in the declared order."""
        return self.index_of(y) in self.up[self.index_of(x)]

    def join(self, x: Any, y: Any) -> Any:
        """x v y, the least upper bound (total on a lattice)."""
        return self.elements[self.join_table[self.index_of(x)][self.index_of(y)]]

    def meet(self, x: Any, y: Any) -> Any:
        """x ^ y, the greatest lower bound (total on a lattice)."""
        return self.elements[self.meet_table[self.index_of(x)][self.index_of(y)]]


def _ordered(indices) -> Tuple[int, ...]:
    return tuple(sorted(indices))


def _elems(lat: FiniteLattice, indices) -> Tuple[Any, ...]:
    """Index set -> elements in the DECLARED enumeration order."""
    return tuple(lat.elements[i] for i in sorted(indices))


def _extreme(lat: FiniteLattice, indices: FrozenSet[int], *, least: bool) -> Optional[int]:
    """The least (or greatest) element of an index set, or None when it has no such element. The
    executable form of Lemma 2.3's "least element of Fix(c) above x"."""
    for a in indices:
        others = lat.up[a] if least else lat.down[a]
        if indices <= others:
            return a
    return None


def lattice(elements, leq, *, name: str = "L") -> FiniteLattice:
    """Build and VALIDATE a finite lattice from an enumerated carrier and its COMPLETE order.

    `leq` is an iterable of (x, y) pairs meaning x <= y and must be the entire relation, including
    every reflexive pair: the declared reduct represents no set by a predicate, so the order is
    enumerated and checked, not generated. Refuses a duplicated element, a pair naming a
    non-element, a failure of reflexivity / antisymmetry / transitivity, or a pair of elements
    lacking a least upper bound or a greatest lower bound."""
    items = tuple(elements)
    if not items:
        raise EmptyLatticeRefusal(
            "the declared lattice carrier is empty: there is no bottom, no top, and no fixed "
            "locus, so every identity this drawer reports would hold vacuously", lattice=name)
    if len(items) > MAX_LATTICE:
        raise BudgetRefusal("the declared carrier exceeds the enumeration budget",
                            lattice=name, size=len(items), budget=MAX_LATTICE)
    try:
        distinct = set(items)
    except TypeError:
        raise LatticeRefusal("the carrier contains an unhashable element", lattice=name)
    if len(distinct) != len(items):
        raise LatticeRefusal("the carrier lists an element twice - L is a finite SET",
                             lattice=name, size=len(items), distinct=len(distinct))
    pos = {x: i for i, x in enumerate(items)}
    n = len(items)

    rel = set()
    for pair in leq:
        try:
            x, y = pair
        except (TypeError, ValueError):
            raise LatticeRefusal("the order relation must be pairs (x, y) meaning x <= y",
                                 lattice=name, supplied=repr(pair))
        if x not in pos or y not in pos:
            raise LatticeRefusal("the order relation names a value outside the carrier",
                                 lattice=name, supplied=(repr(x), repr(y)))
        rel.add((pos[x], pos[y]))

    missing_reflexive = tuple(items[a] for a in range(n) if (a, a) not in rel)
    if missing_reflexive:
        raise LatticeRefusal("the declared order is not reflexive", lattice=name,
                             unreflexive=tuple(repr(x) for x in missing_reflexive))
    for a, b in sorted(rel):
        if a != b and (b, a) in rel:
            raise LatticeRefusal("the declared order is not antisymmetric", lattice=name,
                                 offending=(repr(items[a]), repr(items[b])))
    for a, b in sorted(rel):
        for c in range(n):
            if (b, c) in rel and (a, c) not in rel:
                raise LatticeRefusal(
                    "the declared order is not transitive - the relation must be supplied "
                    "COMPLETE, not as a covering relation",
                    lattice=name, missing=(repr(items[a]), repr(items[c])))

    up = tuple(frozenset(b for b in range(n) if (a, b) in rel) for a in range(n))
    down = tuple(frozenset(b for b in range(n) if (b, a) in rel) for a in range(n))

    join_rows: List[Tuple[int, ...]] = []
    meet_rows: List[Tuple[int, ...]] = []
    for a in range(n):
        jrow: List[int] = []
        mrow: List[int] = []
        for b in range(n):
            j = _lat_extreme_raw(up, down, up[a] & up[b], least=True)
            m = _lat_extreme_raw(up, down, down[a] & down[b], least=False)
            if j is None:
                raise LatticeRefusal("a pair of elements has no least upper bound - the declared "
                                     "poset is not a lattice", lattice=name,
                                     offending=(repr(items[a]), repr(items[b])))
            if m is None:
                raise LatticeRefusal("a pair of elements has no greatest lower bound - the "
                                     "declared poset is not a lattice", lattice=name,
                                     offending=(repr(items[a]), repr(items[b])))
            jrow.append(j)
            mrow.append(m)
        join_rows.append(tuple(jrow))
        meet_rows.append(tuple(mrow))

    bottom_i = _lat_extreme_raw(up, down, frozenset(range(n)), least=True)
    top_i = _lat_extreme_raw(up, down, frozenset(range(n)), least=False)
    if bottom_i is None or top_i is None:
        raise LatticeRefusal("the declared lattice has no bottom or no top element", lattice=name)

    # the longest strict chain, by dynamic programming over the strict order
    depth = [0] * n
    for a in sorted(range(n), key=lambda i: len(down[i])):
        best = 0
        for b in down[a]:
            if b != a:
                best = max(best, depth[b] + 1)
        depth[a] = best
    height = max(depth) if depth else 0

    distributive = True
    for a in range(n):
        for b in range(n):
            for c in range(n):
                lhs = meet_rows[a][join_rows[b][c]]
                rhs = join_rows[meet_rows[a][b]][meet_rows[a][c]]
                if lhs != rhs:
                    distributive = False
                    break
            if not distributive:
                break
        if not distributive:
            break

    return FiniteLattice(
        name=name, elements=items, up=up, down=down,
        join_table=tuple(join_rows), meet_table=tuple(meet_rows),
        bottom=items[bottom_i], top=items[top_i], height=height, distributive=distributive)


def _lat_extreme_raw(up, down, indices: FrozenSet[int], *, least: bool) -> Optional[int]:
    for a in indices:
        others = up[a] if least else down[a]
        if indices <= others:
            return a
    return None


def chain_lattice(elements, *, name: str = "chain") -> FiniteLattice:
    """The totally ordered lattice on the supplied sequence, ascending. §5.1's three-element chain
    Delta < p < top is `chain_lattice(("Delta", "p", "top"))`; §5's controls live here."""
    items = tuple(elements)
    return lattice(items, [(items[a], items[b]) for a in range(len(items))
                           for b in range(a, len(items))], name=name)


def subset_lattice(points, *, name: str = "subsets") -> FiniteLattice:
    """The Boolean lattice of all subsets of a finite point set, ordered by inclusion — a
    DISTRIBUTIVE contrast to the partition lattice, so Cor 3.5's independence from distributivity
    is exhibited on both sides."""
    pts = tuple(points)
    subsets = []
    for bits in range(1 << len(pts)):
        subsets.append(frozenset(pts[i] for i in range(len(pts)) if bits >> i & 1))
    subsets.sort(key=lambda S: (len(S), sorted(map(repr, S))))
    return lattice(subsets, [(A, B) for A in subsets for B in subsets if A <= B], name=name)


def _partitions(points: Tuple[Any, ...]) -> List[FrozenSet[FrozenSet[Any]]]:
    if not points:
        return [frozenset()]
    head, rest = points[0], points[1:]
    out: List[FrozenSet[FrozenSet[Any]]] = []
    for smaller in _partitions(rest):
        blocks = tuple(smaller)
        for i in range(len(blocks)):
            merged = frozenset(blocks[:i] + (blocks[i] | {head},) + blocks[i + 1:])
            out.append(merged)
        out.append(frozenset(blocks + (frozenset({head}),)))
    return out


def partition_lattice(points, *, name: str = "Pi") -> FiniteLattice:
    """The partition lattice Pi(X) ordered by REFINEMENT: E <= F means E is finer than F (§10
    (10.1)). `partition_lattice((0, 1, 2, 3))` is the fifteen-element carrier of the note's GREEN,
    and it is NONDISTRIBUTIVE — the point of Cor 3.5."""
    pts = tuple(points)
    parts = _partitions(pts)
    parts.sort(key=lambda P: (-len(P), sorted(tuple(sorted(map(repr, b))) for b in P)))

    def refines(E, F) -> bool:
        return all(any(b <= c for c in F) for b in E)

    return lattice(parts, [(E, F) for E in parts for F in parts if refines(E, F)], name=name)


# ---- §1.2: the operators, and the polarity laws as a callable a gate can feed (§7.82) -----------

@dataclass(frozen=True)
class OperatorTable:
    """One named same-polarity operator c_i on the declared lattice (§1.2), as a TOTAL value table
    aligned to the lattice enumeration. Build with `operator_table(...)` or `operator_from_fixed`.

    `fixed_locus` is Fix(c) = {x : c(x) = x} (1.2) in enumeration order. Lemma 2.3 makes the table
    and the fixed locus interchangeable data — `operator_from_fixed` is that lemma read as a
    constructor, and the constructed table is verified against the supplied one whenever both
    routes are available."""
    name: str
    polarity: str
    values: Tuple[Any, ...]                    # c(x) for x in lattice.elements, aligned
    fixed_locus: Tuple[Any, ...]
    lattice_name: str


def polarity_laws(lat: FiniteLattice, values, polarity: str) -> Tuple[str, ...]:
    """The §1.2 laws as a PARAMETERIZED PREDICATE, public so a gate can feed it a broken table
    directly rather than only through the builder (§7.82: a gate can only certify a check it can
    feed). Returns the names of the VIOLATED laws in a fixed order; empty means clean.

    A closure operator is monotone, EXTENSIVE (x <= c(x)), and idempotent; an interior operator is
    monotone, CONTRACTIVE (c(x) <= x), and idempotent."""
    if polarity not in POLARITIES:
        raise OperatorRefusal("polarity is outside the declared vocabulary",
                              polarity=repr(polarity), declared=POLARITIES)
    vals = tuple(values)
    n = len(lat.elements)
    if len(vals) != n:
        raise OperatorRefusal("the operator table is not total on the lattice enumeration",
                              expected=n, supplied=len(vals))
    idx: List[int] = []
    for v in vals:
        idx.append(lat.index_of(v))
    violated: List[str] = []
    if not _monotone(lat, idx):
        violated.append("monotone")
    if not _polar(lat, idx, polarity):
        violated.append("extensive" if polarity == POLARITY_CLOSURE else "contractive")
    if not _idempotent(lat, idx):
        violated.append("idempotent")
    return tuple(violated)


def _monotone(lat: FiniteLattice, idx: List[int]) -> bool:
    """x <= y implies c(x) <= c(y). A module-level predicate so the gate can poison exactly this
    guard and watch Lemma 2.3's identity catch the table that gets through."""
    for a in range(len(idx)):
        for b in lat.up[a]:
            if idx[b] not in lat.up[idx[a]]:
                return False
    return True


def _polar(lat: FiniteLattice, idx: List[int], polarity: str) -> bool:
    """Extensivity for closure operators, contractivity for interior operators (§1.2)."""
    for a in range(len(idx)):
        if polarity == POLARITY_CLOSURE:
            if idx[a] not in lat.up[a]:
                return False
        elif idx[a] not in lat.down[a]:
            return False
    return True


def _idempotent(lat: FiniteLattice, idx: List[int]) -> bool:
    return all(idx[idx[a]] == idx[a] for a in range(len(idx)))


def _verify_lemma_23(lat: FiniteLattice, name: str, idx: List[int], polarity: str) -> None:
    """Lemma 2.3 AS A RUNTIME INTEGRITY CHECK: for a closure operator, c(x) is the LEAST element of
    Fix(c) above x; for an interior operator, the GREATEST below. This is a consequence of the
    three §1.2 laws, so on a table that passed them it must hold — and it is exactly the identity
    a poisoned monotonicity guard cannot smuggle a table past."""
    fixed = frozenset(a for a in range(len(idx)) if idx[a] == a)
    for a in range(len(idx)):
        band = fixed & (lat.up[a] if polarity == POLARITY_CLOSURE else lat.down[a])
        best = _extreme(lat, band, least=(polarity == POLARITY_CLOSURE))
        require(best is not None and best == idx[a], NormalFormsIntegrityError,
                "Lemma 2.3: c(x) is the least element of Fix(c) above x (dually the greatest "
                "below) - a closure operator is determined by its fixed locus",
                f"operator {name!r} disagrees at element index {a}",
                operator=name, element=lat.elements[a], reported=lat.elements[idx[a]],
                extremal=None if best is None else lat.elements[best],
                polarity=polarity)


def operator_table(lat: FiniteLattice, name: str, values, *,
                   polarity: str = POLARITY_CLOSURE) -> OperatorTable:
    """Build and VALIDATE one operator from its total value table.

    `values` is either a Mapping x -> c(x) covering the whole carrier, or a sequence aligned to
    `lat.elements`. The §5.1 controls are stated exactly this way in the note — "define closure
    operators by their ordered value tables" (5.2) — so the aligned-sequence form is the note's own
    presentation."""
    if not isinstance(name, str) or not name:
        raise OperatorRefusal("an operator name must be a nonempty string", supplied=repr(name))
    if isinstance(values, dict):
        missing = tuple(x for x in lat.elements if x not in values)
        if missing:
            raise OperatorRefusal("the operator table is not total on the carrier",
                                  operator=name, unmapped=tuple(repr(x) for x in missing))
        extra = tuple(k for k in values if k not in set(lat.elements))
        if extra:
            raise OperatorRefusal("the operator table maps a value outside the carrier",
                                  operator=name, outside=tuple(repr(x) for x in extra))
        vals = tuple(values[x] for x in lat.elements)
    else:
        vals = tuple(values)
    violated = polarity_laws(lat, vals, polarity)
    if violated:
        raise OperatorRefusal(
            "the supplied table is not an operator of its declared polarity on this lattice",
            operator=name, polarity=polarity, violated=violated)
    idx = [lat.index_of(v) for v in vals]
    _verify_lemma_23(lat, name, idx, polarity)
    fixed = tuple(lat.elements[a] for a in range(len(idx)) if idx[a] == a)
    return OperatorTable(name=name, polarity=polarity, values=vals, fixed_locus=fixed,
                         lattice_name=lat.name)


def operator_from_fixed(lat: FiniteLattice, name: str, fixed, *,
                        polarity: str = POLARITY_CLOSURE) -> OperatorTable:
    """Lemma 2.3 READ AS A CONSTRUCTOR: build the unique operator of the declared polarity whose
    fixed locus is the supplied set, by c(x) = the least element of `fixed` above x (dually the
    greatest below). Refuses when no such element exists for some x — that is precisely the case
    where the supplied set is not the fixed locus of any operator of that polarity."""
    if polarity not in POLARITIES:
        raise OperatorRefusal("polarity is outside the declared vocabulary",
                              polarity=repr(polarity), declared=POLARITIES)
    band = frozenset(lat.index_of(x) for x in fixed)
    vals: List[Any] = []
    for a in range(len(lat.elements)):
        reach = band & (lat.up[a] if polarity == POLARITY_CLOSURE else lat.down[a])
        best = _extreme(lat, reach, least=(polarity == POLARITY_CLOSURE))
        if best is None:
            raise OperatorRefusal(
                "the supplied set is not the fixed locus of any operator of this polarity - it "
                "has no extremal element on the required side of some carrier element",
                operator=name, polarity=polarity, element=repr(lat.elements[a]))
        vals.append(lat.elements[best])
    return operator_table(lat, name, tuple(vals), polarity=polarity)


# ---- the family (the declared reduct's second object) ------------------------------------------

@dataclass(frozen=True)
class OperatorFamily:
    """A validated finite same-polarity family {c_i}_{i in I} on ONE finite lattice (§3's standing
    hypothesis). Build with `operator_family(...)`.

    `operators` carries the DECLARED ORDER, which is the total order on I that §7/§8's rewrite
    system orients its swaps by (`ji -> ij` when j > i) and that every printed word and support is
    sorted in. `polarity` is common to the roster by construction: §1.2 excludes a mixed family
    from the lattice theorem altogether."""
    lattice: FiniteLattice
    operators: Tuple[OperatorTable, ...]
    polarity: str

    @property
    def names(self) -> Tuple[str, ...]:
        return tuple(op.name for op in self.operators)


def operator_family(lat: FiniteLattice, operators) -> OperatorFamily:
    """Build and VALIDATE the family. Refuses an EMPTY roster (§7.80: an empty family is vacuously
    order-independent), a mixed-polarity roster (§1.2), a duplicated name, an operator built for a
    different lattice, and a roster above MAX_DIRECTIONS."""
    ops = tuple(operators)
    if not ops:
        raise EmptyFamilyRefusal(
            "the declared operator roster is empty: every pair commutes vacuously, every "
            "subfamily has a one-pass composite vacuously, and Theorem 3.3's four conditions "
            "would all be certified off no operators at all", roster_size=0)
    if len(ops) > MAX_DIRECTIONS:
        raise BudgetRefusal("the declared roster exceeds the permutation/subset budget",
                            roster_size=len(ops), budget=MAX_DIRECTIONS)
    seen: List[str] = []
    for op in ops:
        if not isinstance(op, OperatorTable):
            raise FamilyRefusal("operators must be built with operator_table(...) or "
                                "operator_from_fixed(...)", supplied=repr(type(op).__name__))
        if op.lattice_name != lat.name:
            raise FamilyRefusal("an operator was built on a different lattice",
                                operator=op.name, built_on=op.lattice_name, family_on=lat.name)
        if len(op.values) != len(lat.elements):
            raise FamilyRefusal("an operator table does not match the lattice enumeration",
                                operator=op.name)
        if op.name in seen:
            raise FamilyRefusal(
                "an operator name is declared twice - the direction names remain part of the "
                "data even when two tables happen to agree (S3 after Thm 3.3)", operator=op.name)
        seen.append(op.name)
    polarities = {op.polarity for op in ops}
    if len(polarities) != 1:
        raise FamilyRefusal(
            "the roster mixes polarities - S1.2: mixing an extensive and a contractive operator "
            "requires a different doctrine and is NOT covered by the lattice theorem",
            polarities=tuple(sorted(polarities)))
    return OperatorFamily(lattice=lat, operators=ops, polarity=ops[0].polarity)


def _index_of_name(fam: OperatorFamily, name: str) -> int:
    """§7.86's by-name roster lookup: the required subset is the declared roster and nothing else,
    so a letter outside it is refused with the roster named."""
    for k, op in enumerate(fam.operators):
        if op.name == name:
            return k
    raise WordRefusal("a word letter names no operator in the declared roster",
                      letter=repr(name), roster=fam.names)


def _tables(fam: OperatorFamily) -> Tuple[Tuple[int, ...], ...]:
    lat = fam.lattice
    return tuple(tuple(lat.index_of(v) for v in op.values) for op in fam.operators)


def _identity(fam: OperatorFamily) -> Tuple[int, ...]:
    return tuple(range(len(fam.lattice.elements)))


def _fix_indices(table: Tuple[int, ...]) -> FrozenSet[int]:
    return frozenset(a for a in range(len(table)) if table[a] == a)


# ---- §1.1: the word convention, as callables the gate can feed and poison (§7.82) ---------------

def chronological_order(word) -> Tuple[str, ...]:
    """§1.1: the ALGEBRAIC word `i_1...i_m` denotes c_{i_1} o ... o c_{i_m}, "so the rightmost
    letter acts first". An execution log lists the same composite in the reverse, CHRONOLOGICAL
    order, and "The packet retains both the algebraic word and the chronological path; neither is
    silently reconstructed from the other" — so both orders are printed, never inferred."""
    return tuple(reversed(tuple(word)))


def _apply_order(word) -> Tuple[str, ...]:
    """The order in which letters are APPLIED to a state, i.e. the chronological order of §1.1.
    A separate private callable from `chronological_order` on purpose: `compose_word` builds its
    two independent routes through the two, so poisoning this one makes them disagree and the
    convention becomes a checkable identity instead of an unwritten habit."""
    return tuple(reversed(tuple(word)))


# ---- §2/§3: the Fix algebra ---------------------------------------------------------------------

@dataclass(frozen=True)
class Composite:
    """One composed word W = c_{i_1} o ... o c_{i_m} (§1.1) with its complete Prop 3.2 receipt.

    `fixed_locus` is Fix(W); `generator_intersection` is the same set computed the OTHER way, as
    ⋂_{i∈supp(w)} Fix(c_i) — the two routes of Lemma 2.1 (2.1) / (3.4), required to agree before
    this object exists. `idempotent`, `image_inside_fixed`, and `generators_fix_image` are Prop
    3.2's three equivalent tests (3.5)(i)(ii)(iii), each computed independently.

    `support` is SYNTACTIC (§3 after Thm 3.3, §12.4): a direction that acts as the identity, or
    whose effect is later cancelled, stays in it. `chronological` is the retained execution order
    of §1.1."""
    word: Tuple[str, ...]
    chronological: Tuple[str, ...]
    support: Tuple[str, ...]
    polarity: str
    values: Tuple[Any, ...]
    image: Tuple[Any, ...]
    fixed_locus: Tuple[Any, ...]
    generator_intersection: Tuple[Any, ...]
    idempotent: bool
    image_inside_fixed: bool
    generators_fix_image: bool


def _compose_indices(fam: OperatorFamily, letters: Tuple[str, ...]) -> Tuple[int, ...]:
    """Route A: fold the value arrays, rightmost letter first, using the PUBLIC convention."""
    table = list(_identity(fam))
    tabs = _tables(fam)
    for name in chronological_order(letters):
        t = tabs[_index_of_name(fam, name)]
        table = [t[v] for v in table]
    return tuple(table)


def _evaluate_indices(fam: OperatorFamily, letters: Tuple[str, ...]) -> Tuple[int, ...]:
    """Route B: evaluate pointwise, walking the letters through the PRIVATE convention callable."""
    tabs = _tables(fam)
    order = [_index_of_name(fam, name) for name in _apply_order(letters)]
    out: List[int] = []
    for a in range(len(fam.lattice.elements)):
        cur = a
        for k in order:
            cur = tabs[k][cur]
        out.append(cur)
    return tuple(out)


def _support_of(fam: OperatorFamily, letters: Tuple[str, ...]) -> Tuple[str, ...]:
    """supp(w) in the declared roster order — SYNTACTIC support (§12.4)."""
    present = {name for name in letters}
    return tuple(n for n in fam.names if n in present)


def _check_word(fam: OperatorFamily, word) -> Tuple[str, ...]:
    letters = tuple(word)
    if len(letters) > MAX_WORD_LENGTH:
        raise WordRefusal("the word exceeds the declared length budget",
                          length=len(letters), budget=MAX_WORD_LENGTH)
    for name in letters:
        _index_of_name(fam, name)
    return letters


def compose_word(fam: OperatorFamily, word) -> Composite:
    """Evaluate one word and return its complete Prop 3.2 receipt.

    THE COMPOSITE IS COMPUTED TWICE — by folding the tables (route A) and by pointwise evaluation
    (route B) — through two separate expressions of the §1.1 convention, and a disagreement is an
    integrity halt. Then Lemma 2.1 (2.1) / Prop 3.2 (3.4) is checked as a second two-route tie:
    Fix(W) read off the composite table must equal ⋂_{i∈supp(w)} Fix(c_i), WITHOUT assuming any
    partial composite is idempotent. Finally Prop 3.2's three tests (3.5) are computed
    independently and required to agree.

    The EMPTY word is data: c_∅ = id_L (3.6), Fix(c_∅) = L, the empty intersection taken over the
    whole carrier."""
    lat = fam.lattice
    letters = _check_word(fam, word)
    route_a = _compose_indices(fam, letters)
    route_b = _evaluate_indices(fam, letters)
    require(route_a == route_b, NormalFormsIntegrityError,
            "S1.1 (1.1): fg = f o g, so the rightmost letter of a word acts first - the folded "
            "and the pointwise routes compose the SAME map",
            f"word {letters!r} composes differently by the two routes",
            word=letters, folded_table=route_a, pointwise_table=route_b)

    support = _support_of(fam, letters)
    fixed = _fix_indices(route_a)
    tabs = _tables(fam)
    if support:
        inter = frozenset(range(len(lat.elements)))
        for name in support:
            inter &= _fix_indices(tabs[_index_of_name(fam, name)])
    else:
        inter = frozenset(range(len(lat.elements)))   # the EMPTY intersection is the whole carrier
    require(fixed == inter, NormalFormsIntegrityError,
            "Lemma 2.1 (2.1) / Prop 3.2 (3.4): Fix(W) = the intersection of the constituent fixed "
            "loci, whether or not any partial composite is idempotent",
            f"word {letters!r} disagrees on its fixed locus",
            word=letters, direct=_elems(lat, fixed), intersection=_elems(lat, inter))

    square = tuple(route_a[route_a[a]] for a in range(len(route_a)))
    idempotent = square == route_a
    image = frozenset(route_a)
    image_inside = image <= inter
    generators_fix = all(
        all(tabs[_index_of_name(fam, name)][v] == v for v in image) for name in support)
    require(idempotent == image_inside == generators_fix, NormalFormsIntegrityError,
            "Prop 3.2 (3.5): W^2 = W iff im(W) is inside the common fixed locus iff every "
            "generator in supp(w) fixes W - three equivalent tests of one word",
            f"word {letters!r} gets different answers from the three (3.5) tests",
            word=letters, squares=idempotent, image_inside=image_inside,
            generators_fix=generators_fix)

    return Composite(
        word=letters, chronological=chronological_order(letters), support=support,
        polarity=fam.polarity, values=tuple(lat.elements[v] for v in route_a),
        image=_elems(lat, image), fixed_locus=_elems(lat, fixed),
        generator_intersection=_elems(lat, inter), idempotent=idempotent,
        image_inside_fixed=image_inside, generators_fix_image=generators_fix)


@dataclass(frozen=True)
class OrderedIdempotence:
    """Lemma 2.2 (2.4) for the SELECTED order c o d: the three equivalent conditions, each computed
    independently, plus the exact witness when preservation fails.

    THE DIRECTION MATTERS (§2, after the proof): "The outer operator c must preserve the fixed
    locus of the inner operator d. Preservation in the reverse direction proves idempotence of dc,
    not of cd." `outer` and `inner` are therefore named fields, not positions."""
    outer: str
    inner: str
    composite_word: Tuple[str, ...]
    squares: bool                       # (i)   (cd)^2 = cd
    dcd_equals_cd: bool                 # (ii)  dcd = cd
    preserves_fixed_locus: bool         # (iii) c(Fix(d)) is inside Fix(d)
    idempotent: bool                    # the agreed verdict
    escaping: Tuple[Tuple[Any, Any], ...]   # (y, c(y)) for y in Fix(d) with c(y) outside Fix(d)


def ordered_idempotence(fam: OperatorFamily, outer: str, inner: str) -> OrderedIdempotence:
    """Lemma 2.2 (2.4) for the composite `outer o inner`, by all three routes with a required
    agreement. The escaping witnesses are retained because (iii) is the constructive condition:
    §5.1's control is exactly a(Delta) = p not in Fix(b)."""
    lat = fam.lattice
    c, d = _index_of_name(fam, outer), _index_of_name(fam, inner)
    tabs = _tables(fam)
    cd = compose_word(fam, (outer, inner))
    dcd = compose_word(fam, (inner, outer, inner))
    squares = cd.idempotent
    dcd_eq = dcd.values == cd.values
    fix_d = _fix_indices(tabs[d])
    escaping = tuple((lat.elements[y], lat.elements[tabs[c][y]])
                     for y in sorted(fix_d) if tabs[c][y] not in fix_d)
    preserves = not escaping
    require(squares == dcd_eq == preserves, NormalFormsIntegrityError,
            "Lemma 2.2 (2.4): (cd)^2 = cd iff dcd = cd iff c(Fix(d)) is inside Fix(d)",
            f"the three conditions disagree for outer={outer!r}, inner={inner!r}",
            outer=outer, inner=inner, squares=squares, dcd_equals_cd=dcd_eq,
            preserves_fixed_locus=preserves)
    return OrderedIdempotence(
        outer=outer, inner=inner, composite_word=(outer, inner), squares=squares,
        dcd_equals_cd=dcd_eq, preserves_fixed_locus=preserves, idempotent=squares,
        escaping=escaping)


@dataclass(frozen=True)
class CommutationReport:
    """Theorem 2.4 for one unordered pair, by its three equivalent routes.

    "Pairwise endpoint agreement on one seed is much weaker than equality of the two operators"
    (§2 close) — so `tables_equal` compares the two composites AT EVERY ELEMENT, and
    `disagreeing_elements` names the elements where they differ."""
    left: str
    right: str
    mutual_preservation: bool           # (1)
    both_idempotent: bool               # (2)
    tables_equal: bool                  # (3)
    commutes: bool
    forward: OrderedIdempotence         # left o right
    backward: OrderedIdempotence        # right o left
    disagreeing_elements: Tuple[Tuple[Any, Any, Any], ...]   # (x, (lr)(x), (rl)(x))


def commutation(fam: OperatorFamily, left: str, right: str) -> CommutationReport:
    """Theorem 2.4: mutual fixed-locus preservation, both-composites-idempotent, and equality of
    the two composites are computed independently and required to agree. This is "the exact
    thin-shadow answer to when two crystallization passes may be swapped and deduplicated"."""
    lat = fam.lattice
    fwd = ordered_idempotence(fam, left, right)
    bwd = ordered_idempotence(fam, right, left)
    lr = compose_word(fam, (left, right))
    rl = compose_word(fam, (right, left))
    mutual = fwd.preserves_fixed_locus and bwd.preserves_fixed_locus
    both_idem = fwd.idempotent and bwd.idempotent
    equal = lr.values == rl.values
    require(mutual == both_idem == equal, NormalFormsIntegrityError,
            "Thm 2.4: mutual fixed-locus preservation iff both composites idempotent iff cd = dc",
            f"the three routes disagree for the pair ({left!r}, {right!r})",
            left=left, right=right, mutual_preservation=mutual, both_idempotent=both_idem,
            tables_equal=equal)
    disagreeing = tuple((x, lv, rv) for x, lv, rv in zip(lat.elements, lr.values, rl.values)
                        if lv != rv)
    return CommutationReport(
        left=left, right=right, mutual_preservation=mutual, both_idempotent=both_idem,
        tables_equal=equal, commutes=equal, forward=fwd, backward=bwd,
        disagreeing_elements=disagreeing)


@dataclass(frozen=True)
class SuffixStage:
    """One stage of Prop 3.1's suffix induction: P_k = c_{i_k} ... c_{i_m} (3.1)."""
    k: int                                  # 1-based, as in the note
    suffix: Tuple[str, ...]
    idempotent: bool
    preserved: bool                         # (3.2) at this stage
    fixed_locus: Tuple[Any, ...]
    fixed_locus_split: Tuple[Any, ...]      # (3.3): Fix(c_{i_k}) cap Fix(P_{k+1})


@dataclass(frozen=True)
class RouteCriterion:
    """Prop 3.1 applied INDUCTIVELY along one selected route, plus §5.3's warning made a field.

    `hereditary` is the conjunction of (3.2) at every stage — "all P_k are idempotent if and only
    if (3.2) holds at every stage after substituting the already idempotent P_{k+1}". `final_only`
    is Prop 3.2's weaker final-image test on the same word, and `absorber_gap` is True exactly
    when the final word is idempotent while some proper suffix is not: §5.3's terminal absorber,
    reported rather than hidden."""
    word: Tuple[str, ...]
    stages: Tuple[SuffixStage, ...]
    hereditary: bool
    final_idempotent: bool
    absorber_gap: bool


def route_criterion(fam: OperatorFamily, word) -> RouteCriterion:
    """Prop 3.1 (3.2)/(3.3) applied to every suffix of a selected route, from the right.

    "Proposition 3.1 is exact but route-relative. It permits a selected order even when the
    reverse order fails" — and idempotence of the final word alone does not force its proper
    suffixes to be idempotent, which is why every stage is retained."""
    lat = fam.lattice
    letters = _check_word(fam, word)
    tabs = _tables(fam)
    stages: List[SuffixStage] = []
    hereditary = True
    for k in range(len(letters), 0, -1):
        suffix = letters[k - 1:]
        comp = compose_word(fam, suffix)
        head = tabs[_index_of_name(fam, letters[k - 1])]
        fix_inner = _fix_indices(_compose_indices(fam, letters[k:]))
        preserved = all(head[y] in fix_inner for y in sorted(fix_inner))
        split = frozenset(_fix_indices(head)) & fix_inner
        require(not comp.idempotent or frozenset(lat.index_of(x) for x in comp.fixed_locus)
                == split, NormalFormsIntegrityError,
                "Prop 3.1 (3.3): when the suffix criterion holds, Fix(P_k) = Fix(c_{i_k}) cap "
                "Fix(P_{k+1})",
                f"stage {k} of word {letters!r} disagrees",
                word=letters, stage=k, reported=comp.fixed_locus, split=_elems(lat, split))
        hereditary = hereditary and preserved and comp.idempotent
        stages.append(SuffixStage(
            k=k, suffix=suffix, idempotent=comp.idempotent, preserved=preserved,
            fixed_locus=comp.fixed_locus, fixed_locus_split=_elems(lat, split)))
    stages.reverse()
    final = compose_word(fam, letters)
    gap = final.idempotent and any(not s.idempotent for s in stages if s.k > 1)
    return RouteCriterion(word=letters, stages=tuple(stages), hereditary=hereditary,
                          final_idempotent=final.idempotent, absorber_gap=gap)


# ---- Theorem 3.3: THE CENTRAL EQUIVALENCE, by three independent routes --------------------------

@dataclass(frozen=True)
class OrderIndependenceReport:
    """Theorem 3.3 decided by THREE routes that share no computation:

      `pairwise_commuting`   (1)/(2): every pair mutually preserves fixed loci, equivalently
                             commutes — decided pair by pair through `commutation`.
      `hereditary`           (4): EVERY subfamily has a one-pass composite independent of order,
                             and that composite is idempotent — decided by enumerating every
                             subset of I and every permutation of it.
      `support_determined`   (3): every word depends only on its syntactic support — decided by
                             enumerating every word up to `word_length_bound` and comparing it to
                             the increasing duplicate-free word on its support.

    A disagreement between the three is an INTEGRITY HALT, not a returned False: Theorem 3.3 says
    they are equivalent, so the instrument is reading wrong. `support_determined` is the only
    BOUNDED route and its bound is a public field (§7.74) — it is a confirming route, never the
    authority, and `word_length_bound` below MIN_SUPPORT_BOUND is refused because a bound of 1
    certifies nothing.

    §7.80: `pairwise_vacuous` is True on a singleton roster, where "every pair commutes" quantifies
    over nothing. The positive verdict is still honest there — Thm 3.3(4)'s subfamilies ∅ and {i}
    are genuine — but the vacuity is PUBLISHED beside it rather than folded into a boolean."""
    directions: Tuple[str, ...]
    pairwise_commuting: bool
    hereditary: bool
    support_determined: bool
    order_independent: bool
    word_length_bound: int
    pair_count: int
    pairwise_vacuous: bool
    subfamily_count: int
    word_count: int
    failing_pairs: Tuple[Tuple[str, str], ...]
    one_sided_pairs: Tuple[Tuple[str, str, str], ...]    # (outer, inner, "selected order works")
    failing_subfamilies: Tuple[Tuple[str, ...], ...]


def _increasing(fam: OperatorFamily, names) -> Tuple[str, ...]:
    """The increasing duplicate-free word on a set of names (8.4) — the normal form's target."""
    present = set(names)
    return tuple(n for n in fam.names if n in present)


def order_independence(fam: OperatorFamily, *,
                       word_length_bound: int = 3) -> OrderIndependenceReport:
    """Theorem 3.3 by all three routes, with the required agreement.

    "For a finite family, hereditary order independence on every subfamily is therefore equivalent
    to pairwise mutual fixed-locus preservation" (§0). The hereditary route is the definition the
    application cares about; the pairwise route is the CHEAP one the theorem licenses; the bounded
    support route is a third witness that the two are not sharing a bug."""
    if not isinstance(word_length_bound, int) or word_length_bound < MIN_SUPPORT_BOUND:
        raise WordRefusal(
            "the support-determinacy bound must be an integer of at least MIN_SUPPORT_BOUND - "
            "below it the bounded route sees no repeated or reordered pair and certifies nothing",
            supplied=repr(word_length_bound), minimum=MIN_SUPPORT_BOUND)
    names = fam.names
    n = len(names)
    total_words = sum(n ** k for k in range(1, word_length_bound + 1))
    if total_words > MAX_CENSUS_WORDS:
        raise BudgetRefusal("the bounded support-determinacy census exceeds the word budget",
                            words=total_words, budget=MAX_CENSUS_WORDS,
                            roster_size=n, bound=word_length_bound)

    failing_pairs: List[Tuple[str, str]] = []
    one_sided: List[Tuple[str, str, str]] = []
    pair_count = 0
    for a in range(n):
        for b in range(a + 1, n):
            pair_count += 1
            rep = commutation(fam, names[a], names[b])
            if not rep.commutes:
                failing_pairs.append((names[a], names[b]))
                if rep.forward.idempotent:
                    one_sided.append((names[a], names[b], "".join(rep.forward.composite_word)))
                if rep.backward.idempotent:
                    one_sided.append((names[b], names[a], "".join(rep.backward.composite_word)))
    pairwise = not failing_pairs

    failing_subfamilies: List[Tuple[str, ...]] = []
    subfamily_count = 0
    for bits in range(1 << n):
        subset = tuple(names[k] for k in range(n) if bits >> k & 1)
        subfamily_count += 1
        seen: Optional[Tuple[Any, ...]] = None
        good = True
        for perm in permutations(subset):
            comp = compose_word(fam, perm)
            if seen is None:
                seen = comp.values
            if comp.values != seen or not comp.idempotent:
                good = False
        if not good:
            failing_subfamilies.append(subset)
    hereditary = not failing_subfamilies

    support_determined = True
    words_seen = 0
    stack: List[Tuple[str, ...]] = [()]
    for _ in range(word_length_bound):
        nxt: List[Tuple[str, ...]] = []
        for w in stack:
            for name in names:
                nxt.append(w + (name,))
        stack = nxt
        for w in stack:
            words_seen += 1
            if compose_word(fam, w).values != compose_word(fam, _increasing(fam, w)).values:
                support_determined = False

    require(pairwise == hereditary == support_determined, NormalFormsIntegrityError,
            "Thm 3.3: pairwise commutation, hereditary one-pass order independence over every "
            "subfamily, and support-determinacy of every word are EQUIVALENT",
            "the three routes to Theorem 3.3 disagree on this family",
            directions=names, pairwise=pairwise, hereditary=hereditary,
            support_determined=support_determined, bound=word_length_bound)

    return OrderIndependenceReport(
        directions=names, pairwise_commuting=pairwise, hereditary=hereditary,
        support_determined=support_determined, order_independent=pairwise,
        word_length_bound=word_length_bound, pair_count=pair_count, pairwise_vacuous=(n < 2),
        subfamily_count=subfamily_count, word_count=words_seen,
        failing_pairs=tuple(failing_pairs), one_sided_pairs=tuple(one_sided),
        failing_subfamilies=tuple(failing_subfamilies))


# ---- (3.6)-(3.8), Cor 3.4, Cor 3.5: the P(I) semilattice action --------------------------------

@dataclass(frozen=True)
class SupportVertex:
    """One vertex A ↦ c_A of the action (3.6). `fixed_locus` is Fix(c_A) and
    `generator_intersection` is ⋂_{i∈A} Fix(c_i) (3.8), computed separately. A = ∅ is a vertex:
    c_∅ = id_L with Fix = L."""
    support: Tuple[str, ...]
    word: Tuple[str, ...]
    values: Tuple[Any, ...]
    fixed_locus: Tuple[Any, ...]
    generator_intersection: Tuple[Any, ...]


@dataclass(frozen=True)
class SupportAction:
    """The finite join semilattice (P(I), ∪, ∅) acting on the carrier (Thm 3.3, (3.6)–(3.8)).

    `union_law` is (3.7) c_A c_B = c_{A∪B} verified for EVERY ordered pair of supports;
    `fixed_locus_law` is (3.8) for every support; `adjoint_law` is Cor 3.4's posetal adjunction
    c_A ⊣ j_A (dually j_A ⊣ c_A), i.e. c_A(x) is the least element of the common fixed locus above
    x. All three are True on a clean return — a False one is an integrity halt, not a report.

    `faithful` is Cor 3.5's caveat as data: "The action need not be faithful: distinct support sets
    may induce the same operator." `redundant_pairs` names the collisions and `orientation` records
    reflective versus coreflective. `lattice_distributive` is published because Cor 3.5's content is
    that the Boolean indexing does NOT come from it — the note's own GREEN acts on Π₄."""
    directions: Tuple[str, ...]
    polarity: str
    orientation: str
    vertices: Tuple[SupportVertex, ...]
    subset_count: int
    distinct_operators: int
    faithful: bool
    redundant_pairs: Tuple[Tuple[Tuple[str, ...], Tuple[str, ...]], ...]
    union_law: bool
    fixed_locus_law: bool
    adjoint_law: bool
    lattice_distributive: bool


def support_action(fam: OperatorFamily, *, word_length_bound: int = 3) -> SupportAction:
    """Build the semilattice action, REFUSING the families Theorem 3.3's hypothesis excludes.

    The guard is the point: on an order-dependent family c_A is not well defined, and returning
    "some order's composite" is exactly the conflation §0 exists to separate. The order dependence
    itself is a VERDICT (see `classify_family`); this constructor refuses only when that verdict is
    used as though it were the flat branch."""
    report = order_independence(fam, word_length_bound=word_length_bound)
    if not report.order_independent:
        raise OrderDependenceRefusal(
            "Theorem 3.3's hypothesis fails for this family, so the support-indexed action c_A is "
            "not well defined - a selected order may still be idempotent (Prop 3.1) and fair "
            "saturation still converges (Thm 4.1), and those are the honest readings here",
            directions=fam.names, failing_pairs=report.failing_pairs,
            failing_subfamilies=report.failing_subfamilies)

    lat = fam.lattice
    names = fam.names
    n = len(names)
    vertices: List[SupportVertex] = []
    tables: Dict[Tuple[str, ...], Tuple[int, ...]] = {}
    for bits in range(1 << n):
        support = tuple(names[k] for k in range(n) if bits >> k & 1)
        word = _increasing(fam, support)
        comp = compose_word(fam, word)
        table = _compose_indices(fam, word)
        tables[support] = table
        vertices.append(SupportVertex(
            support=support, word=word, values=comp.values, fixed_locus=comp.fixed_locus,
            generator_intersection=comp.generator_intersection))

    union_law = True
    for A, ta in tables.items():
        for B, tb in tables.items():
            union = _increasing(fam, set(A) | set(B))
            composed = tuple(ta[tb[a]] for a in range(len(lat.elements)))
            if composed != tables[union]:
                union_law = False
    require(union_law, NormalFormsIntegrityError,
            "(3.7): c_A c_B = c_{A union B} on the support semilattice",
            "the union law fails on a family that passed Theorem 3.3's guard",
            directions=names)

    fixed_law = all(v.fixed_locus == v.generator_intersection for v in vertices)
    require(fixed_law, NormalFormsIntegrityError,
            "(3.8): Fix(c_A) = the intersection of Fix(c_i) over i in A",
            "a support vertex disagrees with its generator intersection", directions=names)

    least = fam.polarity == POLARITY_CLOSURE
    adjoint = True
    for support, table in tables.items():
        band = frozenset(a for a in range(len(lat.elements)) if table[a] == a)
        for a in range(len(lat.elements)):
            reach = band & (lat.up[a] if least else lat.down[a])
            best = _extreme(lat, reach, least=least)
            if best is None or best != table[a]:
                adjoint = False
    require(adjoint, NormalFormsIntegrityError,
            "Cor 3.4 (3.10)/(3.11): c_A is left adjoint to the inclusion of the common fixed "
            "locus (dually right adjoint), i.e. c_A(x) is the extremal fixed point on its side",
            "the adjunction fails at some support and element", directions=names)

    distinct = {t for t in tables.values()}
    keys = sorted(tables, key=lambda A: (len(A), A))
    redundant: List[Tuple[Tuple[str, ...], Tuple[str, ...]]] = []
    for i in range(len(keys)):
        for j in range(i + 1, len(keys)):
            if tables[keys[i]] == tables[keys[j]]:
                redundant.append((keys[i], keys[j]))
    return SupportAction(
        directions=names, polarity=fam.polarity, orientation=ORIENTATIONS[fam.polarity],
        vertices=tuple(vertices), subset_count=1 << n, distinct_operators=len(distinct),
        faithful=len(distinct) == (1 << n), redundant_pairs=tuple(redundant),
        union_law=union_law, fixed_locus_law=fixed_law, adjoint_law=adjoint,
        lattice_distributive=lat.distributive)


# ---- §4: fair saturation, and the strict weakness (4.3) ----------------------------------------

@dataclass(frozen=True)
class ScheduleRun:
    """One fair schedule executed from one seed (4.1). `trace` is x_0, x_1, ... to stabilization;
    `strict_increases` counts the steps that actually moved, which the note bounds by the height of
    L; `steps` counts every step including the no-ops fairness forces between them ("fairness alone
    gives no uniform bound on the number of no-op schedule steps")."""
    cycle: Tuple[str, ...]
    trace: Tuple[Any, ...]
    limit: Any
    steps: int
    strict_increases: int


@dataclass(frozen=True)
class Saturation:
    """Theorem 4.1 from one seed, over a family of fair schedules.

    `limit` is the stabilized value; `least_common_fixed_point` is the SAME object computed the
    other way, as the extremal element of ⋂_i Fix(c_i) on the seed's side, by direct enumeration.
    The two routes are required to agree, as are all the schedules with each other: Theorem 4.1
    says the stabilized value is schedule-independent, so a disagreement is the instrument reading
    wrong.

    NO COMMUTATION HYPOTHESIS IS USED — "This schedule-independent eventual saturation needs no
    commutation. It must not be reported as one-pass order independence" (§0), which is why
    `strictly_weaker_than_one_pass` lives on `SeparationReport` and not here."""
    seed: Any
    polarity: str
    limit: Any
    least_common_fixed_point: Any
    common_fixed_points: Tuple[Any, ...]
    runs: Tuple[ScheduleRun, ...]
    schedule_independent: bool
    max_strict_increases: int
    height_bound: int


def _common_fixed(fam: OperatorFamily) -> FrozenSet[int]:
    inter = frozenset(range(len(fam.lattice.elements)))
    for table in _tables(fam):
        inter &= _fix_indices(table)
    return inter


def _check_cycle(fam: OperatorFamily, cycle) -> Tuple[str, ...]:
    """§4: a schedule is FAIR when every i in I occurs infinitely often, so a repeating cycle is
    fair exactly when it names every direction."""
    items = tuple(cycle)
    if not items:
        raise ScheduleRefusal("a schedule cycle is empty", roster=fam.names)
    for name in items:
        _index_of_name(fam, name)
    missing = tuple(n for n in fam.names if n not in set(items))
    if missing:
        raise ScheduleRefusal(
            "the schedule cycle is NOT fair - S4 requires every direction to occur infinitely "
            "often, and Theorem 4.1's conclusion is asserted for nothing else",
            cycle=items, missing=missing, roster=fam.names)
    return items


def fair_saturation(fam: OperatorFamily, seed: Any, *, cycles=None) -> Saturation:
    """Theorem 4.1: iterate x_{n+1} = c_{s_n}(x_n) (4.1) along each fair cycle until nothing moves
    for a whole cycle, and cross-check the common limit against the least (dually greatest) common
    fixed point above (below) the seed, computed directly by enumeration.

    `cycles` defaults to EVERY permutation of the roster — the cheapest exhaustive test of
    schedule-independence available on a finite roster. A supplied unfair cycle is refused."""
    lat = fam.lattice
    start = lat.index_of(seed)
    tabs = _tables(fam)
    if cycles is None:
        if len(fam.names) > MAX_DIRECTIONS:
            raise BudgetRefusal("the permutation schedule census exceeds the roster budget",
                                roster_size=len(fam.names), budget=MAX_DIRECTIONS)
        chosen = tuple(permutations(fam.names))
    else:
        chosen = tuple(_check_cycle(fam, c) for c in cycles)
        if not chosen:
            raise ScheduleRefusal("no schedule cycle was supplied", roster=fam.names)

    runs: List[ScheduleRun] = []
    for cycle in chosen:
        cur = start
        trace = [cur]
        steps = 0
        strict = 0
        while True:
            moved = False
            for name in cycle:
                nxt = tabs[_index_of_name(fam, name)][cur]
                steps += 1
                if nxt != cur:
                    strict += 1
                    moved = True
                    cur = nxt
                trace.append(cur)
            if not moved:
                break
        runs.append(ScheduleRun(cycle=tuple(cycle), trace=tuple(lat.elements[a] for a in trace),
                                limit=lat.elements[cur], steps=steps, strict_increases=strict))

    limits = {run.limit for run in runs}
    require(len(limits) == 1, NormalFormsIntegrityError,
            "Thm 4.1: for every FAIR schedule the iteration stabilizes at the same value - the "
            "stabilized value is schedule-independent",
            "two fair schedules stabilized at different values",
            seed=seed, limits=tuple(sorted(limits, key=repr)))
    limit = runs[0].limit

    least = fam.polarity == POLARITY_CLOSURE
    common = _common_fixed(fam)
    band = common & (lat.up[start] if least else lat.down[start])
    best = _extreme(lat, band, least=least)
    require(best is not None and lat.elements[best] == limit, NormalFormsIntegrityError,
            "Thm 4.1 (4.2): the fair limit IS the least common fixed point above the seed "
            "(dually the greatest below) - two independent routes to one element",
            "the iterated limit and the directly enumerated extremal fixed point disagree",
            seed=seed, iterated=limit,
            enumerated=None if best is None else lat.elements[best])

    max_strict = max(run.strict_increases for run in runs)
    require(max_strict <= lat.height, NormalFormsIntegrityError,
            "Thm 4.1: the number of STRICT state changes is bounded by the height of L",
            "a fair run made more strict moves than the lattice has chain length",
            seed=seed, strict_increases=max_strict, height=lat.height)

    return Saturation(
        seed=seed, polarity=fam.polarity, limit=limit,
        least_common_fixed_point=lat.elements[best], common_fixed_points=_elems(lat, common),
        runs=tuple(runs), schedule_independent=True, max_strict_increases=max_strict,
        height_bound=lat.height)


@dataclass(frozen=True)
class SeparationReport:
    """(4.3) as an object: schedule-independent limit ⇏ one-pass commutation.

    `saturation_schedule_independent` is Theorem 4.1 confirmed FROM EVERY SEED — it holds with no
    hypothesis, so it is a fact about the family, not a finding. `order_independent` is Theorem
    3.3. `strictly_weaker` is True exactly when the first holds and the second fails, which is the
    note's boundary "between simultaneous/fair saturation procedures and a genuine
    order-independent crystallization operator". `witness_pair` is a pair that saturates fine and
    still does not commute; `selected_orders` records which one-sided order Prop 3.1 does license,
    because §5.1's plant has one."""
    directions: Tuple[str, ...]
    seeds: Tuple[Any, ...]
    limits: Tuple[Tuple[Any, Any], ...]           # (seed, limit)
    saturation_schedule_independent: bool
    order_independent: bool
    strictly_weaker: bool
    witness_pair: Optional[Tuple[str, str]]
    selected_orders: Tuple[Tuple[str, str, str], ...]


def saturation_separation(fam: OperatorFamily, *,
                          word_length_bound: int = 3) -> SeparationReport:
    """Run Theorem 4.1 from EVERY seed and Theorem 3.3 on the same family, and report the exact
    strength gap (4.3). This is the drawer's control against the one conflation the note's §0 is
    built to prevent: reporting an eventual saturation as one-pass order independence."""
    lat = fam.lattice
    report = order_independence(fam, word_length_bound=word_length_bound)
    limits: List[Tuple[Any, Any]] = []
    for x in lat.elements:
        sat = fair_saturation(fam, x)
        limits.append((x, sat.limit))
    witness = report.failing_pairs[0] if report.failing_pairs else None
    return SeparationReport(
        directions=fam.names, seeds=lat.elements, limits=tuple(limits),
        saturation_schedule_independent=True, order_independent=report.order_independent,
        strictly_weaker=not report.order_independent, witness_pair=witness,
        selected_orders=report.one_sided_pairs)


# ---- §8: the word-layer rewrite system (the syntactic half of the normal-form theorem) ----------

@dataclass(frozen=True)
class RewriteStep:
    """One application of (8.2): a duplicate contraction ii -> i by mu_i, or an adjacent swap
    ji -> ij (j>i) by lambda_ji. `position` is the left index of the two-letter redex."""
    position: int
    rule: str
    before: Tuple[str, ...]
    after: Tuple[str, ...]


@dataclass(frozen=True)
class Normalization:
    """Theorem 8.3 (8.4) at the WORD layer: the increasing duplicate-free normal form, reached by
    ACTUAL rewriting along the leftmost-redex path.

    `measures` is Lemma 8.1's ordering pair (|w|, inv(w)) (8.3) at every intermediate word, and
    `measure_decreases` is that it strictly drops at every step — termination checked, not
    restated. `support_route` recomputes the target as the increasing duplicate-free word on the
    syntactic support, and the two routes are required to agree.

    THE 2-CELLS ARE NOT CONSTRUCTED. This object is the word-level reduct of §8: (8.5)'s nu_w and
    (8.6)'s theta_{w,w'} need the strict 2-category of §7, which this drawer does not build."""
    alphabet: Tuple[str, ...]
    word: Tuple[str, ...]
    normal_form: Tuple[str, ...]
    support_route: Tuple[str, ...]
    support: Tuple[str, ...]
    path: Tuple[RewriteStep, ...]
    measures: Tuple[Tuple[int, int], ...]
    measure_decreases: bool
    contractions: int
    swaps: int


def _alphabet(names) -> Tuple[str, ...]:
    """The finite TOTALLY ORDERED index set I (§7): the declared order is the roster order, and
    the swap rule ji -> ij is oriented by it."""
    items = tuple(names)
    if not items:
        raise EmptyFamilyRefusal("the rewrite alphabet is empty: every word is already normal and "
                                 "the normal-form theorem certifies nothing", alphabet=())
    if len(set(items)) != len(items):
        raise FamilyRefusal("the rewrite alphabet names a direction twice", alphabet=items)
    return items


def _rank(alphabet: Tuple[str, ...]) -> Dict[str, int]:
    return {name: k for k, name in enumerate(alphabet)}


def _inversions(rank: Dict[str, int], word: Tuple[str, ...]) -> int:
    return sum(1 for a in range(len(word)) for b in range(a + 1, len(word))
               if rank[word[a]] > rank[word[b]])


def _measure(rank: Dict[str, int], word: Tuple[str, ...]) -> Tuple[int, int]:
    """Lemma 8.1 (8.3): words are ordered lexicographically by (length, inversion count)."""
    return (len(word), _inversions(rank, word))


def _redexes(rank: Dict[str, int], word: Tuple[str, ...]) -> Tuple[Tuple[int, str], ...]:
    """Every redex of (8.2) in one word, left to right."""
    out: List[Tuple[int, str]] = []
    for p in range(len(word) - 1):
        if word[p] == word[p + 1]:
            out.append((p, RULE_CONTRACT))
        elif rank[word[p]] > rank[word[p + 1]]:
            out.append((p, RULE_SWAP))
    return tuple(out)


def _fire(word: Tuple[str, ...], position: int, rule: str) -> Tuple[str, ...]:
    if rule == RULE_CONTRACT:
        return word[:position] + (word[position],) + word[position + 2:]
    return word[:position] + (word[position + 1], word[position]) + word[position + 2:]


def _check_letters(alphabet: Tuple[str, ...], word) -> Tuple[str, ...]:
    letters = tuple(word)
    if len(letters) > MAX_WORD_LENGTH:
        raise WordRefusal("the word exceeds the declared length budget",
                          length=len(letters), budget=MAX_WORD_LENGTH)
    outside = tuple(sorted({x for x in letters if x not in set(alphabet)}, key=repr))
    if outside:
        raise WordRefusal("a word letter is outside the declared alphabet",
                          outside=outside, alphabet=alphabet)
    return letters


def normalize_word(alphabet, word) -> Normalization:
    """Rewrite one word to normal form along the leftmost-redex path, checking Lemma 8.1's measure
    at every step and tying the result to the sorted-support route (Thm 8.3 (8.4)).

    "The unit cells are not rewrite rules. Orienting 1 -> i would increase length and destroy
    termination" — so units never appear here, and the empty word is its own normal form."""
    letters_alphabet = _alphabet(alphabet)
    rank = _rank(letters_alphabet)
    current = _check_letters(letters_alphabet, word)
    measures = [_measure(rank, current)]
    path: List[RewriteStep] = []
    decreases = True
    contractions = swaps = 0
    while True:
        redexes = _redexes(rank, current)
        if not redexes:
            break
        position, rule = redexes[0]
        nxt = _fire(current, position, rule)
        path.append(RewriteStep(position=position, rule=rule, before=current, after=nxt))
        if rule == RULE_CONTRACT:
            contractions += 1
        else:
            swaps += 1
        if _measure(rank, nxt) >= _measure(rank, current):
            decreases = False
        current = nxt
        measures.append(_measure(rank, current))

    present = {x for x in _check_letters(letters_alphabet, word)}
    support = tuple(n for n in letters_alphabet if n in present)
    require(current == support, NormalFormsIntegrityError,
            "Thm 8.3 (8.4): the normal form of a word is the increasing duplicate-free word on "
            "its syntactic support - the rewritten route and the sorted-support route agree",
            f"word {tuple(word)!r} rewrote to something other than its support",
            word=tuple(word), rewritten=current, support_route=support)
    require(decreases, NormalFormsIntegrityError,
            "Lemma 8.1 (8.3): every rewrite step strictly decreases (|w|, inv(w))",
            "a rewrite step did not decrease the termination measure",
            word=tuple(word), measures=tuple(measures))

    return Normalization(
        alphabet=letters_alphabet, word=tuple(word), normal_form=current, support_route=support,
        support=support, path=tuple(path), measures=tuple(measures), measure_decreases=decreases,
        contractions=contractions, swaps=swaps)


def reduction_paths(alphabet, word, *, limit: int = MAX_PATHS):
    """EVERY maximal reduction sequence of one word, as tuples of (position, rule) steps.

    §10.5 uses exactly this: "the two actual normalization paths from `321` to `123` determine the
    swap-position sequences s_1s_2s_1 and s_2s_1s_2". The paths are COMPUTED from the rewrite
    system, never transcribed."""
    letters_alphabet = _alphabet(alphabet)
    rank = _rank(letters_alphabet)
    start = _check_letters(letters_alphabet, word)
    out: List[Tuple[Tuple[int, str], ...]] = []

    def walk(current: Tuple[str, ...], sofar: Tuple[Tuple[int, str], ...]) -> None:
        if len(out) > limit:
            raise BudgetRefusal("the word has more reduction paths than the declared budget",
                                word=tuple(word), budget=limit)
        redexes = _redexes(rank, current)
        if not redexes:
            out.append(sofar)
            return
        for position, rule in redexes:
            walk(_fire(current, position, rule), sofar + ((position, rule),))

    walk(start, ())
    return tuple(out)


@dataclass(frozen=True)
class CriticalPeak:
    """One overlapping critical peak of Lemma 8.2, with both competing first reductions and the
    equation the note names as its closer."""
    word: Tuple[str, ...]
    form: str
    left_rule: str
    right_rule: str
    left_result: Tuple[str, ...]
    right_result: Tuple[str, ...]
    left_normal: Tuple[str, ...]
    right_normal: Tuple[str, ...]
    closes: bool
    closing_equation: str


@dataclass(frozen=True)
class PeakCensus:
    """Lemma 8.2's census, computed by EXHAUSTIVE enumeration rather than restated.

    `complete` is the lemma's own closing claim — "There are no other overlapping peaks" — checked:
    every overlapping peak found falls into one of the four declared forms. `all_close` is
    set-level joinability of both branches; the note's stronger content, that the two closing
    2-cells are EQUAL, needs the strict 2-category this drawer does not build, and `nonclaim`
    carries that limit as a field so no consumer reads a coherent Newman argument off it."""
    alphabet: Tuple[str, ...]
    peaks: Tuple[CriticalPeak, ...]
    form_counts: Tuple[Tuple[str, int], ...]
    disjoint_count: int
    all_close: bool
    complete: bool
    nonclaim: str


def critical_peaks(alphabet) -> PeakCensus:
    """The complete overlapping-peak census (Lemma 8.2). Both rewrite rules have a two-letter
    source, so an overlap has length three: the enumeration is over every three-letter word, and
    the disjoint case is counted over four-letter words, where strict interchange closes it."""
    letters = _alphabet(alphabet)
    rank = _rank(letters)
    n = len(letters)
    if n ** 4 > MAX_CENSUS_WORDS:
        raise BudgetRefusal("the critical-peak census exceeds the word budget",
                            alphabet_size=n, words=n ** 4, budget=MAX_CENSUS_WORDS)
    peaks: List[CriticalPeak] = []
    counts: Dict[str, int] = {form: 0 for form in PEAK_FORMS}
    all_close = True
    complete = True
    for a in letters:
        for b in letters:
            for c in letters:
                word = (a, b, c)
                redexes = {p: rule for p, rule in _redexes(rank, word)}
                if 0 not in redexes or 1 not in redexes:
                    continue
                if a == b == c:
                    form = "iii"
                elif redexes[0] == RULE_SWAP and redexes[1] == RULE_CONTRACT:
                    form = "jii"
                elif redexes[0] == RULE_CONTRACT and redexes[1] == RULE_SWAP:
                    form = "jji"
                elif redexes[0] == RULE_SWAP and redexes[1] == RULE_SWAP:
                    form = "kji"
                else:
                    complete = False
                    continue
                counts[form] += 1
                left = _fire(word, 0, redexes[0])
                right = _fire(word, 1, redexes[1])
                ln = normalize_word(letters, left).normal_form
                rn = normalize_word(letters, right).normal_form
                closes = ln == rn
                all_close = all_close and closes
                peaks.append(CriticalPeak(
                    word=word, form=form, left_rule=redexes[0], right_rule=redexes[1],
                    left_result=left, right_result=right, left_normal=ln, right_normal=rn,
                    closes=closes, closing_equation=PEAK_CLOSING_EQUATION[form]))
    disjoint = 0
    for a in letters:
        for b in letters:
            for c in letters:
                for d in letters:
                    word = (a, b, c, d)
                    positions = [p for p, _rule in _redexes(rank, word)]
                    if any(q - p >= 2 for p in positions for q in positions):
                        disjoint += 1
    counts["disjoint"] = disjoint
    require(complete, NormalFormsIntegrityError,
            "Lemma 8.2: every overlapping critical peak has one of the forms iii, jii, jji, kji - "
            "there are no other overlapping peaks",
            "an overlapping peak fell outside the four declared forms", alphabet=letters)
    return PeakCensus(
        alphabet=letters, peaks=tuple(peaks),
        form_counts=tuple((form, counts[form]) for form in PEAK_FORMS),
        disjoint_count=disjoint, all_close=all_close, complete=complete,
        nonclaim="set-level joinability only; the equality of the closing 2-cells needs the "
                 "strict 2-category of S7, which this drawer does not construct")


@dataclass(frozen=True)
class ConfluenceCensus:
    """Every word up to a declared length, every maximal reduction path, one normal form.

    Set-level confluence, stated as such: "Set-level confluence alone would show only that endpoint
    words agree; the commuting critical diamonds prove equality of the selected normalization
    2-cells" (§8 close). This object is the first half only."""
    alphabet: Tuple[str, ...]
    max_length: int
    word_count: int
    path_count: int
    confluent: bool
    divergent_words: Tuple[Tuple[str, ...], ...]


def confluence_census(alphabet, *, max_length: int = 3) -> ConfluenceCensus:
    """Enumerate every word up to `max_length` and every maximal reduction path of each, and check
    that all endpoints coincide with the increasing duplicate-free support word."""
    letters = _alphabet(alphabet)
    n = len(letters)
    if not isinstance(max_length, int) or max_length < MIN_SUPPORT_BOUND:
        raise WordRefusal(
            "the confluence census length must be an integer of at least MIN_SUPPORT_BOUND - "
            "below it the census sees no redex at all and would certify confluence over words "
            "that cannot diverge",
            supplied=repr(max_length), minimum=MIN_SUPPORT_BOUND)
    total = sum(n ** k for k in range(1, max_length + 1))
    if total > MAX_CENSUS_WORDS:
        raise BudgetRefusal("the confluence census exceeds the word budget",
                            words=total, budget=MAX_CENSUS_WORDS, bound=max_length)
    words: List[Tuple[str, ...]] = [()]
    every: List[Tuple[str, ...]] = []
    for _ in range(max_length):
        words = [w + (x,) for w in words for x in letters]
        every.extend(words)
    paths = 0
    divergent: List[Tuple[str, ...]] = []
    for word in every:
        target = normalize_word(letters, word).normal_form
        ends = set()
        for path in reduction_paths(letters, word):
            paths += 1
            current = word
            for position, rule in path:
                current = _fire(current, position, rule)
            ends.add(current)
        if ends != {target}:
            divergent.append(word)
    return ConfluenceCensus(
        alphabet=letters, max_length=max_length, word_count=len(every), path_count=paths,
        confluent=not divergent, divergent_words=tuple(divergent))


# ---- §10.5 / §12.1: the declared finite POSITION detector ---------------------------------------

@dataclass(frozen=True)
class PositionCell:
    """The declared action of "swap at adjacent position p" on a finite comparison fiber.

    This is the note's OWN reduction of the nonthin layer to something finite and checkable: §10.5
    labels the two adjacent swap positions by permutations of three positions, and §12.1 labels
    them by involutions of a four-element history fiber. `invertible` is a computed property of the
    supplied map — a NONINVERTIBLE cell is a legitimate declaration (Cor 15.2(4) sends it to the
    lax branch), not a malformed one."""
    position: int
    fiber: Tuple[Any, ...]
    images: Tuple[Any, ...]          # aligned to `fiber`
    invertible: bool


def position_cell(fiber, position: int, images) -> PositionCell:
    """One declared position cell. `images` is a Mapping or a sequence aligned to `fiber`, and must
    be a TOTAL map of the fiber into itself; invertibility is computed, never required."""
    pts = tuple(fiber)
    if not pts:
        raise CoherenceRefusal("the declared comparison fiber is empty", position=position)
    if len(pts) > MAX_FIBER:
        raise CoherenceRefusal("the declared fiber exceeds the budget",
                               size=len(pts), budget=MAX_FIBER)
    if len(set(pts)) != len(pts):
        raise CoherenceRefusal("the declared fiber lists a point twice", size=len(pts))
    if not isinstance(position, int) or position < 0:
        raise CoherenceRefusal("a cell position must be a nonnegative integer",
                               supplied=repr(position))
    if isinstance(images, dict):
        missing = tuple(repr(x) for x in pts if x not in images)
        if missing:
            raise CoherenceRefusal("the position cell is not total on the declared fiber",
                                   position=position, unmapped=missing)
        vals = tuple(images[x] for x in pts)
    else:
        vals = tuple(images)
    if len(vals) != len(pts):
        raise CoherenceRefusal("the position cell is not total on the declared fiber",
                               position=position, expected=len(pts), supplied=len(vals))
    outside = tuple(repr(v) for v in vals if v not in set(pts))
    if outside:
        raise CoherenceRefusal("a position cell sends a point outside the declared fiber",
                               position=position, outside=outside)
    return PositionCell(position=position, fiber=pts, images=vals,
                        invertible=len(set(vals)) == len(pts))


def standard_position_cells(count: int) -> Tuple[PositionCell, ...]:
    """§10.5's "standard faithful three-position S_3 action", for any number of positions: cell p
    acts by the transposition of positions p and p+1 on the fiber (0, ..., count). Its two adjacent
    generators satisfy the Coxeter braid relation, which is why the detector reports FLAT."""
    pts = tuple(range(count + 1))
    out: List[PositionCell] = []
    for p in range(count):
        images = list(pts)
        images[p], images[p + 1] = images[p + 1], images[p]
        out.append(position_cell(pts, p, tuple(images)))
    return tuple(out)


@dataclass(frozen=True)
class CoherenceDeclaration:
    """The declared nonthin layer: one position cell per adjacent swap position, a doctrine, and
    the weak obligations declared discharged.

    §11.5: in the STRICT doctrine the weak obligations do not arise (Remark 7.2 — "No independent
    pentagon is assumed in the strict theorem: its action pentagon will be derived from coherent
    normalization"); in a WEAK doctrine each must be supplied, and pairwise invertible
    modifications do not close them by themselves."""
    fiber: Tuple[Any, ...]
    cells: Tuple[PositionCell, ...]
    doctrine: str
    discharged: Tuple[str, ...]
    all_invertible: bool
    noninvertible_positions: Tuple[int, ...]
    missing_obligations: Tuple[str, ...]


def coherence_declaration(fiber, cells, *, doctrine: str = DOCTRINE_STRICT,
                          discharged=()) -> CoherenceDeclaration:
    """Build and VALIDATE the declared nonthin layer. Refuses a doctrine outside DOCTRINES, a
    discharged name outside WEAK_OBLIGATIONS (§7.86), cells on a different fiber, and positions
    that are not exactly 0..k-1. Noninvertibility is DATA."""
    pts = tuple(fiber)
    if not pts:
        raise CoherenceRefusal(
            "the declared comparison fiber is empty: every cell on it is trivially invertible and "
            "every normalization path composes to the same (empty) map, so rungs 4 and 5 would "
            "report an invertible flat family off no comparison data at all - the S7.80 guard at "
            "the fiber, found by the empty-input census",
            cells=len(tuple(cells)))
    if len(pts) > MAX_FIBER:
        raise CoherenceRefusal("the declared fiber exceeds the budget",
                               size=len(pts), budget=MAX_FIBER)
    if len(set(pts)) != len(pts):
        raise CoherenceRefusal("the declared fiber lists a point twice", size=len(pts))
    if doctrine not in DOCTRINES:
        raise CoherenceRefusal("the declared doctrine is outside the vocabulary",
                               doctrine=repr(doctrine), declared=DOCTRINES)
    names = tuple(discharged)
    outside = tuple(sorted({x for x in names if x not in set(WEAK_OBLIGATIONS)}, key=repr))
    if outside:
        raise CoherenceRefusal("a discharged obligation is outside the declared vocabulary",
                               outside=outside, declared=WEAK_OBLIGATIONS)
    items = tuple(cells)
    for cell_obj in items:
        if not isinstance(cell_obj, PositionCell):
            raise CoherenceRefusal("position cells must be built with position_cell(...)",
                                   supplied=repr(type(cell_obj).__name__))
        if cell_obj.fiber != pts:
            raise CoherenceRefusal("a position cell was built on a different fiber",
                                   position=cell_obj.position)
    got = sorted(c.position for c in items)
    if got != list(range(len(items))):
        raise CoherenceRefusal("the declared positions are not exactly 0..k-1 - a swap acts at one "
                               "of the adjacent positions of the word", positions=tuple(got))
    ordered = tuple(sorted(items, key=lambda c: c.position))
    noninvertible = tuple(c.position for c in ordered if not c.invertible)
    missing = () if doctrine == DOCTRINE_STRICT else tuple(
        o for o in WEAK_OBLIGATIONS if o not in set(names))
    return CoherenceDeclaration(
        fiber=pts, cells=ordered, doctrine=doctrine, discharged=tuple(names),
        all_invertible=not noninvertible, noninvertible_positions=noninvertible,
        missing_obligations=missing)


def permutation_matrix(cell: PositionCell) -> Tuple[Tuple[int, ...], ...]:
    """Z[-] of a declared cell (12.4): the exact 0/1 permutation matrix over the integers. §12.1's
    faithful detector — "Faithful free-abelian linearization gives distinct permutation matrices"."""
    pts = cell.fiber
    pos = {x: i for i, x in enumerate(pts)}
    return tuple(tuple(1 if pos[cell.images[j]] == i else 0 for j in range(len(pts)))
                 for i in range(len(pts)))


def _compose_images(fiber: Tuple[Any, ...], first: Tuple[Any, ...],
                    second: Tuple[Any, ...]) -> Tuple[Any, ...]:
    """Apply `first`, then `second` — the path order in which §10.5 reads a swap-position sequence."""
    pos = {x: i for i, x in enumerate(fiber)}
    return tuple(second[pos[first[pos[x]]]] for x in fiber)


def _images_to_matrix(fiber: Tuple[Any, ...], images: Tuple[Any, ...]):
    pos = {x: i for i, x in enumerate(fiber)}
    return tuple(tuple(1 if pos[images[j]] == i else 0 for j in range(len(fiber)))
                 for i in range(len(fiber)))


@dataclass(frozen=True)
class HolonomyCensus:
    """The declared cells composed along EVERY actual normalization path of the strictly decreasing
    word (§10.5), which is the executable form of the `kji` volume-consistency check (§13.3).

    `flat` means every path composes to the same fiber permutation — for three directions this is
    exactly (10.10) s_1s_2s_1 = s_2s_1s_2 when the standard cells are declared, and exactly
    (12.3) aba = b != a = bab when §12.1's Klein-four involutions are. `matrices` is the Z[-]
    shadow of each path composite and `zero_shadow_separates` records the note's warning as a
    computed fact: the zero functor identifies every composite and therefore is NOT a valid
    detector. `vacuous` is True when fewer than three directions leave no `kji` peak at all
    (§7.80: the triple-quantified obligation has nothing to quantify over)."""
    alphabet: Tuple[str, ...]
    decreasing_word: Tuple[str, ...]
    paths: Tuple[Tuple[int, ...], ...]
    composites: Tuple[Tuple[Any, ...], ...]
    matrices: Tuple[Any, ...]
    flat: bool
    vacuous: bool
    distinct_composites: int
    zero_shadow_separates: bool


def holonomy_census(alphabet, declaration: CoherenceDeclaration) -> HolonomyCensus:
    """Compose the declared position cells along every reduction path of the decreasing word.

    "It is a detector for the permutation-only braid boundary, not an attempt to use nontrivial
    permutations as distributive-law components of identity monads" (§10.5) — this census reports
    the detector's reading and claims nothing about (7.6) beyond it."""
    letters = _alphabet(alphabet)
    if not isinstance(declaration, CoherenceDeclaration):
        raise CoherenceRefusal("the coherence layer must be built with coherence_declaration(...)",
                               supplied=repr(type(declaration).__name__))
    if len(declaration.cells) != max(len(letters) - 1, 0):
        raise CoherenceRefusal(
            "the declared position cells do not match the roster - a word on |I| letters has "
            "|I|-1 adjacent swap positions",
            roster_size=len(letters), cells=len(declaration.cells))
    decreasing = tuple(reversed(letters))
    fiber = declaration.fiber
    identity = fiber
    if len(letters) < 3:
        return HolonomyCensus(
            alphabet=letters, decreasing_word=decreasing, paths=(), composites=(), matrices=(),
            flat=True, vacuous=True, distinct_composites=0, zero_shadow_separates=False)
    paths: List[Tuple[int, ...]] = []
    composites: List[Tuple[Any, ...]] = []
    matrices: List[Any] = []
    for path in reduction_paths(letters, decreasing):
        positions = tuple(position for position, _rule in path)
        current = identity
        for position in positions:
            current = _compose_images(fiber, current, declaration.cells[position].images)
        paths.append(positions)
        composites.append(current)
        matrices.append(_images_to_matrix(fiber, current))
    distinct = len({c for c in composites})
    # the zero functor applied to each path composite: it sends every cell to the same object, so
    # its images cannot differ. "The zero functor erases the defect and is therefore not a valid
    # detector" (§12.1) — computed here rather than asserted.
    zero_shadow = tuple(tuple(tuple(0 for _ in fiber) for _ in fiber) for _ in composites)
    return HolonomyCensus(
        alphabet=letters, decreasing_word=decreasing, paths=tuple(paths),
        composites=tuple(composites), matrices=tuple(matrices), flat=distinct == 1, vacuous=False,
        distinct_composites=distinct, zero_shadow_separates=len(set(zero_shadow)) > 1)


# ---- §12.2: the domain ledger (ordered partiality is not noncommutation) ------------------------

@dataclass(frozen=True)
class PartialStep:
    """One predeclared direction with an explicitly enumerated domain — §12.2's setting, where "The
    direction j and its domain were predeclared; only its availability changed along the state
    path"."""
    name: str
    domain: Tuple[Any, ...]
    graph: Tuple[Tuple[Any, Any], ...]
    total: bool


def partial_step(carrier, name: str, domain, graph) -> PartialStep:
    """One partial direction on the declared carrier. `graph` is a Mapping or (x, f(x)) pairs and
    must be total on the enumerated domain."""
    pts = tuple(carrier)
    if not isinstance(name, str) or not name:
        raise WordRefusal("a direction name must be a nonempty string", supplied=repr(name))
    dom = tuple(domain)
    outside = tuple(repr(x) for x in dom if x not in set(pts))
    if outside:
        raise WordRefusal("a declared domain is not a subset of the carrier",
                          direction=name, outside=outside)
    pairs = tuple(graph.items()) if isinstance(graph, dict) else tuple(tuple(p) for p in graph)
    mapping = dict(pairs)
    if set(mapping) != set(dom):
        raise WordRefusal("a direction is not total on its enumerated domain",
                          direction=name, domain_size=len(dom), graph_size=len(mapping))
    bad = tuple(repr(x) for x in dom if mapping[x] not in set(pts))
    if bad:
        raise WordRefusal("a direction sends a point outside the carrier",
                          direction=name, sources=bad)
    return PartialStep(name=name, domain=dom, graph=pairs, total=len(dom) == len(pts))


@dataclass(frozen=True)
class RouteEntry:
    """One chronological route at one seed, with the exact §12.2 disposition. Both orders are
    printed because §1.1 forbids reconstructing either from the other."""
    chronological: Tuple[str, ...]
    algebraic: Tuple[str, ...]
    disposition: str
    trace: Tuple[Any, ...]
    failed_step: Optional[int]
    failed_direction: Optional[str]


@dataclass(frozen=True)
class DomainLedger:
    """§12.2's exact ledger for one seed, and the family line it forces.

    "There is no pair of endomorphisms to compare on the seed 0. Returning NONCOMMUTING would
    invent a missing edge, while calling this support birth would invent a declaration change." So
    `status` is COMMON_DOMAIN or UNDEFINED_NO_COMMON_DOMAIN and NEVER SUPPORT_BIRTH: birth is a
    DECLARATION (`domain_status(SUPPORT_BIRTH)`), never inferred from an execution."""
    carrier: Tuple[Any, ...]
    seed: Any
    support: Tuple[str, ...]
    entries: Tuple[RouteEntry, ...]
    status: str
    computed: bool
    partial_directions: Tuple[str, ...]
    detail: str


def domain_ledger(carrier, steps, seed) -> DomainLedger:
    """Execute every chronological permutation route at one seed and return §12.2's ledger.

    Def 11.2 (11.2): the common invariant domain requires EVERY prefix of EVERY permutation to be
    defined; this ledger reports the seed's membership, and "Pairwise overlap of primitive domains
    does not imply (11.2)"."""
    pts = tuple(carrier)
    if not pts:
        raise EmptyLatticeRefusal("the declared carrier is empty", carrier=())
    items = tuple(steps)
    if not items:
        raise EmptyFamilyRefusal("no direction was declared for the domain ledger", carrier=pts)
    if len(items) > MAX_DIRECTIONS:
        raise BudgetRefusal("the ledger roster exceeds the permutation budget",
                            roster_size=len(items), budget=MAX_DIRECTIONS)
    for step in items:
        if not isinstance(step, PartialStep):
            raise WordRefusal("directions must be built with partial_step(...)",
                              supplied=repr(type(step).__name__))
    if seed not in set(pts):
        raise WordRefusal("the seed is not a carrier element", seed=repr(seed))
    by_name = {s.name: s for s in items}
    if len(by_name) != len(items):
        raise WordRefusal("a direction name is declared twice",
                          roster=tuple(s.name for s in items))
    names = tuple(s.name for s in items)

    entries: List[RouteEntry] = []
    for route in permutations(names):
        current = seed
        trace = [current]
        failed_step: Optional[int] = None
        failed_direction: Optional[str] = None
        for k, name in enumerate(route, start=1):
            step = by_name[name]
            mapping = dict(step.graph)
            if current not in mapping:
                failed_step, failed_direction = k, name
                break
            current = mapping[current]
            trace.append(current)
        if failed_step is not None:
            disposition = UNDEFINED_DOMAIN
        elif all(by_name[n].total for n in route):
            disposition = DEFINED_TOTAL
        else:
            disposition = DEFINED_ORDERED_PARTIAL
        entries.append(RouteEntry(
            chronological=tuple(route), algebraic=tuple(reversed(route)),
            disposition=disposition, trace=tuple(trace), failed_step=failed_step,
            failed_direction=failed_direction))

    blocked = tuple(e for e in entries if e.disposition == UNDEFINED_DOMAIN)
    status = UNDEFINED_NO_COMMON_DOMAIN if blocked else COMMON_DOMAIN
    detail = ("every permutation route is defined at this seed" if not blocked else
              "route " + "".join(blocked[0].chronological) + " is undefined at step "
              + str(blocked[0].failed_step))
    return DomainLedger(
        carrier=pts, seed=seed, support=names, entries=tuple(entries), status=status,
        computed=True, partial_directions=tuple(s.name for s in items if not s.total),
        detail=detail)


@dataclass(frozen=True)
class DomainStatus:
    """A DECLARED rung-1 status, for the cases §12.2 forbids inferring. SUPPORT_BIRTH in particular
    "requires a horizontal correspondence or seam" (§14) and is never read off an execution."""
    status: str
    detail: str
    computed: bool


def domain_status(status: str, *, detail: str = "") -> DomainStatus:
    """Declare the rung-1 status directly. Refuses a value outside DOMAIN_STATUSES."""
    if status not in DOMAIN_STATUSES:
        raise LadderRefusal("the declared domain status is outside the vocabulary",
                            supplied=repr(status), declared=DOMAIN_STATUSES)
    return DomainStatus(status=status, detail=detail, computed=False)


# ---- §13.2: the discrete differential and Möbius interaction calculus ---------------------------

@dataclass(frozen=True)
class MobiusReport:
    """(13.3)/(13.4) for one declared observable at one seed, with Prop 13.1 verified BOTH ways and
    the mixed-difference route (13.5) computed as a third.

    `higher_orders_zero` is the GREEN's signature — "each singleton coefficient is -1 and every
    coefficient of order at least two is zero. The three path edges remove three quotient blocks
    independently" — and `nonclaim` carries §13.2's warning that a nonzero higher coefficient is
    NOT Yang-Baxter curvature."""
    seed: Any
    directions: Tuple[str, ...]
    supports: Tuple[Tuple[str, ...], ...]
    values: Tuple[Any, ...]
    coefficients: Tuple[Any, ...]
    reconstructs: bool
    difference_route_agrees: bool
    singleton_coefficients: Tuple[Tuple[str, Any], ...]
    higher_orders_zero: bool
    max_nonzero_order: int
    nonclaim: str


def mobius_coefficients(fam: OperatorFamily, seed: Any, observable: Callable[[Any], Any], *,
                        word_length_bound: int = 3) -> MobiusReport:
    """The Boolean Möbius inversion of a declared G-valued observable over the support cube.

    "Flat normalization makes f_x(A) = v(T_A x) a well-defined function on P(I)" (13.2) — so this
    runs through `support_action` and inherits its guard: on an order-dependent family f is not a
    function of the support at all. The observable must return exact values (int or Fraction);
    a float is refused, because the alternating sum of (13.3) would then print rounding as
    interaction."""
    if not callable(observable):
        raise ObservableRefusal("the declared observable is not callable",
                                supplied=repr(type(observable).__name__))
    action = support_action(fam, word_length_bound=word_length_bound)
    lat = fam.lattice
    at = lat.index_of(seed)
    values: Dict[FrozenSet[str], Any] = {}
    supports: List[Tuple[str, ...]] = []
    ordered_values: List[Any] = []
    for vertex in action.vertices:
        value = observable(vertex.values[at])
        if not isinstance(value, (int, Fraction)):
            raise ObservableRefusal(
                "the declared observable returned a value outside the exact ring - (13.2) fixes an "
                "abelian group G, and a float is neither exact nor a declared group element",
                support=vertex.support, returned=repr(type(value).__name__))
        values[frozenset(vertex.support)] = value
        supports.append(vertex.support)
        ordered_values.append(value)

    coefficients: Dict[FrozenSet[str], Any] = {}
    for support in supports:
        A = frozenset(support)
        total = 0
        for other in supports:
            B = frozenset(other)
            if B <= A:
                sign = -1 if (len(A) - len(B)) % 2 else 1
                total = total + sign * values[B]
        coefficients[A] = total

    reconstructs = True
    for support in supports:
        A = frozenset(support)
        total = 0
        for other in supports:
            B = frozenset(other)
            if B <= A:
                total = total + coefficients[B]
        if total != values[A]:
            reconstructs = False
    require(reconstructs, NormalFormsIntegrityError,
            "Prop 13.1: (13.3) and (13.4) are inverse transformations on every finite support cube",
            "the Moebius coefficients do not reconstruct the observable", seed=seed,
            directions=fam.names)

    difference_ok = True
    for support in supports:
        current: Dict[FrozenSet[str], Any] = dict(values)
        for name in support:
            nxt: Dict[FrozenSet[str], Any] = {}
            for other in supports:
                B = frozenset(other)
                nxt[B] = current[B | {name}] - current[B]      # (13.5), on every subset
            current = nxt
        if current.get(frozenset(), None) != coefficients[frozenset(support)]:
            difference_ok = False
    require(difference_ok, NormalFormsIntegrityError,
            "(13.5): the mixed differences commute and kappa_x(A) is the iterated difference at "
            "the empty support",
            "the difference route disagrees with the Moebius coefficients", seed=seed,
            directions=fam.names)

    singletons = tuple((n, coefficients[frozenset({n})]) for n in fam.names)
    higher = [len(A) for A, value in coefficients.items() if len(A) >= 2 and value != 0]
    orders = [len(A) for A, value in coefficients.items() if value != 0]
    return MobiusReport(
        seed=seed, directions=fam.names, supports=tuple(supports), values=tuple(ordered_values),
        coefficients=tuple(coefficients[frozenset(s)] for s in supports), reconstructs=reconstructs,
        difference_route_agrees=difference_ok, singleton_coefficients=singletons,
        higher_orders_zero=not higher, max_nonzero_order=max(orders) if orders else 0,
        nonclaim="a nonzero higher coefficient is a route-independent interaction in a semantic "
                 "observable, NOT Yang-Baxter curvature (S13.2)")


# ---- Cor 15.2: the seven-step decision ladder as a typed verdict --------------------------------

@dataclass(frozen=True)
class PacketDeclaration:
    """Def 11.3's four independently typed fields, declared BY NAME per route.

    §7.86: the required subset is the module-level object `PACKET_FIELDS`, so the consumer can be
    hardened against it; a field name outside it is refused, and an ABSENT field is the (12.6)
    UNDEFINED verdict naming the missing field and the exact route. A field cannot be supplied by
    declaring it empty: "A state equality cannot be promoted into a packet equality by selecting
    zero maps, empty histories, or an endpoint-only receipt" (§12.3)."""
    routes: Tuple[Tuple[str, Tuple[str, ...]], ...]
    required: Tuple[str, ...]
    complete: bool
    missing: Tuple[Tuple[str, str], ...]        # (route, missing field)


def packet_declaration(routes) -> PacketDeclaration:
    """Declare which of PACKET_FIELDS each named route supplies. `routes` is a Mapping from route
    name to an iterable of field names, or an iterable of (route, fields) pairs."""
    items = tuple(routes.items()) if isinstance(routes, dict) else tuple(
        (name, fields) for name, fields in routes)
    if not items:
        raise PacketRefusal("no route was declared - Def 11.3 asks for the four fields AT EVERY "
                            "object of the common domain, and no route declares nothing",
                            required=PACKET_FIELDS)
    seen: List[str] = []
    rows: List[Tuple[str, Tuple[str, ...]]] = []
    missing: List[Tuple[str, str]] = []
    for name, fields in items:
        if not isinstance(name, str) or not name:
            raise PacketRefusal("a route name must be a nonempty string", supplied=repr(name))
        if name in seen:
            raise PacketRefusal("a route is declared twice", route=name)
        seen.append(name)
        supplied = tuple(fields)
        outside = tuple(sorted({f for f in supplied if f not in set(PACKET_FIELDS)}, key=repr))
        if outside:
            raise PacketRefusal("a declared packet field is outside the declared vocabulary",
                                route=name, outside=outside, required=PACKET_FIELDS)
        rows.append((name, supplied))
        for field_name in PACKET_FIELDS:
            if field_name not in set(supplied):
                missing.append((name, field_name))
    return PacketDeclaration(routes=tuple(rows), required=PACKET_FIELDS, complete=not missing,
                             missing=tuple(missing))


@dataclass(frozen=True)
class RungFinding:
    """One evaluated rung of Cor 15.2, with the verdict it would emit if it blocked."""
    rung: int
    name: str
    passed: bool
    blocking_verdict: Optional[str]
    detail: str


@dataclass(frozen=True)
class LadderClassification:
    """Corollary 15.2's classification of one proposed family, as a TYPED VERDICT.

    The ladder is evaluated IN THE NOTE'S ORDER AND STOPS AT THE FIRST BLOCK: `findings` covers
    rungs 1..`rung` and nothing after, because "if the directions are not endomorphisms of one
    fixed base on D_A^□ ... do not form a commutator" — a thin-law reading below a failed rung 1
    is exactly the reading the corollary forbids, so it is never computed.

    `order_report` is None when rung 1 blocked. `volume_vacuous` is True when fewer than three
    directions leave no Yang-Baxter obligation, and `pairwise_vacuous` when a singleton roster
    leaves no pair — both published beside a positive verdict rather than folded into it (§7.80).

    "This is a decision calculus, not a demand that every application land in the final branch."
    """
    verdict: str
    rung: int
    rung_name: str
    findings: Tuple[RungFinding, ...]
    directions: Tuple[str, ...]
    domain_status: str
    domain_computed: bool
    order_report: Optional[OrderIndependenceReport]
    selected_orders: Tuple[Tuple[str, str, str], ...]
    missing_packet_fields: Tuple[Tuple[str, str], ...]
    noninvertible_positions: Tuple[int, ...]
    holonomy: Optional[HolonomyCensus]
    missing_obligations: Tuple[str, ...]
    pairwise_vacuous: bool
    volume_vacuous: bool
    doctrine: str


def classify_family(fam: OperatorFamily, *, domain, packet: PacketDeclaration,
                    coherence: CoherenceDeclaration,
                    word_length_bound: int = 3) -> LadderClassification:
    """Corollary 15.2's exact classification of a proposed finite crystallization family.

    Every argument is a TYPED OBJECT (§7.86): `domain` is a `DomainStatus` or a computed
    `DomainLedger`, `packet` a `PacketDeclaration`, `coherence` a `CoherenceDeclaration`. The
    verdict is a member of `LADDER_VERDICTS` — a VALUE in this drawer's own codomain, never an
    exception (§7.72), because "these two closure classes compose" is a finding about well-formed
    input and not a complaint about it."""
    if not isinstance(fam, OperatorFamily):
        raise LadderRefusal("the family must be built with operator_family(...)",
                            supplied=repr(type(fam).__name__))
    if not isinstance(domain, (DomainStatus, DomainLedger)):
        raise LadderRefusal(
            "the rung-1 input must be domain_status(...) or a computed domain_ledger(...)",
            supplied=repr(type(domain).__name__))
    if not isinstance(packet, PacketDeclaration):
        raise LadderRefusal("the rung-3 input must be packet_declaration(...)",
                            supplied=repr(type(packet).__name__))
    if not isinstance(coherence, CoherenceDeclaration):
        raise LadderRefusal("the rungs-4/5/6 input must be coherence_declaration(...)",
                            supplied=repr(type(coherence).__name__))

    findings: List[RungFinding] = []
    names = fam.names
    report_holder: Dict[str, Any] = {}

    def stop(verdict: str) -> LadderClassification:
        rung = VERDICT_RUNG[verdict]
        return LadderClassification(
            verdict=verdict, rung=rung, rung_name=LADDER_RUNGS[rung - 1], findings=tuple(findings),
            directions=names, domain_status=domain.status,
            domain_computed=bool(getattr(domain, "computed", False)),
            order_report=report_holder.get("report"),
            selected_orders=tuple(report_holder["report"].one_sided_pairs)
            if report_holder.get("report") is not None else (),
            missing_packet_fields=packet.missing,
            noninvertible_positions=coherence.noninvertible_positions,
            holonomy=report_holder.get("holonomy"),
            missing_obligations=coherence.missing_obligations,
            pairwise_vacuous=(len(names) < 2), volume_vacuous=(len(names) < 3),
            doctrine=coherence.doctrine)

    # rung 1 — base/domain. "do not form a commutator": nothing below is computed if this blocks.
    if domain.status != COMMON_DOMAIN:
        findings.append(RungFinding(
            rung=1, name=LADDER_RUNGS[0], passed=False, blocking_verdict=domain.status,
            detail=getattr(domain, "detail", "")))
        return stop(domain.status)
    findings.append(RungFinding(
        rung=1, name=LADDER_RUNGS[0], passed=True, blocking_verdict=None,
        detail=getattr(domain, "detail", "")))

    # rung 2 — the thin state law.
    report = order_independence(fam, word_length_bound=word_length_bound)
    report_holder["report"] = report
    if not report.order_independent:
        one_sided_names = {(outer, inner) for outer, inner, _word in report.one_sided_pairs}
        every_pair_has_an_order = all(
            (a, b) in one_sided_names or (b, a) in one_sided_names
            for a, b in report.failing_pairs)
        verdict = ONE_SIDED_SELECTED_ORDER if every_pair_has_an_order else FAIR_SATURATION_ONLY
        findings.append(RungFinding(
            rung=2, name=LADDER_RUNGS[1], passed=False, blocking_verdict=verdict,
            detail=("a selected order is idempotent for every failing pair"
                    if every_pair_has_an_order else
                    "some pair preserves neither fixed locus: use fair saturation (Thm 4.1) or "
                    "report the exact ordered defect")))
        return stop(verdict)
    findings.append(RungFinding(
        rung=2, name=LADDER_RUNGS[1], passed=True, blocking_verdict=None,
        detail="every pair mutually preserves fixed loci (Thm 2.4/3.3)"))

    # rung 3 — packet existence. (12.6): UNDEFINED naming the missing field and the exact route.
    if not packet.complete:
        route, field_name = packet.missing[0]
        findings.append(RungFinding(
            rung=3, name=LADDER_RUNGS[2], passed=False,
            blocking_verdict=UNDEFINED_MISSING_PACKET_FIELD,
            detail=f"route {route} does not supply {field_name} "
                   f"({PACKET_FIELD_SYMBOLS[field_name]})"))
        return stop(UNDEFINED_MISSING_PACKET_FIELD)
    findings.append(RungFinding(
        rung=3, name=LADDER_RUNGS[2], passed=True, blocking_verdict=None,
        detail="every declared route supplies s, alpha, beta and chi (Def 11.3)"))

    # rung 4 — direction. A noninvertible distributive cell gives only lax normalization.
    if not coherence.all_invertible:
        findings.append(RungFinding(
            rung=4, name=LADDER_RUNGS[3], passed=False, blocking_verdict=LAX_NORMALIZATION_ONLY,
            detail="position cell(s) "
                   + ", ".join(str(p) for p in coherence.noninvertible_positions)
                   + " are not invertible: the same rewrite orientation may still give a canonical "
                     "LAX normalizer, but arbitrary orders are not equivalent"))
        return stop(LAX_NORMALIZATION_ONLY)
    findings.append(RungFinding(
        rung=4, name=LADDER_RUNGS[3], passed=True, blocking_verdict=None,
        detail="every declared distributive cell is invertible (Def 7.1 (7.2))"))

    # rung 5 — volume coherence.
    holonomy = holonomy_census(names, coherence)
    report_holder["holonomy"] = holonomy
    if not holonomy.flat:
        findings.append(RungFinding(
            rung=5, name=LADDER_RUNGS[4], passed=False, blocking_verdict=CURVATURE_RETAINING,
            detail=f"{holonomy.distinct_composites} distinct path composites on the decreasing "
                   f"word: the family lies in the curvature-retaining branch"))
        return stop(CURVATURE_RETAINING)
    findings.append(RungFinding(
        rung=5, name=LADDER_RUNGS[4], passed=True, blocking_verdict=None,
        detail=("no kji peak exists below three directions: the obligation is VACUOUS"
                if holonomy.vacuous else
                "every normalization path of the decreasing word composes to one cell")))

    # rung 6 — weak coherence.
    if coherence.missing_obligations:
        findings.append(RungFinding(
            rung=6, name=LADDER_RUNGS[5], passed=False, blocking_verdict=WEAK_LIFT_BLOCKED,
            detail="undischarged in the weak doctrine: "
                   + ", ".join(coherence.missing_obligations)))
        return stop(WEAK_LIFT_BLOCKED)
    findings.append(RungFinding(
        rung=6, name=LADDER_RUNGS[5], passed=True, blocking_verdict=None,
        detail=("the strict doctrine derives its action pentagon from coherent normalization "
                "(Remark 7.2)" if coherence.doctrine == DOCTRINE_STRICT else
                "every weak obligation is declared discharged")))

    # rung 7 — the flat crystal.
    findings.append(RungFinding(
        rung=7, name=LADDER_RUNGS[6], passed=True, blocking_verdict=None,
        detail="the support-indexed coherent semilattice action exists"))
    return stop(FLAT_CRYSTAL)

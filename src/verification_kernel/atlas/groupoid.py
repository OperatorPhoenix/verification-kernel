"""atlas/groupoid.py — the X1 finite-groupoid engine

(the s66 wave-2 head: the missing engine the intake page's §1 names as X1, built to the demand of
the notes it unlocks. Charter DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §1 ("a finite groupoid
drawer — objects/arrows/pi_0/stabilizers/homotopy fixed points/weak quotient actions") and its
founding consumer [B-82] SQUARE_ROOT_MONODROMY_NONIDENTITY_PATH_EXTENSION_CONTROL.md, working-tree
digest 4a042769534758cc, dated 2026-07-26. Every note cited here is WORKING_DRAFT authority and
B-82's own §9 nonclaim 29 refuses theorem adoption in as many words; nothing here carries adoption
authority, and nonclaim 31 ("an executable certificate, build, gate, probe") is a statement about
what the NOTE claims, not a prohibition on this drawer — the intake page is the build authority.)

AN ENGINE IS JUDGED BY ITS CONSUMERS. This module is deliberately not a general category-theory
library. Every public surface below is here because a specific blocked note needs it, and each is
named with that note. Nothing is built "while we are in here"; the intake page's §7/§8 rows are the
demand picture and the following table is the whole of it:

  SURFACE                          SERVES (intake row)
  FiniteGroupoid + groupoid(...)   every X1 row: A-9, A-15, A-22, B-50, B-71, B-72, B-76, B-82
  components (pi_0)                B-82 §8.1 (|pi_0 Ext| = 2); A-22 (component/gauge)
  vertex_group (isotropy)          B-82 (0.7)/(2.12) trivial isotropy; A-22 (orbit/stabilizer)
  inertia_groups/inertia_groupoid  B-72 ("nontrivial complete-packet inertia (C_2)"); A-22
  is_discrete                      B-82 (2.8) Disc{1,tau}
  is_contractible                  B-82 (0.10)/(4.6)/(3.23) "≃ 1"; B-71 (forcedness=contractibility)
  discrete_groupoid / terminal     B-82 (0.5) Disc Hom(Z,C_2); (0.10) the terminal groupoid 1
  codiscrete_groupoid              B-71's contractible controls; the GREEN twin of discrete
  deloop (BG)                      B-72 (the global lift groupoid BC_2); B-82's target shape
  disjoint_union                   B-82 (0.11)/(4.8) the represented total 1 ⊔ 1
  skeleton / is_equivalent         B-82's "≃" throughout; A-15 (behavioral quotienting)
  FiniteGroup + cyclic_group       B-82 Prop 1.1 (Aut = C_2); §7.5's C_4 ↠ C_2
  symmetric_group                  A-22's orbit/stabilizer needs unequal orbits; the falsifier for
                                     groups_isomorphic (S_3 vs C_6, same order, not isomorphic)
  empty_groupoid / is_empty        B-82 (3.23) ActExt over the trivial component is EMPTY
  is_group_homomorphism            B-82 §7.5 (the projection C_4 -> C_2 must BE a hom)
  GroupPresentation + homomorphisms  B-82 Thm 2.1 (Hom(Z,C_2)); §7.5 (Hom(C_2,-) vs Hom(Z,-)); A-9
  GroupoidAction + orbits/stabilizer  A-22 (component/gauge as orbit/stabilizer)
  weak_quotient                    B-50 ("weak quotient action"); intake §1 names it
  homotopy_fixed_points            A-9/B-50/B-76 SINGLE-STEP only -- see THE A-9 BOUNDARY below
  residual_action_strictness       B-50 ("weak quotient action"); the measurement behind that word
  CechDatum + holonomy             B-82 §5 (formed and effective descent); A-9 (Cech descent for
                                     finite groupoid local systems)

THE ONE HONESTY POINT THAT SHAPES THE WHOLE BUILD. B-82's extension classifier is indexed by
B(Z), and B(Z) IS NOT A FINITE GROUPOID. The note is explicit (§2.1): its presented category
"contains every finite word gamma^n, but no infinite composite" — countably many arrows. A finite
groupoid type that accepted it would be lying. So presentations are a SEPARATE TYPE from finite
groupoids, `GroupPresentation` is never a `FiniteGroupoid`, and the bridge between them is:

    Hom(pi, G) is a FINITE set whenever the TARGET group G is finite,
    because a homomorphism is determined by the images of finitely many generators.

That is the entire mechanism behind Theorem 2.1, and `homomorphisms` computes it by exhaustive
enumeration over |G|^{n_generators} assignments filtered by the declared relations. The source may
be infinite; the search never is. Any future surface that wants to treat B(Z) as an object rather
than a presentation owes a new type, not a widened one.

THE A-9 BOUNDARY, MEASURED RATHER THAN ASSUMED. A-9's content is the iterated law
(E^hH)^hQ ≃ E^hG for H normal in G with Q = G/H, and B-50 calls the object Q acts on by a
deliberate name: a WEAK quotient action. This engine is strict, and the gate measures exactly what
that costs on the smallest case:

    G = C_4 acting TRIVIALLY on E = B(C_2), H = C_2, Q = C_4/C_2.
    E^hG      = Hom(C_4, C_2) // C_2  ->  pi_0 = 2.
    E^hH      = Hom(C_2, C_2) // C_2  ->  pi_0 = 2, isotropy C_2 at each object.
    The strict residual transport psi_h = g . phi_{g^{-1} h g} along coset representatives is
    the IDENTITY here, so Q acts trivially on E^hH, and
    (E^hH)^hQ = 2 components x Hom(C_2, C_2)  ->  pi_0 = 4.

    4 != 2. The strict construction does not satisfy the iterated law.

This is NOT a claim that A-9's theorem is false -- it is a theorem in the coherent setting, where
the Q-action on E^hH carries comparison 2-cells this engine has no type for. It is a claim about
THIS ENGINE: X1 as delivered pays A-9's single-step homotopy fixed points and does NOT pay its
iterated law, and the gap is exactly the weak-action layer. The intake page's §1 was right to name
weak quotient actions as part of X1; they are the part still owed. Note also what the measurement
did NOT find: across every plant searched here -- including a nonabelian S_3 acting on B(C_3) by
conjugation -- the residual transport came back STRICT, so no small plant yet FORCES the weak type
on strictness grounds alone. The iterated law forces it; strictness does not.

THE DECLARED REDUCT (§7.69's instantiation-clause discipline — the notes quantify over selected
doctrines, semialgebraic sites, packet 2-categories and homotopy fibers; the executable works on a
strictly smaller declared object, and no statement in any of them licenses the restriction, so the
clause is declared here and owed upstream):

  "On finite groupoids presented by an explicit finite object set, arrow set, source/target,
   identity, inverse and composition table, with finite groups presented by an explicit
   multiplication table, with source fundamental data presented as a finite group presentation, and
   with strict actions of finite groups, the reads pi_0, isotropy, inertia, orbit/stabilizer, weak
   quotient, homotopy fixed points, equivalence classification, Hom(pi, G), and Cech 1-cocycle
   holonomy are exact finite computations, and every verdict is decided by exhaustive enumeration."

WHAT THE ENGINE DOES NOT DO, stated where a reader will trip over it (see NONCLAIMS for the full
list). It has no 2-categorical layer: `is_equivalent` is the CLASSIFICATION of finite groupoids up
to equivalence (matching pi_0 with isomorphic isotropy), not a constructed equivalence functor. It
has no weak/pseudo actions: `GroupoidAction` is STRICT, validated as such, and the residual action
on a homotopy fixed-point groupoid — the thing B-50 calls a "weak quotient action" — is measured
for strictness rather than assumed (see `residual_action_strictness`). And it computes no packet
doctrine: B-82's packet P_Omega, its four cells and their cross-laws live in the GATE as the
founding consumer's plant, because they are that note's data and not the engine's.

DISPOSITION DISCIPLINE (§7.72's ladder, kept separate by construction):
  SEMANTIC   — the descent verdicts FORMED / UNFORMED_COCYCLE (the note's own `UNFORMED(...)`
               shape, §7.6), and the strictness verdicts STRICT / WEAK_ONLY. Values in this
               drawer's codomain, never exceptions. A declared Cech datum that fails its cocycle
               condition is a mathematical state of well-formed input, not malformed input.
  META-LEVEL — malformed presentations are declined through the exception channel as typed
               `AtlasRefusal` leaves with registered `GROUPOID_*` codes.
  INTEGRITY  — the theorem invariants this drawer asserts about its OWN output raise
               `GroupoidIntegrityError` (a RuntimeError, outside the ValueError tree): every
               CONSTRUCTED groupoid is re-validated against the axioms from scratch (the fan
               identity at this drawer's grain — a construction that does not land in its own
               codomain is the instrument reading wrong), pi_0 partitions the objects, the
               orbit-stabilizer product |O|*|S| = |G| holds exactly, every homotopy fixed point
               satisfies its cocycle at every pair recomputed, and a skeleton is equivalent to
               what it skeletonizes.

Every guard is an EXPLICIT raise; nothing rides `assert`, so the taxonomy is identical under
`python -O` (§4 ruling 5). Every load-bearing guard is a PARAMETERIZED FUNCTION of its inputs
(napkin 20c's callable-guard clause, §7.82) so a gate can feed it poison. Exception messages are
ASCII; Unicode mathematics lives in docstrings only. Exact arithmetic only — this drawer is
entirely combinatorial: ints, tuples and frozensets, no floats and no rationals anywhere.

NONCLAIMS. Beyond B-82's own §9 list (33 items, none of which this drawer contradicts), the
declared reduct adds these, each of which a consumer could otherwise reasonably assume:
  - NO 2-CATEGORY. There is no layer of natural transformations between functors, no pseudofunctor,
    no bicategory, and no homotopy fiber in the 2-categorical sense. B-82's Ext^h_j is defined as
    hofib(j^*) in a locally discrete doctrine and this drawer reproduces its VALUE (Disc Hom(Z,C_2))
    by Theorem 2.1's own identification, not by constructing a homotopy fiber.
  - NO WEAK ACTIONS, AND THEREFORE NO ITERATED LAW. Actions are strict. B-50's weak quotient
    action is NOT implemented; what is implemented is the strict action groupoid and a MEASUREMENT
    of whether a residual quotient action is strict. A-9's (E^hH)^hQ ≃ E^hG is consequently NOT
    claimed, NOT computed, and measured to FAIL under the strict construction -- see THE A-9
    BOUNDARY above. A consumer who needs it needs the weak-action type, which this drawer declines
    to invent speculatively ahead of the note that will pin its shape.
  - NO GROUP CLASSIFICATION AT SCALE. `groups_isomorphic` is a brute-force bijection search with a
    declared budget and a typed refusal above it. It is correct, not clever, and it is not a
    substitute for an isomorphism-testing algorithm.
  - NO INFINITE GROUPOIDS, and no presented groupoid as an object. See the honesty point above.
  - NO COHOMOLOGY BEYOND DEGREE ONE. `homotopy_fixed_points` of a delooping computes what is
    classically H^1(G; A) as its pi_0, and this drawer says so descriptively; it does not implement
    group cohomology, does not compute H^2, and is not the X2 engine the intake page names.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import permutations, product
from typing import Any, Dict, FrozenSet, Iterable, List, Mapping, Optional, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- typed conventions (§7.74: a convention rides as a field of the object it governs) ----------

COMPOSITION_ORDER = "g_after_f"
# `compose[(g, f)]` is g . f -- the arrow f: x -> y followed by g: y -> z. Stated as a module
# constant and carried as a FiniteGroupoid field because the opposite convention is equally common
# and a silent disagreement would make associativity checks pass while every composite ran backwards.

# ---- the SEMANTIC rung: values in this drawer's codomain, never exceptions ----------------------

FORMED = "FORMED"
# a declared Cech datum satisfies its cocycle condition on every declared triple overlap.
UNFORMED_COCYCLE = "UNFORMED_COCYCLE"
# it does not. B-82 §7.6 writes exactly this shape -- `UNFORMED(PACKET_CROSS_LAW)` -- for the
# matched RED in which four independent cellwise isomorphisms fail to assemble into one.
DESCENT_VERDICTS: Tuple[str, ...] = (FORMED, UNFORMED_COCYCLE)

STRICT = "STRICT"
# a candidate action satisfies (gh) . x = g . (h . x) on the nose, at every element and object.
WEAK_ONLY = "WEAK_ONLY"
# it does not, though each element still acts by a functor. This is the disposition B-50's "weak
# quotient action" names, and it is a VALUE because it is a property of well-formed declared data.
NO_FIXED_POINTS = "NO_FIXED_POINTS"
# there is nothing to act on: the homotopy fixed-point groupoid is empty, so both strictness and
# weakness hold for want of an object. Named rather than folded into STRICT, because a strictness
# claim read off an empty groupoid is exactly the vacuous positive SS7.80 exists to prevent.
STRICTNESS_VERDICTS: Tuple[str, ...] = (STRICT, WEAK_ONLY, NO_FIXED_POINTS)

# §7.86's by-name roster: the accepted reads, declared as a constant, refused at entry otherwise.
INVARIANT_NAMES: Tuple[str, ...] = (
    "n_objects", "n_arrows", "n_components", "isotropy_orders", "is_discrete", "is_contractible")


# ---- the META-LEVEL rung: malformed presentations, declined -------------------------------------

class EmptyGroupoidRefusal(EmptyPresentationRefusal):
    """A declared groupoid, group, presentation, or action is empty. §7.80's inhabitation at this
    drawer's grain, and the reason is sharp: `is_discrete`, `is_contractible` and every
    isotropy-triviality verdict are universally quantified over objects or arrows, so on an empty
    groupoid each comes back POSITIVE for want of a counterexample. A consumer reading
    `is_contractible=True` off a groupoid with no objects has read the empty quantifier, not a
    contractible object -- and the terminal groupoid 1, which B-82 compares against throughout,
    has ONE object, not none."""
    code = "GROUPOID_EMPTY_PRESENTATION"


class GroupoidShapeRefusal(AtlasRefusal):
    """The declared groupoid does not hold together as a directed graph with identities: a repeated
    or unhashable object or arrow, a source/target landing outside the object set, an object with
    no declared identity or with more than one, or an identity whose source and target are not its
    own object. Checked before any composition law is read, so a malformed graph is refused as a
    malformed graph rather than surfacing as a KeyError inside associativity."""
    code = "GROUPOID_SHAPE"


class CompositionRefusal(AtlasRefusal):
    """The declared composition table is not a groupoid composition: it is missing a composable
    pair, defines a non-composable one, lands on an arrow with the wrong source or target, fails
    associativity, or fails a unit law. Composability is `target(f) == source(g)` for the entry
    `(g, f)`, per the COMPOSITION_ORDER convention -- a table written to the opposite convention
    typically fails HERE, with the offending triple named, rather than computing silently."""
    code = "GROUPOID_COMPOSITION"


class InverseRefusal(AtlasRefusal):
    """The declared inverse is missing an arrow, or an arrow's declared inverse does not satisfy
    both g . g^{-1} = id and g^{-1} . g = id. This is the whole difference between a category and a
    groupoid, so it is checked rather than assumed: every read below (pi_0 as connected components
    of an UNDIRECTED reachability, isotropy as a GROUP, orbit-stabilizer) is false in a category
    that merely looks invertible."""
    code = "GROUPOID_INVERSE"


class GroupRefusal(AtlasRefusal):
    """The declared finite group is malformed: a repeated or unhashable element, a multiplication
    table that is partial or lands outside the carrier, a unit that is not two-sided, a missing or
    wrong inverse, or a failure of associativity."""
    code = "GROUPOID_GROUP"


class PresentationRefusal(AtlasRefusal):
    """The declared group presentation is malformed: a repeated or unhashable generator, a relation
    that is not a word over the declared generators, or a letter with a zero exponent. A relation
    is a WORD required to equal the identity; an empty relation word is admitted (it is the trivial
    relation) but a letter naming an undeclared generator is not, because the enumeration below
    would then silently ignore it and return too many homomorphisms."""
    code = "GROUPOID_PRESENTATION"


class ActionRefusal(AtlasRefusal):
    """The declared action is malformed: it is partial on the group or on the groupoid, an element
    does not act by a FUNCTOR (source, target, identity or composition is not preserved), the unit
    does not act as the identity, or the action is not STRICT. Strictness is refused rather than
    tolerated because every read that consumes an action -- orbits, stabilizers, the weak quotient,
    homotopy fixed points -- is stated for strict actions; a weak action needs a different type and
    this drawer does not have one. Use `residual_action_strictness` to MEASURE a candidate before
    declaring it."""
    code = "GROUPOID_ACTION"


class CechRefusal(AtlasRefusal):
    """The declared Cech datum is malformed: an overlap naming a chart outside the declared roster,
    a transition outside the declared structure group, a missing transition, or a holonomy loop
    whose consecutive overlaps do not meet at a shared chart. The COCYCLE CONDITION is NOT refused
    here -- a datum that fails it is well-formed input with a mathematical property, and comes back
    as the UNFORMED_COCYCLE verdict (§7.6's own shape)."""
    code = "GROUPOID_CECH"


class ObjectRefusal(AtlasRefusal):
    """A read named an object, arrow, or group element the declared structure does not contain.
    Refused at entry with the roster size rather than returning an empty isotropy group or an empty
    orbit, either of which is a meaningful VALUE that a typo must never be able to forge."""
    code = "GROUPOID_OBJECT"


class SearchBudgetRefusal(AtlasRefusal):
    """An exhaustive search exceeded its declared budget (§7.83 at the cardinality that selects the
    computation). Three searches here are exponential by nature -- homomorphism enumeration over
    |G|^{n_generators}, homotopy fixed points over the product of hom-set sizes across the group,
    and group isomorphism over |G|! bijections -- and each refuses ABOVE its budget rather than
    running for an unbounded time and rather than silently truncating. A truncated exhaustive
    search is the worst of all outcomes: it returns a POSITIVE verdict ("no such object exists")
    that it did not earn. Raise the budget deliberately."""
    code = "GROUPOID_SEARCH_BUDGET"


class RosterNameRefusal(AtlasRefusal):
    """A by-name invariant lookup asked for a name outside INVARIANT_NAMES (§7.86). The required
    subset is a module constant and the refusal fires at entry, returning the roster."""
    code = "GROUPOID_ROSTER_NAME"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime ----------------

class GroupoidIntegrityError(AtlasIntegrityError):
    """A theorem invariant about THIS drawer's own output failed on well-formed input (§7.75): a
    CONSTRUCTED groupoid (a delooping, a disjoint union, a weak quotient, a homotopy fixed-point
    groupoid, an inertia groupoid, a skeleton) did not itself satisfy the groupoid axioms; pi_0 did
    not partition the object set; the orbit-stabilizer product |O| * |S| = |G| failed as an exact
    integer identity; a returned homotopy fixed point did not satisfy its cocycle condition at some
    pair when recomputed; or a skeleton was not equivalent to what it skeletonized. Every one of
    these is an identity about output this drawer built itself, so a breach is the instrument
    reading wrong -- not a property of the caller's declaration."""
    code = "GROUPOID_INTEGRITY"


# ---- finite groups ------------------------------------------------------------------------------

@dataclass(frozen=True)
class FiniteGroup:
    """A finite group by explicit multiplication table.

      elements   the carrier, in a declared order (a set, no repeats)
      multiply   (a, b) -> a*b, total on elements x elements
      unit       the two-sided identity
      invert     a -> a^{-1}, total

    Build with `finite_group(...)` or `cyclic_group(n)`; do not hand-construct, or the axioms are
    unvalidated. `order` is |G|, which the orbit-stabilizer identity consumes as an exact integer."""
    elements: Tuple[Any, ...]
    multiply: Mapping[Tuple[Any, Any], Any]
    unit: Any
    invert: Mapping[Any, Any]

    @property
    def order(self) -> int:
        return len(self.elements)

    def product(self, a: Any, b: Any) -> Any:
        if (a, b) not in self.multiply:
            raise ObjectRefusal("a group product named an element outside the declared carrier",
                                pair=(a, b), order=self.order)
        return self.multiply[(a, b)]

    def is_abelian(self) -> bool:
        return all(self.multiply[(a, b)] == self.multiply[(b, a)]
                   for a in self.elements for b in self.elements)

    def element_order(self, a: Any) -> int:
        """The multiplicative order of one element -- B-82 §7.5 turns on exactly this number: the
        control's automorphism `a` has a^2 != 1, so it generates C_4 and not C_2."""
        if a not in self.elements:
            raise ObjectRefusal("an order read named an element outside the declared carrier",
                                element=a, order=self.order)
        n, current = 1, a
        while current != self.unit:
            current = self.multiply[(current, a)]
            n += 1
        return n


def finite_group(elements: Iterable[Any], multiply: Mapping[Tuple[Any, Any], Any],
                 unit: Any, invert: Optional[Mapping[Any, Any]] = None) -> FiniteGroup:
    """Build and VALIDATE a finite group. `invert` may be omitted and is then derived by search --
    derivation is safe here because the derived map is validated exactly like a declared one."""
    carrier = tuple(elements)
    _require_carrier(carrier, "group elements")
    carrier_set = set(carrier)
    if unit not in carrier_set:
        raise GroupRefusal("the declared unit is not an element of the carrier", order=len(carrier))
    for a in carrier:
        for b in carrier:
            if (a, b) not in multiply:
                raise GroupRefusal("the multiplication table is partial", pair=(a, b),
                                   order=len(carrier))
            if multiply[(a, b)] not in carrier_set:
                raise GroupRefusal("a product lands outside the declared carrier", pair=(a, b),
                                   value=multiply[(a, b)])
    for a in carrier:
        if multiply[(unit, a)] != a or multiply[(a, unit)] != a:
            raise GroupRefusal("the declared unit is not two-sided", element=a)
    for a in carrier:
        for b in carrier:
            for c in carrier:
                if multiply[(multiply[(a, b)], c)] != multiply[(a, multiply[(b, c)])]:
                    raise GroupRefusal("the multiplication table is not associative",
                                       triple=(a, b, c))
    if invert is None:
        derived: Dict[Any, Any] = {}
        for a in carrier:
            found = [b for b in carrier if multiply[(a, b)] == unit and multiply[(b, a)] == unit]
            if not found:
                raise GroupRefusal("an element has no two-sided inverse in the declared table",
                                   element=a)
            derived[a] = found[0]
        invert = derived
    for a in carrier:
        if a not in invert:
            raise GroupRefusal("the inverse map is partial", element=a)
        b = invert[a]
        if b not in carrier_set or multiply[(a, b)] != unit or multiply[(b, a)] != unit:
            raise GroupRefusal("a declared inverse is not two-sided", element=a, declared=b)
    return FiniteGroup(elements=carrier, multiply=dict(multiply), unit=unit,
                       invert=dict(invert))


def cyclic_group(n: int, *, label: str = "c") -> FiniteGroup:
    """C_n on the residues 0..n-1 under addition. B-82 needs C_2 (Prop 1.1's exact automorphism
    group) and C_4 (§7.5's minimal source control, where a^2 != 1)."""
    if isinstance(n, bool) or not isinstance(n, int) or n < 1:
        raise GroupRefusal("a cyclic group needs a positive order", requested=n)
    elements = tuple(f"{label}{i}" for i in range(n))
    index = {name: i for i, name in enumerate(elements)}
    multiply = {(a, b): elements[(index[a] + index[b]) % n] for a in elements for b in elements}
    return finite_group(elements, multiply, elements[0],
                        {a: elements[(-index[a]) % n] for a in elements})


def symmetric_group(n: int) -> FiniteGroup:
    """S_n on the permutations of 0..n-1, written as image tuples and composed as functions
    (s*t)(i) = s(t(i)), matching COMPOSITION_ORDER.

    Here because the cyclic groups cannot witness what several consumers need: A-22's
    orbit/stabilizer law is only informative on a group with unequal orbits (S_3 on 3 points has
    orbit 3 and stabilizer 2), `groups_isomorphic` needs a same-order NON-isomorphic pair to be
    falsifiable at all (S_3 against C_6), and the residual quotient action of B-50 cannot be
    weak while every group in sight is abelian."""
    if isinstance(n, bool) or not isinstance(n, int) or n < 1:
        raise GroupRefusal("a symmetric group needs a positive degree", requested=n)
    elements = tuple(permutations(range(n)))
    multiply = {(s, t): tuple(s[t[i]] for i in range(n)) for s in elements for t in elements}
    unit = tuple(range(n))
    invert = {s: tuple(sorted(range(n), key=lambda i: s[i])) for s in elements}
    return finite_group(elements, multiply, unit, invert)


def is_group_homomorphism(mapping: Mapping[Any, Any], source: FiniteGroup,
                          target: FiniteGroup) -> bool:
    """Is `mapping` a group homomorphism source -> target? B-82 §7.5's projection C_4 ↠ C_2 must
    BE one for the control to say anything, so it is checked rather than asserted in prose."""
    if any(a not in mapping for a in source.elements):
        return False
    if any(mapping[a] not in set(target.elements) for a in source.elements):
        return False
    if mapping[source.unit] != target.unit:
        return False
    return all(mapping[source.multiply[(a, b)]] == target.multiply[(mapping[a], mapping[b])]
               for a in source.elements for b in source.elements)


def groups_isomorphic(left: FiniteGroup, right: FiniteGroup, *, budget: int = 5040) -> bool:
    """Brute-force isomorphism test by bijection search (§7.83: the |G|! search refuses above its
    declared budget rather than truncating). Correct, not clever -- and deliberately not a general
    isomorphism algorithm; see the module NONCLAIMS."""
    if left.order != right.order:
        return False
    _require_budget(_factorial(left.order), budget, "group isomorphism bijections")
    for image in permutations(right.elements):
        candidate = dict(zip(left.elements, image))
        if is_group_homomorphism(candidate, left, right):
            return True
    return False


def _factorial(n: int) -> int:
    out = 1
    for k in range(2, n + 1):
        out *= k
    return out


# ---- finite groupoids ---------------------------------------------------------------------------

@dataclass(frozen=True)
class FiniteGroupoid:
    """A finite groupoid by explicit tables.

      objects           the object set, in a declared order
      arrows            the arrow set, in a declared order
      source, target    arrow -> object, total
      identity          object -> its identity arrow
      inverse           arrow -> its inverse
      compose           (g, f) -> g . f, total on composable pairs
      composition_order the COMPOSITION_ORDER convention this table is written to (§7.74)

    Build with `groupoid(...)` or one of the constructors (`discrete_groupoid`,
    `codiscrete_groupoid`, `deloop`, `disjoint_union`, `weak_quotient`, `homotopy_fixed_points`,
    `inertia_groupoid`, `skeleton`); do not hand-construct, or the axioms are unvalidated.

    NOT a presented groupoid. B(Z) is not expressible here and must not be forced in -- see the
    module docstring's honesty point. Use `GroupPresentation` for a source with infinitely many
    arrows."""
    objects: Tuple[Any, ...]
    arrows: Tuple[Any, ...]
    source: Mapping[Any, Any]
    target: Mapping[Any, Any]
    identity: Mapping[Any, Any]
    inverse: Mapping[Any, Any]
    compose: Mapping[Tuple[Any, Any], Any]
    composition_order: str = COMPOSITION_ORDER

    def hom(self, x: Any, y: Any) -> Tuple[Any, ...]:
        """The arrows x -> y, in declared arrow order."""
        _require_object(self, x)
        _require_object(self, y)
        return tuple(a for a in self.arrows if self.source[a] == x and self.target[a] == y)

    def loops(self, x: Any) -> Tuple[Any, ...]:
        """The arrows x -> x: the underlying set of the isotropy group at x."""
        return self.hom(x, x)


def groupoid(objects: Iterable[Any], arrows: Iterable[Any],
             source: Mapping[Any, Any], target: Mapping[Any, Any],
             identity: Mapping[Any, Any], inverse: Mapping[Any, Any],
             compose: Mapping[Tuple[Any, Any], Any]) -> FiniteGroupoid:
    """Build and VALIDATE a finite groupoid: the graph shape, the identities, the composition table
    (totality on composable pairs, closure, associativity, unit laws), and the inverses.

    Deliberately the GENERAL surface, so a gate can feed it an adversary: a table that is
    associative but has a wrong inverse, or unital but non-associative, is EXPRESSIBLE here. A
    builder that could only produce valid groupoids could not be trusted to detect an invalid one.

    REFUSES THE EMPTY GROUPOID, because this is the DECLARATION path: a caller presenting no
    objects and asking for verdicts gets §7.80's answer. The empty groupoid is nonetheless a real
    value that CONSTRUCTIONS produce -- B-82's (3.23) is literally one -- and `empty_groupoid()`
    builds it. The split is deliberate: nothing declared, refused; something computed, reported."""
    obj = tuple(objects)
    arr = tuple(arrows)
    _require_carrier(obj, "groupoid objects")
    return _assemble(obj, arr, source, target, identity, inverse, compose)


def _assemble(obj: Tuple[Any, ...], arr: Tuple[Any, ...],
              source: Mapping[Any, Any], target: Mapping[Any, Any],
              identity: Mapping[Any, Any], inverse: Mapping[Any, Any],
              compose: Mapping[Tuple[Any, Any], Any]) -> FiniteGroupoid:
    """Every groupoid axiom, checked, WITHOUT the inhabitation guard. Shared by the declaration
    path (`groupoid`, which adds inhabitation) and the construction path (`_constructed`, which
    permits the empty groupoid as an output value)."""
    _require_distinct(obj, "groupoid objects")
    _require_distinct(arr, "groupoid arrows")
    obj_set, arr_set = set(obj), set(arr)

    for a in arr:
        for role, table in (("source", source), ("target", target)):
            if a not in table:
                raise GroupoidShapeRefusal(f"the {role} map is partial", arrow=a, role=role)
            if table[a] not in obj_set:
                raise GroupoidShapeRefusal(f"an arrow's {role} is not a declared object",
                                           arrow=a, role=role, value=table[a])
    for x in obj:
        if x not in identity:
            raise GroupoidShapeRefusal("an object has no declared identity arrow", object_name=x)
        e = identity[x]
        if e not in arr_set:
            raise GroupoidShapeRefusal("a declared identity is not a declared arrow",
                                       object_name=x, value=e)
        if source[e] != x or target[e] != x:
            raise GroupoidShapeRefusal("a declared identity is not an endo-arrow at its object",
                                       object_name=x, arrow=e)
    if len({identity[x] for x in obj}) != len(obj):
        raise GroupoidShapeRefusal("two objects share one identity arrow", n_objects=len(obj))

    composable = {(g, f) for f in arr for g in arr if target[f] == source[g]}
    declared = set(compose)
    missing, extra = composable - declared, declared - composable
    if missing:
        raise CompositionRefusal(
            "the composition table is missing a composable pair; composability is "
            "target(f) == source(g) for the entry (g, f), per the COMPOSITION_ORDER convention",
            n_missing=len(missing), sample=tuple(sorted(missing, key=repr))[:3])
    if extra:
        raise CompositionRefusal(
            "the composition table defines a NON-composable pair; a table written to the opposite "
            "composition convention typically fails here",
            n_extra=len(extra), sample=tuple(sorted(extra, key=repr))[:3])
    for (g, f), h in compose.items():
        if h not in arr_set:
            raise CompositionRefusal("a composite is not a declared arrow", pair=(g, f), value=h)
        if source[h] != source[f] or target[h] != target[g]:
            raise CompositionRefusal(
                "a composite has the wrong source or target; g . f must run source(f) -> target(g)",
                pair=(g, f), value=h,
                expected=(source[f], target[g]), actual=(source[h], target[h]))
    for f in arr:
        if compose[(identity[target[f]], f)] != f or compose[(f, identity[source[f]])] != f:
            raise CompositionRefusal("a unit law fails at an arrow", arrow=f)
    for f in arr:
        for g in arr:
            if target[f] != source[g]:
                continue
            for h in arr:
                if target[g] != source[h]:
                    continue
                if compose[(h, compose[(g, f)])] != compose[(compose[(h, g)], f)]:
                    raise CompositionRefusal("the composition table is not associative",
                                             triple=(h, g, f))
    for f in arr:
        if f not in inverse:
            raise InverseRefusal("the inverse map is partial", arrow=f)
        i = inverse[f]
        if i not in arr_set:
            raise InverseRefusal("a declared inverse is not a declared arrow", arrow=f, value=i)
        if source[i] != target[f] or target[i] != source[f]:
            raise InverseRefusal("a declared inverse runs the wrong way", arrow=f, value=i)
        if compose[(f, i)] != identity[target[f]] or compose[(i, f)] != identity[source[f]]:
            raise InverseRefusal(
                "a declared inverse is not two-sided; this is the whole difference between a "
                "category and a groupoid, and every read below is false without it", arrow=f)
    return FiniteGroupoid(objects=obj, arrows=arr, source=dict(source), target=dict(target),
                          identity=dict(identity), inverse=dict(inverse), compose=dict(compose),
                          composition_order=COMPOSITION_ORDER)


# ---- constructors -------------------------------------------------------------------------------

def discrete_groupoid(objects: Iterable[Any]) -> FiniteGroupoid:
    """Disc(S): the objects with their identities and nothing else. B-82's classifier is exactly
    this shape -- (0.5) Disc Hom(Z, C_2) and (2.8) Disc{1, tau} -- and its content is that the
    classifier has NO isotropy, which is (0.7)/(2.12)."""
    obj = tuple(objects)
    _require_carrier(obj, "discrete groupoid objects")
    identity = {x: ("id", x) for x in obj}
    arr = tuple(identity[x] for x in obj)
    return _constructed(
        obj, arr, {identity[x]: x for x in obj}, {identity[x]: x for x in obj},
        identity, {identity[x]: identity[x] for x in obj},
        {(identity[x], identity[x]): identity[x] for x in obj})


def empty_groupoid() -> FiniteGroupoid:
    """The empty groupoid: no objects, no arrows.

    A LEGITIMATE VALUE, not a degenerate input. B-82's (3.23) reads
    `ActExt(q; P^triv) = empty` and its §10 boundary table lists "actual recognition over 1" as
    exactly this -- the formed nonexistence result that carries the control's whole point, that
    abstract completion does not imply recognition by a specified actual family. An engine that
    refused to represent it could not state B-82's own conclusion.

    It is nonetheless never DECLARABLE through `groupoid(...)`, which refuses an empty object set
    (§7.80). The asymmetry is the point: nothing presented is a malformed presentation, while
    nothing computed is a result. Read it with `is_empty`; `is_discrete` refuses on it, because
    that verdict alone would come back vacuously True."""
    return _constructed((), (), {}, {}, {}, {}, {})


def is_empty(gpd: FiniteGroupoid) -> bool:
    """No objects. The total, always-safe read -- and the one B-82's (3.23) empty half needs."""
    return not gpd.objects


def terminal_groupoid() -> FiniteGroupoid:
    """The terminal groupoid 1: one object, one arrow. This is what B-82's "≃ 1" compares against
    throughout -- (0.10), (4.6), (4.11), and the contractible half of (3.23)."""
    return discrete_groupoid(("*",))


def codiscrete_groupoid(objects: Iterable[Any]) -> FiniteGroupoid:
    """The indiscrete groupoid on a set: EXACTLY ONE arrow between every ordered pair of objects.
    Connected with trivial isotropy, hence contractible for any nonempty object set -- the GREEN
    twin of `discrete_groupoid`, and the shape B-71's "coherent forcedness = contractibility"
    controls take. Note the pair: on the same object set, discrete and codiscrete agree on object
    count and disagree on every homotopy invariant."""
    obj = tuple(objects)
    _require_carrier(obj, "codiscrete groupoid objects")
    arr = tuple((x, y) for x in obj for y in obj)          # (x, y) is the unique arrow x -> y
    return _constructed(
        obj, arr, {(x, y): x for x, y in arr}, {(x, y): y for x, y in arr},
        {x: (x, x) for x in obj}, {(x, y): (y, x) for x, y in arr},
        {((y, z), (x, y)): (x, z) for x in obj for y in obj for z in obj})


def deloop(group: FiniteGroup) -> FiniteGroupoid:
    """BG: one object, arrows the group elements, composition the group law. B-72's global lift
    groupoid is BC_2, and B-82's automorphism object Aut(P_Omega) = C_2 becomes B(C_2) whenever it
    is used as a target rather than as a set."""
    star = ("*", "B")
    arr = tuple(("g", a) for a in group.elements)
    return _constructed(
        (star,), arr, {a: star for a in arr}, {a: star for a in arr},
        {star: ("g", group.unit)}, {("g", a): ("g", group.invert[a]) for a in group.elements},
        {(("g", a), ("g", b)): ("g", group.multiply[(a, b)])
         for a in group.elements for b in group.elements})


def disjoint_union(*groupoids: FiniteGroupoid) -> FiniteGroupoid:
    """The coproduct, with objects and arrows tagged by summand index. B-82's (0.11)/(4.8) total is
    1 ⊔ 1: two contractible representation fibers integrated over a DISCRETE two-point classifier.
    Over a discrete base the Grothendieck total IS the disjoint union of the fibers, which is why
    this suffices there and would not for a base with arrows."""
    if not groupoids:
        raise EmptyGroupoidRefusal(
            "a disjoint union of NO summands is the empty groupoid, which has no objects and on "
            "which every quantified verdict is vacuously positive", n_summands=0)
    obj: List[Any] = []
    arr: List[Any] = []
    source: Dict[Any, Any] = {}
    target: Dict[Any, Any] = {}
    identity: Dict[Any, Any] = {}
    inverse: Dict[Any, Any] = {}
    compose: Dict[Tuple[Any, Any], Any] = {}
    for i, g in enumerate(groupoids):
        obj += [(i, x) for x in g.objects]
        arr += [(i, a) for a in g.arrows]
        source.update({(i, a): (i, g.source[a]) for a in g.arrows})
        target.update({(i, a): (i, g.target[a]) for a in g.arrows})
        identity.update({(i, x): (i, g.identity[x]) for x in g.objects})
        inverse.update({(i, a): (i, g.inverse[a]) for a in g.arrows})
        compose.update({((i, p), (i, q)): (i, r) for (p, q), r in g.compose.items()})
    return _constructed(tuple(obj), tuple(arr), source, target, identity, inverse, compose)


def _constructed(obj, arr, source, target, identity, inverse, compose) -> FiniteGroupoid:
    """Every constructor routes through here, and here re-validates the result from scratch against
    the groupoid axioms. This is the fan-identity pattern at this drawer's grain: a construction
    that does not land in its own codomain is the instrument reading wrong, so the failure is an
    INTEGRITY halt and not a refusal -- the caller declared nothing wrong.

    Permits the EMPTY groupoid, which `groupoid` refuses: a construction may legitimately produce
    nothing (B-82's (3.23) actual-recognition postfiber over the trivial component is empty), and
    refusing that would make the engine unable to express one of the note's own headline results."""
    try:
        return _assemble(tuple(obj), tuple(arr), source, target, identity, inverse, compose)
    except (GroupoidShapeRefusal, CompositionRefusal, InverseRefusal, EmptyGroupoidRefusal) as exc:
        raise GroupoidIntegrityError(
            "every groupoid this drawer CONSTRUCTS satisfies the groupoid axioms, re-validated "
            "from scratch against the same builder a caller's declaration goes through",
            "a constructed groupoid failed validation",
            failure_code=getattr(exc, "code", None), failure=str(exc)[:200],
            n_objects=len(tuple(obj)), n_arrows=len(tuple(arr))) from exc


# ---- the reads ----------------------------------------------------------------------------------

def components(gpd: FiniteGroupoid) -> Tuple[FrozenSet[Any], ...]:
    """pi_0: the connected components, as a partition of the object set. B-82 §8.1 turns on
    |pi_0 Ext| = 2 against |pi_0 Rep| = 1 -- "a failure of full-path forcedness need not be a
    failure of ordinary representability"."""
    parent = {x: x for x in gpd.objects}

    def find(x: Any) -> Any:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a in gpd.arrows:
        rx, ry = find(gpd.source[a]), find(gpd.target[a])
        if rx != ry:
            parent[rx] = ry
    grouped: Dict[Any, List[Any]] = {}
    for x in gpd.objects:
        grouped.setdefault(find(x), []).append(x)
    out = tuple(frozenset(v) for v in grouped.values())
    _require_partition(gpd.objects, out)
    return out


def vertex_group(gpd: FiniteGroupoid, obj: Any) -> FiniteGroup:
    """The isotropy (vertex, automorphism) group at one object. B-82's (0.7)/(2.12) is that BOTH
    extension components have trivial isotropy -- "multiple completion type, not one type with
    residual completion gauge" -- and that is a statement about this group at each of two objects.

    Returned as a validated FiniteGroup, so "the isotropy is C_2" becomes a checkable isomorphism
    rather than a cardinality."""
    _require_object(gpd, obj)
    loops = gpd.loops(obj)
    multiply = {(a, b): gpd.compose[(a, b)] for a in loops for b in loops}
    return finite_group(loops, multiply, gpd.identity[obj],
                        {a: gpd.inverse[a] for a in loops})


def inertia_groups(gpd: FiniteGroupoid) -> Dict[Any, FiniteGroup]:
    """The isotropy group at every object. B-72 reports "nontrivial complete-packet inertia (C_2)",
    which is this roster being nontrivial somewhere."""
    return {x: vertex_group(gpd, x) for x in gpd.objects}


def inertia_groupoid(gpd: FiniteGroupoid) -> FiniteGroupoid:
    """The inertia groupoid Lambda(X): objects are the LOOPS (x, a: x -> x), and an arrow
    (x, a) -> (y, b) is an arrow f: x -> y with f . a . f^{-1} = b.

    This is the object B-72 and A-22 mean by inertia, and it is not the same as `inertia_groups`:
    the roster records each isotropy group separately, while Lambda(X) also records how CONJUGATION
    along arrows identifies them. Its pi_0 is the set of conjugacy classes of loops in X."""
    obj = tuple((x, a) for x in gpd.objects for a in gpd.loops(x))
    obj_set = set(obj)
    arr: List[Any] = []
    for (x, a) in obj:
        for f in gpd.arrows:
            if gpd.source[f] != x:
                continue
            conj = gpd.compose[(gpd.compose[(f, a)], gpd.inverse[f])]
            if (gpd.target[f], conj) in obj_set:
                arr.append(((x, a), f, (gpd.target[f], conj)))
    source = {e: e[0] for e in arr}
    target = {e: e[2] for e in arr}
    identity = {o: (o, gpd.identity[o[0]], o) for o in obj}
    inverse = {e: (e[2], gpd.inverse[e[1]], e[0]) for e in arr}
    compose = {}
    for e2 in arr:
        for e1 in arr:
            if e1[2] == e2[0]:
                compose[(e2, e1)] = (e1[0], gpd.compose[(e2[1], e1[1])], e2[2])
    return _constructed(obj, tuple(arr), source, target, identity, inverse, compose)


def is_discrete(gpd: FiniteGroupoid) -> bool:
    """Every arrow is an identity. B-82's classifier is Disc{1, tau} (2.8): two objects, no
    nonidentity arrows, hence no gauge relating the two extension types.

    REFUSES ON THE EMPTY GROUPOID. This is the one read here whose quantifier is genuinely vacuous
    on nothing -- "every arrow is an identity" is True when there are no arrows -- so returning it
    would hand a consumer a positive verdict earned by absence (§7.80). `is_connected` and
    `is_contractible` need no such guard: both require EXACTLY ONE component, which the empty
    groupoid honestly fails."""
    if is_empty(gpd):
        raise EmptyGroupoidRefusal(
            "is_discrete is universally quantified over arrows, so on the empty groupoid it would "
            "return True for want of a counterexample; read is_empty instead", n_objects=0)
    return all(a == gpd.identity[gpd.source[a]] for a in gpd.arrows)


def is_connected(gpd: FiniteGroupoid) -> bool:
    """Exactly one component. Correctly False on the empty groupoid, which has none."""
    return len(components(gpd)) == 1


def is_contractible(gpd: FiniteGroupoid) -> bool:
    """Equivalent to the terminal groupoid 1: CONNECTED with TRIVIAL isotropy everywhere. This is
    the "≃ 1" of B-82 (0.10)/(4.6)/(4.11) and the contractible half of (3.23).

    Both halves are load-bearing and neither implies the other: a discrete two-object groupoid has
    trivial isotropy and is not contractible (that is B-82's classifier), while B(C_2) is connected
    and is not contractible (that is B-72's inertia). Correctly False on the empty groupoid --
    `is_connected` requires exactly one component, so no vacuity guard is needed here, and the
    empty/contractible pair is precisely B-82's (3.23)."""
    return is_connected(gpd) and all(len(gpd.loops(x)) == 1 for x in gpd.objects)


def skeleton(gpd: FiniteGroupoid) -> FiniteGroupoid:
    """One object per component, with its isotropy group; the full subgroupoid on a set of chosen
    representatives. Equivalent to the original, which is CHECKED here on the integrity rung rather
    than assumed."""
    reps = [min(block, key=repr) for block in components(gpd)]
    keep = set(reps)
    arr = tuple(a for a in gpd.arrows
                if gpd.source[a] in keep and gpd.target[a] in keep)
    arr_set = set(arr)
    out = _constructed(
        tuple(reps), arr,
        {a: gpd.source[a] for a in arr}, {a: gpd.target[a] for a in arr},
        {x: gpd.identity[x] for x in reps}, {a: gpd.inverse[a] for a in arr},
        {(g, f): gpd.compose[(g, f)] for (g, f) in gpd.compose
         if g in arr_set and f in arr_set})
    _require_skeleton_equivalence(_equivalence_invariant(gpd), _equivalence_invariant(out))
    return out


def _equivalence_invariant(gpd: FiniteGroupoid) -> Tuple[Tuple[int, int], ...]:
    """The complete equivalence invariant of a finite groupoid, in a comparable normal form: for
    each component, (its isotropy order, a stable tag). Finite groupoids are classified up to
    equivalence by pi_0 together with the isomorphism type of the isotropy group at each component,
    so this is a COMPLETE invariant only once the orders are refined by isomorphism type -- which
    `is_equivalent` does, and which this helper deliberately does not attempt on its own."""
    out = []
    for block in components(gpd):
        rep = min(block, key=repr)
        out.append((len(gpd.loops(rep)), len(block)))
    return tuple(sorted(out))


def is_equivalent(left: FiniteGroupoid, right: FiniteGroupoid, *, budget: int = 5040) -> bool:
    """Are the two finite groupoids equivalent? Finite groupoids are classified up to equivalence
    by pi_0 together with the isomorphism type of the isotropy group at each component, so this
    matches components by isotropy type and looks for a perfect matching.

    THIS IS A CLASSIFICATION, NOT A CONSTRUCTION (see the module NONCLAIMS): a True does not hand
    back an equivalence functor, and B-82's displayed "≃"s are read here as the classification
    statement they are at the level of objects."""
    left_blocks = components(left)
    right_blocks = components(right)
    if len(left_blocks) != len(right_blocks):
        return False
    left_groups = [vertex_group(left, min(b, key=repr)) for b in left_blocks]
    right_groups = [vertex_group(right, min(b, key=repr)) for b in right_blocks]
    used = [False] * len(right_groups)

    def match(i: int) -> bool:
        if i == len(left_groups):
            return True
        for j, g in enumerate(right_groups):
            if not used[j] and groups_isomorphic(left_groups[i], g, budget=budget):
                used[j] = True
                if match(i + 1):
                    return True
                used[j] = False
        return False

    return match(0)


def invariant(gpd: FiniteGroupoid, name: str) -> Any:
    """One named homotopy invariant (§7.86: the accepted subset is the module constant
    INVARIANT_NAMES and a name outside it refuses at entry, returning the roster). The reporting
    surface a consumer uses to compare two groupoids field by field."""
    if name not in INVARIANT_NAMES:
        raise RosterNameRefusal("a by-name invariant lookup asked for a name outside the roster",
                                requested=name, roster=INVARIANT_NAMES)
    if name == "n_objects":
        return len(gpd.objects)
    if name == "n_arrows":
        return len(gpd.arrows)
    if name == "n_components":
        return len(components(gpd))
    if name == "isotropy_orders":
        return tuple(sorted(len(gpd.loops(x)) for x in gpd.objects))
    if name == "is_discrete":
        return is_discrete(gpd)
    return is_contractible(gpd)


# ---- presentations, and Hom(pi, G) for a FINITE target ------------------------------------------

@dataclass(frozen=True)
class GroupPresentation:
    """A group by generators and relations. NOT a FiniteGroupoid and never convertible to one: the
    presented group may be infinite, and B-82's B(Z) is exactly that case.

      generators  the declared generator names
      relations   words required to equal the identity; a word is a tuple of (generator, exponent)

    `Hom(pi, G)` is finite for every finite G because a homomorphism is determined by the images of
    the generators -- that is the whole mechanism of B-82's Theorem 2.1."""
    generators: Tuple[Any, ...]
    relations: Tuple[Tuple[Tuple[Any, int], ...], ...]


def presentation(generators: Iterable[Any],
                 relations: Iterable[Iterable[Tuple[Any, int]]] = ()) -> GroupPresentation:
    """Build and VALIDATE a finite group presentation."""
    gens = tuple(generators)
    _require_carrier(gens, "presentation generators")
    gen_set = set(gens)
    rels: List[Tuple[Tuple[Any, int], ...]] = []
    for word in relations:
        letters = tuple(word)
        for letter in letters:
            if not isinstance(letter, tuple) or len(letter) != 2:
                raise PresentationRefusal("a relation letter is not a (generator, exponent) pair",
                                          letter=letter)
            g, e = letter
            if g not in gen_set:
                raise PresentationRefusal("a relation names an undeclared generator; the "
                                          "enumeration would silently ignore it and return too "
                                          "many homomorphisms", letter=letter, generators=gens)
            if isinstance(e, bool) or not isinstance(e, int) or e == 0:
                raise PresentationRefusal("a relation letter has a zero or non-integer exponent",
                                          letter=letter)
        rels.append(letters)
    return GroupPresentation(generators=gens, relations=tuple(rels))


def free_loop_presentation() -> GroupPresentation:
    """B(Z) exactly as B-82 §2.1 presents it: one object, generating arrows gamma and gammabar
    (2.1), and the two inverse relations (2.2). The presented group is Z -- infinite -- which is
    why this is a presentation and not a groupoid."""
    return presentation(("gamma", "gammabar"),
                        ((("gamma", 1), ("gammabar", 1)), (("gammabar", 1), ("gamma", 1))))


def cyclic_presentation(n: int) -> GroupPresentation:
    """B(C_n): one generator c with c^n = 1. B-82 §7.5's RED needs B(C_2) beside B(Z) to show they
    are DIFFERENT extension problems -- "do not replace B(Z) by B(C_2) merely because the sheet
    permutation has order two"."""
    if isinstance(n, bool) or not isinstance(n, int) or n < 1:
        raise PresentationRefusal("a cyclic presentation needs a positive order", requested=n)
    return presentation(("c",), ((("c", n),),))


def evaluate_word(word: Tuple[Tuple[Any, int], ...], assignment: Mapping[Any, Any],
                  group: FiniteGroup) -> Any:
    """Evaluate a word left to right under an assignment of generators to group elements."""
    value = group.unit
    for g, e in word:
        base = assignment[g] if e > 0 else group.invert[assignment[g]]
        for _ in range(abs(e)):
            value = group.multiply[(value, base)]
    return value


def homomorphisms(pres: GroupPresentation, group: FiniteGroup,
                  *, budget: int = 100000) -> Tuple[Dict[Any, Any], ...]:
    """Hom(pi, G): every homomorphism from the presented group into a FINITE group, by exhaustive
    enumeration over generator images filtered by the relations.

    THE SOURCE MAY BE INFINITE; THE SEARCH IS NOT. This is B-82's Theorem 2.1 in executable form:
    a strict boundary-framed B(Z)-assignment is determined by h = P(gamma) in Aut(P_Omega), and
    every such h defines one, so the classifier is Hom(Z, C_2) with two elements. The enumeration
    refuses above its declared budget rather than truncating (§7.83) -- a truncated exhaustive
    search returns a positive "no such object" verdict it did not earn."""
    _require_budget(group.order ** len(pres.generators), budget, "homomorphism assignments")
    out: List[Dict[Any, Any]] = []
    for image in product(group.elements, repeat=len(pres.generators)):
        assignment = dict(zip(pres.generators, image))
        if all(evaluate_word(word, assignment, group) == group.unit for word in pres.relations):
            out.append(assignment)
    return tuple(out)


# ---- actions, orbits, the weak quotient, and homotopy fixed points -------------------------------

@dataclass(frozen=True)
class GroupoidAction:
    """A STRICT action of a finite group on a finite groupoid: each element acts by a functor, the
    unit acts as the identity, and (gh) . x = g . (h . x) on the nose.

    Strictness is validated, not assumed -- see `ActionRefusal` and the module NONCLAIMS. B-50's
    "weak quotient action" is a genuinely different object that this drawer does not implement;
    `residual_action_strictness` MEASURES whether a candidate is strict so that the gap is
    reported rather than papered over."""
    group: FiniteGroup
    groupoid: FiniteGroupoid
    on_objects: Mapping[Tuple[Any, Any], Any]
    on_arrows: Mapping[Tuple[Any, Any], Any]


def action(group: FiniteGroup, gpd: FiniteGroupoid,
           on_objects: Mapping[Tuple[Any, Any], Any],
           on_arrows: Mapping[Tuple[Any, Any], Any]) -> GroupoidAction:
    """Build and VALIDATE a strict groupoid action: totality, functoriality of each element
    (source, target, identity and composition preserved), the unit law, and strictness."""
    obj_set, arr_set = set(gpd.objects), set(gpd.arrows)
    for g in group.elements:
        for x in gpd.objects:
            if (g, x) not in on_objects:
                raise ActionRefusal("the object action is partial", element=g, object_name=x)
            if on_objects[(g, x)] not in obj_set:
                raise ActionRefusal("the object action lands outside the object set",
                                    element=g, object_name=x, value=on_objects[(g, x)])
        for a in gpd.arrows:
            if (g, a) not in on_arrows:
                raise ActionRefusal("the arrow action is partial", element=g, arrow=a)
            if on_arrows[(g, a)] not in arr_set:
                raise ActionRefusal("the arrow action lands outside the arrow set",
                                    element=g, arrow=a, value=on_arrows[(g, a)])
    for g in group.elements:
        for a in gpd.arrows:
            ga = on_arrows[(g, a)]
            if gpd.source[ga] != on_objects[(g, gpd.source[a])] \
                    or gpd.target[ga] != on_objects[(g, gpd.target[a])]:
                raise ActionRefusal("an element does not act by a functor: source or target is "
                                    "not preserved", element=g, arrow=a)
        for x in gpd.objects:
            if on_arrows[(g, gpd.identity[x])] != gpd.identity[on_objects[(g, x)]]:
                raise ActionRefusal("an element does not preserve an identity arrow",
                                    element=g, object_name=x)
        for (p, q), r in gpd.compose.items():
            if on_arrows[(g, r)] != gpd.compose[(on_arrows[(g, p)], on_arrows[(g, q)])]:
                raise ActionRefusal("an element does not preserve a composite",
                                    element=g, pair=(p, q))
    for x in gpd.objects:
        if on_objects[(group.unit, x)] != x:
            raise ActionRefusal("the group unit does not act as the identity on objects",
                                object_name=x)
    for a in gpd.arrows:
        if on_arrows[(group.unit, a)] != a:
            raise ActionRefusal("the group unit does not act as the identity on arrows", arrow=a)
    for g in group.elements:
        for h in group.elements:
            gh = group.multiply[(g, h)]
            for x in gpd.objects:
                if on_objects[(gh, x)] != on_objects[(g, on_objects[(h, x)])]:
                    raise ActionRefusal(
                        "the action is not STRICT on objects: (gh).x != g.(h.x). A weak action is "
                        "a different object and this drawer does not implement one; use "
                        "residual_action_strictness to measure a candidate first",
                        pair=(g, h), object_name=x)
            for a in gpd.arrows:
                if on_arrows[(gh, a)] != on_arrows[(g, on_arrows[(h, a)])]:
                    raise ActionRefusal("the action is not STRICT on arrows", pair=(g, h), arrow=a)
    return GroupoidAction(group=group, groupoid=gpd, on_objects=dict(on_objects),
                          on_arrows=dict(on_arrows))


def trivial_action(group: FiniteGroup, gpd: FiniteGroupoid) -> GroupoidAction:
    """The action in which every element acts as the identity functor. With this action the
    homotopy fixed points of B(A) are Hom(G, A) // A -- classically H^1(G; A) at pi_0 -- which is
    the value the gate ties `homotopy_fixed_points` against."""
    return action(group, gpd,
                  {(g, x): x for g in group.elements for x in gpd.objects},
                  {(g, a): a for g in group.elements for a in gpd.arrows})


def orbit(act: GroupoidAction, obj: Any) -> FrozenSet[Any]:
    """The orbit of one object under the action. A-22 reads component and gauge as orbit and
    stabilizer, so both are surfaces here and their product is checked."""
    _require_object(act.groupoid, obj)
    return frozenset(act.on_objects[(g, obj)] for g in act.group.elements)


def stabilizer(act: GroupoidAction, obj: Any) -> FiniteGroup:
    """The stabilizer subgroup of one object, as a validated FiniteGroup."""
    _require_object(act.groupoid, obj)
    elements = tuple(g for g in act.group.elements if act.on_objects[(g, obj)] == obj)
    multiply = {(a, b): act.group.multiply[(a, b)] for a in elements for b in elements}
    return finite_group(elements, multiply, act.group.unit,
                        {a: act.group.invert[a] for a in elements})


def orbit_stabilizer(act: GroupoidAction, obj: Any) -> Tuple[FrozenSet[Any], FiniteGroup]:
    """The orbit and the stabilizer together, with the counting identity |O| * |S| = |G| CHECKED as
    an exact integer identity on the integrity rung. A-22's "component/gauge as orbit/stabilizer"
    is this theorem, and a residual of anything but zero is the instrument reading wrong."""
    o = orbit(act, obj)
    s = stabilizer(act, obj)
    _require_orbit_stabilizer(len(o), s.order, act.group.order)
    return o, s


def weak_quotient(act: GroupoidAction) -> FiniteGroupoid:
    """The action groupoid X // G (the semidirect-product groupoid): objects are those of X, and an
    arrow x -> y is a pair (g, f) with g in G and f: g.x -> y in X. Composition is
    (h, e) . (g, f) = (hg, e . (h.f)).

    This is what the intake page's §1 and B-50 call the weak quotient. For X DISCRETE it is the
    ordinary action groupoid, whose pi_0 is the orbit set and whose isotropy at x is the stabilizer
    of x -- both tied in the gate against `orbit` and `stabilizer` computed independently.

    The name is the note's, and it is worth reading literally: the quotient is WEAK because the
    isotropy is retained rather than divided out. Taking pi_0 of this groupoid is the strict
    quotient, and that is exactly the information the weak one keeps and the strict one loses."""
    gpd, grp = act.groupoid, act.group
    obj = gpd.objects
    arr: List[Any] = []
    source: Dict[Any, Any] = {}
    target: Dict[Any, Any] = {}
    for g in grp.elements:
        for f in gpd.arrows:
            x = _preimage_object(act, g, gpd.source[f])
            if x is None:
                continue
            arr.append((g, f))
            source[(g, f)] = x
            target[(g, f)] = gpd.target[f]
    identity = {x: (grp.unit, gpd.identity[x]) for x in obj}
    inverse: Dict[Any, Any] = {}
    compose: Dict[Tuple[Any, Any], Any] = {}
    for (g, f) in arr:
        gi = grp.invert[g]
        inverse[(g, f)] = (gi, act.on_arrows[(gi, gpd.inverse[f])])
    for (h, e) in arr:
        for (g, f) in arr:
            if source[(h, e)] != target[(g, f)]:
                continue
            compose[((h, e), (g, f))] = (grp.multiply[(h, g)],
                                         gpd.compose[(e, act.on_arrows[(h, f)])])
    return _constructed(obj, tuple(arr), source, target, identity, inverse, compose)


def _preimage_object(act: GroupoidAction, g: Any, y: Any) -> Optional[Any]:
    """The unique x with g.x == y (the action of g on objects is a bijection, being invertible)."""
    gi = act.group.invert[g]
    x = act.on_objects[(gi, y)]
    return x if act.on_objects[(g, x)] == y else None


def homotopy_fixed_points(act: GroupoidAction, *, budget: int = 200000) -> FiniteGroupoid:
    """X^{hG}: the groupoid of homotopy fixed points of a strict action.

    An object is a pair (x, phi) with x in Ob(X) and phi_g : g.x -> x for each g, satisfying

        phi_1 = id_x        and        phi_{gh} = phi_g . (g . phi_h),

    the descent (twisted-form) convention; the types check as
    phi_g . (g.phi_h) : (gh).x = g.(h.x) -> g.x -> x. An arrow (x, phi) -> (y, psi) is an arrow
    a: x -> y of X with a . phi_g = psi_g . (g . a) for every g.

    THREE INDEPENDENTLY KNOWN VALUES pin this construction, and the gate ties all three:
      - X DISCRETE: phi_g must be an identity, so g.x = x; homotopy fixed points are the STRICT
        fixed points, discrete.
      - X = B(A) with TRIVIAL action: phi is a group homomorphism G -> A and arrows are
        conjugations, so X^{hG} = Hom(G, A) // A -- classically H^1(G; A) at pi_0.
      - X = B(A) with G acting through alpha: G -> Aut(A): phi is a CROSSED homomorphism, the
        twisted Z^1(G, A), modulo the same conjugation.

    Serves the SINGLE-STEP homotopy fixed points A-9, B-50 and B-76 all rest on. It does NOT pay
    A-9's iterated law: see THE A-9 BOUNDARY in the module docstring, where the gate's measured
    counterexample is stated. The candidate enumeration is bounded per object by the product of
    the hom-set sizes and refuses above the declared budget (§7.83)."""
    gpd, grp = act.groupoid, act.group
    total = 0
    for x in gpd.objects:
        size = 1
        for g in grp.elements:
            size *= max(1, len(gpd.hom(act.on_objects[(g, x)], x)))
        total += size
    _require_budget(total, budget, "homotopy fixed-point candidates")

    obj: List[Any] = []
    for x in gpd.objects:
        choices = [gpd.hom(act.on_objects[(g, x)], x) for g in grp.elements]
        for combo in product(*choices):
            phi = dict(zip(grp.elements, combo))
            # phi_1 = id is REDUNDANT given the cocycle below -- taking g = h = 1 gives
            # phi_1 = phi_1 . phi_1, and an idempotent in a groupoid is an identity. It is kept
            # because the normalisation is part of the definition and a reader should not have to
            # re-derive it, and it is recorded as redundant so that a mutation sweep finding this
            # line unfalsifiable reads as expected rather than as a gap.
            if phi[grp.unit] != gpd.identity[x]:
                continue
            if not _cocycle_holds(act, x, phi):
                continue
            obj.append((x, tuple(sorted(phi.items(), key=lambda kv: repr(kv[0])))))
    for (x, frozen) in obj:
        _require_cocycle(act, x, dict(frozen))

    arr: List[Any] = []
    for left in obj:
        for right in obj:
            x, phi = left[0], dict(left[1])
            y, psi = right[0], dict(right[1])
            for a in gpd.hom(x, y):
                if all(gpd.compose[(a, phi[g])]
                       == gpd.compose[(psi[g], act.on_arrows[(g, a)])] for g in grp.elements):
                    arr.append((left, a, right))
    source = {e: e[0] for e in arr}
    target = {e: e[2] for e in arr}
    identity = {o: (o, gpd.identity[o[0]], o) for o in obj}
    inverse = {e: (e[2], gpd.inverse[e[1]], e[0]) for e in arr}
    compose = {(e2, e1): (e1[0], gpd.compose[(e2[1], e1[1])], e2[2])
               for e2 in arr for e1 in arr if e1[2] == e2[0]}
    return _constructed(tuple(obj), tuple(arr), source, target, identity, inverse, compose)


def _cocycle_holds(act: GroupoidAction, x: Any, phi: Mapping[Any, Any]) -> bool:
    gpd, grp = act.groupoid, act.group
    return all(phi[grp.multiply[(g, h)]]
               == gpd.compose[(phi[g], act.on_arrows[(g, phi[h])])]
               for g in grp.elements for h in grp.elements)


def residual_action_strictness(act: GroupoidAction, subgroup: Tuple[Any, ...]) -> str:
    """MEASURE whether the residual action of G/H on X^{hH} is STRICT or only WEAK.

    A-9 needs (E^hH)^{hQ} ≃ E^{hG} for H normal in G with Q = G/H, and that iterated statement
    presupposes an action of Q on E^{hH}. B-50 calls the object a WEAK quotient action, and this
    function is why that word is there: for a chosen coset representative g of q, the assignment
    (x, phi) |-> (g.x, psi) with psi_h = g . phi_{g^{-1} h g} generally depends on the
    representative, so the assignment is a functor for each q but need not satisfy
    (q q') = q . q' on the nose.

    Returns STRICT, WEAK_ONLY, or NO_FIXED_POINTS. A WEAK_ONLY is a real obstruction and NOT a
    defect: this drawer implements strict actions only (see the NONCLAIMS), so a WEAK_ONLY says
    exactly that the iterated law needs the weak-action type this engine does not yet have.
    Reporting it is the point; assuming strictness and proceeding would be the error.
    NO_FIXED_POINTS is the §7.80 case -- X^{hH} empty, so strictness would hold for want of an
    object -- and is named rather than reported as STRICT."""
    grp = act.group
    sub = tuple(subgroup)
    _require_subgroup(grp, sub)
    fixed = homotopy_fixed_points(_restricted_action(act, sub))
    if is_empty(fixed):
        return NO_FIXED_POINTS
    cosets = _cosets(grp, sub)
    rep = {coset: min(coset, key=repr) for coset in cosets}
    transported: Dict[Tuple[Any, Any], Any] = {}
    for coset in cosets:
        g = rep[coset]
        for o in fixed.objects:
            transported[(coset, o)] = _transport(act, sub, g, o)
    composite = {(c1, c2): _coset_of(cosets, grp.multiply[(rep[c1], rep[c2])])
                 for c1 in cosets for c2 in cosets}
    return strictness_of_transport(cosets, composite, transported, fixed.objects)


def strictness_of_transport(cosets: Tuple[FrozenSet[Any], ...],
                            composite: Mapping[Tuple[Any, Any], Any],
                            transported: Mapping[Tuple[Any, Any], Any],
                            objects: Tuple[Any, ...]) -> str:
    """The strictness comparison itself, as a PARAMETERIZED FUNCTION of a transport table (§7.82).

    Split out from `residual_action_strictness` so a gate can feed it a transport table directly.
    Without that split WEAK_ONLY would be unfalsifiable at the sizes this engine can search: every
    residual action found on a small plant so far is strict, so a verdict the gate could never
    provoke would be a branch no cell covers."""
    if not objects:
        return NO_FIXED_POINTS
    for c1 in cosets:
        for c2 in cosets:
            for o in objects:
                direct = transported.get((composite[(c1, c2)], o))
                iterated = transported.get((c1, transported.get((c2, o))))
                if direct != iterated:
                    return WEAK_ONLY
    return STRICT


def _restricted_action(act: GroupoidAction, subgroup: Tuple[Any, ...]) -> GroupoidAction:
    grp = act.group
    multiply = {(a, b): grp.multiply[(a, b)] for a in subgroup for b in subgroup}
    sub = finite_group(subgroup, multiply, grp.unit, {a: grp.invert[a] for a in subgroup})
    return action(sub, act.groupoid,
                  {(g, x): act.on_objects[(g, x)] for g in subgroup for x in act.groupoid.objects},
                  {(g, a): act.on_arrows[(g, a)] for g in subgroup for a in act.groupoid.arrows})


def _transport(act: GroupoidAction, subgroup: Tuple[Any, ...], g: Any, o: Any) -> Any:
    """The candidate residual transport of a homotopy fixed point along a coset representative."""
    grp, gpd = act.group, act.groupoid
    x, frozen = o[0], dict(o[1])
    gi = grp.invert[g]
    psi = {h: act.on_arrows[(g, frozen[grp.multiply[(grp.multiply[(gi, h)], g)]])]
           for h in subgroup}
    return (act.on_objects[(g, x)], tuple(sorted(psi.items(), key=lambda kv: repr(kv[0]))))


def _cosets(grp: FiniteGroup, subgroup: Tuple[Any, ...]) -> Tuple[FrozenSet[Any], ...]:
    seen: List[FrozenSet[Any]] = []
    for g in grp.elements:
        coset = frozenset(grp.multiply[(g, h)] for h in subgroup)
        if coset not in seen:
            seen.append(coset)
    return tuple(seen)


def _coset_of(cosets: Tuple[FrozenSet[Any], ...], g: Any) -> Optional[FrozenSet[Any]]:
    for coset in cosets:
        if g in coset:
            return coset
    return None


def _require_subgroup(grp: FiniteGroup, subgroup: Tuple[Any, ...]) -> None:
    if not subgroup:
        raise EmptyGroupoidRefusal("the declared subgroup is empty; a subgroup contains the unit",
                                   order=grp.order)
    members = set(subgroup)
    if not members <= set(grp.elements):
        raise GroupRefusal("the declared subgroup has an element outside the group",
                           n_outside=len(members - set(grp.elements)))
    if grp.unit not in members:
        raise GroupRefusal("the declared subgroup does not contain the unit")
    for a in subgroup:
        for b in subgroup:
            if grp.multiply[(a, b)] not in members:
                raise GroupRefusal("the declared subgroup is not closed under multiplication",
                                   pair=(a, b))
        if grp.invert[a] not in members:
            raise GroupRefusal("the declared subgroup is not closed under inverses", element=a)
    for g in grp.elements:
        for h in subgroup:
            if grp.multiply[(grp.multiply[(g, h)], grp.invert[g])] not in members:
                raise GroupRefusal(
                    "the declared subgroup is not NORMAL; the quotient G/H does not form, so no "
                    "residual action can be posed at all", element=g, conjugated=h)


# ---- Cech data for finite groupoid local systems -------------------------------------------------

@dataclass(frozen=True)
class CechDatum:
    """A Cech 1-cochain on a finite cover, valued in a finite group.

      charts       the declared chart names
      regions      the CONNECTED COMPONENTS of the overlap locus, over which transitions live
      transitions  (region, chart i, chart j) -> g_ij in the structure group, TOTAL
      group        the structure group

    THE REGION INDEX IS LOAD-BEARING, and it is why this is not a flat overlap table. B-82's cover
    (3.2)-(3.3) has two charts whose overlap U_01 has TWO connected components, V_+ and V_-, and the
    entire content of the control is that g_01 differs between them: 1 on V_+ and tau on V_- (3.9).
    A model that keyed transitions by chart pair alone could not express that at all -- and, worse,
    the cocycle condition would then have no composable triple over a two-chart cover, so
    `descent_verdict` would return FORMED for want of anything to check. Keying by region makes the
    triples i,j,k range over all charts WITHIN one region, which is (3.11) verbatim and is never
    vacuous: the case i = j = k alone forces g_ii to be the unit.

    The transition table is required TOTAL over (region, i, j), matching the note's (3.10) where
    g_00 = g_11 = 1 and g_10 = g_01^{-1} are declared beside g_01 rather than inferred."""
    charts: Tuple[Any, ...]
    regions: Tuple[Any, ...]
    transitions: Mapping[Tuple[Any, Any, Any], Any]
    group: FiniteGroup


def cech_datum(charts: Iterable[Any], regions: Iterable[Any],
               transitions: Mapping[Tuple[Any, Any, Any], Any],
               group: FiniteGroup) -> CechDatum:
    """Build and VALIDATE a Cech datum: chart and region rosters, and a TOTAL transition table over
    (region, chart, chart) landing in the structure group. The COCYCLE CONDITION is deliberately
    not checked here -- it is a mathematical property of well-formed data and comes back as a
    verdict, per §7.6's own `UNFORMED(...)` typing."""
    chart_tuple = tuple(charts)
    region_tuple = tuple(regions)
    _require_carrier(chart_tuple, "Cech charts")
    _require_carrier(region_tuple, "Cech overlap regions")
    group_set = set(group.elements)
    for key in transitions:
        if not isinstance(key, tuple) or len(key) != 3:
            raise CechRefusal("a transition key is not a (region, chart, chart) triple", key=key)
        r, i, j = key
        if r not in region_tuple:
            raise CechRefusal("a transition names a region outside the declared roster",
                              key=key, regions=region_tuple)
        if i not in chart_tuple or j not in chart_tuple:
            raise CechRefusal("a transition names a chart outside the declared roster",
                              key=key, charts=chart_tuple)
    for r in region_tuple:
        for i in chart_tuple:
            for j in chart_tuple:
                if (r, i, j) not in transitions:
                    raise CechRefusal(
                        "the transition table is partial; the note's (3.10) declares g_00, g_11 "
                        "and g_10 beside g_01 rather than inferring them, and a partial table "
                        "would make the cocycle check skip the triples it is missing",
                        key=(r, i, j))
                if transitions[(r, i, j)] not in group_set:
                    raise CechRefusal("a transition is not an element of the structure group",
                                      key=(r, i, j), value=transitions[(r, i, j)])
    return CechDatum(charts=chart_tuple, regions=region_tuple,
                     transitions=dict(transitions), group=group)


def descent_verdict(datum: CechDatum) -> str:
    """FORMED when g_jk g_ij = g_ik holds for every region and every chart triple (3.11),
    UNFORMED_COCYCLE otherwise.

    B-82's (3.11) states the square-root datum satisfies this "on every selected triple overlap",
    and §7.6's matched RED is a datum that does not -- the note writes that outcome as
    `UNFORMED(PACKET_CROSS_LAW)`, which is exactly why this is a typed VALUE and not an exception:
    the caller declared nothing malformed, the declared data simply does not glue."""
    for r in datum.regions:
        for i in datum.charts:
            for j in datum.charts:
                for k in datum.charts:
                    left = datum.group.multiply[(datum.transitions[(r, j, k)],
                                                 datum.transitions[(r, i, j)])]
                    if left != datum.transitions[(r, i, k)]:
                        return UNFORMED_COCYCLE
    return FORMED


def holonomy(datum: CechDatum, loop: Iterable[Tuple[Any, Any, Any]]) -> Any:
    """The holonomy of the declared local system around a loop, as an element of the structure
    group. `loop` is a sequence of (region, from chart, to chart) steps; consecutive steps must
    meet at a shared chart, and the loop must return to its starting chart.

    B-82's monodromy (3.17) IS this computation. Crossing from U_0 to U_1 through V_+ contributes
    1, and returning from U_1 to U_0 through V_- contributes tau, so one circuit gives tau -- the
    transposition, which is why the actual square-root family lands on the tau component and not
    the trivial one. §7.4's matched GREEN replaces g_01 by 1 on BOTH components: every local count
    is unchanged and the holonomy becomes trivial, which is the note's point that "finite pointwise
    census does not determine the actual extension component"."""
    steps = tuple(loop)
    if not steps:
        raise CechRefusal("an empty holonomy loop would return the identity, letting a caller "
                          "read a trivial monodromy off no path at all", n_steps=0)
    value = datum.group.unit
    previous_chart = None
    first_chart = None
    for step in steps:
        if not isinstance(step, tuple) or len(step) != 3:
            raise CechRefusal("a holonomy step is not a (region, chart, chart) triple", step=step)
        r, start, end = step
        if (r, start, end) not in datum.transitions:
            raise CechRefusal("a holonomy step names an undeclared region or chart", step=step)
        if previous_chart is None:
            first_chart = start
        elif previous_chart != start:
            raise CechRefusal(
                "consecutive holonomy steps do not meet at a shared chart, so the declared "
                "sequence is not a path in the cover",
                step=step, expected_chart=previous_chart, actual_chart=start)
        value = datum.group.multiply[(datum.transitions[(r, start, end)], value)]
        previous_chart = end
    if previous_chart != first_chart:
        raise CechRefusal(
            "the declared holonomy path is not a LOOP: it ends on a different chart than it "
            "started on, so its composite is a comparison between two trivializations rather "
            "than a monodromy",
            start_chart=first_chart, end_chart=previous_chart, n_steps=len(steps))
    return value


# ---- the guards (parameterized functions, poisonable by a gate; §7.82) --------------------------

def _require_carrier(items: Tuple[Any, ...], role: str) -> None:
    """A DECLARED carrier is a finite INHABITED set presented in an order (§7.80 at this drawer's
    grain: `is_discrete` and every isotropy verdict are quantified over objects or arrows, and on
    an empty carrier each returns positive for want of a counterexample).

    Only the declaration path calls this. A construction may produce the empty groupoid -- see
    `_constructed` and `empty_groupoid` -- and the reads that would be vacuous on it refuse there
    instead, pointing the caller at `is_empty`."""
    if not items:
        raise EmptyGroupoidRefusal(
            "a declared carrier is empty; every quantified verdict this drawer computes "
            "(is_discrete, trivial isotropy) would be vacuously positive on it, and the terminal "
            "groupoid 1 has ONE object rather than none. A COMPUTED empty groupoid is a different "
            "thing and is a legitimate value: read it with is_empty",
            role=role, size=0)
    _require_distinct(items, role)


def _require_distinct(items: Tuple[Any, ...], role: str) -> None:
    """A carrier is a SET presented in an order: hashable, no repeats. Applies on both the
    declaration and the construction path, because a repeat silently collapses every table keyed
    by the carrier."""
    try:
        distinct = set(items)
    except TypeError as exc:
        raise GroupoidShapeRefusal("a declared carrier holds an unhashable item",
                                   role=role) from exc
    if len(distinct) != len(items):
        raise GroupoidShapeRefusal("a declared carrier repeats an item; a carrier is a finite SET "
                                   "presented in an order", role=role, size=len(items))


def _require_object(gpd: FiniteGroupoid, obj: Any) -> None:
    if obj not in gpd.objects:
        raise ObjectRefusal("a read named an object outside the declared groupoid",
                            object_name=obj, n_objects=len(gpd.objects))


def _require_budget(needed: int, budget: int, what: str) -> None:
    """§7.83 at the cardinality that selects the computation. An exhaustive search that silently
    truncated would return a POSITIVE verdict ("no such object exists") it did not earn."""
    if isinstance(budget, bool) or not isinstance(budget, int) or budget < 1:
        raise SearchBudgetRefusal("a search budget must be a positive integer",
                                  what=what, budget=budget)
    if needed > budget:
        raise SearchBudgetRefusal(
            "an exhaustive search would exceed its declared budget; refusing rather than "
            "truncating, because a truncated exhaustive search reports a positive "
            "no-such-object verdict it did not earn",
            what=what, needed=needed, budget=budget)


def _require_partition(objects: Tuple[Any, ...],
                       blocks: Tuple[FrozenSet[Any], ...]) -> None:
    """pi_0 partitions the object set: every object in exactly one component."""
    covered = [x for block in blocks for x in block]
    require(len(covered) == len(objects) and set(covered) == set(objects),
            GroupoidIntegrityError,
            "pi_0 partitions the object set: every object lies in exactly one component",
            "the returned components do not partition the objects",
            n_objects=len(objects), n_blocks=len(blocks), n_covered=len(covered))


def _require_orbit_stabilizer(orbit_size: int, stabilizer_order: int, group_order: int) -> None:
    """|O| * |S| = |G|, as an exact integer identity. A-22 reads component and gauge as orbit and
    stabilizer, so this is the counting law that read rests on -- the fan identity at this
    drawer's grain, with a residual that must be exactly zero."""
    require(orbit_size * stabilizer_order == group_order, GroupoidIntegrityError,
            "the orbit-stabilizer counting identity |O| * |S| = |G| holds exactly",
            "the orbit and stabilizer sizes do not multiply to the group order",
            orbit_size=orbit_size, stabilizer_order=stabilizer_order, group_order=group_order,
            residual=orbit_size * stabilizer_order - group_order)


def _require_cocycle(act: GroupoidAction, obj: Any, phi: Mapping[Any, Any]) -> None:
    """Every RETURNED homotopy fixed point satisfies its cocycle condition at every pair, on a
    recomputation independent of the filter that selected it."""
    require(_cocycle_holds(act, obj, phi), GroupoidIntegrityError,
            "every returned homotopy fixed point satisfies phi_{gh} = phi_g . (g . phi_h) at "
            "every pair, and phi_1 = id",
            "a returned homotopy fixed point fails its own cocycle condition",
            object_name=obj, n_elements=act.group.order)


def _require_skeleton_equivalence(original: Tuple[Tuple[int, int], ...],
                                  reduced: Tuple[Tuple[int, int], ...]) -> None:
    """A skeleton is equivalent to what it skeletonizes: same component count, same isotropy orders
    component by component. Checked because `skeleton` DISCARDS objects, and discarding the wrong
    ones is a silent failure that every downstream invariant would inherit."""
    require(len(original) == len(reduced)
            and sorted(o[0] for o in original) == sorted(r[0] for r in reduced),
            GroupoidIntegrityError,
            "a skeleton is equivalent to the groupoid it skeletonizes (same pi_0, same isotropy "
            "orders component by component)",
            "the skeleton changed a homotopy invariant",
            original=original, reduced=reduced)

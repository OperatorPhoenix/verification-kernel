"""atlas/pair_ideals.py — the pairwise Nerode-Betti ideals on a declared finite grammar chain

(the s65 tier-1 translation of the MECHANICS development
`developments/PAIRWISE_NERODE_BETTI_IDEALS.md`, digest c1659e0492ae049d, dated 2026-07-22;
charter DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §3 item 4. The note is WORKING_DRAFT authority,
NOT an adopted MCH- theorem — its §8 final nonclaim says so in as many words — so nothing here
carries adoption authority. What this drawer IS: the note's own §9 obligation 2, "an exact finite
control emitting the corners, resolution matrices, Hilbert numerator, and reconstructed relation
grid for at least one nonprincipal pair ideal", paid executably; and obligation 3's crosswalk to a
shipped grammar-time type, `crystallize.brute_force_blocks`, tied grade by grade in the gate.)

THE DECLARED REDUCT (§7.69's instantiation-clause discipline — the note quantifies over all of
N^2 and over a chain with no last stage; the executable works on a BOX, and NO statement in the
note licenses that restriction, so the clause is declared here and owed upstream):

  "On a finite carrier with a finite nested conservative grammar chain and a declared finite
   horizon, the pair ideals are computable by exhaustive word enumeration to the Pareto frontier,
   and (5.2) reconstructs E_{p,h} for every (p,h) below the declared horizon."

TERMINATION IS DICKSON'S LEMMA IN TWO VARIABLES (Thm 3.1's proof, verbatim: "At most one minimal
corner has any fixed first coordinate... There is no infinite strictly decreasing sequence in N").
There is NO infinitary content anywhere in this module: the Pareto frontier of any set of grades
in N^2 is a finite antichain, and every read below is a finite integer computation on it.

THE LAWS IMPLEMENTED (each cites the note's own equation numbers):

  Def 2.1 (2.2)  J_{x,y} = ( u^{nu(w)} v^{|w|} : T_{nu(w)}(x,w) != T_{nu(w)}(y,w) ) in k[u,v],
                 with nu(w) = min{p : w in W_p} (1.4). The ideal is REPRESENTED BY ITS PARETO
                 CORNER SET — a finite antichain of exponent pairs — never by a polynomial
                 library; every arithmetic below is exact integer arithmetic on those pairs.
  Thm 3.1 (3.1)  x E_{p,h} y  <=>  u^p v^h NOT in J_{x,y}; the separation region (3.2) is an
                 upset with finitely many Pareto-minimal corners (3.3), and (3.4) says those
                 corners ARE the minimal generators.
  Cor 3.2 (3.7)  the exact blind-staircase area |B| = sum (a_{i+1} - a_i) b_i, under the stated
                 boundary conditions a_1 = 0 and b_r = 0 — see the DEGENERACY note below.
  Thm 4.1 (4.1)  the minimal bigraded free resolution: adjacent-corner relations (4.3), returned
                 as exponent data by `PairIdeal.resolution`.
  Cor 4.2 (4.6)/(4.9)  the Hilbert numerator and the signed boundary current share one atom
                 multiset; `PairIdeal.signed_boundary` returns it.
  §5 (5.2)       E_{p,h} = {(x,y) : u^p v^h not in J_{x,y}} — the labeled family reconstructs
                 every finite-grade future relation and every quotient Q_{p,h}.

A MEASURED DEGENERACY IN COR 3.2 (recorded, not repaired — the note's arithmetic is correct and
its hypothesis is simply unsatisfiable under its own §1). (3.7)'s boundary condition b_r = 0 asks
for a separating word of LENGTH ZERO, and the only such word is the empty word, which §1.5 admits
at stage 0. So b_r = 0 forces a_r = 0, hence r = 1 and the single corner (0,0) — i.e. J = S, the
pair already split by the present observation, blind region empty, area 0. Under the note's own
hypotheses the NONTRIVIAL bounded case never occurs. `blind_staircase_area` therefore implements
(3.7) literally, as a pure function of an antichain (so the corollary's arithmetic stays
exercisable on synthetic corner sets), and `blind_area_in_box` supplies the read the declared
reduct actually supports: the exact integer count of blind grades inside the declared box.

DISPOSITION DISCIPLINE (§7.72's ladder, kept separate by construction):
  SEMANTIC   — `SEPARATED` / `BLIND`, and the ideal kinds `UNIT` / `PROPER` / `BLIND_TO_HORIZON`.
               Values in this drawer's own codomain. Never exceptions.
  EPISTEMIC  — `UNDETERMINED`: the grade lies ABOVE the declared horizon and dominates no known
               corner. Also a value. It is NOT `BLIND` (§7.80's verdict discipline: "not
               separated at the horizon" is not "equal"), and no default promotes it.
  META-LEVEL — malformed presentations are declined through the exception channel, as typed
               `AtlasRefusal` leaves with registered `PAIR_IDEALS_*` codes.
  INTEGRITY  — the antichain/upset self-check on this drawer's OWN output, and the reconstructed
               relation's equivalence property, raise `PairIdealsIntegrityError` (a RuntimeError,
               deliberately outside the ValueError tree).

Every guard is an EXPLICIT raise; nothing rides `assert`, so the taxonomy is identical under
`python -O` (§4 ruling 5). Every load-bearing guard is a PARAMETERIZED FUNCTION of its inputs
(napkin 20c's s65 callable-guard clause, §7.82) so a gate can feed it poison.

NONCLAIMS (the note's §8, restated as executable scope). The corner set forgets the identity and
multiplicity of distinguishing words (§6.8) — `resolution` is the IDEAL's resolution, never the
labeled witness complex of (5.9). An arbitrary hand-assembled `IdealFamily` need not define an
equivalence relation at all (§6.7); this drawer therefore CHECKS the property rather than assuming
it, and the check is the integrity rung, not a proof of the input. A blind verdict is a statement
about traces to the declared horizon, never about mechanism identity, packet seams, homotopies,
or curvature classes. Varying carriers are OUT OF SCOPE: §5.1's birth roster beta(x) and the
NOT-PRESENT outcome are not implemented, and a caller with a growing carrier must not read a blind
verdict as joint presence (§6.5). Exact integers and tuples only; no floats anywhere.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, Dict, FrozenSet, Iterable, List, Mapping, Optional, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- the SEMANTIC and EPISTEMIC rungs: values in this drawer's codomain, never exceptions -------

SEPARATED = "SEPARATED"            # u^p v^h in J_{x,y} — decided by Thm 3.1, at every grade
BLIND = "BLIND"                    # x E_{p,h} y — decided, because (p,h) lies inside the box
UNDETERMINED = "UNDETERMINED"      # above the declared horizon and dominating no known corner
SEPARATION_VERDICTS: Tuple[str, ...] = (SEPARATED, BLIND, UNDETERMINED)

IDEAL_UNIT = "UNIT"                             # J = S: split at grade (0,0) (note (2.2)'s edge)
IDEAL_PROPER = "PROPER"                         # 0 != J != S: r >= 1 corners, none at the origin
IDEAL_BLIND_TO_HORIZON = "BLIND_TO_HORIZON"     # no separating word inside the declared box
# Deliberately NOT named ZERO. The note writes J_{x,y} = 0 for "no finite admitted word
# distinguishes the pair"; under a FINITE breadth/depth horizon that statement is not certifiable,
# only its box-restricted shadow is. Naming the kind for what was measured is the whole of §7.80's
# verdict discipline at the type grain.
IDEAL_KINDS: Tuple[str, ...] = (IDEAL_UNIT, IDEAL_PROPER, IDEAL_BLIND_TO_HORIZON)


# ---- the META-LEVEL rung: malformed presentations, declined ------------------------------------

class EmptyChainRefusal(EmptyPresentationRefusal):
    """Nothing was presented: an empty carrier, an empty stage list, or a stage whose word roster
    is empty. Not a small instance of the problem — the ABSENCE of one. Every verdict this drawer
    reports is universally quantified over states, pairs, or words, so on an empty presentation
    each would come back positive for the reason ∀x∈∅ is true (§7.80)."""
    code = "PAIR_IDEALS_EMPTY_PRESENTATION"


class ChainShapeRefusal(AtlasRefusal):
    """The declared chain does not hold together: a non-natural horizon, a stage count that
    disagrees between the rosters and the trace tables, a word that is not a tuple of letters, a
    duplicated word inside one roster, or a word LONGER than the declared depth horizon. The last
    one matters most — the box is the whole of the declared reduct, and a roster reaching past it
    would put corners outside the region this drawer can honestly speak about."""
    code = "PAIR_IDEALS_CHAIN_SHAPE"


class CarrierRefusal(AtlasRefusal):
    """The carrier is malformed (a repeated state, or an unhashable one), a read named a state the
    carrier does not contain, or a labeled family does not cover every unordered pair of its own
    carrier. A carrier is a finite SET presented in an order; a repeat would silently collapse the
    trace table and make the pair census wrong by an amount nothing reports, and a family with a
    hole would reconstruct a partition from a relation that is undefined on part of the grid."""
    code = "PAIR_IDEALS_CARRIER"


class DegenerateCarrierRefusal(AtlasRefusal):
    """There is no PAIR here: a carrier with fewer than two states, or a read asking for J_{x,x}.
    §7.83's cardinality-consuming guard at this drawer's own count — the pair family over a
    one-state carrier is EMPTY, so "(5.2) reconstructs every E_{p,h}" holds on it vacuously and a
    consumer would read a positive reconstruction verdict off nothing at all. J_{x,x} is likewise
    blind for the trivial reason that a state has its own trace."""
    code = "PAIR_IDEALS_DEGENERATE_CARRIER"


class PrefixClosureRefusal(AtlasRefusal):
    """A stage roster is not prefix-closed, or does not contain the empty word. §1 requires
    prefix-closed rosters and §1.5 puts epsilon in W_0 carrying the complete declared present
    observation — the grade-(0,0) edge case of (2.2) is defined by that convention alone."""
    code = "PAIR_IDEALS_PREFIX_CLOSURE"


class NestedBreadthRefusal(AtlasRefusal):
    """W_p is not contained in W_{p+1} (§1.1). The §6.1 control: admit a letter at stage 0 and
    remove it at stage 1 and separation DISAPPEARS upward, so the separation region is not an
    upset and no monomial ideal represents it at all — containing v would force containing uv."""
    code = "PAIR_IDEALS_NESTED_BREADTH"


class NonconservativeTraceRefusal(AtlasRefusal):
    """An old word's trace changed at a later stage, violating (1.2). The §6.2 control, and the
    sharpest of the four: (3.5)'s proof leans on it in one clause — "nestedness admits w at stage
    p, and conservativity preserves its distinguishing trace there" — so without it Thm 3.1 does
    not merely lose a corollary, it loses its proof. Nested syntax does not save it; the roster can
    be unchanged while the semantics is redefined underneath."""
    code = "PAIR_IDEALS_NONCONSERVATIVE"


class PartialTraceRefusal(AtlasRefusal):
    """A declared word has no trace at some state, or a declared transition left the carrier or
    failed. §1.2 requires TOTAL typed traces retaining LIVE, REFUSAL, TERMINATION, INVALIDITY and
    every other outcome DISTINCTLY; §6.4's control shows what quantifying only over jointly legal
    words costs — a refusal read as an absence lets two states be declared equal. Totalize with
    distinct typed outcomes, never silently."""
    code = "PAIR_IDEALS_PARTIAL_TRACE"


class GradeRefusal(AtlasRefusal):
    """A grade query is not a point of N^2, or a RECONSTRUCTION was asked for above the declared
    horizon. The second is the one that matters: a partition has no room for an UNDETERMINED
    element, so a block roster above the box would read as a decided merge for every pair whose
    ideal has no corner inside it. Per-pair `verdict` types the same grade UNDETERMINED and is the
    honest read there."""
    code = "PAIR_IDEALS_GRADE"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime ---------------

class PairIdealsIntegrityError(AtlasIntegrityError):
    """A theorem invariant about THIS drawer's own output failed on well-formed input (§7.75): the
    returned corner set is not the strictly-ordered antichain of (3.3), it does not generate the
    observed separation upset (3.4), or a reconstructed block roster merged two states the pairwise
    relation (5.2) does not relate (§5's automatic-equivalence claim; §6.7's control shows an
    arbitrary family need not even be transitive). A breach is the instrument reading wrong."""
    code = "PAIR_IDEALS_INTEGRITY"


# ---- the declared system (§1), as a finite staged presentation ---------------------------------

@dataclass(frozen=True)
class GrammarChain:
    """The note's §1 declared system, made finite and inspectable.

      carrier       the fixed finite carrier X, presented in an order (a set, no repeats)
      rosters       W_0, ..., W_P, each a tuple of words; a word is a tuple of letters
      traces        T_0, ..., T_P, each a mapping (state, word) -> the complete typed trace (1.1)
      depth_horizon H: the declared cumulative depth bound (§1.4 — horizon h holds every admitted
                    word of length AT MOST h, never the exact-length shell of §6.3)

    This is the VALIDATED surface, and it is deliberately the general one: §6.1's non-nested
    breadth and §6.2's nonconservative semantics are both EXPRESSIBLE here, which is what lets a
    gate feed them in. `chain_from_transition_system` is the ergonomic constructor and satisfies
    both hypotheses by construction, so it cannot express its own adversary."""
    carrier: Tuple[Any, ...]
    rosters: Tuple[Tuple[Tuple[Any, ...], ...], ...]
    traces: Tuple[Mapping[Tuple[Any, Tuple[Any, ...]], Any], ...]
    depth_horizon: int

    @property
    def breadth_horizon(self) -> int:
        """P: the last declared stage."""
        return len(self.rosters) - 1


# ---- the pair ideal, as its Pareto corner set --------------------------------------------------

@dataclass(frozen=True)
class PairIdeal:
    """J_{x,y} (Def 2.1), carried by its finite Pareto antichain (3.4). `corners` is ordered
    a_1 < ... < a_r with b_1 > ... > b_r, exactly (3.3)."""
    left: Any
    right: Any
    corners: Tuple[Tuple[int, int], ...]
    kind: str
    breadth_horizon: int
    depth_horizon: int

    def contains(self, p: int, h: int) -> bool:
        """u^p v^h in J_{x,y}: some minimal generator divides it (the (3.4) membership test)."""
        _require_grade(p, h)
        return any(a <= p and b <= h for a, b in self.corners)

    def verdict(self, p: int, h: int) -> str:
        """The typed separation verdict at grade (p,h), by Thm 3.1 (3.1).

        SEPARATED is decided at EVERY grade, above the box included: the region is an upset, so a
        grade dominating a known corner separates no matter how far out it sits. BLIND is decided
        only inside the box, where exhaustive enumeration has seen every word with nu(w) <= p and
        |w| <= h. Outside it, UNDETERMINED — the epistemic rung, and never BLIND."""
        if self.contains(p, h):
            return SEPARATED
        if p <= self.breadth_horizon and h <= self.depth_horizon:
            return BLIND
        return UNDETERMINED

    def blind_area(self) -> Optional[int]:
        """Cor 3.2 (3.7) on this ideal's corners, or None when the blind region is unbounded."""
        return blind_staircase_area(self.corners)

    def blind_area_in_box(self) -> int:
        """The exact integer count of blind grades inside the DECLARED BOX [0,P] x [0,H] — the
        read the reduct supports where (3.7)'s bounded case is degenerate (see the module note)."""
        return blind_area_in_box(self.corners, self.breadth_horizon, self.depth_horizon)

    def syzygy_degrees(self) -> Tuple[Tuple[int, int], ...]:
        """The adjacent least-common-multiple degrees (a_{i+1}, b_i) of Thm 4.1 (4.3) — the
        non-origin POSITIVE atoms of the signed boundary (4.9). Empty when r <= 1."""
        c = self.corners
        return tuple((c[i + 1][0], c[i][1]) for i in range(len(c) - 1))

    def signed_boundary(self) -> Dict[Tuple[int, int], int]:
        """The atom multiset shared by Cor 4.2's Hilbert numerator (4.6) and the mixed backward
        difference of the blindness indicator (4.9): +1 at the origin, -1 at each Pareto corner,
        +1 at each adjacent lcm degree. Zero-coefficient atoms are dropped, so the J = S case
        returns the empty current — the note's "the two origin atoms cancel" — and the
        no-corner case returns exactly {(0,0): 1}."""
        atoms: Dict[Tuple[int, int], int] = {(0, 0): 1}
        for grade in self.corners:
            atoms[grade] = atoms.get(grade, 0) - 1
        for grade in self.syzygy_degrees():
            atoms[grade] = atoms.get(grade, 0) + 1
        return {g: k for g, k in sorted(atoms.items()) if k != 0}

    def resolution(self) -> Optional[Dict[str, Any]]:
        """Thm 4.1's minimal bigraded free resolution (4.1), as exact exponent data:

          generator_shifts  the (4.2) shifts (a_i, b_i) of the free module mapping onto J
          relation_shifts   the (4.3) shifts (a_{i+1}, b_i) of the syzygy module
          relation_matrix   (i, u_exponent, v_exponent) for psi(f_i) = u^{a_{i+1}-a_i} e_i
                            - v^{b_i-b_{i+1}} e_{i+1}; every exponent is STRICTLY positive, which
                            is precisely why the resolution is minimal (the note's closing proof
                            step: each entry lies in the homogeneous maximal ideal (u,v))
          betti             (r, r-1), the two nonzero Betti numbers

        None for the two degenerate kinds, where §4's standing assumption 0 != J != S fails and
        the quotient has the trivial zero resolution."""
        if self.kind != IDEAL_PROPER:
            return None
        c = self.corners
        return {
            "generator_shifts": c,
            "relation_shifts": self.syzygy_degrees(),
            "relation_matrix": tuple((i, c[i + 1][0] - c[i][0], c[i][1] - c[i + 1][1])
                                     for i in range(len(c) - 1)),
            "betti": (len(c), len(c) - 1),
        }


@dataclass(frozen=True)
class IdealFamily:
    """The labeled family (5.1) on one fixed carrier, keyed by unordered pairs."""
    carrier: Tuple[Any, ...]
    ideals: Mapping[FrozenSet, PairIdeal]
    breadth_horizon: int
    depth_horizon: int

    def ideal(self, x: Any, y: Any) -> PairIdeal:
        _require_pair(self.carrier, x, y)
        return self.ideals[frozenset((x, y))]

    def verdict(self, x: Any, y: Any, p: int, h: int) -> str:
        """(5.2) at one pair and one grade."""
        return self.ideal(x, y).verdict(p, h)

    def blocks(self, p: int, h: int) -> Tuple[FrozenSet[Any], ...]:
        """Q_{p,h} = X / E_{p,h}, reconstructed from the pairwise ideals alone by (5.2).

        Refused above the declared horizon: see `GradeRefusal`. The equivalence property the note
        gets for free from the trace construction (§5) is CHECKED here rather than assumed, on the
        integrity rung — a union-find would transitively close whatever it was handed, and §6.7's
        control is a family of pairwise ideals that is not transitive at all."""
        _require_grade(p, h)
        _require_in_box(p, h, self.breadth_horizon, self.depth_horizon)
        _require_family_covers(self.carrier, self.ideals)
        parent: Dict[Any, Any] = {x: x for x in self.carrier}

        def find(x: Any) -> Any:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for pair_ideal_record in self.ideals.values():
            if pair_ideal_record.verdict(p, h) == BLIND:
                root_l, root_r = find(pair_ideal_record.left), find(pair_ideal_record.right)
                if root_l != root_r:
                    parent[root_l] = root_r
        grouped: Dict[Any, List[Any]] = {}
        for x in self.carrier:
            grouped.setdefault(find(x), []).append(x)
        blocks = tuple(frozenset(members) for members in grouped.values())
        _require_equivalence(
            blocks, lambda a, b: self.ideals[frozenset((a, b))].verdict(p, h) == BLIND)
        return blocks


# ---- the Pareto frontier and the staircase reads (exact integer arithmetic) ---------------------

def pareto_corners(grades: Iterable[Tuple[int, int]]) -> Tuple[Tuple[int, int], ...]:
    """The finite minimal antichain generating the upset spanned by `grades` (Thm 3.1 (3.3)/(3.4)).

    Keep the least depth seen at each breadth, then sweep breadth upward keeping only strict
    improvements. The result is ordered a_1 < ... < a_r with b_1 > ... > b_r. FINITENESS is the
    two-variable Dickson's lemma and nothing more: at most one minimal corner per first coordinate,
    and no infinite strictly decreasing sequence in N."""
    least_depth: Dict[int, int] = {}
    for grade in grades:
        p, h = grade
        _require_grade(p, h)
        if p not in least_depth or h < least_depth[p]:
            least_depth[p] = h
    out: List[Tuple[int, int]] = []
    best = None
    for p in sorted(least_depth):
        h = least_depth[p]
        if best is None or h < best:
            out.append((p, h))
            best = h
    return tuple(out)


def blind_staircase_area(corners: Tuple[Tuple[int, int], ...]) -> Optional[int]:
    """Cor 3.2 (3.7): |B| = sum_{i=1}^{r-1} (a_{i+1} - a_i) b_i, the exact integer area of the
    blind region, or None when that region is unbounded.

    THE CARDINALITY-CONSUMING SITE (§7.83). The (3.7) sum runs to r-1, so it evaluates to 0 on
    r = 0 and on every principal ideal — reporting "the blind region is empty" for a pair that is
    blind EVERYWHERE, and for a single corner sitting off the axes with two unbounded strips under
    it. The boundary conditions Cor 3.2 states in prose are therefore enforced HERE, at the count,
    before the sum is taken. The only corner set that passes them under §1.5 is ((0,0),) — see the
    module docstring's degeneracy note — and it correctly yields 0."""
    if not corners:
        return None
    if corners[0][0] != 0 or corners[-1][1] != 0:
        return None
    return sum((corners[i + 1][0] - corners[i][0]) * corners[i][1]
               for i in range(len(corners) - 1))


def blind_area_in_box(corners: Tuple[Tuple[int, int], ...],
                      breadth_horizon: int, depth_horizon: int) -> int:
    """The exact integer count of blind grades inside the declared box [0,P] x [0,H] — the
    box-restricted read Cor 3.2's degenerate bounded case leaves to be supplied. Column p is blind
    for every depth strictly below the least corner depth at or before p, truncated at H."""
    _require_grade(breadth_horizon, depth_horizon)
    total = 0
    for p in range(breadth_horizon + 1):
        depths = [b for a, b in corners if a <= p]
        cutoff = min(depths) if depths else depth_horizon + 1
        total += min(cutoff, depth_horizon + 1)
    return total


# ---- the guards (parameterized functions, poisonable by a gate; §7.82) -------------------------

def _require_grade(p: Any, h: Any) -> None:
    for name, value in (("p", p), ("h", h)):
        if isinstance(value, bool) or not isinstance(value, int) or value < 0:
            raise GradeRefusal(
                f"the grade coordinate {name} must be a natural number (a point of N^2, note "
                "(2.1)'s bigrading)", coordinate=name, value=value)


def _require_in_box(p: int, h: int, breadth_horizon: int, depth_horizon: int) -> None:
    if p > breadth_horizon or h > depth_horizon:
        raise GradeRefusal(
            "a RECONSTRUCTION (5.2) was asked for a grade above the declared horizon. Nothing "
            "outside the box has been enumerated, so every pair with no corner inside it would "
            "join a block there on no evidence — a decided merge printed from an undetermined "
            "verdict (§7.80: 'not separated at the horizon' is not 'equal'). Ask the per-pair "
            "verdict, which types this grade UNDETERMINED, or declare a wider horizon.",
            grade=(p, h), breadth_horizon=breadth_horizon, depth_horizon=depth_horizon)


def _require_pair(carrier: Tuple[Any, ...], x: Any, y: Any) -> None:
    if len(carrier) < 2:
        raise DegenerateCarrierRefusal(
            "a pair read needs at least two states; the pair family over this carrier is empty "
            "and every (5.2) claim about it holds vacuously", carrier_size=len(carrier))
    absent = tuple(s for s in (x, y) if s not in carrier)
    if absent:
        raise CarrierRefusal("a pair read named a state outside the declared carrier",
                             states=absent, carrier_size=len(carrier))
    if x == y:
        raise DegenerateCarrierRefusal(
            "J_{x,x} is not a pair ideal: a state has its own trace at every word, so the read "
            "would report blindness for a reason that is about identity and not about the "
            "grammar chain", states=(x,))


def _require_family_covers(carrier: Tuple[Any, ...],
                           ideals: Mapping[FrozenSet, PairIdeal]) -> None:
    """A reconstruction (5.2) reads the relation at EVERY unordered pair, so the family owes every
    one of them. The count guard rides here too (§7.83): a one-state carrier has no pairs at all,
    and the block roster it would return is the vacuous positive §7.80 names."""
    if len(carrier) < 2:
        raise DegenerateCarrierRefusal(
            "a reconstruction needs at least two states; over a smaller carrier the pair family is "
            "empty and the block roster carries no information at all",
            carrier_size=len(carrier))
    wanted = {frozenset((x, y)) for i, x in enumerate(carrier) for y in carrier[i + 1:]}
    missing = wanted - set(ideals)
    if missing:
        raise CarrierRefusal(
            "the labeled family does not cover every unordered pair of its declared carrier, so "
            "(5.2)'s relation is undefined somewhere on the grid it is being read over",
            n_missing=len(missing), carrier_size=len(carrier))


def _require_antichain(corners: Tuple[Tuple[int, int], ...]) -> None:
    ordered = all(corners[i][0] < corners[i + 1][0] and corners[i][1] > corners[i + 1][1]
                  for i in range(len(corners) - 1))
    require(ordered, PairIdealsIntegrityError,
            "the returned minimal generators form a Pareto ANTICHAIN ordered a_1 < ... < a_r with "
            "b_1 > ... > b_r (Thm 3.1 (3.3))",
            "a returned corner dominates another, so the generator set is not minimal",
            corners=corners)


def _require_generates(corners: Tuple[Tuple[int, int], ...],
                       grades: Tuple[Tuple[int, int], ...]) -> None:
    covers = all(any(a <= p and b <= h for a, b in corners) for p, h in grades)
    attained = set(corners) <= set(grades)
    require(covers and attained, PairIdealsIntegrityError,
            "the antichain generates exactly the observed separation upset (Thm 3.1 (3.4)): every "
            "observed separating grade dominates a corner, and every corner is itself observed",
            "the corner set and the observed grades generate different upsets",
            corners=corners, n_grades=len(grades))


def _require_equivalence(blocks: Tuple[FrozenSet[Any], ...],
                         related: Callable[[Any, Any], bool]) -> None:
    offending = None
    for block in blocks:
        members = tuple(block)
        for i, x in enumerate(members):
            for y in members[i + 1:]:
                if not related(x, y):
                    offending = (x, y)
                    break
            if offending is not None:
                break
        if offending is not None:
            break
    require(offending is None, PairIdealsIntegrityError,
            "the reconstructed relation (5.2) is an EQUIVALENCE on the declared carrier (note §5: "
            "the trace construction makes it one automatically; §6.7's control shows an ARBITRARY "
            "family of pairwise ideals need not even be transitive)",
            "two states share a block without being pairwise blind", pair=offending)


def validate_chain(chain: GrammarChain) -> None:
    """Every §1 hypothesis, checked explicitly on the caller's object. Ordered so each check runs
    on data the earlier ones have already made well-formed — totality before conservativity, in
    particular, so a missing trace is refused as a missing trace and not raised as a KeyError."""
    if not chain.carrier:
        raise EmptyChainRefusal("the declared carrier is empty", part="carrier", size=0)
    if not chain.rosters:
        raise EmptyChainRefusal("the declared stage list is empty", part="rosters", size=0)

    horizon = chain.depth_horizon
    if isinstance(horizon, bool) or not isinstance(horizon, int) or horizon < 0:
        raise ChainShapeRefusal("the declared depth horizon must be a natural number",
                                value=horizon)
    if len(chain.traces) != len(chain.rosters):
        raise ChainShapeRefusal(
            "every declared stage owes a trace table (§1.2's totality is per stage)",
            n_rosters=len(chain.rosters), n_traces=len(chain.traces))
    try:
        carrier_set = set(chain.carrier)
    except TypeError as exc:
        raise CarrierRefusal(
            "the carrier holds an unhashable state; a carrier is a finite set presented in an "
            "order, and its states index the trace tables") from exc
    if len(carrier_set) != len(chain.carrier):
        raise CarrierRefusal("the declared carrier repeats a state",
                             carrier_size=len(chain.carrier))

    for stage, roster in enumerate(chain.rosters):
        if not roster:
            raise EmptyChainRefusal("a declared stage has an empty word roster; §1.5 puts the "
                                    "empty word in W_0 and nestedness keeps it there",
                                    part="roster", stage=stage)
        for word in roster:
            if not isinstance(word, tuple):
                raise ChainShapeRefusal("a declared word is not a tuple of letters",
                                        stage=stage, word=word)
            if len(word) > horizon:
                raise ChainShapeRefusal(
                    "a declared word is longer than the declared depth horizon; the box IS the "
                    "declared reduct, and a corner outside it is a claim this drawer cannot make",
                    stage=stage, word=word, depth_horizon=horizon)
        if len(set(roster)) != len(roster):
            raise ChainShapeRefusal("a declared roster repeats a word", stage=stage)

    for stage, roster in enumerate(chain.rosters):
        admitted = set(roster)
        if () not in admitted:
            raise PrefixClosureRefusal(
                "the empty word is not admitted at this stage; §1.5 puts epsilon in W_0 carrying "
                "the complete declared present observation, and the grade-(0,0) case of (2.2) is "
                "defined by that convention alone", stage=stage)
        for word in roster:
            for k in range(len(word)):
                if word[:k] not in admitted:
                    raise PrefixClosureRefusal(
                        "a declared roster is not prefix-closed (§1)",
                        stage=stage, word=word, absent_prefix=word[:k])

    for stage in range(len(chain.rosters) - 1):
        later = set(chain.rosters[stage + 1])
        dropped = tuple(w for w in chain.rosters[stage] if w not in later)
        if dropped:
            raise NestedBreadthRefusal(
                "W_p is not contained in W_{p+1} (§1.1). The §6.1 control: separation that "
                "disappears upward is not an upset, and no monomial ideal represents it — "
                "containing v would force containing uv",
                stage=stage, dropped_words=dropped[:4], n_dropped=len(dropped))

    for stage, roster in enumerate(chain.rosters):
        table = chain.traces[stage]
        for x in chain.carrier:
            for word in roster:
                if (x, word) not in table:
                    raise PartialTraceRefusal(
                        "a declared word has no trace at a declared state; §1.2 requires TOTAL "
                        "typed traces, and §6.4's control shows what an absence costs — a refusal "
                        "read as a missing word lets two states be declared equal",
                        stage=stage, state=x, word=word)

    # Consecutive stages suffice for the full (1.2): trace equality is transitive along the chain.
    for stage in range(len(chain.rosters) - 1):
        older, newer = chain.traces[stage], chain.traces[stage + 1]
        for x in chain.carrier:
            for word in chain.rosters[stage]:
                if newer[(x, word)] != older[(x, word)]:
                    raise NonconservativeTraceRefusal(
                        "an old word's trace changed at a later stage, violating (1.2). The §6.2 "
                        "control, and the one (3.5)'s proof leans on directly: 'nestedness admits "
                        "w at stage p, and conservativity preserves its distinguishing trace "
                        "there'. Nested syntax does not save it",
                        stage=stage + 1, state=x, word=word,
                        old_trace=older[(x, word)], new_trace=newer[(x, word)])


# ---- the readers -------------------------------------------------------------------------------

def first_admission(chain: GrammarChain) -> Dict[Tuple[Any, ...], int]:
    """nu(w) = min{p : w in W_p} (1.4), for every word the chain ever admits."""
    nu: Dict[Tuple[Any, ...], int] = {}
    for stage, roster in enumerate(chain.rosters):
        for word in roster:
            if word not in nu:
                nu[word] = stage
    return nu


def _pair_ideal(chain: GrammarChain, nu: Mapping[Tuple[Any, ...], int],
                x: Any, y: Any) -> PairIdeal:
    """Def 2.1 (2.2) literally: a word contributes the generator exponent (nu(w), |w|) exactly when
    its traces at STAGE nu(w) disagree. Conservativity — validated, never assumed — is what makes
    that stage the right one to read and makes the answer independent of every later stage."""
    grades: List[Tuple[int, int]] = []
    for word, stage in nu.items():
        table = chain.traces[stage]
        if table[(x, word)] != table[(y, word)]:
            grades.append((stage, len(word)))
    corners = pareto_corners(grades)
    _require_antichain(corners)
    _require_generates(corners, tuple(grades))
    if not corners:
        kind = IDEAL_BLIND_TO_HORIZON
    elif corners == ((0, 0),):
        kind = IDEAL_UNIT
    else:
        kind = IDEAL_PROPER
    return PairIdeal(left=x, right=y, corners=corners, kind=kind,
                     breadth_horizon=chain.breadth_horizon, depth_horizon=chain.depth_horizon)


def pair_ideal(chain: GrammarChain, x: Any, y: Any) -> PairIdeal:
    """J_{x,y} (Def 2.1) on a validated chain, as its Pareto corner set."""
    validate_chain(chain)
    _require_pair(chain.carrier, x, y)
    return _pair_ideal(chain, first_admission(chain), x, y)


def ideal_family(chain: GrammarChain) -> IdealFamily:
    """The labeled family (5.1) over every unordered pair of the carrier."""
    validate_chain(chain)
    if len(chain.carrier) < 2:
        raise DegenerateCarrierRefusal(
            "the pair family over a carrier with fewer than two states is EMPTY, so '(5.2) "
            "reconstructs every E_{p,h}' would hold on it for the reason that there is nothing to "
            "reconstruct (§7.80/§7.83: the guard belongs at the count that selects the claim)",
            carrier_size=len(chain.carrier))
    nu = first_admission(chain)
    ideals: Dict[FrozenSet, PairIdeal] = {}
    for i, x in enumerate(chain.carrier):
        for y in chain.carrier[i + 1:]:
            ideals[frozenset((x, y))] = _pair_ideal(chain, nu, x, y)
    return IdealFamily(carrier=tuple(chain.carrier), ideals=ideals,
                       breadth_horizon=chain.breadth_horizon,
                       depth_horizon=chain.depth_horizon)


# ---- the ergonomic constructor -----------------------------------------------------------------

def chain_from_transition_system(states: Iterable[Any],
                                 letters: Iterable[Tuple[Any, int]],
                                 delta: Callable[[Any, Any], Any],
                                 b: Callable[[Any, Any], Any],
                                 c: Callable[[Any], Any],
                                 *, breadth_horizon: int, depth_horizon: int) -> GrammarChain:
    """Build the §1 staged presentation from a declared finite transition system.

    `letters` is an ordered roster of (letter, birth stage) pairs, so breadth grows by ADMITTING
    LETTERS: W_p is every word of length at most `depth_horizon` over the letters born at stage at
    most p. That roster is prefix-closed (§1) and nested (§1.1) by construction, and the complete
    labeled run does not depend on the stage, so the chain is conservative (1.2) by construction
    too. A letter born after `breadth_horizon` is simply never admitted — which is how a caller
    declares a system whose separating witness lives ABOVE the horizon.

    The trace is the note's (1.1) complete typed trace, spelled out as the labeled run
    (c(x), b(x,a_1), c(x_1), b(x_1,a_2), ..., c(x_n)) — the same object `crystallize.py` groups by,
    which is what makes the two routes comparable AT ALL. The independence the gate exercises is in
    how E_{p,h} is derived from that object, not in the object.

    Totality is enforced, not assumed: a transition that raises or leaves the declared carrier is a
    PartialTraceRefusal, never a silent self-loop."""
    for name, value in (("breadth_horizon", breadth_horizon), ("depth_horizon", depth_horizon)):
        if isinstance(value, bool) or not isinstance(value, int) or value < 0:
            raise ChainShapeRefusal(f"{name} must be a natural number", coordinate=name,
                                    value=value)
    carrier = tuple(states)
    if not carrier:
        raise EmptyChainRefusal("no states were declared", part="carrier", size=0)
    letter_roster = tuple(letters)
    carrier_set = set(carrier)

    def step(x: Any, a: Any) -> Any:
        try:
            nxt = delta(x, a)
        except Exception as exc:                       # noqa: BLE001 - retyped, never swallowed
            raise PartialTraceRefusal(
                "the declared transition failed; §1.2 wants a TOTAL typed trace, so totalize with "
                "a distinct terminal outcome (STOP/REFUSAL/...) rather than leaving the letter "
                "inadmissible", state=x, letter=a) from exc
        if nxt not in carrier_set:
            raise PartialTraceRefusal(
                "the declared transition left the declared carrier, so the trace of a longer word "
                "is undefined", state=x, letter=a, target=nxt)
        return nxt

    def run(x: Any, word: Tuple[Any, ...]) -> Tuple[Any, ...]:
        out = [c(x)]
        cur = x
        for a in word:
            out.append(b(cur, a))
            cur = step(cur, a)
            out.append(c(cur))
        return tuple(out)

    rosters: List[Tuple[Tuple[Any, ...], ...]] = []
    traces: List[Dict[Tuple[Any, Tuple[Any, ...]], Any]] = []
    for stage in range(breadth_horizon + 1):
        alphabet = tuple(a for a, birth in letter_roster if birth <= stage)
        roster: List[Tuple[Any, ...]] = [()]
        frontier: List[Tuple[Any, ...]] = [()]
        for _ in range(depth_horizon):
            frontier = [w + (a,) for w in frontier for a in alphabet]
            roster.extend(frontier)
        rosters.append(tuple(roster))
        traces.append({(x, w): run(x, w) for x in carrier for w in roster})

    chain = GrammarChain(carrier=carrier, rosters=tuple(rosters), traces=tuple(traces),
                         depth_horizon=depth_horizon)
    validate_chain(chain)                    # the builder validates its own output
    return chain

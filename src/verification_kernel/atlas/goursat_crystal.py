"""atlas/goursat_crystal.py — the incidence span's transmitted symmetry, by Goursat

(the s66 wave-2 translation of the MECHANICS development
`developments/NEARBY_MONODROMY_WALL_INERTIA_COMPARISON_SPANS_AND_SQUARE_ROOT_CONTROL.md`,
working-tree sha256 `e675f6e47204a31a2ab5ffcdffd10b1448e866ad3f8754c6371d69e1e78f8ce9`,
authority WORKING_DRAFT, review verdict `PASS_AT_MATHEMATICAL_WORKING_DRAFT_SCOPE` (the review's
LAST superseding section, §8, per the intake page's M-C rule); charter row [B-56] at
atlas_tools/docs/DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §8. Every statement below is cited AT
ITS NUMBER in the note at THAT digest; the note is the authority for the mathematics and this
module is the authority for nothing but its own execution.

REVIEW-BYTE DRIFT, RECORDED NOT SMOOTHED (the M-C/M-D discipline). The review of record pins a
"postrepair, PRE-ROUTING" theorem sha256 `8A5A7EC1…` at 36,397 bytes / 1,646 lines. Current bytes
are `e675f6e4…` at 36,573 bytes / 1,648 lines: +2 lines and +176 bytes. Removing the two-line
routing header (the review back-link, 150 bytes) does NOT reproduce the pinned digest — 26 bytes
remain unexplained — and the note is UNTRACKED in the MECHANICS working tree (napkin 0s), so no
history can pin the direction. HONEST RECORD: drifted, magnitude known, direction unknown. This
drawer is built against CURRENT bytes and both digests are recorded here. The drift is small and
the review's §§1–3 (the group-theoretic core this drawer implements) reported no defect, but the
"reviewed PASS" authority for the exact current bytes is UNSUPPORTED pending re-diff.

WHAT THIS DRAWER IS. A comparison between two symmetry groups is NOT a presumed arrow between
them — it is a SPAN, and the span carries strictly more information than either endpoint. Given
one selected incidence witness with endpoint homomorphisms

    G <--p-- E --q--> H

this drawer computes, exactly and on finite groups presented by explicit multiplication tables,
what symmetry the incidence actually transmits:

  `goursat_crystal`     Thm 2.1 (0.6): N_U = p(ker q) is normal in A = p(E), N_W = q(ker p) is
                        normal in B = q(E), and Θ_h : A/N_U → B/N_W, p(e)N_U ↦ q(e)N_W, is a
                        canonical isomorphism — the INCIDENCE-TRANSMITTED SYMMETRY CRYSTAL, the
                        maximal common quotient of the endpoint symmetries. The drawer builds Θ_h
                        explicitly and verifies well-definedness, bijectivity and the homomorphism
                        law, then builds its inverse by the note's own symmetric formula.
  `goursat_normal_form` §2.1 (2.5)–(2.9): the endpoint relation S_h = (p,q)(E) ≤ A × B, the
                        classification tuple (A, N_U; B, N_W; Θ_h) (2.7), the pure incidence gauge
                        K_0 = ker p ∩ ker q (2.8), and the exact sequence 1 → K_0 → E → S_h → 1
                        (2.9) verified by order and by kernel. "The Goursat crystal does not erase
                        the need to record K_0 at the full groupoid grain."
  `graph_threshold`     Thm 3.1: the span is the graph of a unique surjective homomorphism
                        φ_h : A → B EXACTLY when N_W = 1 (3.2), and then ker φ_h = N_U (3.3); it
                        is an isomorphism exactly when both one-sided kernels vanish (3.4). The
                        threshold is decided by two independent routes — the kernel route and a
                        direct functionality test of the relation S_h — required to agree.
  `wall_quotient_certificate`  §2.2 (2.10)–(2.13): B/N_W is the FINEST quotient of the reachable
                        wall group making the incidence functional. Certified by EXHAUSTIVE
                        enumeration of the normal subgroups of B: M is admissible iff N_W ⊆ M, and
                        the finest admissible one is N_W itself. The universal property is
                        computed, not asserted.
  `coarse_map`          §3.1 (3.7)/(3.8): the selector-free surjection A → B/N_W with kernel N_U,
                        available even when N_W ≠ 1. "It is the common transmitted crystal, not a
                        choice of one wall endpoint from each incidence fiber."
  `liftable_restriction` §1.2 (1.6)/(1.7): the comparison attached to an ACTUAL holonomy image,
                        A_U = G_U ∩ p(E) and B_U = q(p^{-1}(G_U)), with (3.6)'s extra condition
                        for a map total on all of G_U.
  `section_classifier`  §3.2/§3.3: a coherent packet-level lift is a HOMOMORPHIC section of the
                        pullback (3.9)/(3.11), a strictly separate gate from the graph criterion.
                        Four statuses (3.16), and (3.19)'s rule that section ambiguity disappears
                        at the wall exactly when it lands in ker q.
  `square_root_control` §5: the actual complex square-root family as a declared finite object —
                        (5.33) p = q = id with K_0 = N_U = N_W = 1, Theorem 5.1's (5.36)–(5.39),
                        and Prop 5.2's two-component classifier (5.41)/(5.42) with the actual
                        family selecting the nontrivial component.
  `control_table`       §6.1 (6.1)'s four separating controls computed verbatim, including the
                        "equal groups, ambiguous" row: isomorphic endpoint groups with NO canonical
                        identification. "Endpoint group type is not incidence transport."

NAME PROVENANCE (§7.71's homonym ledger; the intake page §4 already records `crystallization` as
three objects in one span). This note's "crystal" is a SIXTH sense and the ledger needs the row:
here a crystal is the GROUP-THEORETIC MAXIMAL COMMON QUOTIENT A/N_U ≅ B/N_W of a span of finite
groups (0.6). It is NOT:

  * the LATTICE FIXED-POINT sense of [A-40], shipped as `atlas/normal_forms.py` — there a crystal
    is a support-indexed common fixed locus of closure/interior operators on one lattice;
  * `atlas/guard_atoms.py`'s `FiniteGuardCrystal` — a typed guard quotient over a control-sort set;
  * the AXIS-RELATIVE QUOTIENT sense of [A-6], shipped as `atlas/axis_congruence.py`;
  * the TOWER-STABILIZATION sense of [A-10]/F5, shipped as `atlas/tower_cert.py`; or
  * `atlas/crystallize.py`'s NERODE fixed point.

The note's §7.2 states the one genuine relation among them and it is a DUALITY, not an identity:
"The canonical state quotient collapses every input distinction that no declared future can see.
The Goursat wall quotient collapses only those output distinctions that a single open symmetry
cannot choose between." One removes unobservable INPUT variation; the other removes unavoidable
OUTPUT ambiguity. §2.2 says so directly — "This variance is not the variance of the canonical state
quotient" — so a consumer must not read a crystallize.py or axis_congruence.py verdict off this
drawer, nor the reverse. Nothing here imports or delegates to any of them, and no public name below
repeats their vocabulary or `nonthin_comparison.py`'s (`Comparison…`, `Endpoint…`,
`DomainSpanFactorization`, `Descent`).

THE DECLARED REDUCT — TRANSCRIBED CANDIDATE, NOTHING ADOPTED (§7.69's instantiation-clause
discipline; no MECHANICS statement licenses this reduction, so the clause is OWED by the formal
side and stated here as a candidate only):

    "Theorems 2.1, 3.1, 5.1, Proposition 5.2, and Sections 2.1, 2.2, 3.1, 3.4 and 6.1 survive
    verbatim on the declared reduct in which G, E and H are finite groups supplied as explicitly
    enumerated carriers with total multiplication tables, and p, q are supplied as total value
    tables verified to be homomorphisms. Every displayed subgroup, quotient, image, kernel and
    normal-subgroup family is finite and computed by enumeration; no set is represented by a
    predicate. The proofs of §§2–3 are elementwise coset arguments over exactly these objects and
    use no property of G, E, H beyond finiteness of the enumeration. The fundamental group Π of
    (1.4) enters only through Hom(Π, −): for Π free of rank one — the case of the square-root
    family (0.12) — a homomorphism is exactly the image of the generator, so ker ρ and im ρ are
    computed exactly as an integer modulus and a cyclic subgroup; for finite Π the section problem
    (3.11) is decided by enumerating the subgroups of the pullback."

THE DISPOSITION LADDER (§7.72, enforced BY TYPE — no consumer can witness one rung by another):

  SEMANTIC (values in this drawer's own codomain, NEVER exceptions)
    GRAPH_STATUSES        Thm 3.1's exact threshold: SPAN_ISOMORPHISM / GRAPH_OF_MAP / COARSE_ONLY
    TRANSMISSION_STATUSES §7.5's relational positions: FULLY / PARTIALLY / NOTHING transmitted
    SECTION_STATUSES      (3.16)'s four rows, from no coherent comparison to multiple laws
  META-LEVEL refusal (malformed input declined; `AtlasRefusal` leaves, registered codes)
    the presentation is not the declared reduct at all: a table that is not a finite group, a
    value table that is not a homomorphism, a span whose two legs do not share an apex, a supplied
    subgroup that is not one, an enumeration outside the declared budget, an empty carrier.
  INTEGRITY halt (`GoursatCrystalIntegrityError` via `refusal.require`; §7.75)
    a theorem this drawer asserts ABOUT ITS OWN OUTPUT failed on well-formed input: an image that
    is not a subgroup, N_U or N_W disagreeing between the kernel route (0.5) and the subdirect
    route (2.6), the normality claims of Thm 2.1, Θ_h ill defined / not bijective / not
    multiplicative, the two Θ_h routes disagreeing, |A/N_U| ≠ |B/N_W|, (2.9)'s order identity or
    kernel identity, Thm 3.1's two routes disagreeing, φ_h's kernel differing from N_U, or the
    §2.2 admissible-quotient family failing to be exactly the filter above N_W.

INHABITATION — the §7.80/§7.83 census. THE TRAP THIS NOTE CARRIES is a TRUE-BUT-EMPTY positive:

  |E| = 1        DATA, and the sharpest adversary in the drawer. A = B = 1, so N_U = N_W = 1 and
                 Thm 3.1 reports SPAN_ISOMORPHISM — a correct statement about trivial groups that
                 a consumer will read as "the endpoint symmetries are identified" while NOTHING is
                 transmitted and both endpoints are entirely unreached. The verdict is therefore
                 never published alone: `crystal_order`, `crystal_trivial`, `transmission`,
                 `unliftable_open_index` [G:A] and `unreached_wall_index` [H:B] ride beside it
                 (§7.5: "inertia outside B is not reached at all"), and the gate plants exactly
                 this span against a reader that concludes transport from SPAN_ISOMORPHISM.
  |G| = 0        REFUSED (`EmptyGroupRefusal`). A group carrier contains at least its identity;
                 an empty carrier is the absence of a presentation, not a small instance of one.
  A = 1          DATA with `crystal_trivial` True: the quotient A/N_U is the trivial group and
                 Θ_h's universally quantified well-definedness ranges over one coset.
  ker p = 1      DATA. Then N_W = 1 and the graph threshold holds; this is (3.14)'s setting, where
                 the endpoint law forms and a coherent section still does NOT exist.
  Π free rank 1  DATA. Hom(Z, X) ≅ X as a set, so `free_cyclic_sections` enumerates the fiber
                 p^{-1}(g) and the classifier's statuses are decided exactly.

NONCLAIMS (the note's §9, carried; each is a permanent scope ceiling of this drawer). This drawer
does not claim: a canonical map from nearby monodromy to wall inertia without a selected complete
incidence witness; that isomorphic endpoint groups determine an incidence relation; that the graph
criterion supplies a coherent multiplicative section; that elementwise incidence lifts satisfy
group relations; that the Goursat crystal retains pure incidence gauge; that wall inertia is
monodromy of the wall point; that branch count determines monodromy, inertia or transmitted
symmetry; conservation of group order, rank, branch number or isotropy across a wall; equality of a
chosen-sheet stabilizer and unchosen-packet inertia; the full automorphism group of
ℂ[ε]/(ε²); an ordinary specialization morphism replacing (5.27); a global chosen square root; any
analytic, étale, constructible, ramified or complete-packet stack theorem; any nearby-cycle,
vanishing-cycle, perverse-sheaf, derived or exodromy comparison; a quotient-stack identification of
complete-packet inertia; coherent ordinary representability of every structured incidence;
actual-family recognition from abstract representation; a source-grounded ATLAS-TOOLS conformance
result; any neural, biological, physical or population-level interpretation; or adoption, an `MCH-`
identifier, or authorization to push.

THIS DRAWER ADDITIONALLY DOES NOT CLAIM, beyond the note's own list, the parts of the note it does
not implement. It builds NO packet, site, chart, sheaf, local system, or path doctrine: §§4.2–4.3,
5.1–5.5 and 5.7–5.8 enter only as DECLARED FINITE DATA (a group, a homomorphism, a generator
image), so the 37-object product site (5.6), the descent of §5.8, the complete packet cells of
§5.4–5.5, and actual-family recognition are named and NOT verified here. The section classifier
computes π₀ with respect to the WALL-LAW equivalence of (3.19) — two sections are identified when
they induce the same ρ_W — which is a strictly coarser relation than (3.15)'s boundary-framed
incidence conjugacy, whose arrows need the packet data this drawer does not have; `section_pi0` is
therefore reported under its own name and never as the groupoid's π₀.

Exact arithmetic only: ints, tuples and frozensets. No floats anywhere.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import permutations
from typing import Any, Dict, FrozenSet, List, Optional, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- the SEMANTIC disposition vocabularies (§7.72's first rung: values, never exceptions) -------

# Thm 3.1's exact thresholds (3.2)/(3.3)/(3.4).
SPAN_ISOMORPHISM = "SPAN_ISOMORPHISM"      # N_U = N_W = 1 (3.4): phi_h is an isomorphism A -> B
GRAPH_OF_MAP = "GRAPH_OF_MAP"              # N_W = 1, N_U != 1 (3.2): a surjection with kernel N_U
COARSE_ONLY = "COARSE_ONLY"                # N_W != 1: only the selector-free (3.7) forms
GRAPH_STATUSES: Tuple[str, ...] = (SPAN_ISOMORPHISM, GRAPH_OF_MAP, COARSE_ONLY)

# §7.5's relational positions of the transmitted crystal. "These are relational positions, not
# temporal depletion laws." Read against the LIFTABLE endpoint image A, never against G.
FULLY_TRANSMITTED = "FULLY_TRANSMITTED"        # N_U = 1: no liftable open symmetry dies
PARTIALLY_TRANSMITTED = "PARTIALLY_TRANSMITTED"   # 1 != A/N_U != A
NOTHING_TRANSMITTED = "NOTHING_TRANSMITTED"    # A/N_U = 1: the crystal is trivial
TRANSMISSION_STATUSES: Tuple[str, ...] = (
    FULLY_TRANSMITTED, PARTIALLY_TRANSMITTED, NOTHING_TRANSMITTED)

# (3.16)'s four exact statuses of the section classifier. The third and fourth are separated by
# (3.19): section ambiguity disappears at the wall exactly when it lands in ker q.
NO_COHERENT_COMPARISON = "NO_COHERENT_COMPARISON"     # Cmp is empty
FORCED_COMPARISON = "FORCED_COMPARISON"               # Cmp is a point
RESIDUAL_GAUGE = "RESIDUAL_GAUGE"                     # one wall law, several sections
MULTIPLE_LAWS = "MULTIPLE_LAWS"                       # several wall laws; a selector is extra
SECTION_STATUSES: Tuple[str, ...] = (
    NO_COHERENT_COMPARISON, FORCED_COMPARISON, RESIDUAL_GAUGE, MULTIPLE_LAWS)

# §1.1's orientation convention, as a typed field AND a callable (§7.74/§7.82): "Use the exit
# convention v : W -> U. ... If an entrance convention is selected instead, the displayed endpoint
# order reverses. Nothing reverses the underlying structured correspondence without a separately
# supplied adjoint or opposite-correspondence doctrine."
ORIENTATION_EXIT = "exit"
ORIENTATION_ENTRANCE = "entrance"
ORIENTATIONS: Tuple[str, ...] = (ORIENTATION_EXIT, ORIENTATION_ENTRANCE)

# §4.2's five automorphism objects, which "remain distinct". A declared roster (§7.86) so a
# consumer naming one of them is checked against the vocabulary instead of a free string.
AUTOMORPHISM_OBJECTS: Tuple[str, ...] = (
    "open_packet_inertia",          # 1. I_U(P_U)
    "wall_packet_inertia",          # 2. I_W(P_W)
    "incidence_witness_inertia",    # 3. I_v(h)
    "completion_inertia",           # 4. boundary-invisible full-path completion inertia
    "representation_gauge",         # 5. coherent-representation gauge
)
# The span (0.3) relates the FIRST THREE only: "It supplies no automatic map from completion
# inertia or representation gauge to wall inertia."
SPAN_RELATES: Tuple[str, ...] = AUTOMORPHISM_OBJECTS[:3]

# §6.1's four separating controls, by the note's own row names.
CONTROL_PERFECT = "perfect_square_root"
CONTROL_MONODROMY_DIES = "monodromy_dies"
CONTROL_WALL_INERTIA_APPEARS = "wall_inertia_appears"
CONTROL_EQUAL_AMBIGUOUS = "equal_groups_ambiguous"
CONTROL_ROWS: Tuple[str, ...] = (
    CONTROL_PERFECT, CONTROL_MONODROMY_DIES, CONTROL_WALL_INERTIA_APPEARS,
    CONTROL_EQUAL_AMBIGUOUS)

# Prop 5.2 (5.42): the two components of the comparison-decorated extension classifier.
COMPONENT_TRIVIAL = "triv"
COMPONENT_SQUARE_ROOT = "sq"
EXTENSION_COMPONENTS: Tuple[str, ...] = (COMPONENT_TRIVIAL, COMPONENT_SQUARE_ROOT)

# declared enumeration budgets (§7.83: never quietly start an enumeration whose size the caller did
# not declare). The subgroup lattice and the section search are the cardinality-consuming sites.
MAX_ORDER = 32                 # |G|, |E|, |H|
MAX_SUBGROUPS = 512            # the enumerated subgroup lattice of one group
MAX_PULLBACK_ORDER = 256       # |Pi x_G E|


# ---- the META-LEVEL rung: malformed input, declined (§7.72; atlas/refusal.py owns the base) -----

class GroupTableRefusal(AtlasRefusal):
    """The supplied carrier and table are not a finite group: a duplicated or unhashable element, a
    table that is not total on the carrier square, a product outside the carrier, a failure of
    associativity, no two-sided identity, or an element without an inverse. The declared reduct
    supplies the multiplication table explicitly and it is validated as such — no set is
    represented by a predicate and no law is assumed from a name."""
    code = "GOURSAT_GROUP_TABLE"


class HomomorphismRefusal(AtlasRefusal):
    """A supplied value table is not a homomorphism of the declared groups: not total on the
    source, a value outside the target, or f(xy) != f(x)f(y) for some pair. §1.1's endpoint maps
    are homomorphisms by hypothesis, and every theorem below quantifies over that hypothesis, so a
    table that fails it is not one of the objects the note's theorems speak about."""
    code = "GOURSAT_HOMOMORPHISM"


class SpanRefusal(AtlasRefusal):
    """The comparison datum is not a span: the two legs do not share their apex group, a leg was
    not built by `hom(...)`, or an orientation outside ORIENTATIONS was declared. (0.3) is the
    canonical datum — "The span (0.3), not a presumed arrow G -> H, is the canonical comparison
    datum" — so a pair of maps that do not meet at one apex is refused rather than repaired."""
    code = "GOURSAT_SPAN"


class SubgroupRefusal(AtlasRefusal):
    """A supplied element set is not a subgroup of the declared group, is not a subset of its
    carrier, or is not normal where the construction requires normality. Used for the declared
    holonomy image G_U of (1.5): "Let G_U := im rho_U <= G" is a hypothesis, and a caller who
    supplies a non-subgroup is outside it."""
    code = "GOURSAT_SUBGROUP"


class EnumerationBudgetRefusal(AtlasRefusal):
    """An enumeration outside the declared budget: a group order above MAX_ORDER, a subgroup
    lattice above MAX_SUBGROUPS, or a pullback above MAX_PULLBACK_ORDER. The theorems are finite,
    not cheap (§7.83); the drawer refuses rather than start a computation whose size the caller did
    not declare."""
    code = "GOURSAT_ENUMERATION"


class GeneratorRefusal(AtlasRefusal):
    """The declared free-cyclic holonomy datum is malformed: a generator image outside the target
    carrier, or a component name outside EXTENSION_COMPONENTS. For Pi free of rank one a
    homomorphism IS the image of the generator (1.4)/(5.40), so that image is the whole datum and
    is validated as an element of the group it is claimed to live in."""
    code = "GOURSAT_GENERATOR"


class EmptyGroupRefusal(EmptyPresentationRefusal):
    """The declared carrier is empty. A group contains at least its identity, so an empty carrier
    is not a small group — it is the ABSENCE of a presentation, on which every displayed image,
    kernel, quotient and isomorphism claim below would hold vacuously (§7.80)."""
    code = "GOURSAT_EMPTY_GROUP"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime (§7.75) -------

class GoursatCrystalIntegrityError(AtlasIntegrityError):
    """A theorem this drawer asserts about ITS OWN OUTPUT failed on well-formed input: an image
    that is not a subgroup, N_U/N_W disagreeing between the kernel route (0.5) and the subdirect
    route (2.6), Thm 2.1's normality, Θ_h ill defined / not bijective / not multiplicative, the two
    Θ_h routes disagreeing, |A/N_U| != |B/N_W|, (2.9)'s order or kernel identity, Thm 3.1's two
    routes disagreeing, ker φ_h != N_U, or §2.2's admissible family failing to be exactly the
    filter above N_W. A RuntimeError outside the ValueError tree: a caller's malformed-input
    handler must not swallow the instrument reading wrong."""
    code = "GOURSAT_INTEGRITY"


# ---- the finite group (the declared reduct's first object) --------------------------------------

@dataclass(frozen=True)
class FiniteGroup:
    """A finite group presented by an explicitly enumerated carrier and a total multiplication
    table. Build with `group(...)`, `cyclic_group(...)`, `trivial_group()`, `direct_product(...)`
    or `symmetric_group(...)`; do not hand-construct.

    `elements` is the canonical enumeration and every printed subgroup, coset and image is listed
    in it. `table[i][j]` is the index of e_i · e_j, `identity` is the neutral element and
    `inverses[i]` the index of e_i^{-1}. `abelian` is published because Thm 2.1's normality claims
    are automatic in the abelian case and load-bearing outside it."""
    name: str
    elements: Tuple[Any, ...]
    table: Tuple[Tuple[int, ...], ...]
    identity: Any
    identity_index: int
    inverses: Tuple[int, ...]
    abelian: bool

    @property
    def order(self) -> int:
        return len(self.elements)

    def index_of(self, x: Any) -> int:
        """The position of an element in the canonical enumeration; refuses a non-element."""
        try:
            return self.elements.index(x)
        except ValueError:
            raise GroupTableRefusal("value is not an element of the declared group",
                                    group=self.name, value=repr(x))

    def mul(self, x: Any, y: Any) -> Any:
        return self.elements[self.table[self.index_of(x)][self.index_of(y)]]

    def inv(self, x: Any) -> Any:
        return self.elements[self.inverses[self.index_of(x)]]

    def order_of(self, x: Any) -> int:
        """The multiplicative order of one element — the exact datum (5.39) needs: for Pi free of
        rank one, ker(n |-> g^n) is exactly (order of g)·Z."""
        a = self.index_of(x)
        cur, n = a, 1
        while cur != self.identity_index:
            cur = self.table[cur][a]
            n += 1
        return n


def _elems(grp: FiniteGroup, indices) -> Tuple[Any, ...]:
    """Index set -> elements in the DECLARED enumeration order."""
    return tuple(grp.elements[i] for i in sorted(indices))


def group(name: str, elements, table) -> FiniteGroup:
    """Build and VALIDATE a finite group from its carrier and total multiplication table.

    `table` is a sequence of rows (or a Mapping (x, y) -> xy) with `table[i][j]` the product
    e_i · e_j, given either as elements or as carrier indices. Every group law is CHECKED:
    closure, associativity over all triples, a two-sided identity, and inverses."""
    if not isinstance(name, str) or not name:
        raise GroupTableRefusal("a group name must be a nonempty string", supplied=repr(name))
    items = tuple(elements)
    if not items:
        raise EmptyGroupRefusal(
            "the declared group carrier is empty: a group contains at least its identity, and "
            "every image, kernel, quotient and isomorphism claim would hold vacuously here",
            group=name)
    if len(items) > MAX_ORDER:
        raise EnumerationBudgetRefusal("the declared group order exceeds the budget",
                                       group=name, order=len(items), budget=MAX_ORDER)
    try:
        distinct = set(items)
    except TypeError:
        raise GroupTableRefusal("the carrier contains an unhashable element", group=name)
    if len(distinct) != len(items):
        raise GroupTableRefusal("the carrier lists an element twice - the carrier is a finite SET",
                                group=name, order=len(items), distinct=len(distinct))
    pos = {x: i for i, x in enumerate(items)}
    n = len(items)

    if isinstance(table, dict):
        rows: List[List[int]] = []
        for x in items:
            row: List[int] = []
            for y in items:
                if (x, y) not in table:
                    raise GroupTableRefusal(
                        "the multiplication table is not total on the carrier square",
                        group=name, missing=(repr(x), repr(y)))
                row.append(_cell_index(name, pos, table[(x, y)]))
            rows.append(row)
    else:
        raw = tuple(table)
        if len(raw) != n:
            raise GroupTableRefusal("the multiplication table has the wrong number of rows",
                                    group=name, expected=n, supplied=len(raw))
        rows = []
        for i, r in enumerate(raw):
            cells = tuple(r)
            if len(cells) != n:
                raise GroupTableRefusal("a multiplication table row has the wrong width",
                                        group=name, row=i, expected=n, supplied=len(cells))
            rows.append([_cell_index(name, pos, c) for c in cells])
    tab = tuple(tuple(r) for r in rows)

    identity_index = None
    for e in range(n):
        if all(tab[e][x] == x and tab[x][e] == x for x in range(n)):
            identity_index = e
            break
    if identity_index is None:
        raise GroupTableRefusal("the declared table has no two-sided identity", group=name)

    for x in range(n):
        for y in range(n):
            for z in range(n):
                if tab[tab[x][y]][z] != tab[x][tab[y][z]]:
                    raise GroupTableRefusal(
                        "the declared table is not associative", group=name,
                        offending=(repr(items[x]), repr(items[y]), repr(items[z])))

    inverses: List[int] = []
    for x in range(n):
        found = None
        for y in range(n):
            if tab[x][y] == identity_index and tab[y][x] == identity_index:
                found = y
                break
        if found is None:
            raise GroupTableRefusal("an element has no two-sided inverse", group=name,
                                    element=repr(items[x]))
        inverses.append(found)

    abelian = all(tab[x][y] == tab[y][x] for x in range(n) for y in range(n))
    return FiniteGroup(name=name, elements=items, table=tab, identity=items[identity_index],
                       identity_index=identity_index, inverses=tuple(inverses), abelian=abelian)


def _cell_index(name: str, pos: Dict[Any, int], value: Any) -> int:
    if value in pos:
        return pos[value]
    if isinstance(value, int) and 0 <= value < len(pos):
        return value
    raise GroupTableRefusal("a multiplication table entry lies outside the carrier",
                            group=name, entry=repr(value))


def trivial_group(name: str = "1") -> FiniteGroup:
    """The one-element group. DATA, not a degenerate case: it is the endpoint of (6.1)'s
    `monodromy dies` and `wall inertia appears` rows."""
    return group(name, (0,), ((0,),))


def cyclic_group(n: int, name: Optional[str] = None) -> FiniteGroup:
    """C_n on the residues {0, …, n−1} under addition. C_2 is the note's deck group (5.16)/(5.26)
    and C_4 is the nonsplit-section control (3.14)."""
    if not isinstance(n, int) or n < 1:
        raise GroupTableRefusal("a cyclic order must be a positive integer", supplied=repr(n))
    if n > MAX_ORDER:
        raise EnumerationBudgetRefusal("the declared cyclic order exceeds the budget",
                                       order=n, budget=MAX_ORDER)
    elems = tuple(range(n))
    return group(name or f"C{n}", elems, tuple(tuple((i + j) % n for j in elems) for i in elems))


def direct_product(left: FiniteGroup, right: FiniteGroup,
                   name: Optional[str] = None) -> FiniteGroup:
    """The product group, with elements the ordered pairs. (6.1)'s last row is the span
    G <-pr1- G x G -pr2-> G, and §6.3(3) replaces a diagonal incidence group by C_2 x C_2."""
    elems = tuple((a, b) for a in left.elements for b in right.elements)
    pos = {x: i for i, x in enumerate(elems)}
    if len(elems) > MAX_ORDER:
        raise EnumerationBudgetRefusal("the product order exceeds the budget",
                                       order=len(elems), budget=MAX_ORDER)
    rows = tuple(
        tuple(pos[(left.mul(a1, a2), right.mul(b1, b2))] for (a2, b2) in elems)
        for (a1, b1) in elems)
    return group(name or f"{left.name}x{right.name}", elems, rows)


def symmetric_group(n: int, name: Optional[str] = None) -> FiniteGroup:
    """S_n on the permutations of {0, …, n−1}, composed as (p·q)(k) = p(q(k)).

    Present because Theorem 2.1's normality claims are AUTOMATIC in an abelian group: without a
    nonabelian span the `N_U is normal in A` half of the theorem is never load-bearing, and the
    gate plants S_3 exactly to make it so."""
    if not isinstance(n, int) or n < 1 or n > 4:
        raise EnumerationBudgetRefusal("symmetric groups are supplied for 1 <= n <= 4 only",
                                       supplied=repr(n), budget=MAX_ORDER)
    elems = tuple(permutations(range(n)))
    pos = {x: i for i, x in enumerate(elems)}
    rows = tuple(tuple(pos[tuple(p[q[k]] for k in range(n))] for q in elems) for p in elems)
    return group(name or f"S{n}", elems, rows)


# ---- subgroups, normality, cosets (all by enumeration; no set is a predicate) -------------------

def _closure(grp: FiniteGroup, seed: FrozenSet[int]) -> FrozenSet[int]:
    """The subgroup generated by a set of indices. In a finite group closure under multiplication
    already gives inverses, but the identity is adjoined explicitly so the empty seed is the
    trivial subgroup rather than the empty set."""
    current = set(seed) | {grp.identity_index}
    changed = True
    while changed:
        changed = False
        for x in tuple(current):
            for y in tuple(current):
                z = grp.table[x][y]
                if z not in current:
                    current.add(z)
                    changed = True
    return frozenset(current)


def is_subgroup(grp: FiniteGroup, elements) -> bool:
    """A PARAMETERIZED PREDICATE (§7.82) a gate can feed directly: is the supplied element set a
    subgroup — nonempty, closed under multiplication, and closed under inverses?"""
    try:
        idx = frozenset(grp.index_of(x) for x in elements)
    except GroupTableRefusal:
        return False
    if not idx:
        return False
    return (all(grp.table[a][b] in idx for a in idx for b in idx)
            and all(grp.inverses[a] in idx for a in idx))


def is_normal(grp: FiniteGroup, elements) -> bool:
    """A PARAMETERIZED PREDICATE (§7.82): is the supplied subgroup closed under conjugation? Thm
    2.1's first claim is exactly this for N_U in A and N_W in B."""
    if not is_subgroup(grp, elements):
        return False
    idx = frozenset(grp.index_of(x) for x in elements)
    for g in range(grp.order):
        gi = grp.inverses[g]
        for a in idx:
            if grp.table[grp.table[g][a]][gi] not in idx:
                return False
    return True


def subgroups(grp: FiniteGroup, *, budget: int = MAX_SUBGROUPS) -> Tuple[Tuple[Any, ...], ...]:
    """EVERY subgroup of a finite group, by breadth-first closure from the trivial subgroup.

    Complete: every subgroup is reached by adjoining its elements one at a time, and each
    intermediate closure is a subgroup contained in it. This exhaustive family is what makes §2.2's
    universal property a CERTIFICATE rather than a restatement — the admissible quotients are
    checked against the whole lattice, not against a chosen candidate."""
    trivial = frozenset({grp.identity_index})
    found = {trivial}
    frontier = [trivial]
    while frontier:
        current = frontier.pop()
        for g in range(grp.order):
            if g in current:
                continue
            nxt = _closure(grp, current | {g})
            if nxt not in found:
                if len(found) >= budget:
                    raise EnumerationBudgetRefusal(
                        "the enumerated subgroup lattice exceeds the declared budget",
                        group=grp.name, budget=budget)
                found.add(nxt)
                frontier.append(nxt)
    return tuple(sorted((_elems(grp, s) for s in found), key=lambda s: (len(s), repr(s))))


def normal_subgroups(grp: FiniteGroup, *, budget: int = MAX_SUBGROUPS
                     ) -> Tuple[Tuple[Any, ...], ...]:
    """Every NORMAL subgroup, in the same order — the exact family §2.2's universal property
    quantifies over."""
    return tuple(s for s in subgroups(grp, budget=budget) if is_normal(grp, s))


def _cosets(grp: FiniteGroup, sub: FrozenSet[int]) -> Tuple[FrozenSet[int], ...]:
    """The left cosets gN, in the enumeration order of their least representative."""
    seen: List[FrozenSet[int]] = []
    for g in range(grp.order):
        coset = frozenset(grp.table[g][a] for a in sub)
        if coset not in seen:
            seen.append(coset)
    return tuple(sorted(seen, key=lambda c: min(c)))


# ---- homomorphisms ------------------------------------------------------------------------------

@dataclass(frozen=True)
class GroupHom:
    """One homomorphism of finite groups, as a total value table aligned to the source enumeration.
    Build with `hom(...)`. `image` and `kernel` are computed and published as element tuples; both
    are verified to be subgroups before this object exists."""
    name: str
    source: FiniteGroup
    target: FiniteGroup
    values: Tuple[Any, ...]                  # f(x) for x in source.elements, aligned
    image: Tuple[Any, ...]
    kernel: Tuple[Any, ...]
    injective: bool
    surjective: bool


def is_homomorphism(source: FiniteGroup, target: FiniteGroup, values) -> bool:
    """A PARAMETERIZED PREDICATE (§7.82) a gate can feed a broken table directly: is the supplied
    total value table multiplicative, f(xy) = f(x)f(y), at every pair?"""
    vals = tuple(values)
    if len(vals) != source.order:
        return False
    try:
        idx = [target.index_of(v) for v in vals]
    except GroupTableRefusal:
        return False
    for x in range(source.order):
        for y in range(source.order):
            if idx[source.table[x][y]] != target.table[idx[x]][idx[y]]:
                return False
    return True


def hom(name: str, source: FiniteGroup, target: FiniteGroup, values) -> GroupHom:
    """Build and VALIDATE one homomorphism. `values` is a Mapping x -> f(x) covering the source, or
    a sequence aligned to `source.elements`."""
    if not isinstance(name, str) or not name:
        raise HomomorphismRefusal("a homomorphism name must be a nonempty string",
                                  supplied=repr(name))
    if isinstance(values, dict):
        missing = tuple(repr(x) for x in source.elements if x not in values)
        if missing:
            raise HomomorphismRefusal("the value table is not total on the source carrier",
                                      hom=name, unmapped=missing)
        vals = tuple(values[x] for x in source.elements)
    else:
        vals = tuple(values)
    if len(vals) != source.order:
        raise HomomorphismRefusal("the value table is not total on the source carrier",
                                  hom=name, expected=source.order, supplied=len(vals))
    outside = tuple(repr(v) for v in vals if v not in set(target.elements))
    if outside:
        raise HomomorphismRefusal("a value lies outside the declared target carrier",
                                  hom=name, outside=outside, target=target.name)
    if not is_homomorphism(source, target, vals):
        raise HomomorphismRefusal(
            "the supplied table is not multiplicative - f(xy) = f(x)f(y) fails somewhere, so it is "
            "not one of the endpoint homomorphisms (0.3) the theorems quantify over",
            hom=name, source=source.name, target=target.name)
    idx = [target.index_of(v) for v in vals]
    image = frozenset(idx)
    kernel = frozenset(x for x in range(source.order) if idx[x] == target.identity_index)
    require(is_subgroup(target, _elems(target, image)), GoursatCrystalIntegrityError,
            "the image of a homomorphism is a subgroup of its target",
            f"hom {name!r} produced an image that is not a subgroup",
            hom=name, image=_elems(target, image))
    require(is_normal(source, _elems(source, kernel)), GoursatCrystalIntegrityError,
            "the kernel of a homomorphism is a normal subgroup of its source",
            f"hom {name!r} produced a kernel that is not normal",
            hom=name, kernel=_elems(source, kernel))
    return GroupHom(name=name, source=source, target=target, values=vals,
                    image=_elems(target, image), kernel=_elems(source, kernel),
                    injective=len(kernel) == 1, surjective=len(image) == target.order)


def identity_hom(grp: FiniteGroup, name: str = "id") -> GroupHom:
    return hom(name, grp, grp, grp.elements)


def trivial_hom(source: FiniteGroup, target: FiniteGroup, name: str = "1") -> GroupHom:
    """The constant homomorphism onto the identity — (6.1)'s `monodromy dies` right leg and
    `wall inertia appears` left leg."""
    return hom(name, source, target, tuple(target.identity for _ in source.elements))


def _apply(f: GroupHom, index: int) -> int:
    return f.target.index_of(f.values[index])


def _image_indices(f: GroupHom, subset: FrozenSet[int]) -> FrozenSet[int]:
    return frozenset(_apply(f, x) for x in subset)


def _kernel_indices(f: GroupHom) -> FrozenSet[int]:
    return frozenset(f.source.index_of(x) for x in f.kernel)


def _cross_kernel_image(leg: GroupHom, other: GroupHom) -> FrozenSet[int]:
    """(0.5): N_U := p(ker q) and N_W := q(ker p) — THE CROSS PATTERN, the image under ONE leg of
    the kernel of the OTHER.

    Isolated as its own callable because the natural bug is the UNCROSSED p(ker p), which is
    always trivial: a drawer carrying that bug would report every span as a graph of a map and
    every crystal as everything transmitted. The subdirect route (2.6) is computed independently
    and the two are required to agree, so the bug cannot survive (§7.82)."""
    return _image_indices(leg, _kernel_indices(other))


# ---- the span (0.3): the canonical comparison datum ---------------------------------------------

@dataclass(frozen=True)
class InertiaSpan:
    """One selected incidence's endpoint inertia span G <-p- E -q-> H (0.2)/(0.3). Build with
    `span(...)`.

    "The span (0.3), not a presumed arrow G -> H, is the canonical comparison datum." `left` is the
    open-chamber inertia I_U(P_U), `right` the wall inertia I_W(P_W), and `apex` the complete
    incidence-witness inertia I_v(h) (1.3) — the first three of the five automorphism objects
    §4.2 keeps distinct, and the only three this span relates.

    `orientation` is §1.1's convention as a typed field (§7.74). The declared exit convention
    v : W -> U lists the open endpoint first; under the entrance convention "the displayed endpoint
    order reverses", which `span(...)` performs ONCE at construction, recording both the declared
    convention and the normalized legs so no downstream site has to re-derive it."""
    name: str
    left: FiniteGroup
    apex: FiniteGroup
    right: FiniteGroup
    p: GroupHom
    q: GroupHom
    orientation: str
    reversed_at_build: bool


def _orient(p: GroupHom, q: GroupHom, orientation: str) -> Tuple[GroupHom, GroupHom, bool]:
    """§1.1's convention, applied ONCE and as a callable a gate can feed both ways: under the exit
    convention the legs are listed (open, wall); under the entrance convention the displayed
    endpoint order reverses. "Nothing reverses the underlying structured correspondence without a
    separately supplied adjoint or opposite-correspondence doctrine" — so this reverses the
    DISPLAY, and the underlying pair of homomorphisms is untouched."""
    if orientation == ORIENTATION_EXIT:
        return p, q, False
    return q, p, True


def span(name: str, p: GroupHom, q: GroupHom, *,
         orientation: str = ORIENTATION_EXIT) -> InertiaSpan:
    """Build and VALIDATE the endpoint inertia span. Both legs must share their source — the apex
    E — which is the whole content of "span, not arrow": a pair of maps that do not meet at one
    incidence witness is refused rather than composed into a presumed G -> H."""
    if not isinstance(name, str) or not name:
        raise SpanRefusal("a span name must be a nonempty string", supplied=repr(name))
    for leg in (p, q):
        if not isinstance(leg, GroupHom):
            raise SpanRefusal("span legs must be built with hom(...)",
                              supplied=repr(type(leg).__name__))
    if orientation not in ORIENTATIONS:
        raise SpanRefusal("the declared orientation is outside the vocabulary",
                          supplied=repr(orientation), declared=ORIENTATIONS)
    if p.source.name != q.source.name or p.source.elements != q.source.elements:
        raise SpanRefusal(
            "the two legs do not share an apex - (0.3) is a SPAN out of one incidence-witness "
            "inertia group, not two independent maps",
            left_source=p.source.name, right_source=q.source.name)
    left_leg, right_leg, flipped = _orient(p, q, orientation)
    return InertiaSpan(name=name, left=left_leg.target, apex=left_leg.source,
                       right=right_leg.target, p=left_leg, q=right_leg,
                       orientation=orientation, reversed_at_build=flipped)


# ---- Theorem 2.1 and §2.1: the crystal and the Goursat normal form ------------------------------

def _coset_of(grp: FiniteGroup, sub: FrozenSet[int], a: int) -> FrozenSet[int]:
    return frozenset(grp.table[a][x] for x in sub)


def _coset_list(grp: FiniteGroup, ambient: FrozenSet[int],
                sub: FrozenSet[int]) -> Tuple[FrozenSet[int], ...]:
    """The distinct cosets of `sub` inside the subgroup `ambient`, ordered by least representative."""
    seen: List[FrozenSet[int]] = []
    for a in sorted(ambient):
        c = _coset_of(grp, sub, a)
        if c not in seen:
            seen.append(c)
    return tuple(sorted(seen, key=lambda c: min(c)))


def _covers_exactly(cosets: Tuple[FrozenSet[int], ...], ambient: FrozenSet[int]) -> bool:
    """Lagrange's partition property, as a checkable invariant of an ENUMERATION: the listed cosets
    are pairwise disjoint, cover the ambient subgroup exactly, and account for every element. A
    truncated or duplicated coset list fails it, which is why the check exists here rather than
    being assumed of `_coset_list`."""
    if not cosets:
        return not ambient
    total = 0
    seen: FrozenSet[int] = frozenset()
    for c in cosets:
        if c & seen:
            return False
        seen = seen | c
        total += len(c)
    return seen == ambient and total == len(ambient)


@dataclass(frozen=True)
class GoursatCrystal:
    """Theorem 2.1 (0.6) and the §2.1 normal form (2.5)–(2.9), computed in full.

    `crystal` is Θ_h as an explicit table of coset pairs; `crystal_order` is |A/N_U| = |B/N_W|.
    `transmission` reads §7.5's relational positions off the crystal, and it is published BESIDE
    `graph_status` on purpose: a span whose apex is trivial has N_U = N_W = 1 and is an
    "isomorphism" of two TRIVIAL images while transmitting nothing and reaching neither endpoint.
    `unliftable_open_index` [G:A] and `unreached_wall_index` [H:B] make that visible — "inertia
    outside B is not reached at all" (§7.5).

    `gauge` is K_0 = ker p ∩ ker q (2.8), the pure incidence automorphisms invisible at BOTH
    endpoints, and `exact_sequence_holds` is (2.9) checked by order AND by kernel: "The Goursat
    crystal does not erase the need to record K_0 at the full groupoid grain."

    The classification tuple (2.7) is exactly (`left_image`, `left_kernel`; `right_image`,
    `right_kernel`; `crystal`)."""
    span_name: str
    left_image: Tuple[Any, ...]              # A = p(E) (0.4)
    right_image: Tuple[Any, ...]             # B = q(E) (0.4)
    left_kernel: Tuple[Any, ...]             # N_U = p(ker q) (0.5)
    right_kernel: Tuple[Any, ...]            # N_W = q(ker p) (0.5)
    left_normal: bool                        # N_U normal in A (Thm 2.1)
    right_normal: bool                       # N_W normal in B (Thm 2.1)
    relation: Tuple[Tuple[Any, Any], ...]    # S_h = (p,q)(E) (2.5)
    relation_order: int
    gauge: Tuple[Any, ...]                   # K_0 = ker p cap ker q (2.8)
    gauge_order: int
    exact_sequence_holds: bool               # (2.9)
    left_cosets: Tuple[Tuple[Any, ...], ...]
    right_cosets: Tuple[Tuple[Any, ...], ...]
    crystal: Tuple[Tuple[Tuple[Any, ...], Tuple[Any, ...]], ...]   # Θ_h as coset pairs (0.6)
    crystal_order: int
    crystal_trivial: bool
    transmission: str
    unliftable_open_index: int               # [G : A]
    unreached_wall_index: int                # [H : B]
    orientation: str


def goursat_crystal(sp: InertiaSpan) -> GoursatCrystal:
    """Theorem 2.1: build the incidence-transmitted symmetry crystal and verify every claim.

    TWO INDEPENDENT ROUTES to (N_U, N_W). The kernel route is (0.5) directly; the subdirect route
    reads them off the endpoint relation by (2.6), N_U = {a ∈ A : (a,1) ∈ S_h} and
    N_W = {b ∈ B : (1,b) ∈ S_h}. A disagreement is an integrity halt.

    Θ_h is then BUILT, not asserted: well-definedness is checked over every pair of apex elements
    with the same p-image, bijectivity and the homomorphism law over every coset pair, and the
    inverse is constructed by the note's own symmetric formula ("The same argument with p and q
    interchanged constructs its inverse") and required to invert it."""
    if not isinstance(sp, InertiaSpan):
        raise SpanRefusal("expected a span built with span(...)",
                          supplied=repr(type(sp).__name__))
    G, H, E = sp.left, sp.right, sp.apex
    p, q = sp.p, sp.q
    apex = frozenset(range(E.order))

    A = _image_indices(p, apex)
    B = _image_indices(q, apex)
    N_U = _cross_kernel_image(p, q)                       # (0.5)
    N_W = _cross_kernel_image(q, p)                       # (0.5)

    relation = tuple(sorted({(_apply(p, e), _apply(q, e)) for e in apex}))
    subdirect_left = frozenset(a for (a, b) in relation if b == H.identity_index)   # (2.6)
    subdirect_right = frozenset(b for (a, b) in relation if a == G.identity_index)  # (2.6)
    require(N_U == subdirect_left and N_W == subdirect_right, GoursatCrystalIntegrityError,
            "(2.6): the one-sided kernels read off the endpoint relation S_h agree with the "
            "cross-kernel images (0.5) - N_U = {a : (a,1) in S_h} and N_W = {b : (1,b) in S_h}",
            f"span {sp.name!r} disagrees between the kernel route and the subdirect route",
            span=sp.name, kernel_route_left=_elems(G, N_U),
            subdirect_route_left=_elems(G, subdirect_left),
            kernel_route_right=_elems(H, N_W),
            subdirect_route_right=_elems(H, subdirect_right))

    left_normal = is_normal_in(G, A, N_U)
    right_normal = is_normal_in(H, B, N_W)
    require(left_normal and right_normal, GoursatCrystalIntegrityError,
            "Thm 2.1: N_U = p(ker q) is normal in A = p(E) and N_W = q(ker p) is normal in B",
            f"span {sp.name!r} produced a one-sided kernel that is not normal in its image",
            span=sp.name, left_normal=left_normal, right_normal=right_normal,
            left_kernel=_elems(G, N_U), right_kernel=_elems(H, N_W))

    left_cosets = _coset_list(G, A, N_U)
    right_cosets = _coset_list(H, B, N_W)
    require(_covers_exactly(left_cosets, A) and _covers_exactly(right_cosets, B),
            GoursatCrystalIntegrityError,
            "Thm 2.1: the cosets of N_U in A partition A, and those of N_W in B partition B - "
            "the quotients Theta_h compares are enumerated completely",
            f"span {sp.name!r} produced a coset enumeration that does not cover its image",
            span=sp.name, left_cosets=tuple(_elems(G, c) for c in left_cosets),
            left_image=_elems(G, A), right_cosets=tuple(_elems(H, c) for c in right_cosets),
            right_image=_elems(H, B))
    require(len(left_cosets) == len(right_cosets), GoursatCrystalIntegrityError,
            "Thm 2.1 (0.6): |A/N_U| = |B/N_W| - the two one-sided quotients retain the SAME "
            "maximal transmitted symmetry",
            f"span {sp.name!r} produced quotients of different order",
            span=sp.name, left_order=len(left_cosets), right_order=len(right_cosets))

    left_pos = {c: i for i, c in enumerate(left_cosets)}
    right_pos = {c: i for i, c in enumerate(right_cosets)}
    forward: Dict[int, int] = {}
    for e in sorted(apex):
        source = left_pos[_coset_of(G, N_U, _apply(p, e))]
        target = right_pos[_coset_of(H, N_W, _apply(q, e))]
        prior = forward.get(source)
        require(prior is None or prior == target, GoursatCrystalIntegrityError,
                "Thm 2.1 (0.6): Theta_h is WELL DEFINED - p(e_1)N_U = p(e_2)N_U forces "
                "q(e_1)N_W = q(e_2)N_W",
                f"span {sp.name!r} sends one source coset to two different target cosets",
                span=sp.name, source_coset=_elems(G, left_cosets[source]),
                first_target=_elems(H, right_cosets[prior]) if prior is not None else None,
                second_target=_elems(H, right_cosets[target]))
        forward[source] = target
    require(len(forward) == len(left_cosets), GoursatCrystalIntegrityError,
            "Thm 2.1 (0.6): Theta_h is TOTAL on A/N_U - every coset of the liftable image is the "
            "image of some incidence automorphism",
            f"span {sp.name!r} left a source coset unmapped",
            span=sp.name, mapped=len(forward), cosets=len(left_cosets))
    require(len(set(forward.values())) == len(right_cosets), GoursatCrystalIntegrityError,
            "Thm 2.1 (0.6): Theta_h is BIJECTIVE onto B/N_W",
            f"span {sp.name!r} produced a non-bijective comparison",
            span=sp.name, hit=len(set(forward.values())), cosets=len(right_cosets))

    for i, ci in enumerate(left_cosets):
        for j, cj in enumerate(left_cosets):
            product = _coset_of(G, N_U, G.table[min(ci)][min(cj)])
            image_product = _coset_of(H, N_W,
                                      H.table[min(right_cosets[forward[i]])]
                                      [min(right_cosets[forward[j]])])
            require(forward[left_pos[product]] == right_pos[image_product],
                    GoursatCrystalIntegrityError,
                    "Thm 2.1 (0.6): Theta_h is MULTIPLICATIVE - multiplication is inherited from E",
                    f"span {sp.name!r} produced a comparison that is not a homomorphism",
                    span=sp.name, left_factor=_elems(G, ci), right_factor=_elems(G, cj))

    backward: Dict[int, int] = {}
    for e in sorted(apex):
        source = right_pos[_coset_of(H, N_W, _apply(q, e))]
        target = left_pos[_coset_of(G, N_U, _apply(p, e))]
        prior = backward.get(source)
        require(prior is None or prior == target, GoursatCrystalIntegrityError,
                "Thm 2.1: the symmetric formula with p and q interchanged constructs the INVERSE "
                "of Theta_h, so it is well defined too",
                f"span {sp.name!r} has an ill-defined inverse comparison",
                span=sp.name, source_coset=_elems(H, right_cosets[source]))
        backward[source] = target
    require(all(backward[forward[i]] == i for i in range(len(left_cosets)))
            and all(forward[backward[j]] == j for j in range(len(right_cosets))),
            GoursatCrystalIntegrityError,
            "Thm 2.1: the two symmetric constructions are mutually inverse",
            f"span {sp.name!r} produced comparisons that do not invert each other", span=sp.name)

    gauge = _kernel_indices(p) & _kernel_indices(q)                       # (2.8)
    exact = (E.order == len(gauge) * len(relation)
             and gauge == frozenset(e for e in apex
                                    if (_apply(p, e), _apply(q, e))
                                    == (G.identity_index, H.identity_index)))
    require(exact, GoursatCrystalIntegrityError,
            "(2.9): 1 -> K_0 -> E -> S_h -> 1 is exact - |E| = |K_0| |S_h| and K_0 is exactly the "
            "kernel of E -> S_h",
            f"span {sp.name!r} fails the pure-gauge exact sequence",
            span=sp.name, apex_order=E.order, gauge_order=len(gauge),
            relation_order=len(relation))

    order = len(left_cosets)
    # A TRIVIAL CRYSTAL DOMINATES. N_U = 1 on a trivial image A would otherwise print
    # FULLY_TRANSMITTED for §6.1's `wall inertia appears` row, of which §6.2 says in as many words
    # "Its Goursat crystal is trivial" — nothing is transmitted there, and the reason (nothing was
    # liftable) does not soften the reading.
    if order == 1:
        transmission = NOTHING_TRANSMITTED
    elif len(N_U) == 1:
        transmission = FULLY_TRANSMITTED
    else:
        transmission = PARTIALLY_TRANSMITTED
    return GoursatCrystal(
        span_name=sp.name, left_image=_elems(G, A), right_image=_elems(H, B),
        left_kernel=_elems(G, N_U), right_kernel=_elems(H, N_W),
        left_normal=left_normal, right_normal=right_normal,
        relation=tuple((G.elements[a], H.elements[b]) for a, b in relation),
        relation_order=len(relation), gauge=_elems(E, gauge), gauge_order=len(gauge),
        exact_sequence_holds=exact,
        left_cosets=tuple(_elems(G, c) for c in left_cosets),
        right_cosets=tuple(_elems(H, c) for c in right_cosets),
        crystal=tuple((_elems(G, left_cosets[i]), _elems(H, right_cosets[forward[i]]))
                      for i in range(len(left_cosets))),
        crystal_order=order, crystal_trivial=order == 1, transmission=transmission,
        unliftable_open_index=G.order // len(A), unreached_wall_index=H.order // len(B),
        orientation=sp.orientation)


def is_normal_in(grp: FiniteGroup, ambient: FrozenSet[int], sub: FrozenSet[int]) -> bool:
    """Normality of `sub` in the SUBGROUP `ambient`, not in the whole group. Theorem 2.1 claims
    exactly this: N_U is normal in A = p(E), which need not be normal in G."""
    for a in ambient:
        ai = grp.inverses[a]
        for x in sub:
            if grp.table[grp.table[a][x]][ai] not in sub:
                return False
    return True


def restrict_to_subgroup(grp: FiniteGroup, elements, name: Optional[str] = None) -> FiniteGroup:
    """A subgroup, re-presented as a finite group in its own right. Needed because §1.2 says the
    results "apply to (1.7) after replacing (E, A, B) by (E_U, A_U, B_U)": the restricted objects
    must be the SAME KIND of object, so the restriction is performed and revalidated rather than
    tracked as a subset flag."""
    if not is_subgroup(grp, elements):
        raise SubgroupRefusal("the supplied element set is not a subgroup of the declared group",
                              group=grp.name, supplied=tuple(repr(x) for x in elements))
    items = _elems(grp, frozenset(grp.index_of(x) for x in elements))
    pos = {x: i for i, x in enumerate(items)}
    rows = tuple(tuple(pos[grp.mul(a, b)] for b in items) for a in items)
    return group(name or f"{grp.name}|sub", items, rows)


def _restrict_hom(f: GroupHom, source: FiniteGroup, target: FiniteGroup,
                  name: Optional[str] = None) -> GroupHom:
    return hom(name or f"{f.name}|res", source, target,
               tuple(f.values[f.source.index_of(x)] for x in source.elements))


# ---- Theorem 3.1: the exact graph threshold ------------------------------------------------------

def _relation_fibers(sp: InertiaSpan) -> Dict[int, FrozenSet[int]]:
    """The A-fibers of the endpoint relation S_h: for each p-image, the set of its q-partners.

    Thm 3.1's SECOND route, isolated as its own callable (§7.82) because it must not be derived
    from the kernel criterion it is there to cross-check: "if S_h is the graph of a function and
    k in ker p, then both (1,1) and (1,q(k)) lie in the graph"."""
    fibers: Dict[int, FrozenSet[int]] = {}
    for e in range(sp.apex.order):
        a = _apply(sp.p, e)
        fibers[a] = fibers.get(a, frozenset()) | {_apply(sp.q, e)}
    return fibers


@dataclass(frozen=True)
class GraphThreshold:
    """Theorem 3.1's exact threshold, decided by TWO independent routes.

    `kernel_route` is the criterion as stated, N_W = q(ker p) = 1 (3.2). `functional_route` tests
    the endpoint relation S_h directly: is every A-fiber of the relation a singleton? The theorem
    says these coincide, so a disagreement is an integrity halt.

    `status` is a value in GRAPH_STATUSES. When the threshold holds, `phi` is the unique surjective
    homomorphism (3.1) with `phi_kernel` = N_U (3.3); it is an isomorphism exactly when both
    one-sided kernels vanish (3.4). `ambiguous_witness` names an A-element with two wall partners
    when the threshold fails — the exact reason no map forms."""
    span_name: str
    status: str
    graph_forms: bool
    is_isomorphism: bool
    kernel_route: bool
    functional_route: bool
    phi: Optional[GroupHom]
    phi_kernel: Tuple[Any, ...]
    phi_image: Tuple[Any, ...]
    ambiguous_witness: Optional[Tuple[Any, Tuple[Any, ...]]]
    endpoints_reached: bool


def graph_threshold(sp: InertiaSpan) -> GraphThreshold:
    """Theorem 3.1: the span is the graph of a unique surjective homomorphism exactly when
    N_W = q(ker p) = 1, and then ker φ_h = N_U.

    `endpoints_reached` rides beside the verdict because SPAN_ISOMORPHISM on a span with a trivial
    apex is a true statement about two trivial images and says nothing about G and H (§7.5, §7.80).
    """
    crystal = goursat_crystal(sp)
    G, H, E = sp.left, sp.right, sp.apex
    p, q = sp.p, sp.q
    apex = frozenset(range(E.order))
    A = _image_indices(p, apex)
    B = _image_indices(q, apex)
    N_U = frozenset(G.index_of(x) for x in crystal.left_kernel)
    N_W = frozenset(H.index_of(x) for x in crystal.right_kernel)

    fibers = _relation_fibers(sp)
    functional = all(len(v) == 1 for v in fibers.values())
    kernel_route = len(N_W) == 1
    require(kernel_route == functional, GoursatCrystalIntegrityError,
            "Thm 3.1 (3.2): S_h is the graph of a function iff q(ker p) = 1",
            f"span {sp.name!r} disagrees between the kernel route and the functionality route",
            span=sp.name, kernel_route=kernel_route, functional_route=functional)

    witness = None
    if not functional:
        bad = min(a for a, v in fibers.items() if len(v) > 1)
        witness = (G.elements[bad], _elems(H, fibers[bad]))

    phi = None
    phi_kernel: Tuple[Any, ...] = ()
    phi_image: Tuple[Any, ...] = ()
    if functional:
        a_group = restrict_to_subgroup(G, _elems(G, A), f"{sp.name}:A")
        b_group = restrict_to_subgroup(H, _elems(H, B), f"{sp.name}:B")
        phi = hom(f"phi[{sp.name}]", a_group, b_group,
                  tuple(H.elements[min(fibers[G.index_of(x)])] for x in a_group.elements))
        phi_kernel = phi.kernel
        phi_image = phi.image
        require(frozenset(G.index_of(x) for x in phi.kernel) == N_U,
                GoursatCrystalIntegrityError,
                "Thm 3.1 (3.3): when the graph threshold holds, ker phi_h = N_U = p(ker q)",
                f"span {sp.name!r} produced a map whose kernel is not the one-sided kernel",
                span=sp.name, phi_kernel=phi.kernel, expected=crystal.left_kernel)
        require(phi.surjective, GoursatCrystalIntegrityError,
                "Thm 3.1 (3.1): phi_h is surjective onto B = q(E)",
                f"span {sp.name!r} produced a non-surjective endpoint map", span=sp.name)

    if not functional:
        status = COARSE_ONLY
    elif len(N_U) == 1:
        status = SPAN_ISOMORPHISM
    else:
        status = GRAPH_OF_MAP
    require((status == SPAN_ISOMORPHISM) == (len(N_U) == 1 and len(N_W) == 1),
            GoursatCrystalIntegrityError,
            "Thm 3.1 (3.4): the endpoint map is an isomorphism exactly when BOTH one-sided "
            "kernels vanish",
            f"span {sp.name!r} reported an isomorphism outside (3.4)", span=sp.name, status=status)
    return GraphThreshold(
        span_name=sp.name, status=status, graph_forms=functional,
        is_isomorphism=status == SPAN_ISOMORPHISM, kernel_route=kernel_route,
        functional_route=functional, phi=phi, phi_kernel=phi_kernel, phi_image=phi_image,
        ambiguous_witness=witness,
        endpoints_reached=(len(A) == G.order and len(B) == H.order))


# ---- §2.2: the universal property of the wall quotient, CERTIFIED -------------------------------

@dataclass(frozen=True)
class WallQuotientCertificate:
    """§2.2 (2.10)–(2.13) by exhaustive enumeration of the normal subgroups of B.

    A normal M is ADMISSIBLE when B -> B/M satisfies (2.11): p(e_1) = p(e_2) implies
    q(e_1)M = q(e_2)M. The theorem says the admissible family is exactly the filter above N_W, and
    that the FINEST admissible quotient is B/N_W itself. Both halves are computed here and required
    to agree, so the universal property is a certificate and not a restatement.

    `dual_finest` is the same computation with the legs interchanged — §2.2's closing sentence:
    "Dually, A/N_U removes exactly the liftable open symmetry invisible at the wall"."""
    span_name: str
    normal_subgroup_count: int
    admissible: Tuple[Tuple[Any, ...], ...]
    finest_admissible: Tuple[Any, ...]
    equals_one_sided_kernel: bool
    filter_matches: bool
    coarser_admissible_count: int
    dual_finest: Tuple[Any, ...]


def _admissible(sp: InertiaSpan, leg: GroupHom, other: GroupHom, target: FiniteGroup,
                sub_indices: FrozenSet[int]) -> bool:
    """(2.11) checked DIRECTLY on the fibers of the first leg: every `other`-image over one fiber
    lands in a single coset of the candidate subgroup."""
    fibers: Dict[int, List[int]] = {}
    for e in range(sp.apex.order):
        fibers.setdefault(_apply(leg, e), []).append(_apply(other, e))
    for values in fibers.values():
        first = _coset_of(target, sub_indices, values[0])
        for v in values[1:]:
            if _coset_of(target, sub_indices, v) != first:
                return False
    return True


def wall_quotient_certificate(sp: InertiaSpan) -> WallQuotientCertificate:
    """Certify §2.2: B/N_W is the finest quotient of the reachable wall group that makes the
    incidence functional from A."""
    crystal = goursat_crystal(sp)
    G, H = sp.left, sp.right
    B = frozenset(H.index_of(x) for x in crystal.right_image)
    A = frozenset(G.index_of(x) for x in crystal.left_image)
    N_W = frozenset(H.index_of(x) for x in crystal.right_kernel)
    N_U = frozenset(G.index_of(x) for x in crystal.left_kernel)

    b_group = restrict_to_subgroup(H, _elems(H, B), f"{sp.name}:B")
    candidates = normal_subgroups(b_group)
    admissible: List[Tuple[Any, ...]] = []
    filter_matches = True
    for M in candidates:
        idx = frozenset(H.index_of(x) for x in M)
        ok = _admissible(sp, sp.p, sp.q, H, idx)
        if ok:
            admissible.append(M)
        if ok != (N_W <= idx):
            filter_matches = False
    require(filter_matches, GoursatCrystalIntegrityError,
            "S2.2 (2.12): a quotient B -> B/M makes the incidence functional iff N_W is contained "
            "in M - the admissible family is exactly the filter above the one-sided kernel",
            f"span {sp.name!r} has an admissible quotient outside the filter above N_W",
            span=sp.name, one_sided_kernel=crystal.right_kernel)
    finest = min(admissible, key=len) if admissible else ()
    require(frozenset(H.index_of(x) for x in finest) == N_W, GoursatCrystalIntegrityError,
            "S2.2 (2.13): the FINEST admissible quotient is B/N_W itself",
            f"span {sp.name!r} found a finer admissible quotient than B/N_W",
            span=sp.name, finest=finest, one_sided_kernel=crystal.right_kernel)

    a_group = restrict_to_subgroup(G, _elems(G, A), f"{sp.name}:A")
    dual = [M for M in normal_subgroups(a_group)
            if _admissible(sp, sp.q, sp.p, G, frozenset(G.index_of(x) for x in M))]
    dual_finest = min(dual, key=len) if dual else ()
    require(frozenset(G.index_of(x) for x in dual_finest) == N_U, GoursatCrystalIntegrityError,
            "S2.2 (dual): A/N_U removes exactly the liftable open symmetry invisible at the wall",
            f"span {sp.name!r} disagrees on the dual finest quotient",
            span=sp.name, finest=dual_finest, one_sided_kernel=crystal.left_kernel)
    return WallQuotientCertificate(
        span_name=sp.name, normal_subgroup_count=len(candidates), admissible=tuple(admissible),
        finest_admissible=finest,
        equals_one_sided_kernel=frozenset(H.index_of(x) for x in finest) == N_W,
        filter_matches=filter_matches, coarser_admissible_count=len(admissible) - 1,
        dual_finest=dual_finest)


# ---- §3.1: the selector-free coarse map ---------------------------------------------------------

@dataclass(frozen=True)
class CoarseMap:
    """§3.1 (3.7)/(3.8): the canonical surjection A -> B/N_W, p(e) |-> q(e)N_W, with kernel N_U.

    Available even when N_W != 1, and SELECTOR-FREE: "It is the common transmitted crystal, not a
    choice of one wall endpoint from each incidence fiber." `selector_free` is a published field
    precisely so a consumer cannot mistake it for a chosen lift."""
    span_name: str
    assignments: Tuple[Tuple[Any, Tuple[Any, ...]], ...]     # a |-> q(e)N_W as a coset
    kernel: Tuple[Any, ...]
    surjective: bool
    selector_free: bool


def coarse_map(sp: InertiaSpan) -> CoarseMap:
    """Build (3.7) and verify (3.8): its kernel is exactly N_U."""
    crystal = goursat_crystal(sp)
    G, H = sp.left, sp.right
    N_W = frozenset(H.index_of(x) for x in crystal.right_kernel)
    N_U = frozenset(G.index_of(x) for x in crystal.left_kernel)
    assign: Dict[int, FrozenSet[int]] = {}
    for e in range(sp.apex.order):
        assign[_apply(sp.p, e)] = _coset_of(H, N_W, _apply(sp.q, e))
    identity_coset = _coset_of(H, N_W, H.identity_index)
    kernel = frozenset(a for a, c in assign.items() if c == identity_coset)
    require(kernel == N_U, GoursatCrystalIntegrityError,
            "(3.8): the selector-free coarse map A -> B/N_W has kernel exactly N_U",
            f"span {sp.name!r} produced a coarse map with the wrong kernel",
            span=sp.name, kernel=_elems(G, kernel), expected=crystal.left_kernel)
    reached = {frozenset(c) for c in assign.values()}
    return CoarseMap(
        span_name=sp.name,
        assignments=tuple((G.elements[a], _elems(H, assign[a])) for a in sorted(assign)),
        kernel=_elems(G, kernel), surjective=len(reached) == crystal.crystal_order,
        selector_free=True)


# ---- §1.2: restriction to the liftable holonomy image -------------------------------------------

@dataclass(frozen=True)
class LiftableRestriction:
    """§1.2 (1.6)/(1.7): the comparison attached to an ACTUAL holonomy image G_U.

    `liftable` is A_U, computed by BOTH of (1.6)'s descriptions — p(E_U) and G_U ∩ p(E) — and
    required to agree. `reachable` is B_U. `total_map_on_holonomy` is (3.6): a map total on all of
    G_U needs G_U ⊆ p(E) AND the graph criterion; without the first, "the canonical map is defined
    only on A_U = G_U ∩ p(E)"."""
    span_name: str
    holonomy_image: Tuple[Any, ...]                 # G_U (1.5)
    apex_preimage: Tuple[Any, ...]                  # E_U = p^{-1}(G_U)
    liftable: Tuple[Any, ...]                       # A_U (1.6)
    reachable: Tuple[Any, ...]                      # B_U (1.6)
    routes_agree: bool
    holonomy_inside_image: bool                     # (3.6) first condition
    total_map_on_holonomy: bool
    restricted: InertiaSpan


def liftable_restriction(sp: InertiaSpan, holonomy_image) -> LiftableRestriction:
    """Restrict the span to a declared holonomy image and rebuild it as a span in its own right,
    so every theorem above applies verbatim to (1.7)."""
    G, H, E = sp.left, sp.right, sp.apex
    if not is_subgroup(G, holonomy_image):
        raise SubgroupRefusal(
            "the declared holonomy image is not a subgroup of the open endpoint group - (1.5) "
            "states G_U := im rho_U <= G as a hypothesis",
            group=G.name, supplied=tuple(repr(x) for x in holonomy_image))
    G_U = frozenset(G.index_of(x) for x in holonomy_image)
    E_U = frozenset(e for e in range(E.order) if _apply(sp.p, e) in G_U)
    A_U_direct = _image_indices(sp.p, E_U)
    A_U_meet = G_U & _image_indices(sp.p, frozenset(range(E.order)))
    require(A_U_direct == A_U_meet, GoursatCrystalIntegrityError,
            "(1.6): A_U = p(E_U) = G_U cap p(E) - the two descriptions of the liftable "
            "open-holonomy subgroup agree",
            f"span {sp.name!r} disagrees between the two (1.6) descriptions",
            span=sp.name, image_route=_elems(G, A_U_direct), meet_route=_elems(G, A_U_meet))
    B_U = _image_indices(sp.q, E_U)

    e_group = restrict_to_subgroup(E, _elems(E, E_U), f"{sp.name}:E_U")
    a_group = restrict_to_subgroup(G, _elems(G, A_U_direct), f"{sp.name}:A_U")
    b_group = restrict_to_subgroup(H, _elems(H, B_U), f"{sp.name}:B_U")
    restricted = span(f"{sp.name}|holonomy",
                      _restrict_hom(sp.p, e_group, a_group, f"p[{sp.name}|U]"),
                      _restrict_hom(sp.q, e_group, b_group, f"q[{sp.name}|U]"),
                      orientation=ORIENTATION_EXIT)
    inside = G_U <= _image_indices(sp.p, frozenset(range(E.order)))
    return LiftableRestriction(
        span_name=sp.name, holonomy_image=_elems(G, G_U), apex_preimage=_elems(E, E_U),
        liftable=_elems(G, A_U_direct), reachable=_elems(H, B_U), routes_agree=True,
        holonomy_inside_image=inside,
        total_map_on_holonomy=inside and graph_threshold(restricted).graph_forms,
        restricted=restricted)


# ---- §3.2/§3.3: coherent lifts are a SEPARATE gate ----------------------------------------------

@dataclass(frozen=True)
class Pullback:
    """The group pullback Ê_{ρ,h} = Π ×_G E (0.11)/(3.9) with its projection r (3.10). "An endpoint
    homomorphism is still weaker than a coherent packet-level lift"; this object is where the
    second, independent gate lives."""
    group: FiniteGroup
    r: GroupHom                                   # Ê -> Pi (3.10)
    apex_component: GroupHom                      # Ê -> E
    pairs: Tuple[Tuple[Any, Any], ...]


def pullback(rho: GroupHom, leg: GroupHom, name: str = "pullback") -> Pullback:
    """Build (3.9) for a FINITE Π: the subgroup of Π × E on which ρ(γ) = p(e)."""
    if rho.target.elements != leg.target.elements or rho.target.name != leg.target.name:
        raise SpanRefusal("the holonomy and the span leg do not share their target group",
                          holonomy_target=rho.target.name, leg_target=leg.target.name)
    pi, apex = rho.source, leg.source
    if pi.order * apex.order > MAX_PULLBACK_ORDER:
        raise EnumerationBudgetRefusal("the pullback exceeds the declared budget",
                                       order=pi.order * apex.order, budget=MAX_PULLBACK_ORDER)
    product = direct_product(pi, apex, f"{name}:product")
    carrier = tuple((g, e) for g in pi.elements for e in apex.elements
                    if rho.values[pi.index_of(g)] == leg.values[apex.index_of(e)])
    hat = restrict_to_subgroup(product, carrier, name)
    return Pullback(
        group=hat,
        r=hom(f"r[{name}]", hat, pi, tuple(x[0] for x in hat.elements)),
        apex_component=hom(f"e[{name}]", hat, apex, tuple(x[1] for x in hat.elements)),
        pairs=hat.elements)


def homomorphic_sections(r: GroupHom, *, budget: int = MAX_SUBGROUPS) -> Tuple[GroupHom, ...]:
    """EVERY homomorphic section of a surjection of finite groups (3.11), by enumerating the
    subgroups of the source and keeping those the projection maps isomorphically onto the target.

    "An elementwise lift for every γ is not enough. Equation (3.11) encodes units, inverses,
    multiplication, and every relation in Π." A subgroup mapping bijectively IS such a section, and
    every section arises as its own image, so this enumeration is complete."""
    out: List[GroupHom] = []
    for sub in subgroups(r.source, budget=budget):
        if len(sub) != r.target.order:
            continue
        hit = {r.values[r.source.index_of(x)] for x in sub}
        if len(hit) != r.target.order:
            continue
        inverse: Dict[Any, Any] = {}
        for x in sub:
            inverse[r.values[r.source.index_of(x)]] = x
        out.append(hom(f"section{len(out)}[{r.name}]", r.target, r.source,
                       tuple(inverse[g] for g in r.target.elements)))
    return tuple(out)


@dataclass(frozen=True)
class SectionClassifier:
    """§3.3's classifier (3.15)/(3.16) at the reduct's grain.

    `status` is a value in SECTION_STATUSES. `wall_laws` are the induced ρ_{W,s} = qρ̃ (3.13), one
    per section, and `wall_law_count` separates (3.16)'s third and fourth rows by (3.19): "section
    ambiguity disappears at the wall exactly when it lands in ker q".

    SCOPE, CARRIED AS A FIELD (§7.74). `pi0_relation` is `wall_law`: two sections are identified
    here when they induce the SAME wall law, which is strictly coarser than (3.15)'s
    boundary-framed incidence conjugacy — whose arrows need packet data this drawer does not have.
    This is never reported as the section groupoid's π₀."""
    span_name: str
    pullback_order: int
    section_count: int
    wall_laws: Tuple[Tuple[Any, ...], ...]
    wall_law_count: int
    status: str
    pi0_relation: str
    gauge: Tuple[Any, ...]                        # K = ker p (3.17)
    graph_law_agrees: Optional[bool]              # (3.21) when the threshold holds
    factors_through_image: Tuple[bool, ...]       # (3.20) per section


def section_classifier(sp: InertiaSpan, rho: GroupHom) -> SectionClassifier:
    """Classify the coherent lifts of a FINITE framed holonomy ρ_U : Π -> G through the span.

    The graph criterion and this gate are INDEPENDENT: (3.14)'s C_2 <- C_4 -> C_2 satisfies
    q(ker p) = 1, so the endpoint law forms, while p : C_4 -> C_2 admits no homomorphic section at
    all. The drawer reports both, side by side, and never infers one from the other."""
    hat = pullback(rho, sp.p, f"{sp.name}:hat")
    sections = homomorphic_sections(hat.r)
    laws: List[Tuple[Any, ...]] = []
    factors: List[bool] = []
    pi = rho.source
    for s in sections:
        wall = tuple(sp.q.values[sp.apex.index_of(
            hat.apex_component.values[hat.group.index_of(s.values[pi.index_of(g)])])]
            for g in pi.elements)
        laws.append(wall)
        rho_kernel = frozenset(pi.index_of(x) for x in rho.kernel)
        factors.append(all(wall[k] == sp.right.identity for k in rho_kernel))
    distinct = tuple(sorted(set(laws), key=repr))
    if not sections:
        status = NO_COHERENT_COMPARISON
    elif len(sections) == 1:
        status = FORCED_COMPARISON
    elif len(distinct) == 1:
        status = RESIDUAL_GAUGE
    else:
        status = MULTIPLE_LAWS

    threshold = graph_threshold(sp)
    agrees: Optional[bool] = None
    if threshold.graph_forms and threshold.phi is not None and sections:
        composed = tuple(threshold.phi.values[threshold.phi.source.index_of(g)]
                         for g in rho.values)
        agrees = all(law == composed for law in laws)
        require(agrees, GoursatCrystalIntegrityError,
                "(3.21): when the graph threshold holds, every section's wall law is phi_h rho_U",
                f"span {sp.name!r} has a section whose wall law leaves the endpoint law",
                span=sp.name, endpoint_law=composed, section_laws=distinct)
    return SectionClassifier(
        span_name=sp.name, pullback_order=hat.group.order, section_count=len(sections),
        wall_laws=distinct, wall_law_count=len(distinct), status=status,
        pi0_relation="wall_law", gauge=sp.p.kernel, graph_law_agrees=agrees,
        factors_through_image=tuple(factors))


@dataclass(frozen=True)
class FreeCyclicComparison:
    """The Π = Z case (0.12)/(1.4), where Hom(Z, X) is exactly the image of the generator.

    For the square-root family this is the whole of (5.22)/(5.38)/(5.39): `open_kernel_modulus` m
    means ker ρ_U = mZ, and `wall_kernel_modulus` likewise for the transported law. A modulus of 0
    would mean an injective law; on a finite target it is always positive.

    Sections are the fiber p^{-1}(g): Z is free of rank one, so any preimage of the generator
    extends uniquely to a homomorphic section, and none exists exactly when g is unliftable."""
    span_name: str
    generator_image: Any
    open_image: Tuple[Any, ...]
    open_kernel_modulus: int
    liftable: bool
    section_count: int
    wall_generators: Tuple[Any, ...]
    wall_law_count: int
    status: str
    wall_image: Tuple[Any, ...]
    wall_kernel_modulus: Optional[int]


def free_cyclic_comparison(sp: InertiaSpan, generator_image: Any) -> FreeCyclicComparison:
    """The comparison carried by a framed holonomy Z -> G given by its generator's image."""
    G, H, E = sp.left, sp.right, sp.apex
    if generator_image not in set(G.elements):
        raise GeneratorRefusal("the declared generator image is not an element of the open "
                               "endpoint group", group=G.name, supplied=repr(generator_image))
    g = G.index_of(generator_image)
    fiber = tuple(e for e in range(E.order) if _apply(sp.p, e) == g)
    walls = tuple(sorted({_apply(sp.q, e) for e in fiber}))
    if not fiber:
        status = NO_COHERENT_COMPARISON
    elif len(fiber) == 1:
        status = FORCED_COMPARISON
    elif len(walls) == 1:
        status = RESIDUAL_GAUGE
    else:
        status = MULTIPLE_LAWS
    wall_modulus = H.order_of(H.elements[walls[0]]) if len(walls) == 1 else None
    wall_image = _elems(H, _closure(H, frozenset({walls[0]}))) if len(walls) == 1 else ()
    return FreeCyclicComparison(
        span_name=sp.name, generator_image=generator_image,
        open_image=_elems(G, _closure(G, frozenset({g}))),
        open_kernel_modulus=G.order_of(generator_image),
        liftable=bool(fiber), section_count=len(fiber),
        wall_generators=_elems(H, frozenset(walls)), wall_law_count=len(walls), status=status,
        wall_image=wall_image, wall_kernel_modulus=wall_modulus)


# ---- §5: the actual complex square-root family --------------------------------------------------

@dataclass(frozen=True)
class SquareRootControl:
    """§5 and Theorem 5.1: the actual family (5.11) reduced to its declared finite group data.

    "Thus the two C_2's are identified here because one global deck involution acts equivariantly
    on the selected complete incidence witness. Their abstract isomorphism alone would prove
    nothing" (§0) — so this object is the DIAGONAL span (5.32), not a pair of abstract C_2's, and
    `endpoint_map_is_diagonal` records which one it is.

    Prop 5.2's classifier (5.41) is the two-element set Hom(Z, C_2); `components` is its (5.42)
    table and `actual_component` is the one the source family's monodromy (5.22) recognizes. "The
    abstract classifier contains no selector; the supplied source geometry supplies the
    actual-recognition postfiber."

    WHAT IS NOT BUILT: no site, chart, sheaf, packet, trace or descent datum. §§5.1–5.5 and 5.7–5.8
    are named here and verified nowhere; only their group-level shadow is computed."""
    crystal: GoursatCrystal
    threshold: GraphThreshold
    comparison: FreeCyclicComparison
    endpoint_map_is_diagonal: bool
    gauge_trivial: bool
    open_kernel_modulus: int
    wall_kernel_modulus: int
    components: Tuple[Tuple[str, Any, Any], ...]      # (5.42): name, gamma on P_U, wall endpoint
    component_count: int
    actual_component: str
    verified_not_built: Tuple[str, ...]


def square_root_control() -> SquareRootControl:
    """Build §5's perfect diagonal control and Theorem 5.1's receipt (5.36)–(5.39), together with
    Proposition 5.2's two-component classifier."""
    c2 = cyclic_group(2, "C2")
    tau = 1
    sp = span("square_root", identity_hom(c2, "p=id"), identity_hom(c2, "q=id"))
    crystal = goursat_crystal(sp)
    threshold = graph_threshold(sp)
    comparison = free_cyclic_comparison(sp, tau)
    diagonal = all((sp.p.values[i], sp.q.values[i]) == (x, x) for i, x in enumerate(c2.elements))
    components = tuple(
        (name, c2.elements[k],
         sp.q.values[sp.apex.index_of(c2.elements[k])])
        for name, k in ((COMPONENT_TRIVIAL, 0), (COMPONENT_SQUARE_ROOT, 1)))
    return SquareRootControl(
        crystal=crystal, threshold=threshold, comparison=comparison,
        endpoint_map_is_diagonal=diagonal,
        gauge_trivial=crystal.gauge_order == 1,
        open_kernel_modulus=comparison.open_kernel_modulus,
        wall_kernel_modulus=comparison.wall_kernel_modulus or 0,
        components=components, component_count=len(components),
        actual_component=COMPONENT_SQUARE_ROOT,
        verified_not_built=("selected site (5.4)", "product-site objects (5.6)",
                            "complete packet cells (5.4)-(5.5)", "decorated traces",
                            "effective descent (5.8)", "actual-family recognition (4.3)"))


# ---- §6.1: the four separating controls ---------------------------------------------------------

@dataclass(frozen=True)
class ControlRow:
    """One row of (6.1), computed rather than transcribed."""
    name: str
    left_kernel: Tuple[Any, ...]
    right_kernel: Tuple[Any, ...]
    crystal_order: int
    graph_status: str
    transmission: str
    left_order: int
    right_order: int


def control_table(witness: Optional[FiniteGroup] = None) -> Tuple[ControlRow, ...]:
    """(6.1)'s four controls, which "separate every group-level threshold".

    Row 1 is the perfect square root C_2 <-id- C_2 -id-> C_2. Rows 2–4 are built over the supplied
    witness group (default C_2): the dying monodromy G <-id- G -1-> 1, the appearing wall inertia
    1 <-1- H -id-> H, and the equal-groups/ambiguous product span G <-pr1- G x G -pr2-> G, whose
    endpoint groups are isomorphic with NO canonical identification. "Endpoint group type is not
    incidence transport."""
    g = witness or cyclic_group(2, "C2")
    one = trivial_group()
    rows: List[ControlRow] = []
    c2 = cyclic_group(2, "C2")
    specs = (
        (CONTROL_PERFECT, span("perfect", identity_hom(c2, "p1"), identity_hom(c2, "q1"))),
        (CONTROL_MONODROMY_DIES,
         span("dies", identity_hom(g, "p2"), trivial_hom(g, one, "q2"))),
        (CONTROL_WALL_INERTIA_APPEARS,
         span("appears", trivial_hom(g, one, "p3"), identity_hom(g, "q3"))),
        (CONTROL_EQUAL_AMBIGUOUS, _product_span(g)),
    )
    for name, sp in specs:
        crystal = goursat_crystal(sp)
        rows.append(ControlRow(
            name=name, left_kernel=crystal.left_kernel, right_kernel=crystal.right_kernel,
            crystal_order=crystal.crystal_order, graph_status=graph_threshold(sp).status,
            transmission=crystal.transmission, left_order=sp.left.order,
            right_order=sp.right.order))
    return tuple(rows)


def _product_span(g: FiniteGroup) -> InertiaSpan:
    """(6.1)'s last row and §6.3(3): G <-pr1- G x G -pr2-> G."""
    prod = direct_product(g, g, f"{g.name}x{g.name}")
    return span("ambiguous",
                hom("pr1", prod, g, tuple(a for (a, _b) in prod.elements)),
                hom("pr2", prod, g, tuple(b for (_a, b) in prod.elements)))


def diagonal_span(g: FiniteGroup, name: str = "diagonal") -> InertiaSpan:
    """§7.4's partner of the product span: the SAME endpoint group types, transmitted crystal G
    rather than 1. "A parameter atlas that records only endpoint groups misses this wall."""
    return span(name, identity_hom(g, f"p[{name}]"), identity_hom(g, f"q[{name}]"))


# ---- §4.1: framing, and the intrinsic output as an equivalence class -----------------------------

def automorphisms(grp: FiniteGroup, *, budget: int = 8) -> Tuple[GroupHom, ...]:
    """Every automorphism of a small finite group, by enumerating the identity-fixing permutations
    of its carrier and keeping the multiplicative ones. §4.1's frame changes (4.2) live here."""
    if grp.order > budget:
        raise EnumerationBudgetRefusal("the automorphism enumeration exceeds the declared budget",
                                       group=grp.name, order=grp.order, budget=budget)
    rest = tuple(x for x in grp.elements if x != grp.identity)
    out: List[GroupHom] = []
    for perm in permutations(rest):
        images = {grp.identity: grp.identity}
        images.update(dict(zip(rest, perm)))
        values = tuple(images[x] for x in grp.elements)
        if is_homomorphism(grp, grp, values):
            out.append(hom(f"aut{len(out)}[{grp.name}]", grp, grp, values))
    return tuple(out)


def frame_transport(sp: InertiaSpan, left_frame: GroupHom, right_frame: GroupHom,
                    name: Optional[str] = None) -> InertiaSpan:
    """§4.1 (4.2)/(4.3): transport a span along packet frame changes.

    "Thus the unframed intrinsic output is an equivalence class of spans, or a conjugacy class of
    maps when the graph threshold holds. A literal group homomorphism requires the selected
    basepoint, packet frames, and incidence witness used above." The transported span is returned
    as a span in its own right so the invariance can be CHECKED rather than asserted."""
    for frame, grp in ((left_frame, sp.left), (right_frame, sp.right)):
        if frame.source.elements != grp.elements or not frame.injective or not frame.surjective:
            raise SubgroupRefusal(
                "a frame change must be an automorphism of the endpoint group it acts on",
                endpoint=grp.name, frame=frame.name)
    return span(name or f"{sp.name}|framed",
                hom(f"{sp.p.name}'", sp.apex, sp.left,
                    tuple(left_frame.values[sp.left.index_of(x)] for x in sp.p.values)),
                hom(f"{sp.q.name}'", sp.apex, sp.right,
                    tuple(right_frame.values[sp.right.index_of(x)] for x in sp.q.values)),
                orientation=sp.orientation)

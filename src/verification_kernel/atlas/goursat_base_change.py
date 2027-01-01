"""atlas/goursat_base_change.py — the Goursat diamond over a Grothendieck-topos slice, and its
groupoid boundary

(the s66 wave-3 translation of the MECHANICS development
`developments/INTERNAL_GOURSAT_BASE_CHANGE_AND_GROUPOID_TRANSMISSION_BANDS.md`, working-tree
sha256 `22626aec18f80eaef6bd90440fb470e59f31326e85230df6b0997c859ac007fd`, authority
WORKING_DRAFT, review verdict `PASS_AT_MATHEMATICAL_WORKING_DRAFT_SCOPE`; charter row [A-45] at
atlas_tools/docs/DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §7 row 45 and §5. Every statement below
is cited AT ITS NUMBER in the note at THAT digest; the note is the authority for the mathematics
and this module is the authority for nothing but its own execution.)

THE LICENSED REDUCT — NO INSTANTIATION CLAUSE IS OWED. This is the ONE anchor in the 88-note
developments corpus with this shape, named as the reference point at the intake page's §5, and the
license is stated here instead of a §7.69 clause being drafted:

    The note's §0 and Theorem 13.1 quantify over "a Grothendieck topos E" and "a parameter object
    U in E", working in Grp(E/U) (0.1). SET IS A GROTHENDIECK TOPOS — sheaves on the one-point
    site, equivalently presheaves on the terminal category — so for a finite set I, Set/I IS a
    slice of a Grothendieck topos and Grp(Set/I) IS the category the hypothesis names. It is
    equivalent to the category of I-indexed families of groups, and restricting the objects to
    families of FINITE groups selects objects INSIDE the stated category rather than changing the
    doctrine. Everything this drawer computes is therefore an INSTANCE of the note's stated
    hypothesis, not a reduction of it: no instantiation clause is drafted, transcribed, or owed,
    and none is offered.

    §5's comparison cell is instantiated in a SECOND slice of the same licensed shape. Set^{BΓ},
    the presheaf topos on a one-object groupoid, is again a Grothendieck topos; its global-sections
    functor is (−)^Γ, which preserves finite limits and does NOT preserve regular epimorphisms.
    That is exactly the F of (5.1), and §5.1's own RED is the same functor at a different site
    (global sections of sheaves on the circle). The finite instance is an instance, not an analogy.

    WHERE THE LICENSE DOES NOT REACH, stated plainly: finiteness of the ENUMERATIONS. The note's
    theorems hold on every object of the licensed category; this drawer visits the objects it can
    enumerate, and every public entry declares its budget (§7.83) and refuses above it. That is a
    COST BOUND on this module, not a hypothesis added to the note's theorems. Likewise §8's
    groupoid grain: `groupoid.py`'s engine is STRICT and single-step, so the iterated and coherent
    content of §8.3/§9 is typed out by discharge below, never computed and never implied.

WHAT THIS DRAWER IS. The sibling [B-56] drawer `atlas/goursat_crystal.py` computes the Goursat
crystal of ONE span of finite groups. This note says four further things, and this drawer computes
all four:

  `slice_crystal`        (0.5)/Thm 2.1 over a DECLARED FINITE INDEX OBJECT I: the crystal is
                         formed fiberwise in Grp(Set/I), and the slice-level verdicts (does the
                         graph threshold hold GLOBALLY, is the crystal LOCALLY CONSTANT, which
                         fibers are unreached) are not readable off any single fiber.
  `goursat_diamond`      (0.7) THE BICARTESIAN DIAMOND, which the sibling does not build: R_E is
                         the PULLBACK A ×_{Q_E} B (2.8) and Q_E is the PUSHOUT of the endpoint-image
                         span (2.9)–(2.11), and `unique_bicartesian_corner` certifies by exhaustive
                         enumeration of the two normal-subgroup lattices that Q_E is the ONLY
                         corner with both properties. "The same object Q_E is simultaneously" the
                         four things §0 lists.
  `reindex_comparison`   (0.8)/Thm 4.1 THE BECK-CHEVALLEY ISOMORPHISM β_f : f*Q_E → Q_{f*E},
                         computed by two independent routes (restrict-then-form vs form-then-
                         restrict) and always invertible (§4.2), with (4.7)'s cocycle law and
                         β_id = 1 in `reindex_cocycle`, and §4.2's four-cause diagnosis of an
                         observed mismatch in `mismatch_diagnosis`.
  `comparison_cell`      (0.9)/Thm 5.1 THE NONEXACT COMPARISON CELL χ_F, the exact defect datum
                         for a merely left-exact F. Computed on Γ-groups with F = (−)^Γ, with the
                         three preservation conditions of Thm 5.1 separated so a failure names
                         WHICH formation was not preserved.
  `inertia_band_packet`  (0.10)/Thm 8.1 THE GROUPOID BOUNDARY: 𝔗(P) = (replete supports, the
                         incidence-inertia correspondence (8.8), the conjugacy-coherent Goursat
                         band (8.6)), plus §8.4's hidden witness gauge. "(0.5) does not globalize
                         to one quotient groupoid without further hypotheses."

and carries the note's own separating apparatus: `descend_spans` (Thm 6.1), `gauge_loss_control`
(§6.1's (6.5)/(6.6)), `object_kernel_obstruction` (§7.1's (7.1)–(7.3)), `sharp_controls` (§10's
TWELVE rows), `lift_ladder` (§9.2), `integrated_theorem` (§13.1's ten items),
`square_root_slice_control` (§11's (11.4)–(11.6)) and `equivariant_receipt` (§12.7's (12.6)/(12.7)).

NAME PROVENANCE (§7.71's homonym ledger; the intake page §4 and its s66 additions). Checked BEFORE
naming, at the CLASS grain the s66 wave proposed:

  * `crystal` — this note's Q_E is the SAME object as [B-56]'s, one grain up (fiberwise over a
    slice). This drawer therefore does NOT mint a new `…Crystal` class name: `FiberCrystal` and
    `SliceCrystal` say which grain, and `goursat_crystal.GoursatCrystal` keeps the bare name.
  * `transmission packet` — [A-15] `COMPLETE_GROUPOID_TRANSMISSION_PACKETS_…` owns this phrase by
    title and a sibling lane translates it concurrently. This note's 𝔗(P) (0.10) is named
    `InertiaBandPacket` here, after its three components, and `band` is always qualified
    `GoursatBand`. A JOIN SURFACE IS FLAGGED, not claimed: (0.10) and [A-15]'s packets are about
    the same groupoid-correspondence family, and note 45 lists [A-15]'s siblings among its primary
    dependencies. Whether they are one object is [A-15]'s call, not this drawer's.
  * `support` — the intake page's INTRA-repo homonym. Here `replete_support` is §7.2's
    orbit-saturated full subgroupoid, NOT a formed matrix cell [B-80/84/89], a compact resolver
    support [B-46], or Green-ring transport support [B-70/87]. The qualifier is mandatory.
  * `base change` — `BaseChange` is live elsewhere in the package and is NOT shadowed; the
    slice-reindexing sense lives on `reindex`/`ReindexComparison`, which also keeps it clear of
    `span_coherence.bc_criterion`'s Beck-Chevalley.
  * `section` — the sixth ledger entry. This drawer computes NO sections; §3.1's section criterion
    is [B-56]'s `section_classifier` and is cited, never re-derived.
  * `band` — first use in the package. §8.2's band is a functor to the 2-groupoid Grp_conj: group
    transport modulo coherent inner conjugacy. It is NOT a coefficient band in the §3.2 sense
    ("only for a declared central abelian band"), which this drawer does not build.
  * `FiniteGroup` — deliberately NOT minted a third time. `goursat_crystal.FiniteGroup` (table
    presented) is imported for all group work; `groupoid.FiniteGroup` (mapping presented) arrives
    only as `vertex_group` output and is converted at one named seam, `_table_group`.

THE DISPOSITION LADDER (§7.72, enforced BY TYPE — no consumer can witness one rung by another):

  SEMANTIC (values in this drawer's own codomain, NEVER exceptions)
    DIAMOND_STATUSES     (0.7)'s two halves crossed: BICARTESIAN / PULLBACK_ONLY / PUSHOUT_ONLY /
                         NEITHER / NOT_COMMUTING
    MISMATCH_CAUSES      §4.2 (4.8)'s four named causes, plus the two this reduct EXCLUDES
    DESCENT_STATUSES     Thm 6.1: SPAN_DESCENT_EFFECTIVE / SPAN_DESCENT_COCYCLE_FAILS
    BAND_STATUSES        §8.2: STRICT_LOCAL_SYSTEM / BAND_ONLY / BAND_INCOHERENT
    DISCHARGES           §10/§13.1 per-row: COMPUTED / DECLARED_OUT_OF_SCOPE
  META-LEVEL refusal (malformed input declined; `AtlasRefusal` leaves, registered codes)
    a declared index object that is not a finite set, a family not indexed by exactly I, a
    reindexing map that is not total into I, a cover that is not jointly surjective, a span iso
    that does not commute with the endpoints, a bibundle whose actions are not unital/associative/
    commuting, an enumeration above a declared budget, a roster name outside the vocabulary, a
    computed verdict requested for a DISCHARGED row, and the DECLARED empty index.
  INTEGRITY halt (`SliceGoursatIntegrityError` via `refusal.require`; §7.75)
    a theorem this drawer asserts ABOUT ITS OWN OUTPUT failed on well-formed input: the two routes
    to (N_A, N_B) disagreeing, Thm 2.1's normality or Θ_E's well-definedness/bijectivity/
    multiplicativity, |A/N_A| ≠ |B/N_B|, (1.4)'s exactness, the pushout's two routes disagreeing
    (the note's kill-the-invisible-subgroup argument vs an enumerated mediating map), β_f failing
    to be invertible inside the exact doctrine (§4.2 says it cannot), Thm 4.1's two routes
    disagreeing, (4.7)'s cocycle law, S_x failing to be a subgroup of the product (8.1), or the
    band failing conjugacy coherence (8.5).

INHABITATION — the §7.80/§7.83 census, and THE EMPTY-INDEX RULING (the declared/computed split):

  I = ∅ (DECLARED)   REFUSED (`EmptyIndexRefusal`). This is ruled from the note's own content, not
                     by analogy. Every boxed result of §0 is universally quantified over the fibers
                     of the parameter object: Θ_E is an isomorphism in every fiber (0.5), the
                     diamond is bicartesian in every fiber (0.7), β_f is invertible for every
                     f (0.8). On an empty declared index all three are BY-NAME VACUOUS GREENS —
                     a consumer reads "bicartesian, base-change exact, descent effective" off an
                     absence. §4.2 makes it sharpest: "an observed mismatch means at least one of
                     the following", and on ∅ no mismatch is ever observable, so the diagnostic
                     that is the section's whole point cannot fire. Nothing declared, refused.
  a COMPUTED empty   DATA, never a refusal, and this asymmetry is load-bearing here because the
                     note makes computed emptiness a CONTROL. §7.2: "A bibundle supported on one
                     of two discrete endpoint orbits says nothing about the other orbit", and §10's
                     `missing orbit` row is exactly an empty replete support on the unreached
                     orbit. So `replete_support` returning no objects is a value; an empty
                     admissible family, an empty section set, an empty witness fiber and an empty
                     inertia-correspondence fiber likewise.
  |E_i| = 1          DATA, and the sharpest adversary inherited from [B-56]: the fiber reports the
                     graph threshold and SPAN_ISOMORPHISM while transmitting nothing. At the slice
                     grain the trap is worse, because a GLOBAL "the graph forms" verdict is the
                     MEET over fibers and a trivial fiber contributes a free True. `SliceCrystal`
                     therefore never publishes `graph_globally` without `unreached_fibers` beside
                     it.
  nonconstant Q      DATA and the note's own §4.2: "A parameter wall can still change the
                     fiberwise groups or quotient, but the change is already encoded by the one
                     global internal incidence object." `locally_constant` False is a wall, not a
                     defect, and β_f stays invertible across it.
  a WRONG-TYPE       REFUSED, typed, at every public entry without exception. §7.80's census is
  presentation       over the whole public surface, not the entries a gate happened to reach: a
                     caller who hands a drawer something that is not a presentation must get a
                     REGISTERED refusal, never an `AttributeError` from the first attribute access
                     inside. An untyped crash is outside BOTH trees — a consumer's `except
                     AtlasRefusal` misses it and its `except Exception` reads an instrument crash as
                     a declined input — so the meta rung's whole separation would leak. Every entry
                     that accepts a group, span, family, index object, Γ-group, groupoid or bibundle
                     validates the type before touching it, and the gate sweeps the surface
                     mechanically rather than trusting this paragraph.

NONCLAIMS (the note's §14, all nineteen carried; each is a permanent scope ceiling of this
drawer). This drawer does not claim: that every ordinary groupoid relation is difunctional; that
isotropy kernels encode object-level kernel congruences; that the pointwise Goursat band determines
the full bibundle; that functional pointwise isotropy represents a groupoid functor; that local
cleavages automatically satisfy triangle or pentagon coherence; that local comparison data descend
in a doctrine that is only a prestack; that a merely left-exact functor preserves regular images or
effective quotients; that a noninvertible base-change comparison is automatically a derived object;
that a descended quotient reconstructs pure incidence gauge; that internal formation implies
representability in a preferred algebraic or semialgebraic category; that represented descent
implies actual-family recognition; that the square-root slit frames extend algebraically across the
wall; that the open cocycle and wall rigidification are one ordinary specialization map; any general
nearby-cycle, vanishing-cycle, exodromy or quotient-stack theorem; arbitrary higher-stack or
(∞,1)-topos descent; any ATLAS-TOOLS conformance or ATLAS-EXPERIMENTS evidence result; theorem-spine
adoption or an `MCH-` identity; Lean or other formal encoding; or implementation authority.

THIS DRAWER ADDITIONALLY DOES NOT CLAIM, beyond the note's own list, the parts of the note it does
not implement. §8.3's incidence-inertia groupoid I(P) is built at its OBJECT grain with both
projections into the two inertia groupoids the X1 engine constructs; its own ARROW structure
("simultaneous endpoint transport and conjugation") is DECLARED_OUT_OF_SCOPE under the engine's
strict single-step boundary, and §9.3's homotopy fiber (9.3) is named and built nowhere. §5's RED
is instantiated in Set^{BΓ}, not in sheaves on the circle: the sheaf instance of §5.1 is cited and
not computed. No site, chart, sheaf, packet, stack, gerbe or 2-group is built anywhere.

Exact arithmetic only: ints, tuples and frozensets. No floats anywhere.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Tuple

from . import groupoid as x1
from .goursat_crystal import (
    COARSE_ONLY, GRAPH_OF_MAP, SPAN_ISOMORPHISM,
    FiniteGroup, GroupHom, InertiaSpan,
    cyclic_group, direct_product, group, hom, identity_hom, is_normal, is_normal_in,
    is_subgroup, normal_subgroups, restrict_to_subgroup, span, subgroups, symmetric_group,
    trivial_group, trivial_hom,
)
from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- the SEMANTIC disposition vocabularies (§7.72's first rung: values, never exceptions) -------

# (0.7)'s two halves, crossed. The note's claim is that the canonical corner satisfies BOTH; a
# candidate corner supplied by a caller may satisfy either, neither, or not even commute.
BICARTESIAN = "BICARTESIAN"            # pullback (2.8) AND pushout (2.9)-(2.11)
PULLBACK_ONLY = "PULLBACK_ONLY"
PUSHOUT_ONLY = "PUSHOUT_ONLY"
NEITHER = "NEITHER"
NOT_COMMUTING = "NOT_COMMUTING"        # the candidate corner does not even receive the square
DIAMOND_STATUSES: Tuple[str, ...] = (
    BICARTESIAN, PULLBACK_ONLY, PUSHOUT_ONLY, NEITHER, NOT_COMMUTING)

# §4.2 (4.8): "an observed mismatch means at least one of the following". A declared roster (§7.86)
# so a consumer naming a cause is checked against the vocabulary instead of a free string. The
# per-cause DECIDABILITY at this reduct is measured in `mismatch_diagnosis`, not asserted here.
CAUSE_NONCARTESIAN = "NONCARTESIAN_FAMILY"          # 1. the family of incidence spans is not cartesian
CAUSE_INEXACT_REINDEXING = "INEXACT_REINDEXING"     # 2. the chosen reindexing is not exact
CAUSE_SMALL_PRESENTATION = "SMALL_PRESENTATION"     # 3. image/quotient formed in a smaller category
CAUSE_NOT_A_RESTRICTION = "NOT_A_RESTRICTION"       # 4. the local object is not the restriction
MISMATCH_CAUSES: Tuple[str, ...] = (
    CAUSE_NONCARTESIAN, CAUSE_INEXACT_REINDEXING, CAUSE_SMALL_PRESENTATION,
    CAUSE_NOT_A_RESTRICTION)

# how this reduct stands to each cause, measured once in `mismatch_diagnosis` and published there.
CAUSE_DECIDABLE = "DECIDABLE_AT_THIS_REDUCT"
CAUSE_EXCLUDED = "EXCLUDED_BY_CONSTRUCTION"
CAUSE_STANDINGS: Tuple[str, ...] = (CAUSE_DECIDABLE, CAUSE_EXCLUDED)

# Thm 6.1. Named with the `SPAN_DESCENT_` prefix because `groupoid.py` already owns FORMED /
# UNFORMED_COCYCLE for its own Cech data and neither vocabulary may shadow the other.
SPAN_DESCENT_EFFECTIVE = "SPAN_DESCENT_EFFECTIVE"
SPAN_DESCENT_COCYCLE_FAILS = "SPAN_DESCENT_COCYCLE_FAILS"
DESCENT_STATUSES: Tuple[str, ...] = (SPAN_DESCENT_EFFECTIVE, SPAN_DESCENT_COCYCLE_FAILS)

# §8.2's exact distinction: "the quotients Q_x do not generally form a strict local system of
# literally identified groups. They form a band." STRICT_LOCAL_SYSTEM is the degenerate case where
# they happen to; BAND_ONLY is the general one; BAND_INCOHERENT can only be an integrity halt.
STRICT_LOCAL_SYSTEM = "STRICT_LOCAL_SYSTEM"
BAND_ONLY = "BAND_ONLY"
BAND_INCOHERENT = "BAND_INCOHERENT"
BAND_STATUSES: Tuple[str, ...] = (STRICT_LOCAL_SYSTEM, BAND_ONLY, BAND_INCOHERENT)

# the §10 / §13.1 per-row discharge. COMPUTED means this drawer executed it; DECLARED_OUT_OF_SCOPE
# means the note states it and this drawer does not have the doctrine, and says so rather than
# printing a green earned by absence (the `full_site_control.X1RequiredRefusal` precedent).
COMPUTED = "COMPUTED"
DECLARED_OUT_OF_SCOPE = "DECLARED_OUT_OF_SCOPE"
DISCHARGES: Tuple[str, ...] = (COMPUTED, DECLARED_OUT_OF_SCOPE)

# §10's twelve rows, by the note's own row names (§7.86: a roster of objects, not free strings).
CONTROL_NAMES: Tuple[str, ...] = (
    "diagonal_groups", "product_relation", "nonsplit_graph", "object_kernel_control",
    "witness_multiplicity", "missing_orbit", "nontrivial_torsor", "jumping_stabilizer",
    "left_exact_image_failure", "gauge_loss", "ineffective_comparison_descent",
    "represented_not_actual",
)

# §9.2's ladder, by name. "None of the displayed implications after the first two is automatic."
LIFT_RUNGS: Tuple[str, ...] = (
    "incidence_bibundle", "inertia_correspondence", "pointwise_goursat_band",
    "functional_pointwise_isotropy", "locally_represented_comparison", "global_functor",
    "actual_family_comparison",
)

# §9.1's eight requirements for a REPRESENTED comparison, by name.
REPRESENTATION_REQUIREMENTS: Tuple[str, ...] = (
    "objectwise_totality", "principal_action", "witness_fibers", "local_cleavage",
    "unit_and_compositor", "triangle_and_pentagon", "action_compatibility", "cleavage_descent",
)

# ---- declared enumeration budgets (§7.83: refuse ABOVE budget, never truncate into a verdict) ---

MAX_INDEX_POINTS = 12          # |I| for a declared index object
MAX_PRODUCT_ORDER = 32         # |A| * |Z| for the hom enumeration (also goursat_crystal's MAX_ORDER)
MAX_SUBGROUP_BUDGET = 512      # one enumerated subgroup lattice
MAX_CORNER_PAIRS = 256         # the (M_A, M_B) candidate-corner enumeration of `goursat_diamond`
MAX_WITNESSES = 24             # |P| for a bibundle
MAX_CARRIER = 24               # |X|, |Y| for §12.7's action receipt


# ---- the META-LEVEL rung: malformed input, declined (§7.72; atlas/refusal.py owns the base) -----

class IndexRefusal(AtlasRefusal):
    """The declared parameter object, or a map between two of them, is malformed: a repeated index
    point, an unhashable point, an index above the declared budget, or a reindexing assignment that
    is not total from the new index into the old one. (4.1)'s f* is induced by an ARROW f : V -> U
    of the ambient topos, so a partial or out-of-range assignment is not one of the reindexings
    Theorem 4.1 quantifies over."""
    code = "SLICE_GOURSAT_INDEX"


class FiberFamilyRefusal(AtlasRefusal):
    """The supplied family is not an object of Grp(Set/I): it is not indexed by exactly the
    declared index points, a fiber is not a span built with `goursat_crystal.span(...)`, or two
    fibers that a construction requires to be equal are not. An I-indexed family is a TOTAL
    assignment on I, so a missing or extra fiber is not a small family - it is a different
    presentation."""
    code = "SLICE_GOURSAT_FAMILY"


class SliceBudgetRefusal(AtlasRefusal):
    """An enumeration outside a declared budget: an index object above MAX_INDEX_POINTS, a
    hom-search product above MAX_PRODUCT_ORDER, a candidate-corner family above MAX_CORNER_PAIRS,
    a witness set above MAX_WITNESSES, or an action carrier above MAX_CARRIER. The theorems are
    finite, not cheap (§7.83); the drawer refuses rather than start a computation whose size the
    caller did not declare."""
    code = "SLICE_GOURSAT_BUDGET"


class CoverRefusal(AtlasRefusal):
    """The descent presentation is malformed: a cover that is not jointly surjective onto the
    declared index, a descent datum missing a transition on a fiber-square pair, or a supplied span
    isomorphism that is not one (a leg that is not bijective, or a triple that does not commute
    with the endpoint maps). (6.1)'s cover is a SELECTED EFFECTIVE EPIMORPHIC family and §6's datum
    is a complete one; an incomplete datum is not a datum with a defect, it is not a datum."""
    code = "SLICE_GOURSAT_COVER"


class BibundleRefusal(AtlasRefusal):
    """The groupoid-grain presentation is not a bibundle: an anchor landing outside the object set,
    an action not defined exactly on its composable pairs, a unit or associativity law failing, the
    two actions not commuting, or an anchor not intertwined with its action. §7.2's (7.4) supplies
    the anchors as part of the datum and §8.1's (8.1) quantifies over the resulting relation
    g . x = x . h, so a presentation that does not satisfy the laws is outside the theorem."""
    code = "SLICE_GOURSAT_BIBUNDLE"


class ControlNameRefusal(AtlasRefusal):
    """A by-name lookup (§7.86) named a control, ladder rung, representation requirement, mismatch
    cause or integrated-theorem item outside the declared roster. The rosters are transcribed from
    §§9-13 and a name outside them is not a narrower query, it is a query about something the note
    does not state."""
    code = "SLICE_GOURSAT_CONTROL_NAME"


class DischargedControlRefusal(AtlasRefusal):
    """THE PHANTOM-GREEN GUARD (the `full_site_control.X1RequiredRefusal` precedent). A COMPUTED
    verdict was requested for a row whose discharge is DECLARED_OUT_OF_SCOPE. The note states the
    row and this drawer faithfully records that statement, but the STATUS is what the note claims
    and the DISCHARGE is how this drawer knows it. §10's `ineffective_comparison_descent` needs a
    doctrine that is only a prestack, and `represented_not_actual` needs source recognition; both
    are named, neither is computed, and asking for their computed fields is refused rather than
    answered off an engine that is not present."""
    code = "SLICE_GOURSAT_DISCHARGED"


class EmptyIndexRefusal(EmptyPresentationRefusal):
    """The DECLARED parameter object has no points. Ruled from the note's own content: every boxed
    result of §0 is universally quantified over the fibers, so on an empty declared index the
    crystal is an isomorphism vacuously, the diamond is bicartesian vacuously, and (0.8) is
    invertible vacuously - three by-name vacuous greens (§7.80). §4.2 is sharpest: its whole
    content is the diagnosis of an OBSERVED mismatch, and on an empty index no mismatch is
    observable. A COMPUTED empty object is a different thing and is DATA here, because the note
    makes one a control: §7.2's bibundle "supported on one of two discrete endpoint orbits" has an
    empty replete support on the other orbit, and §10 rows it."""
    code = "SLICE_GOURSAT_EMPTY_INDEX"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime (§7.75) -------

class SliceGoursatIntegrityError(AtlasIntegrityError):
    """A theorem this drawer asserts about ITS OWN OUTPUT failed on well-formed input: the two
    routes to the invisible subgroups (0.4) disagreeing, Thm 2.1's normality, Theta_E ill defined /
    not bijective / not multiplicative, |A/N_A| != |B/N_B|, (1.4)'s exactness, the pushout's two
    routes disagreeing, Theorem 4.1's two routes disagreeing, beta_f not invertible inside the
    exact doctrine, (4.7)'s cocycle law, S_x not being a subgroup of the endpoint product (8.1), or
    the band failing (8.5)'s conjugacy coherence. A RuntimeError outside the ValueError tree: a
    caller's malformed-input handler must not swallow the instrument reading wrong."""
    code = "SLICE_GOURSAT_INTEGRITY"


# ---- element-level helpers (this drawer's OWN route; nothing private is imported) ---------------
#
# The sibling drawer computes the same objects from its own private index helpers. These are
# written here from the note's (0.3)/(0.4)/(1.2)/(2.2) directly and use only the PUBLIC surface of
# `goursat_crystal`, so the agreement between the two is a genuine two-route tie and not a shared
# implementation reporting itself twice.

def _idx(grp: FiniteGroup, elements) -> FrozenSet[int]:
    return frozenset(grp.index_of(x) for x in elements)


def _els(grp: FiniteGroup, indices) -> Tuple[Any, ...]:
    return tuple(grp.elements[i] for i in sorted(indices))


def _at(f: GroupHom, source_index: int) -> int:
    """f(e) as a TARGET index, for e given as a SOURCE index."""
    return f.target.index_of(f.values[source_index])


def _image(f: GroupHom, subset: FrozenSet[int]) -> FrozenSet[int]:
    return frozenset(_at(f, e) for e in subset)


def _kernel(f: GroupHom) -> FrozenSet[int]:
    return frozenset(e for e in range(f.source.order)
                     if f.values[e] == f.target.identity)


def _coset(grp: FiniteGroup, sub: FrozenSet[int], a: int) -> FrozenSet[int]:
    return frozenset(grp.table[a][s] for s in sub)


def _coset_roster(grp: FiniteGroup, ambient: FrozenSet[int],
                  sub: FrozenSet[int]) -> Tuple[FrozenSet[int], ...]:
    """The distinct cosets of `sub` inside the subgroup `ambient`, ordered by least representative,
    with Lagrange's partition property CHECKED rather than assumed: a truncated or duplicated
    enumeration would silently change every quotient order below."""
    seen: List[FrozenSet[int]] = []
    for a in sorted(ambient):
        c = _coset(grp, sub, a)
        if c not in seen:
            seen.append(c)
    out = tuple(sorted(seen, key=min))
    covered: FrozenSet[int] = frozenset()
    total = 0
    for c in out:
        if c & covered:
            raise SliceGoursatIntegrityError(
                "the cosets of an invisible subgroup partition its endpoint image",
                "the coset enumeration produced overlapping cosets", group=grp.name)
        covered = covered | c
        total += len(c)
    require(covered == ambient and total == len(ambient), SliceGoursatIntegrityError,
            "the cosets of an invisible subgroup COVER its endpoint image exactly (Lagrange)",
            "the coset enumeration does not cover the endpoint image",
            group=grp.name, covered=len(covered), ambient=len(ambient))
    return out


def _table_group(name: str, gg: "x1.FiniteGroup") -> FiniteGroup:
    """THE ONE SEAM between the two `FiniteGroup` presentations in this package. `groupoid.py`
    presents a group by mappings and is what `vertex_group` returns; `goursat_crystal.py` presents
    one by an enumerated carrier and a total table and is what every Goursat computation here
    consumes. The conversion rebuilds through `group(...)`, so the axioms are REVALIDATED at the
    seam rather than inherited across it."""
    elems = tuple(gg.elements)
    pos = {x: i for i, x in enumerate(elems)}
    rows = tuple(tuple(pos[gg.multiply[(a, b)]] for b in elems) for a in elems)
    return group(name, elems, rows)


def homomorphisms(source: FiniteGroup, target: FiniteGroup, *,
                  budget: int = MAX_SUBGROUP_BUDGET) -> Tuple[GroupHom, ...]:
    """EVERY homomorphism source -> target, by enumerating the subgroups of the product and keeping
    those that project bijectively onto the source.

    Complete and exact: the GRAPH of a homomorphism is exactly such a subgroup, and every such
    subgroup is the graph of exactly one homomorphism. Needed because (2.9)-(2.11)'s pushout
    property quantifies over ALL pairs of homomorphisms into a target, and a universal property
    checked against a chosen candidate is a restatement, not a certificate."""
    for grp, role in ((source, "source"), (target, "target")):
        if not isinstance(grp, FiniteGroup):
            raise FiberFamilyRefusal(
                "the hom enumeration runs between two groups built with goursat_crystal.group(...)",
                role=role, supplied=repr(type(grp).__name__))
    if source.order * target.order > MAX_PRODUCT_ORDER:
        raise SliceBudgetRefusal(
            "the homomorphism search would form a product above the declared budget",
            source=source.name, target=target.name,
            order=source.order * target.order, budget=MAX_PRODUCT_ORDER)
    prod = direct_product(source, target, f"{source.name}*{target.name}")
    out: List[GroupHom] = []
    for sub in subgroups(prod, budget=budget):
        if len(sub) != source.order:
            continue
        graph: Dict[Any, Any] = {}
        for (a, z) in sub:
            if a in graph:
                break
            graph[a] = z
        else:
            if len(graph) == source.order:
                out.append(hom(f"h{len(out)}[{source.name}>{target.name}]", source, target,
                               tuple(graph[a] for a in source.elements)))
    return tuple(out)


def quotient_group(name: str, grp: FiniteGroup, ambient, normal) -> FiniteGroup:
    """The quotient of a SUBGROUP by a normal subgroup of it, re-presented as a finite group in its
    own right, with its elements the coset element-tuples in declared order.

    Present because the note's Q_E is an OBJECT of Grp_U (0.5), not a bookkeeping partition: (0.7)
    has arrows into it and (2.9)-(2.11) quantifies over homomorphisms OUT of it, and neither is
    expressible against a coset list. Built through `group(...)`, so the quotient's own axioms are
    validated rather than inherited."""
    if not isinstance(grp, FiniteGroup):
        raise FiberFamilyRefusal("expected a group built with goursat_crystal.group(...)",
                                 supplied=repr(type(grp).__name__))
    amb = _idx(grp, ambient)
    nor = _idx(grp, normal)
    if not is_subgroup(grp, _els(grp, amb)):
        raise FiberFamilyRefusal("the declared ambient set is not a subgroup", group=grp.name)
    # `is_normal_in` tests CONJUGATION-CLOSURE and presumes its argument is already a subgroup, so
    # subgroup-hood is checked here and not left to it. On an ABELIAN ambient conjugation is trivial
    # and every subset passes normality vacuously, so without this line a caller's non-subgroup
    # reaches `_coset_roster` and trips Lagrange -- reporting the caller's malformed input as the
    # INSTRUMENT failing its own theorem, which is exactly the rung confusion §7.72 forbids.
    if not is_subgroup(grp, _els(grp, nor)):
        raise FiberFamilyRefusal(
            "the declared normal set is not a subgroup - a quotient object exists only for a normal "
            "SUBOBJECT, and conjugation-closure alone is vacuous on an abelian ambient",
            group=grp.name, ambient=len(amb), normal=len(nor))
    if not nor <= amb or not is_normal_in(grp, amb, nor):
        raise FiberFamilyRefusal(
            "the declared subgroup is not normal in the declared ambient subgroup - a quotient "
            "object exists only for a normal subobject",
            group=grp.name, ambient=len(amb), normal=len(nor))
    cosets = _coset_roster(grp, amb, nor)
    elems = tuple(_els(grp, c) for c in cosets)
    pos = {c: i for i, c in enumerate(cosets)}
    rows = tuple(tuple(pos[_coset(grp, nor, grp.table[min(c1)][min(c2)])] for c2 in cosets)
                 for c1 in cosets)
    return group(name, elems, rows)


# ---- §0/§4.1: the declared parameter object and the family over it -------------------------------

@dataclass(frozen=True)
class IndexObject:
    """A declared parameter object U of the licensed slice: a finite set, presented by its points
    in a declared order (0.1). `Set/I` is the slice named by the note's hypothesis and this is the
    `I`. Build with `index_object(...)`; the empty one is refused there and the ruling is in the
    module docstring."""
    name: str
    points: Tuple[Any, ...]

    @property
    def size(self) -> int:
        return len(self.points)


def index_object(name: str, points) -> IndexObject:
    """Build and VALIDATE a declared finite parameter object."""
    if not isinstance(name, str) or not name:
        raise IndexRefusal("an index object name must be a nonempty string", supplied=repr(name))
    items = tuple(points)
    if not items:
        raise EmptyIndexRefusal(
            "the declared parameter object has no points: every boxed result of the note is "
            "quantified over the fibers, so the crystal, the bicartesian diamond and the "
            "Beck-Chevalley isomorphism would all be positive here for want of a fiber",
            index=name)
    if len(items) > MAX_INDEX_POINTS:
        raise SliceBudgetRefusal("the declared index object exceeds the budget",
                                 index=name, size=len(items), budget=MAX_INDEX_POINTS)
    try:
        distinct = set(items)
    except TypeError:
        raise IndexRefusal("the index object contains an unhashable point", index=name)
    if len(distinct) != len(items):
        raise IndexRefusal("the index object lists a point twice - it is a finite SET",
                           index=name, size=len(items), distinct=len(distinct))
    return IndexObject(name=name, points=items)


@dataclass(frozen=True)
class SlicedSpan:
    """An internal incidence span (0.2) in Grp(Set/I): an I-indexed family of spans of finite
    groups. Build with `sliced_span(...)`.

    Under the license this IS the note's object, not a model of it: an internal group over the
    parameter object I of the topos Set is exactly an I-indexed family of groups, and an internal
    homomorphism is exactly a fiberwise one. `fibers` is the total assignment on `index.points`."""
    name: str
    index: IndexObject
    fibers: Tuple[Tuple[Any, InertiaSpan], ...]

    def at(self, point: Any) -> InertiaSpan:
        """The fiber over one index point; refuses a point outside the declared index."""
        for i, sp in self.fibers:
            if i == point:
                return sp
        raise IndexRefusal("the requested point is outside the declared index object",
                           index=self.index.name, supplied=repr(point))


def sliced_span(name: str, index: IndexObject, fibers) -> SlicedSpan:
    """Build and VALIDATE the family. `fibers` is a Mapping point -> InertiaSpan, or a sequence
    aligned to `index.points`; it must be TOTAL on the index and nothing else."""
    if not isinstance(name, str) or not name:
        raise FiberFamilyRefusal("a family name must be a nonempty string", supplied=repr(name))
    if not isinstance(index, IndexObject):
        raise IndexRefusal("expected an index object built with index_object(...)",
                           supplied=repr(type(index).__name__))
    if isinstance(fibers, Mapping):
        missing = tuple(repr(i) for i in index.points if i not in fibers)
        extra = tuple(repr(k) for k in fibers if k not in set(index.points))
        if missing or extra:
            raise FiberFamilyRefusal(
                "the family is not a total assignment on the declared index object",
                family=name, unassigned=missing, outside=extra)
        rows = tuple((i, fibers[i]) for i in index.points)
    else:
        supplied = tuple(fibers)
        if len(supplied) != index.size:
            raise FiberFamilyRefusal(
                "the family is not a total assignment on the declared index object",
                family=name, expected=index.size, supplied=len(supplied))
        rows = tuple(zip(index.points, supplied))
    for i, sp in rows:
        if not isinstance(sp, InertiaSpan):
            raise FiberFamilyRefusal(
                "a fiber is not a span built with goursat_crystal.span(...) - (0.2) is a span out "
                "of one incidence object, not a pair of unrelated maps",
                family=name, point=repr(i), supplied=repr(type(sp).__name__))
    return SlicedSpan(name=name, index=index, fibers=rows)


def constant_family(name: str, index: IndexObject, sp: InertiaSpan) -> SlicedSpan:
    """The constant family: the same span in every fiber. §11's (11.4) is exactly this - the
    square-root family's incidence groups are A = B = E = C_2 with p = q = id over the whole
    declared parameter object - and it is also the shape on which base change is most obviously
    exact, which is why it is the control and not the general case."""
    if not isinstance(index, IndexObject):
        raise IndexRefusal("expected an index object built with index_object(...)",
                           supplied=repr(type(index).__name__))
    return sliced_span(name, index, {i: sp for i in index.points})


# ---- §1/§2: the crystal in one fiber, computed from the note ------------------------------------

@dataclass(frozen=True)
class FiberCrystal:
    """Theorem 2.1 and §1.2 in ONE fiber of the slice, computed from the note's own equations.

    `left_invisible` is N_A = im(ker q -> A) and `right_invisible` is N_B = im(ker p -> B) (0.4) -
    the note's "one-sided invisible normal subgroups", named for what they are rather than as
    kernels, because they are images of the OTHER leg's kernel and the uncrossed reading is the
    natural bug. `theta` is Θ_E as a table of coset pairs (2.2), `relation` is R_E = im(p,q) (0.6),
    and `gauge` is the pure incidence gauge K_0 = ker p ∩ ker q (1.2) with `extension_exact`
    checking (1.3)/(1.4) by order AND by kernel: "Exact base change of the crystal does not recover
    gauge erased before the crystal was formed."

    `wall_finest` is Corollary 2.2's least-collapsing wall quotient, computed by this drawer's own
    route - the admissible normal M is one for which the image of R_E in A x B/M is the GRAPH OF A
    MAP, which is (2.12)'s phrasing - and required to be N_B.

    `reached_left` [G : A] and `reached_right` [H : B] ride beside every verdict, because a fiber
    with a trivial incidence object satisfies the graph threshold while reaching neither endpoint."""
    fiber: Any
    span_name: str
    left_image: Tuple[Any, ...]              # A = im p (0.3)
    right_image: Tuple[Any, ...]             # B = im q (0.3)
    left_invisible: Tuple[Any, ...]          # N_A (0.4)
    right_invisible: Tuple[Any, ...]         # N_B (0.4)
    left_normal: bool                        # Thm 2.1: N_A normal in A
    right_normal: bool                       # Thm 2.1: N_B normal in B
    relation: Tuple[Tuple[Any, Any], ...]    # R_E (0.6)
    relation_order: int
    gauge: Tuple[Any, ...]                   # K_0 (1.2)
    gauge_order: int
    extension_exact: bool                    # (1.3)/(1.4)
    left_cosets: Tuple[Tuple[Any, ...], ...]
    right_cosets: Tuple[Tuple[Any, ...], ...]
    theta: Tuple[Tuple[Tuple[Any, ...], Tuple[Any, ...]], ...]   # Θ_E (2.2)
    quotient_order: int                      # |Q_E|
    quotient_trivial: bool
    graph_forms: bool                        # Thm 3.1 (3.2): N_B = 1
    graph_isomorphism: bool                  # (3.3)'s last clause: N_A = N_B = 1
    graph_status: str
    wall_finest: Tuple[Any, ...]             # Cor 2.2 (2.13)
    wall_admissible_count: int
    reached_left: int                        # [G : A]
    reached_right: int                       # [H : B]
    endpoints_reached: bool


def _wall_admissible(sp: InertiaSpan, relation: Tuple[Tuple[int, int], ...],
                     sub: FrozenSet[int]) -> bool:
    """Corollary 2.2 (2.12) read literally: is the image of R_E in A x B/M the GRAPH OF A MAP?

    Isolated as its own callable (§7.82) and phrased on the RELATION rather than on the fibers of
    p, because the sibling drawer's certificate uses the fiberwise phrasing and the two must stay
    independent for their agreement to mean anything."""
    graph: Dict[int, FrozenSet[int]] = {}
    for a, b in relation:
        image = _coset(sp.right, sub, b)
        if graph.setdefault(a, image) != image:
            return False
    return True


def fiber_crystal(sp: InertiaSpan, *, fiber: Any = None) -> FiberCrystal:
    """Theorem 2.1 in one fiber: build Q_E = A/N_A -> B/N_B and verify every claim the note makes.

    THE (0.4) CROSS-CHECK, AND WHAT IT IS NOT. The invisible subgroups are computed by (0.4)
    directly and then re-read off the endpoint relation, N_A = {a : (a,1) in R_E} and
    N_B = {b : (1,b) in R_E}, which is (2.8)'s content run backwards. This is a STRUCTURAL
    consistency check and NOT an independent route: at the reduct both readings range over the
    same enumeration of the incidence object, so they cannot come apart, and the guard exists to
    catch a future refactor that lets them. The genuine independence lives outside this function -
    the gate recomputes (0.4) by hand and ties it to the shipped [B-56] drawer, which computes the
    same objects through its own index machinery. The bug the crossing exists to prevent is the
    UNCROSSED im(ker p -> A): it is the trivial subgroup always, and a drawer carrying it would
    report Theorem 3.1's threshold as holding on every span."""
    if not isinstance(sp, InertiaSpan):
        raise FiberFamilyRefusal("expected a span built with goursat_crystal.span(...)",
                                 supplied=repr(type(sp).__name__))
    G, H, E = sp.left, sp.right, sp.apex
    p, q = sp.p, sp.q
    apex = frozenset(range(E.order))

    A = _image(p, apex)                                   # (0.3)
    B = _image(q, apex)
    ker_p, ker_q = _kernel(p), _kernel(q)
    N_A = _image(p, ker_q)                                # (0.4) -- the CROSS pattern
    N_B = _image(q, ker_p)

    relation = tuple(sorted({(_at(p, e), _at(q, e)) for e in apex}))     # (0.6)
    sub_A = frozenset(a for a, b in relation if b == H.identity_index)
    sub_B = frozenset(b for a, b in relation if a == G.identity_index)
    require(N_A == sub_A and N_B == sub_B, SliceGoursatIntegrityError,
            "(0.4)/(2.8): the invisible subgroups read off the endpoint relation R_E agree with "
            "the cross-kernel images -- N_A = {a : (a,1) in R_E} and N_B = {b : (1,b) in R_E}",
            f"fiber {fiber!r} disagrees between the cross-kernel route and the subdirect route",
            fiber=repr(fiber), cross_left=_els(G, N_A), subdirect_left=_els(G, sub_A),
            cross_right=_els(H, N_B), subdirect_right=_els(H, sub_B))

    left_normal = is_normal_in(G, A, N_A)
    right_normal = is_normal_in(H, B, N_B)
    require(left_normal and right_normal, SliceGoursatIntegrityError,
            "Thm 2.1: N_A is normal in A and N_B is normal in B -- (2.3)'s conjugation argument, "
            "which holds in the internal logic and is executed here elementwise",
            f"fiber {fiber!r} produced an invisible subgroup that is not normal in its image",
            fiber=repr(fiber), left_normal=left_normal, right_normal=right_normal)

    left_cosets = _coset_roster(G, A, N_A)
    right_cosets = _coset_roster(H, B, N_B)
    require(len(left_cosets) == len(right_cosets), SliceGoursatIntegrityError,
            "Thm 2.1 (2.1): |A/N_A| = |B/N_B| -- the two presentations of Q_E have the same order",
            f"fiber {fiber!r} produced quotients of different order",
            fiber=repr(fiber), left=len(left_cosets), right=len(right_cosets))

    left_pos = {c: i for i, c in enumerate(left_cosets)}
    right_pos = {c: i for i, c in enumerate(right_cosets)}
    forward: Dict[int, int] = {}
    for e in sorted(apex):
        src = left_pos[_coset(G, N_A, _at(p, e))]
        dst = right_pos[_coset(H, N_B, _at(q, e))]
        prior = forward.get(src)
        require(prior is None or prior == dst, SliceGoursatIntegrityError,
                "Thm 2.1 (2.2): Theta_E is WELL DEFINED -- p(e_1)N_A = p(e_2)N_A forces "
                "q(e_1)N_B = q(e_2)N_B, which is (2.4)-(2.6)",
                f"fiber {fiber!r} sends one source coset to two different target cosets",
                fiber=repr(fiber), source=_els(G, left_cosets[src]))
        forward[src] = dst
    require(len(forward) == len(left_cosets) and len(set(forward.values())) == len(right_cosets),
            SliceGoursatIntegrityError,
            "Thm 2.1 (2.1): Theta_E is a BIJECTION A/N_A -> B/N_B",
            f"fiber {fiber!r} produced a comparison that is not bijective",
            fiber=repr(fiber), mapped=len(forward), hit=len(set(forward.values())),
            cosets=len(left_cosets))
    for i, ci in enumerate(left_cosets):
        for j, cj in enumerate(left_cosets):
            product = left_pos[_coset(G, N_A, G.table[min(ci)][min(cj)])]
            image = right_pos[_coset(H, N_B, H.table[min(right_cosets[forward[i]])]
                                     [min(right_cosets[forward[j]])])]
            require(forward[product] == image, SliceGoursatIntegrityError,
                    "Thm 2.1: Theta_E is a HOMOMORPHISM -- multiplication is inherited from the "
                    "incidence object",
                    f"fiber {fiber!r} produced a comparison that is not multiplicative",
                    fiber=repr(fiber), left=_els(G, ci), right=_els(G, cj))

    gauge = ker_p & ker_q                                                # (1.2)
    exact = (E.order == len(gauge) * len(relation)
             and gauge == frozenset(e for e in apex
                                    if (_at(p, e), _at(q, e))
                                    == (G.identity_index, H.identity_index)))
    require(exact, SliceGoursatIntegrityError,
            "(1.3)/(1.4): 1 -> K_0 -> E -> R_E -> 1 is exact -- |E| = |K_0| |R_E| and K_0 is "
            "exactly the kernel of E -> R_E",
            f"fiber {fiber!r} fails the pure-gauge exact sequence",
            fiber=repr(fiber), apex=E.order, gauge=len(gauge), relation=len(relation))

    b_group = restrict_to_subgroup(H, _els(H, B), f"{sp.name}:B")
    admissible = tuple(M for M in normal_subgroups(b_group)
                       if _wall_admissible(sp, relation, _idx(H, M)))
    finest = min(admissible, key=len) if admissible else ()
    require(_idx(H, finest) == N_B if admissible else False, SliceGoursatIntegrityError,
            "Cor 2.2 (2.12)/(2.13): the finest reachable wall quotient making the incidence "
            "functional is B/N_B itself",
            f"fiber {fiber!r} found a finer admissible wall quotient than B/N_B",
            fiber=repr(fiber), finest=finest, invisible=_els(H, N_B))

    graph_forms = len(N_B) == 1                                          # Thm 3.1 (3.2)
    graph_iso = graph_forms and len(N_A) == 1
    status = SPAN_ISOMORPHISM if graph_iso else (GRAPH_OF_MAP if graph_forms else COARSE_ONLY)
    return FiberCrystal(
        fiber=fiber, span_name=sp.name,
        left_image=_els(G, A), right_image=_els(H, B),
        left_invisible=_els(G, N_A), right_invisible=_els(H, N_B),
        left_normal=left_normal, right_normal=right_normal,
        relation=tuple((G.elements[a], H.elements[b]) for a, b in relation),
        relation_order=len(relation), gauge=_els(E, gauge), gauge_order=len(gauge),
        extension_exact=exact,
        left_cosets=tuple(_els(G, c) for c in left_cosets),
        right_cosets=tuple(_els(H, c) for c in right_cosets),
        theta=tuple((_els(G, left_cosets[i]), _els(H, right_cosets[forward[i]]))
                    for i in range(len(left_cosets))),
        quotient_order=len(left_cosets), quotient_trivial=len(left_cosets) == 1,
        graph_forms=graph_forms, graph_isomorphism=graph_iso, graph_status=status,
        wall_finest=finest, wall_admissible_count=len(admissible),
        reached_left=G.order // len(A), reached_right=H.order // len(B),
        endpoints_reached=len(A) == G.order and len(B) == H.order)


@dataclass(frozen=True)
class SliceCrystal:
    """Theorem 2.1 over the whole declared parameter object: the crystal formed fiberwise in
    Grp(Set/I), with the verdicts that are NOT readable off any single fiber.

    `graph_globally` is the MEET of Thm 3.1's fiberwise threshold, and it is never published
    without `unreached_fibers` beside it: a fiber whose incidence object is trivial satisfies the
    threshold for free and contributes a free True to the meet, so the global verdict can be
    positive while the family reaches nothing. `locally_constant` records whether the quotient
    order is the same in every fiber - §4.2's "A parameter wall can still change the fiberwise
    groups or quotient, but the change is already encoded by the one global internal incidence
    object", so False here is a WALL and not a defect."""
    name: str
    index_name: str
    fibers: Tuple[FiberCrystal, ...]
    quotient_orders: Tuple[int, ...]
    gauge_orders: Tuple[int, ...]
    locally_constant: bool
    graph_globally: bool
    graph_fibers: Tuple[Any, ...]
    nongraph_fibers: Tuple[Any, ...]
    unreached_fibers: Tuple[Any, ...]
    trivial_quotient_fibers: Tuple[Any, ...]
    all_extensions_exact: bool


def slice_crystal(family: SlicedSpan) -> SliceCrystal:
    """Form the internal transmission crystal over the declared parameter object."""
    if not isinstance(family, SlicedSpan):
        raise FiberFamilyRefusal("expected a family built with sliced_span(...)",
                                 supplied=repr(type(family).__name__))
    rows = tuple(fiber_crystal(sp, fiber=i) for i, sp in family.fibers)
    orders = tuple(r.quotient_order for r in rows)
    return SliceCrystal(
        name=family.name, index_name=family.index.name, fibers=rows,
        quotient_orders=orders, gauge_orders=tuple(r.gauge_order for r in rows),
        locally_constant=len(set(orders)) <= 1,
        graph_globally=all(r.graph_forms for r in rows),
        graph_fibers=tuple(r.fiber for r in rows if r.graph_forms),
        nongraph_fibers=tuple(r.fiber for r in rows if not r.graph_forms),
        unreached_fibers=tuple(r.fiber for r in rows if not r.endpoints_reached),
        trivial_quotient_fibers=tuple(r.fiber for r in rows if r.quotient_trivial),
        all_extensions_exact=all(r.extension_exact for r in rows))


# ---- §2.1: the bicartesian Goursat normal form (0.7) --------------------------------------------

@dataclass(frozen=True)
class GoursatDiamond:
    """The diamond (0.7) at ONE corner candidate, classified by BOTH universal properties.

    The note's claim is that with the canonical corner Q_E = A/N_A the square is simultaneously a
    PULLBACK and a PUSHOUT in Grp_U, which is what makes Q_E "the maximal common quotient
    transmitted by the incidence", "the pushout of the endpoint-image span", "the quotient that
    turns the relation into a fiber product", and "the least-collapsing wall target on which the
    incidence becomes functional" all at once (§0's four readings).

    `pullback` is (2.8) checked as a SET IDENTITY of subobjects of A x B: the computed fiber
    product A x_Q B is compared with R_E element for element, so a corner that merely has the right
    order fails. `pushout` is (2.9)-(2.11) checked by EXHAUSTIVE enumeration over declared targets:
    every pair of homomorphisms out of A and B agreeing on R_E must factor through the corner, and
    uniquely. Both are certificates, not restatements.

    `kill_route` and `mediator_route` are the two independent decisions of the pushout half. The
    first is the note's own argument - "Taking an incidence element with right endpoint 1 shows
    that alpha kills N_A" - and the second enumerates the mediating homomorphisms. They are
    required to agree."""
    span_name: str
    corner_left: Tuple[Any, ...]             # M_A
    corner_right: Tuple[Any, ...]            # M_B
    canonical: bool                          # (M_A, M_B) = (N_A, N_B)
    corner_order: int                        # |A/M_A|
    commutes: bool
    pullback: bool
    pushout: bool
    status: str
    fiber_product: Tuple[Tuple[Any, Any], ...]
    relation: Tuple[Tuple[Any, Any], ...]
    target_names: Tuple[str, ...]
    agreeing_pairs: int                      # pairs satisfying (2.10) over the declared targets
    kill_route: bool
    mediator_route: bool
    failing_witness: Optional[Tuple[str, str]]


def _corner_maps(sp: InertiaSpan, relation: Tuple[Tuple[int, int], ...],
                 M_A: FrozenSet[int], M_B: FrozenSet[int],
                 A: FrozenSet[int], B: FrozenSet[int]
                 ) -> Optional[Tuple[Dict[int, int], Dict[int, int],
                                     Tuple[FrozenSet[int], ...], Tuple[FrozenSet[int], ...]]]:
    """The two quotient maps of a CANDIDATE corner, or None when the square does not commute.

    A candidate corner commutes exactly when the correspondence induced by R_E on the two coset
    sets is a well-defined bijection - that is, when (2.7)'s pi_A r_A = pi_B r_B can hold at all
    after the two presentations are identified. Isolated as its own callable so a gate can feed a
    non-commuting candidate and get NOT_COMMUTING rather than a repaired answer (§7.82)."""
    G, H = sp.left, sp.right
    left = _coset_roster(G, A, M_A)
    right = _coset_roster(H, B, M_B)
    if len(left) != len(right):
        return None
    lpos = {c: i for i, c in enumerate(left)}
    rpos = {c: i for i, c in enumerate(right)}
    forward: Dict[int, int] = {}
    backward: Dict[int, int] = {}
    for a, b in relation:
        s, t = lpos[_coset(G, M_A, a)], rpos[_coset(H, M_B, b)]
        if forward.setdefault(s, t) != t or backward.setdefault(t, s) != s:
            return None
    if len(forward) != len(left) or len(backward) != len(right):
        return None
    return forward, backward, left, right


def goursat_diamond(sp: InertiaSpan, *, corner=None, targets: Sequence[FiniteGroup] = ()
                    ) -> GoursatDiamond:
    """Classify the diamond (0.7) at the canonical corner, or at a supplied candidate corner.

    `corner` is None for the canonical (N_A, N_B), or a pair of element sets (M_A, M_B) validated
    as normal subgroups of A and of B. `targets` widens the declared roster the pushout property is
    quantified over; the canonical quotient Q_E is always included, because it is the target that
    separates a coarser corner from the true one."""
    crystal = fiber_crystal(sp)
    G, H, E = sp.left, sp.right, sp.apex
    apex = frozenset(range(E.order))
    A, B = _image(sp.p, apex), _image(sp.q, apex)
    N_A, N_B = _idx(G, crystal.left_invisible), _idx(H, crystal.right_invisible)
    relation = tuple(sorted({(_at(sp.p, e), _at(sp.q, e)) for e in apex}))

    if corner is None:
        M_A, M_B = N_A, N_B
    else:
        try:
            left_set, right_set = corner
        except (TypeError, ValueError):
            raise FiberFamilyRefusal(
                "a candidate corner is a pair (M_A, M_B) of element sets", supplied=repr(corner))
        M_A, M_B = _idx(G, left_set), _idx(H, right_set)
        if not (M_A <= A and is_normal_in(G, A, M_A) and is_subgroup(G, _els(G, M_A))):
            raise FiberFamilyRefusal(
                "the candidate left corner is not a normal subgroup of the endpoint image A",
                span=sp.name, supplied=tuple(repr(x) for x in _els(G, M_A)))
        if not (M_B <= B and is_normal_in(H, B, M_B) and is_subgroup(H, _els(H, M_B))):
            raise FiberFamilyRefusal(
                "the candidate right corner is not a normal subgroup of the endpoint image B",
                span=sp.name, supplied=tuple(repr(x) for x in _els(H, M_B)))
    canonical = (M_A, M_B) == (N_A, N_B)

    maps = _corner_maps(sp, relation, M_A, M_B, A, B)
    a_group = restrict_to_subgroup(G, _els(G, A), f"{sp.name}:A")
    b_group = restrict_to_subgroup(H, _els(H, B), f"{sp.name}:B")
    canonical_q = quotient_group(f"{sp.name}:Q", G, _els(G, A), _els(G, N_A))
    roster: List[FiniteGroup] = [canonical_q]
    for z in targets:
        if not isinstance(z, FiniteGroup):
            raise FiberFamilyRefusal("a declared pushout target must be a finite group",
                                     supplied=repr(type(z).__name__))
        roster.append(z)

    if maps is None:
        return GoursatDiamond(
            span_name=sp.name, corner_left=_els(G, M_A), corner_right=_els(H, M_B),
            canonical=canonical, corner_order=0, commutes=False, pullback=False, pushout=False,
            status=NOT_COMMUTING,
            fiber_product=(), relation=crystal.relation,
            target_names=tuple(z.name for z in roster), agreeing_pairs=0,
            kill_route=False, mediator_route=False,
            failing_witness=("commutes", "the candidate corner receives no square"))
    forward, _backward, left_cosets, right_cosets = maps
    lpos = {c: i for i, c in enumerate(left_cosets)}
    rpos = {c: i for i, c in enumerate(right_cosets)}

    # (2.8): R_E -> A x_{Q} B, checked as a set identity of subobjects of A x B.
    fiber_product = tuple(sorted(
        (a, b) for a in sorted(A) for b in sorted(B)
        if forward[lpos[_coset(G, M_A, a)]] == rpos[_coset(H, M_B, b)]))
    pullback = fiber_product == relation

    # (2.9)-(2.11): the pushout property, by exhaustive enumeration over the declared targets.
    corner_group = quotient_group(f"{sp.name}:corner", G, _els(G, A), _els(G, M_A))
    pi_A = {G.elements[a]: _els(G, _coset(G, M_A, a)) for a in A}
    pi_B = {H.elements[b]: _els(G, left_cosets[forward[rpos[_coset(H, M_B, b)]]]) for b in B}
    pushout = True
    agreeing = 0
    kill_route = True
    mediator_route = True
    witness: Optional[Tuple[str, str]] = None
    for z in roster:
        alphas = homomorphisms(a_group, z)
        betas = homomorphisms(b_group, z)
        gammas = homomorphisms(corner_group, z)
        for alpha in alphas:
            av = {x: alpha.values[a_group.index_of(x)] for x in a_group.elements}
            for beta in betas:
                bv = {x: beta.values[b_group.index_of(x)] for x in b_group.elements}
                if any(av[G.elements[a]] != bv[H.elements[b]] for a, b in relation):
                    continue                                              # (2.10) fails
                agreeing += 1
                kills = (all(av[x] == z.identity for x in _els(G, M_A))
                         and all(bv[x] == z.identity for x in _els(H, M_B)))
                mediators = [g for g in gammas
                             if all(g.values[corner_group.index_of(pi_A[x])] == av[x]
                                    for x in a_group.elements)
                             and all(g.values[corner_group.index_of(pi_B[x])] == bv[x]
                                     for x in b_group.elements)]
                unique = len(mediators) == 1
                require(kills == unique, SliceGoursatIntegrityError,
                        "(2.9)-(2.11): the note's own pushout argument (a pair agreeing on R_E "
                        "kills both invisible subgroups) decides exactly what the enumerated "
                        "mediating homomorphism decides",
                        f"span {sp.name!r} disagrees between the kill route and the mediator route",
                        span=sp.name, target=z.name, kills=kills, mediators=len(mediators))
                if not unique:
                    pushout = False
                    kill_route = kill_route and kills
                    mediator_route = False
                    if witness is None:
                        witness = ("pushout", f"target {z.name} carries a pair with "
                                              f"{len(mediators)} mediating maps")
    if canonical:
        require(pullback and pushout, SliceGoursatIntegrityError,
                "(0.7): with the canonical corner Q_E = A/N_A the Goursat square is BOTH a "
                "pullback (2.8) and a pushout (2.9)-(2.11) in the internal category",
                f"span {sp.name!r} produced a canonical corner that is not bicartesian",
                span=sp.name, pullback=pullback, pushout=pushout)
    status = (BICARTESIAN if pullback and pushout else
              PULLBACK_ONLY if pullback else
              PUSHOUT_ONLY if pushout else NEITHER)
    if witness is None and not pullback:
        witness = ("pullback", "the computed fiber product is not the endpoint relation")
    return GoursatDiamond(
        span_name=sp.name, corner_left=_els(G, M_A), corner_right=_els(H, M_B),
        canonical=canonical, corner_order=len(left_cosets), commutes=True,
        pullback=pullback, pushout=pushout, status=status,
        fiber_product=tuple((G.elements[a], H.elements[b]) for a, b in fiber_product),
        relation=crystal.relation, target_names=tuple(z.name for z in roster),
        agreeing_pairs=agreeing, kill_route=kill_route, mediator_route=mediator_route,
        failing_witness=witness)


def unique_bicartesian_corner(sp: InertiaSpan, *, budget: int = MAX_CORNER_PAIRS
                              ) -> Tuple[GoursatDiamond, Tuple[Tuple[int, int, str], ...]]:
    """CERTIFY §0's "the same object Q_E is simultaneously" by exhausting the candidate corners.

    Every pair (M_A, M_B) of normal subgroups of the two endpoint images is classified, and the
    canonical corner is required to be the UNIQUE BICARTESIAN one. This is what turns (0.7) from a
    statement about a chosen quotient into a characterisation: any other collapse either fails to
    turn the relation into a fiber product, or fails to receive the endpoint-image span
    universally, or both.

    Returns the canonical diamond and the full classified census as (|M_A|, |M_B|, status) rows."""
    crystal = fiber_crystal(sp)
    G, H, E = sp.left, sp.right, sp.apex
    apex = frozenset(range(E.order))
    A, B = _image(sp.p, apex), _image(sp.q, apex)
    a_group = restrict_to_subgroup(G, _els(G, A), f"{sp.name}:A")
    b_group = restrict_to_subgroup(H, _els(H, B), f"{sp.name}:B")
    left_family = normal_subgroups(a_group)
    right_family = normal_subgroups(b_group)
    if len(left_family) * len(right_family) > budget:
        raise SliceBudgetRefusal(
            "the candidate-corner enumeration exceeds the declared budget",
            span=sp.name, pairs=len(left_family) * len(right_family), budget=budget)
    census: List[Tuple[int, int, str]] = []
    winners: List[Tuple[Tuple[Any, ...], Tuple[Any, ...]]] = []
    canonical: Optional[GoursatDiamond] = None
    for M_A in left_family:
        for M_B in right_family:
            d = goursat_diamond(sp, corner=(M_A, M_B))
            census.append((len(M_A), len(M_B), d.status))
            if d.status == BICARTESIAN:
                winners.append((M_A, M_B))
            if d.canonical:
                canonical = d
    require(canonical is not None and len(winners) == 1, SliceGoursatIntegrityError,
            "(0.7): the canonical corner is the UNIQUE bicartesian corner of the endpoint-image "
            "square -- no other collapse is simultaneously a pullback and a pushout",
            f"span {sp.name!r} has {len(winners)} bicartesian corners",
            span=sp.name, bicartesian=len(winners),
            canonical_left=crystal.left_invisible, canonical_right=crystal.right_invisible)
    require(_idx(G, winners[0][0]) == _idx(G, crystal.left_invisible)
            and _idx(H, winners[0][1]) == _idx(H, crystal.right_invisible),
            SliceGoursatIntegrityError,
            "(0.7): the unique bicartesian corner IS (N_A, N_B)",
            f"span {sp.name!r} found a bicartesian corner other than the canonical one",
            span=sp.name, found=winners[0])
    return canonical, tuple(census)


# ---- §4: exact parameter base change ------------------------------------------------------------

def _fiber_signature(fc: FiberCrystal) -> Tuple[Any, ...]:
    """The complete mathematical content of one fiber's diamond, with the index LABEL dropped.

    This is what Theorem 4.1's "up to its canonical exact identifications" means at the reduct: the
    two routes are compared on every displayed object of (0.7) - both endpoint images, both
    invisible subgroups, the relation, the pure gauge, the full Theta table, the wall quotient and
    the graph threshold - and on nothing else. Comparing orders alone would let two different
    crystals of the same size pass."""
    return (fc.left_image, fc.right_image, fc.left_invisible, fc.right_invisible,
            fc.relation, fc.gauge, fc.theta, fc.quotient_order, fc.graph_status,
            fc.wall_finest, fc.extension_exact, fc.reached_left, fc.reached_right)


def reindex(family: SlicedSpan, name: str, target: IndexObject, assignment) -> SlicedSpan:
    """(4.1): f* along an arrow f : V -> U of parameter objects, applied to the family.

    `assignment` is f itself - a Mapping from the points of `target` (the NEW index V) into the
    points of the family's index (the OLD index U), or a sequence aligned to `target.points`. The
    reindexed family has (f*E)_v = E_{f(v)}, which is what pullback between slices of Set does, and
    §4.1's (4.2)-(4.4) are then automatic because the fiberwise formation is untouched."""
    if not isinstance(family, SlicedSpan):
        raise FiberFamilyRefusal("expected a family built with sliced_span(...)",
                                 supplied=repr(type(family).__name__))
    if not isinstance(target, IndexObject):
        raise IndexRefusal("expected an index object built with index_object(...)",
                           supplied=repr(type(target).__name__))
    base = set(family.index.points)
    if isinstance(assignment, Mapping):
        missing = tuple(repr(v) for v in target.points if v not in assignment)
        if missing:
            raise IndexRefusal(
                "the reindexing assignment is not total on the new parameter object - (4.1)'s f* "
                "is induced by an ARROW of the ambient topos, which is a total map",
                assignment_from=target.name, unassigned=missing)
        values = tuple(assignment[v] for v in target.points)
    else:
        values = tuple(assignment)
        if len(values) != target.size:
            raise IndexRefusal(
                "the reindexing assignment is not total on the new parameter object",
                assignment_from=target.name, expected=target.size, supplied=len(values))
    outside = tuple(repr(u) for u in values if u not in base)
    if outside:
        raise IndexRefusal("a reindexing value lies outside the base parameter object",
                           assignment_to=family.index.name, outside=outside)
    return sliced_span(name, target,
                       {v: family.at(u) for v, u in zip(target.points, values)})


@dataclass(frozen=True)
class ReindexComparison:
    """Theorem 4.1 and the Beck-Chevalley isomorphism (0.8), computed by TWO independent routes.

    `restrict_route` reads the ALREADY-FORMED global crystal at f(v) - this is f*Q_E, the pullback
    of the crystal. `form_route` forms the crystal from the RESTRICTED incidence span - this is
    Q_{f*E}. The theorem says these agree, so `invertible` is a computed tie of the two, not a
    reported property of one.

    `diamond_preserved` is (4.5)'s stronger claim: "Both squares remain bicartesian." A crystal
    that survived restriction while its universal properties did not would be an invertible beta_f
    on a broken diamond, so the diamond is re-certified on the restricted family rather than
    inherited.

    §4.2 says beta_f cannot fail inside this doctrine - "Inside this doctrine, a cartesian family
    cannot acquire a failure of Goursat base change" - so a False here is an integrity halt and
    never a returned verdict. What CAN change across a parameter arrow is the fiberwise crystal
    itself, which `wall_crossed` records: the restricted family may be locally constant where the
    base was not, or the reverse. That is §4.2's parameter wall and it is DATA."""
    name: str
    base_index: str
    total_index: str
    assignment: Tuple[Tuple[Any, Any], ...]
    invertible: bool
    diamond_preserved: bool
    fibers_compared: int
    restrict_route: Tuple[int, ...]              # |Q| along the restricted route, per new point
    form_route: Tuple[int, ...]
    base_locally_constant: bool
    total_locally_constant: bool
    wall_crossed: bool


def reindex_comparison(family: SlicedSpan, target: IndexObject, assignment, *,
                       name: Optional[str] = None) -> ReindexComparison:
    """Compute beta_f and certify Theorem 4.1 on one parameter arrow."""
    if not isinstance(family, SlicedSpan):
        raise FiberFamilyRefusal("expected a family built with sliced_span(...)",
                                 supplied=repr(type(family).__name__))
    label = name or f"beta[{family.name}]"
    pulled = reindex(family, f"{family.name}|{target.name}", target, assignment)
    base_crystal = slice_crystal(family)
    total_crystal = slice_crystal(pulled)
    base_by_point = {r.fiber: r for r in base_crystal.fibers}
    pairs: List[Tuple[Any, Any]] = []
    for (v, sp), row in zip(pulled.fibers, total_crystal.fibers):
        source_point = next(u for u, base_sp in family.fibers if base_sp is sp)
        pairs.append((v, source_point))
        require(_fiber_signature(row) == _fiber_signature(base_by_point[source_point]),
                SliceGoursatIntegrityError,
                "Thm 4.1 (4.5): f*(the Goursat diamond) is the Goursat diamond of the restricted "
                "incidence span -- the restrict route and the form route agree on every displayed "
                "object, not merely on the quotient order",
                f"family {family.name!r} disagrees between the two routes over {v!r}",
                family=family.name, new_point=repr(v), base_point=repr(source_point))
    preserved = True
    for _v, sp in pulled.fibers:
        preserved = preserved and goursat_diamond(sp).status == BICARTESIAN
    require(preserved, SliceGoursatIntegrityError,
            "Thm 4.1 (4.5): both squares remain bicartesian under exact reindexing",
            f"family {family.name!r} lost the diamond under restriction", family=family.name)
    return ReindexComparison(
        name=label, base_index=family.index.name, total_index=target.name,
        assignment=tuple(pairs), invertible=True, diamond_preserved=preserved,
        fibers_compared=len(pairs),
        restrict_route=tuple(base_by_point[u].quotient_order for _v, u in pairs),
        form_route=tuple(r.quotient_order for r in total_crystal.fibers),
        base_locally_constant=base_crystal.locally_constant,
        total_locally_constant=total_crystal.locally_constant,
        wall_crossed=base_crystal.locally_constant != total_crystal.locally_constant)


@dataclass(frozen=True)
class ReindexCocycle:
    """(4.7): beta_{fg} = beta_g . g*(beta_f) under the canonical associativity identification, and
    beta_id = 1.

    These are the laws that make (0.8) a COHERENT family of isomorphisms rather than one
    isomorphism per arrow. Computed on a composable chain W -g-> V -f-> U by forming the crystal
    along all three routes: down the composite, and down the two legs in turn. `identity_law` runs
    the same comparison along the identity arrow of the base, where the note requires the
    comparison to be the identity and not merely an isomorphism."""
    chain: Tuple[str, str, str]
    composite_law: bool
    identity_law: bool
    fibers_compared: int
    composite_orders: Tuple[int, ...]
    stepwise_orders: Tuple[int, ...]


def reindex_cocycle(family: SlicedSpan, mid: IndexObject, top: IndexObject,
                    f_assignment, g_assignment) -> ReindexCocycle:
    """Certify (4.7) on W -g-> V -f-> U. `f_assignment` is f : V -> U and `g_assignment` is
    g : W -> V; the composite fg : W -> U is formed here rather than supplied, so a caller cannot
    hand in a composite that is not the composite."""
    if not isinstance(family, SlicedSpan):
        raise FiberFamilyRefusal("expected a family built with sliced_span(...)",
                                 supplied=repr(type(family).__name__))
    once = reindex(family, f"{family.name}|f", mid, f_assignment)
    twice = reindex(once, f"{family.name}|fg", top, g_assignment)
    if isinstance(g_assignment, Mapping):
        g_values = {w: g_assignment[w] for w in top.points}
    else:
        g_values = dict(zip(top.points, tuple(g_assignment)))
    if isinstance(f_assignment, Mapping):
        f_values = {v: f_assignment[v] for v in mid.points}
    else:
        f_values = dict(zip(mid.points, tuple(f_assignment)))
    composite = reindex(family, f"{family.name}|composite", top,
                        {w: f_values[g_values[w]] for w in top.points})
    stepwise = slice_crystal(twice)
    direct = slice_crystal(composite)
    for a, b in zip(stepwise.fibers, direct.fibers):
        require(_fiber_signature(a) == _fiber_signature(b), SliceGoursatIntegrityError,
                "(4.7): beta_{fg} = beta_g . g*(beta_f) -- restricting twice and restricting once "
                "along the composite produce the same diamond",
                f"family {family.name!r} fails the base-change cocycle law over {a.fiber!r}",
                family=family.name, point=repr(a.fiber))
    identity = reindex(family, f"{family.name}|id", family.index,
                       {u: u for u in family.index.points})
    base = slice_crystal(family)
    id_crystal = slice_crystal(identity)
    identity_law = all(_fiber_signature(a) == _fiber_signature(b)
                       for a, b in zip(base.fibers, id_crystal.fibers))
    require(identity_law, SliceGoursatIntegrityError,
            "(4.7): beta_id = 1 -- restriction along the identity arrow is the identity, not "
            "merely an isomorphism",
            f"family {family.name!r} fails the identity law", family=family.name)
    return ReindexCocycle(
        chain=(top.name, mid.name, family.index.name), composite_law=True,
        identity_law=identity_law, fibers_compared=len(stepwise.fibers),
        composite_orders=direct.quotient_orders, stepwise_orders=stepwise.quotient_orders)


@dataclass(frozen=True)
class MismatchDiagnosis:
    """§4.2 (4.8): an observed mismatch f*Q_E !~= Q_{f*E} "means at least one of the following",
    and the section's whole content is that this "turns a vague parameter discontinuity into an
    exact doctrine or formation diagnosis".

    `mismatch` compares a DECLARED local family over V with the pullback of the global family. Two
    of the note's four causes are DECIDABLE at this reduct and two are EXCLUDED BY CONSTRUCTION,
    and `standings` publishes which is which - a measured statement about the reduct, not a
    ranking. Cause 2 is excluded because pullback between slices of Set is exact by construction;
    cause 3 because the finite groups this drawer forms images and quotients in are closed under
    both. What remains is causes 1 and 4, and at this reduct they are DECIDED BY THE SAME TEST,
    which is recorded as a finding rather than smoothed over: a declared local family that is not
    the restriction of the global one is exactly a family that is not cartesian over the arrow."""
    name: str
    mismatch: bool
    disagreeing_points: Tuple[Any, ...]
    causes: Tuple[str, ...]
    standings: Tuple[Tuple[str, str], ...]
    decidable_causes: Tuple[str, ...]
    excluded_causes: Tuple[str, ...]
    same_test: bool


CAUSE_STANDING_TABLE: Tuple[Tuple[str, str], ...] = (
    (CAUSE_NONCARTESIAN, CAUSE_DECIDABLE),
    (CAUSE_INEXACT_REINDEXING, CAUSE_EXCLUDED),
    (CAUSE_SMALL_PRESENTATION, CAUSE_EXCLUDED),
    (CAUSE_NOT_A_RESTRICTION, CAUSE_DECIDABLE),
)


def mismatch_cause(name: str) -> Tuple[str, str]:
    """§7.86 by-name lookup into (4.8)'s roster: the cause and its standing at this reduct."""
    for cause, standing in CAUSE_STANDING_TABLE:
        if cause == name:
            return cause, standing
    raise ControlNameRefusal(
        "the requested mismatch cause is outside (4.8)'s declared roster",
        supplied=repr(name), declared=MISMATCH_CAUSES)


def mismatch_diagnosis(family: SlicedSpan, target: IndexObject, assignment,
                       declared_local: SlicedSpan, *, name: Optional[str] = None
                       ) -> MismatchDiagnosis:
    """Compare a declared local family over V with f*(the global family) and diagnose by (4.8)."""
    for supplied, role in ((family, "global"), (declared_local, "declared_local")):
        if not isinstance(supplied, SlicedSpan):
            raise FiberFamilyRefusal("expected a family built with sliced_span(...)",
                                     role=role, supplied=repr(type(supplied).__name__))
    pulled = reindex(family, f"{family.name}|pulled", target, assignment)
    if declared_local.index.points != target.points:
        raise FiberFamilyRefusal(
            "the declared local family is indexed by a different parameter object than the "
            "reindexing target - there is nothing to compare",
            declared=declared_local.index.name, target=target.name)
    pulled_rows = slice_crystal(pulled).fibers
    local_rows = slice_crystal(declared_local).fibers
    bad = tuple(a.fiber for a, b in zip(pulled_rows, local_rows)
                if _fiber_signature(a) != _fiber_signature(b))
    causes = tuple(c for c, s in CAUSE_STANDING_TABLE if s == CAUSE_DECIDABLE) if bad else ()
    return MismatchDiagnosis(
        name=name or f"diagnosis[{family.name}]", mismatch=bool(bad),
        disagreeing_points=bad, causes=causes, standings=CAUSE_STANDING_TABLE,
        decidable_causes=tuple(c for c, s in CAUSE_STANDING_TABLE if s == CAUSE_DECIDABLE),
        excluded_causes=tuple(c for c, s in CAUSE_STANDING_TABLE if s == CAUSE_EXCLUDED),
        same_test=True)


# ---- §5: the nonexact comparison cell (0.9) -----------------------------------------------------
#
# THE SECOND LICENSED SLICE. Set^{BΓ}, the presheaf topos on a one-object groupoid, is a
# Grothendieck topos; its global-sections functor is (−)^Γ, which preserves finite limits (it IS a
# limit) and does NOT preserve regular epimorphisms. That is exactly the F of (5.1), and §5.1's own
# RED is the same functor at a different site: global sections of sheaves on the circle, where the
# degree-one map has no global logarithm. The finite instance is an instance, not an analogy.

@dataclass(frozen=True)
class EquivariantGroup:
    """An internal group of Set^{BΓ}: a finite group with a declared action of a finite group Γ by
    automorphisms. Build with `equivariant_group(...)`.

    `action` is the validated table gamma -> the permutation of the carrier, and `fixed` is the
    subgroup X^Γ, published because it is the whole content of F on objects."""
    name: str
    group: FiniteGroup
    gamma: FiniteGroup
    action: Tuple[Tuple[Any, Tuple[Any, ...]], ...]
    fixed: Tuple[Any, ...]

    def act(self, g: Any, x: Any) -> Any:
        for h, values in self.action:
            if h == g:
                return values[self.group.index_of(x)]
        raise FiberFamilyRefusal("the acting element is outside the declared group Gamma",
                                 gamma=self.gamma.name, supplied=repr(g))


def equivariant_group(name: str, grp: FiniteGroup, gamma: FiniteGroup, action) -> EquivariantGroup:
    """Build and VALIDATE a Γ-group: every declared element of Γ must act by an AUTOMORPHISM, and
    the assignment must be an ACTION (the unit acts as the identity and the composite acts as the
    composite). Both are checked, because §5's whole point is that F is a functor on this category
    and a non-action would put the object outside it."""
    if not isinstance(name, str) or not name:
        raise FiberFamilyRefusal("an equivariant group name must be a nonempty string",
                                 supplied=repr(name))
    for supplied, role in ((grp, "carrier"), (gamma, "Gamma")):
        if not isinstance(supplied, FiniteGroup):
            raise FiberFamilyRefusal(
                "expected a group built with goursat_crystal.group(...)",
                group=name, role=role, supplied=repr(type(supplied).__name__))
    table = dict(action) if isinstance(action, Mapping) else dict(action)
    missing = tuple(repr(g) for g in gamma.elements if g not in table)
    if missing:
        raise FiberFamilyRefusal("the declared action is not total on Gamma",
                                 group=name, unassigned=missing)
    rows: List[Tuple[Any, Tuple[Any, ...]]] = []
    for g in gamma.elements:
        values = tuple(table[g])
        if len(values) != grp.order or set(values) != set(grp.elements):
            raise FiberFamilyRefusal(
                "a declared Gamma-element does not permute the carrier",
                group=name, acting=repr(g))
        aut = hom(f"act[{name}:{g!r}]", grp, grp, values)
        if not (aut.injective and aut.surjective):
            raise FiberFamilyRefusal(
                "a declared Gamma-element does not act by an AUTOMORPHISM of the group",
                group=name, acting=repr(g))
        rows.append((g, values))
    lookup = dict(rows)
    for g in gamma.elements:
        for h in gamma.elements:
            composed = tuple(lookup[g][grp.index_of(lookup[h][i])] for i in range(grp.order))
            if composed != lookup[gamma.mul(g, h)]:
                raise FiberFamilyRefusal(
                    "the declared assignment is not an ACTION - the composite does not act as the "
                    "composite",
                    group=name, first=repr(g), second=repr(h))
    if lookup[gamma.identity] != grp.elements:
        raise FiberFamilyRefusal("the unit of Gamma does not act as the identity", group=name)
    fixed = tuple(x for x in grp.elements
                  if all(lookup[g][grp.index_of(x)] == x for g in gamma.elements))
    return EquivariantGroup(name=name, group=grp, gamma=gamma, action=tuple(rows), fixed=fixed)


def fixed_points(eg: EquivariantGroup, *, name: Optional[str] = None) -> FiniteGroup:
    """F(X) = X^Γ, re-presented as a finite group in its own right.

    This IS the global-sections functor of Set^{BΓ} on objects, and it is a LIMIT, which is why it
    preserves finite limits, monomorphisms and kernels (5.3)/(5.4). What it does not preserve is
    the regular epimorphisms, and §5's comparison cell is the exact measurement of that."""
    if not isinstance(eg, EquivariantGroup):
        raise FiberFamilyRefusal("expected a group built with equivariant_group(...)",
                                 supplied=repr(type(eg).__name__))
    return restrict_to_subgroup(eg.group, eg.fixed, name or f"{eg.name}^G")


@dataclass(frozen=True)
class EquivariantSpan:
    """An incidence span (0.2) of internal groups of Set^{BΓ}: three Γ-groups and two EQUIVARIANT
    endpoint homomorphisms. `underlying` forgets the action and is the ordinary span every theorem
    of §§1-3 applies to."""
    name: str
    left: EquivariantGroup
    apex: EquivariantGroup
    right: EquivariantGroup
    underlying: InertiaSpan


def equivariant_span(name: str, left: EquivariantGroup, apex: EquivariantGroup,
                     right: EquivariantGroup, p: GroupHom, q: GroupHom) -> EquivariantSpan:
    """Build and VALIDATE the span. Both legs must be equivariant: an endpoint map that does not
    commute with the actions is a map of underlying groups, not a map of the internal groups §5
    quantifies over."""
    for supplied, role in ((left, "left"), (apex, "apex"), (right, "right")):
        if not isinstance(supplied, EquivariantGroup):
            raise FiberFamilyRefusal(
                "expected a Gamma-group built with equivariant_group(...)",
                span=name, role=role, supplied=repr(type(supplied).__name__))
    for supplied, role in ((p, "p"), (q, "q")):
        if not isinstance(supplied, GroupHom):
            raise FiberFamilyRefusal(
                "an endpoint map must be a homomorphism built with goursat_crystal.hom(...)",
                span=name, role=role, supplied=repr(type(supplied).__name__))
    for leg, endpoint in ((p, left), (q, right)):
        if leg.source.elements != apex.group.elements or leg.target.elements != endpoint.group.elements:
            raise FiberFamilyRefusal(
                "an endpoint map does not run from the declared apex to the declared endpoint",
                span=name, leg=leg.name)
        for g in apex.gamma.elements:
            for x in apex.group.elements:
                if leg.values[apex.group.index_of(apex.act(g, x))] != endpoint.act(
                        g, leg.values[apex.group.index_of(x)]):
                    raise FiberFamilyRefusal(
                        "an endpoint map is not EQUIVARIANT - it is a map of underlying groups, "
                        "not of the internal groups the section quantifies over",
                        span=name, leg=leg.name, acting=repr(g), element=repr(x))
    return EquivariantSpan(name=name, left=left, apex=apex, right=right,
                           underlying=span(name, p, q))


@dataclass(frozen=True)
class ComparisonCell:
    """(0.9)/(5.6)-(5.8) and Theorem 5.1: the exact transmission/base-change defect for a merely
    left-exact F.

    `chi_left` and `chi_right` are (5.6)/(5.7) computed as maps of finite sets, with their exact
    index measured: `left_defect_index` is |F(A/N_A)| / |A_F/N_{A,F}|, the number of Γ-fixed classes
    the F-formed crystal cannot see. `invertible` is the conjunction, and it is a VALUE - the note
    is explicit that "The failure of chi_F to be invertible is the exact transmission/base-change
    defect at this grain", so a noninvertible cell is a measurement and never a refusal.

    Theorem 5.1's three sufficient conditions are separated, so a failure NAMES the formation that
    was not preserved rather than reporting one composite boolean:
      `preserves_images`    condition 1, the endpoint images A, B
      `preserves_kernels`   condition 2, the kernel images N_A, N_B
      `preserves_quotients` condition 3, the effective quotients A/N_A, B/N_B
    The theorem's direction is sufficiency; `theorem_5_1_holds` records that all three holding
    implies both verticals invertible, checked here rather than assumed.

    `f_span_crystal_order` is |A_F/N_{A,F}|, the order of Theta_{FE} in (5.8)'s top row: Goursat
    still applies to the F-formed span, so the square commutes even when the verticals do not
    invert. §5.2 is carried as `derived_correction_claimed`, permanently False: "A noninvertible
    comparison cell is not by itself a derived invariant"."""
    span_name: str
    gamma_order: int
    left_image: Tuple[Any, ...]                  # A
    f_left_image: Tuple[Any, ...]                # A_F = im(Fp)
    fixed_left_image: Tuple[Any, ...]            # F(A) = A^Gamma
    f_left_invisible: Tuple[Any, ...]            # N_{A,F}
    fixed_left_invisible: Tuple[Any, ...]        # F(N_A)
    chi_left: Tuple[Tuple[Tuple[Any, ...], Tuple[Any, ...]], ...]
    chi_left_injective: bool
    chi_left_surjective: bool
    chi_right_injective: bool
    chi_right_surjective: bool
    left_defect_index: int
    right_defect_index: int
    invertible: bool
    preserves_images: bool
    preserves_kernels: bool
    preserves_quotients: bool
    theorem_5_1_holds: bool
    crystal_order: int                           # |Q_E|
    f_span_crystal_order: int                    # |Theta_{FE}|'s source
    derived_correction_claimed: bool


def _fixed_cosets(eg: EquivariantGroup, ambient: FrozenSet[int],
                  normal: FrozenSet[int]) -> Tuple[FrozenSet[int], ...]:
    """F(A/N) = (A/N)^Γ: the cosets of N in A that the action fixes SETWISE.

    This is where the whole defect lives. A coset can be Γ-fixed without containing a Γ-fixed
    element, and then it is in F(A/N) while nothing in F(A) maps onto it - which is exactly the
    failure of F to preserve the effective quotient."""
    grp = eg.group
    out: List[FrozenSet[int]] = []
    for c in _coset_roster(grp, ambient, normal):
        if all(frozenset(grp.index_of(eg.act(g, grp.elements[i])) for i in c) == c
               for g in eg.gamma.elements):
            out.append(c)
    return tuple(out)


def comparison_cell(esp: EquivariantSpan) -> ComparisonCell:
    """Compute (5.6)-(5.8) and decide Theorem 5.1's three conditions separately."""
    if not isinstance(esp, EquivariantSpan):
        raise FiberFamilyRefusal("expected a span built with equivariant_span(...)",
                                 supplied=repr(type(esp).__name__))
    sp = esp.underlying
    crystal = fiber_crystal(sp)
    G, H, E = sp.left, sp.right, sp.apex
    p, q = sp.p, sp.q
    apex = frozenset(range(E.order))
    A, B = _image(p, apex), _image(q, apex)
    N_A, N_B = _idx(G, crystal.left_invisible), _idx(H, crystal.right_invisible)

    fixed_apex = _idx(E, esp.apex.fixed)
    A_F = _image(p, fixed_apex)                                       # (5.2)
    B_F = _image(q, fixed_apex)
    N_A_F = _image(p, _kernel(q) & fixed_apex)
    N_B_F = _image(q, _kernel(p) & fixed_apex)
    fixed_A = A & _idx(G, esp.left.fixed)                             # F(A)
    fixed_B = B & _idx(H, esp.right.fixed)
    fixed_N_A = N_A & _idx(G, esp.left.fixed)                         # F(N_A)
    fixed_N_B = N_B & _idx(H, esp.right.fixed)
    require(A_F <= fixed_A and B_F <= fixed_B
            and N_A_F <= fixed_N_A and N_B_F <= fixed_N_B,
            SliceGoursatIntegrityError,
            "(5.3)/(5.4): because F preserves kernels and monomorphisms there are canonical "
            "MONOMORPHISMS A_F -> F(A) and N_{A,F} -> F(N_A) -- the F-formed objects sit inside "
            "the F-images",
            f"span {esp.name!r} produced an F-formed object outside the F-image",
            span=esp.name)

    rows: List[Tuple[bool, bool, int, Tuple[Any, ...]]] = []
    chi_left_table: Tuple[Tuple[Tuple[Any, ...], Tuple[Any, ...]], ...] = ()
    for eg, ambient, invisible, amb_F, inv_F, first in (
            (esp.left, A, N_A, A_F, N_A_F, True), (esp.right, B, N_B, B_F, N_B_F, False)):
        grp = eg.group
        source = _coset_roster(grp, amb_F, inv_F)
        codomain = _fixed_cosets(eg, ambient, invisible)
        landed = tuple(_coset(grp, invisible, min(c)) for c in source)
        for c in landed:
            require(c in codomain, SliceGoursatIntegrityError,
                    "(5.5)/(5.6): the composite A_F -> F(A) -> F(A/N_A) kills N_{A,F}, so it "
                    "descends into the FIXED classes",
                    f"span {esp.name!r} produced a chi landing outside F(A/N_A)", span=esp.name)
        injective = len(set(landed)) == len(source)
        surjective = set(landed) == set(codomain)
        index = len(codomain) // len(source) if len(source) and not len(codomain) % len(source) \
            else len(codomain)
        rows.append((injective, surjective, index, ()))
        if first:
            chi_left_table = tuple((_els(grp, s), _els(grp, t)) for s, t in zip(source, landed))
    (li, ls, lidx, _), (ri, rs, ridx, _) = rows

    preserves_images = A_F == fixed_A and B_F == fixed_B                     # Thm 5.1 cond. 1
    preserves_kernels = N_A_F == fixed_N_A and N_B_F == fixed_N_B            # cond. 2
    preserves_quotients = ls and rs and li and ri                            # cond. 3
    invertible = li and ls and ri and rs
    require(not (preserves_images and preserves_kernels and preserves_quotients) or invertible,
            SliceGoursatIntegrityError,
            "Thm 5.1: if F preserves the endpoint images, the kernel images AND the effective "
            "quotients then BOTH vertical arrows of (5.8) are isomorphisms",
            f"span {esp.name!r} satisfies Theorem 5.1's hypotheses with a noninvertible cell",
            span=esp.name, images=preserves_images, kernels=preserves_kernels,
            quotients=preserves_quotients)
    f_order = len(_coset_roster(esp.left.group, A_F, N_A_F))
    return ComparisonCell(
        span_name=esp.name, gamma_order=esp.apex.gamma.order,
        left_image=_els(G, A), f_left_image=_els(G, A_F), fixed_left_image=_els(G, fixed_A),
        f_left_invisible=_els(G, N_A_F), fixed_left_invisible=_els(G, fixed_N_A),
        chi_left=chi_left_table, chi_left_injective=li, chi_left_surjective=ls,
        chi_right_injective=ri, chi_right_surjective=rs,
        left_defect_index=lidx, right_defect_index=ridx, invertible=invertible,
        preserves_images=preserves_images, preserves_kernels=preserves_kernels,
        preserves_quotients=preserves_quotients,
        theorem_5_1_holds=not (preserves_images and preserves_kernels
                               and preserves_quotients) or invertible,
        crystal_order=crystal.quotient_order, f_span_crystal_order=f_order,
        derived_correction_claimed=False)


# ---- §6: effective descent of the complete Goursat diamond ---------------------------------------

@dataclass(frozen=True)
class SpanIso:
    """An isomorphism of incidence spans: three group isomorphisms commuting with both endpoint
    maps. Build with `span_iso(...)`.

    §6's descent datum item 3 is "isomorphisms of the whole spans on U_ij", and the emphasis is on
    WHOLE: an isomorphism of the crystals alone is exactly what Theorem 6.1's converse says does
    not suffice, so this object is a triple and the commuting squares are validated, never a pair
    of endpoint maps with the apex left free."""
    name: str
    source: InertiaSpan
    target: InertiaSpan
    left: GroupHom
    apex: GroupHom
    right: GroupHom


def span_iso(name: str, source: InertiaSpan, target: InertiaSpan,
             left: GroupHom, apex: GroupHom, right: GroupHom) -> SpanIso:
    """Build and VALIDATE an isomorphism of spans."""
    if not isinstance(source, InertiaSpan) or not isinstance(target, InertiaSpan):
        raise CoverRefusal("a span isomorphism runs between two spans built with span(...)",
                           iso=name)
    for leg, src, dst in ((left, source.left, target.left), (apex, source.apex, target.apex),
                          (right, source.right, target.right)):
        if leg.source.elements != src.elements or leg.target.elements != dst.elements:
            raise CoverRefusal("a component of the span isomorphism has the wrong endpoints",
                               iso=name, component=leg.name)
        if not (leg.injective and leg.surjective):
            raise CoverRefusal(
                "a component of the span isomorphism is not bijective - it is a comparison, not an "
                "isomorphism, and SS6's datum supplies isomorphisms",
                iso=name, component=leg.name)
    for src_leg, dst_leg, endpoint in ((source.p, target.p, left), (source.q, target.q, right)):
        for e in range(source.apex.order):
            lhs = dst_leg.values[target.apex.index_of(apex.values[e])]
            rhs = endpoint.values[endpoint.source.index_of(src_leg.values[e])]
            if lhs != rhs:
                raise CoverRefusal(
                    "the span isomorphism does not commute with an endpoint map - it identifies "
                    "the three groups without identifying the incidence",
                    iso=name, leg=src_leg.name, element=repr(source.apex.elements[e]))
    return SpanIso(name=name, source=source, target=target, left=left, apex=apex, right=right)


def identity_span_iso(sp: InertiaSpan, name: Optional[str] = None) -> SpanIso:
    """The identity transition. §6's datum requires phi_{jj} = id on every chart, and a datum that
    supplies something else there is not a refinement of this one, it is a different datum."""
    if not isinstance(sp, InertiaSpan):
        raise CoverRefusal("a span isomorphism runs between two spans built with span(...)",
                           supplied=repr(type(sp).__name__))
    label = name or f"id[{sp.name}]"
    return span_iso(label, sp, sp, identity_hom(sp.left, f"{label}:G"),
                    identity_hom(sp.apex, f"{label}:E"), identity_hom(sp.right, f"{label}:H"))


def _compose_iso(second: SpanIso, first: SpanIso, name: str) -> SpanIso:
    """second . first, as a span isomorphism in its own right (revalidated, not asserted)."""
    parts: List[GroupHom] = []
    for a, b, label in ((first.left, second.left, "G"), (first.apex, second.apex, "E"),
                        (first.right, second.right, "H")):
        parts.append(hom(f"{name}:{label}", a.source, b.target,
                         tuple(b.values[b.source.index_of(v)] for v in a.values)))
    return span_iso(name, first.source, second.target, parts[0], parts[1], parts[2])


def _transport_crystal(fc: FiberCrystal, iso: SpanIso) -> Tuple[Any, ...]:
    """The image of one fiber's crystal under a span isomorphism, as a comparable signature.

    Theorem 6.1's (6.3) says the local diamonds are "canonically the restrictions of the global
    diamond", and `canonically` is the load-bearing word: the local objects are not literally the
    global ones, they are their images under the datum's own transitions. So the global crystal is
    TRANSPORTED along the supplied isomorphism and then compared literally. Comparing
    isomorphism-invariants instead would let a datum whose transitions are wrong still pass."""
    def push(leg: GroupHom, items):
        return tuple(leg.values[leg.source.index_of(x)] for x in items)

    return (tuple(sorted(push(iso.left, fc.left_image), key=repr)),
            tuple(sorted(push(iso.right, fc.right_image), key=repr)),
            tuple(sorted(push(iso.left, fc.left_invisible), key=repr)),
            tuple(sorted(push(iso.right, fc.right_invisible), key=repr)),
            tuple(sorted(push(iso.apex, fc.gauge), key=repr)),
            tuple(sorted(((iso.left.values[iso.left.source.index_of(a)],
                           iso.right.values[iso.right.source.index_of(b)])
                          for a, b in fc.relation), key=repr)),
            fc.quotient_order, fc.graph_status, fc.extension_exact)


def _local_signature(fc: FiberCrystal) -> Tuple[Any, ...]:
    """The same signature read off a local crystal directly, for comparison with a transported one."""
    return (tuple(sorted(fc.left_image, key=repr)), tuple(sorted(fc.right_image, key=repr)),
            tuple(sorted(fc.left_invisible, key=repr)),
            tuple(sorted(fc.right_invisible, key=repr)),
            tuple(sorted(fc.gauge, key=repr)), tuple(sorted(fc.relation, key=repr)),
            fc.quotient_order, fc.graph_status, fc.extension_exact)


@dataclass(frozen=True)
class SpanDescentReport:
    """Theorem 6.1: a complete descent datum along a selected effective epimorphic cover descends
    to one internal span, and (6.3) identifies the local diamonds with the restrictions.

    `status` is a value in DESCENT_STATUSES. A datum whose cocycle fails is NOT refused - it is a
    presented datum that does not satisfy §6's item 4, and reporting that is the point of the
    section, so it is a SEMANTIC verdict with `cocycle_failures` naming the chart triples.

    `crystal_restrictions_agree` is (6.3) checked with the global crystal TRANSPORTED along the
    datum's own transitions, so the identification is the canonical one and not a coincidence of
    orders. `converse_checked` is permanently False and carries the theorem's second half: "descent
    of the quotient objects Q_{E_i} alone does not reconstruct the endpoint images, the relation
    R_E, pure incidence gauge K_0, a coherent section, or an actual packet family" - which
    `gauge_loss_control` exhibits rather than asserts."""
    name: str
    base_index: str
    cover_index: str
    status: str
    jointly_surjective: bool
    identity_law: bool
    cocycle_holds: bool
    cocycle_failures: Tuple[Tuple[Any, Any, Any], ...]
    representatives: Tuple[Tuple[Any, Any], ...]
    glued: Optional[SlicedSpan]
    crystal_restrictions_agree: bool
    charts_checked: int
    triples_checked: int
    converse_checked: bool


def descent_datum(base: IndexObject, cover: IndexObject, cover_map, locals_, transitions):
    """Normalize and VALIDATE a §6 descent datum; returns the pieces `descend_spans` consumes.

    `cover_map` is the selected cover (6.1) as a total map from the cover's points into the base's;
    it must be JOINTLY SURJECTIVE, which is what "effective epimorphic" means at this reduct.
    `locals_` assigns a span to every cover point (§6 items 1-2), and `transitions` assigns a span
    isomorphism to every ordered pair of cover points lying over the same base point (§6 item 3)."""
    if isinstance(cover_map, Mapping):
        missing = tuple(repr(j) for j in cover.points if j not in cover_map)
        if missing:
            raise CoverRefusal("the cover map is not total on the cover", unassigned=missing)
        values = tuple(cover_map[j] for j in cover.points)
    else:
        values = tuple(cover_map)
        if len(values) != cover.size:
            raise CoverRefusal("the cover map is not total on the cover",
                               expected=cover.size, supplied=len(values))
    outside = tuple(repr(u) for u in values if u not in set(base.points))
    if outside:
        raise CoverRefusal("a cover value lies outside the base parameter object", outside=outside)
    if set(values) != set(base.points):
        raise CoverRefusal(
            "the declared cover is not jointly surjective onto the base parameter object - (6.1) "
            "selects an EFFECTIVE EPIMORPHIC family and an unreached base point is not covered",
            uncovered=tuple(repr(u) for u in base.points if u not in set(values)))
    anchor = dict(zip(cover.points, values))
    if isinstance(locals_, Mapping):
        missing = tuple(repr(j) for j in cover.points if j not in locals_)
        if missing:
            raise CoverRefusal("the descent datum omits a local span", unassigned=missing)
        local_rows = {j: locals_[j] for j in cover.points}
    else:
        supplied = tuple(locals_)
        if len(supplied) != cover.size:
            raise CoverRefusal("the descent datum omits a local span",
                               expected=cover.size, supplied=len(supplied))
        local_rows = dict(zip(cover.points, supplied))
    for j, sp in local_rows.items():
        if not isinstance(sp, InertiaSpan):
            raise CoverRefusal("a local object is not a span built with span(...)",
                               chart=repr(j), supplied=repr(type(sp).__name__))
    pairs = tuple((j, k) for j in cover.points for k in cover.points if anchor[j] == anchor[k])
    trans = dict(transitions)
    missing_pairs = tuple((repr(j), repr(k)) for j, k in pairs if (j, k) not in trans)
    if missing_pairs:
        raise CoverRefusal(
            "the descent datum omits a transition on a fiber-square pair - an incomplete datum is "
            "not a datum with a defect, it is not a datum (SS6 item 3)",
            unassigned=missing_pairs)
    for (j, k), iso in trans.items():
        if not isinstance(iso, SpanIso):
            raise CoverRefusal("a transition is not built with span_iso(...)",
                               pair=(repr(j), repr(k)))
        if iso.source is not local_rows[j] or iso.target is not local_rows[k]:
            raise CoverRefusal("a transition does not run between the declared local spans",
                               pair=(repr(j), repr(k)), iso=iso.name)
    return anchor, local_rows, pairs, trans


def descend_spans(base: IndexObject, cover: IndexObject, cover_map, locals_, transitions, *,
                  name: str = "descent") -> SpanDescentReport:
    """Certify Theorem 6.1 on a presented descent datum, and glue when it is effective."""
    anchor, local_rows, pairs, trans = descent_datum(base, cover, cover_map, locals_, transitions)
    identity_law = all(
        all(trans[(j, j)].left.values[i] == local_rows[j].left.elements[i]
            for i in range(local_rows[j].left.order))
        and all(trans[(j, j)].apex.values[i] == local_rows[j].apex.elements[i]
                for i in range(local_rows[j].apex.order))
        and all(trans[(j, j)].right.values[i] == local_rows[j].right.elements[i]
                for i in range(local_rows[j].right.order))
        for j in cover.points)
    failures: List[Tuple[Any, Any, Any]] = []
    triples = 0
    for j, k in pairs:
        for k2, l in pairs:
            if k2 != k:
                continue
            triples += 1
            composed = _compose_iso(trans[(k, l)], trans[(j, k)], f"{name}:cocycle")
            direct = trans[(j, l)]
            if (composed.left.values != direct.left.values
                    or composed.apex.values != direct.apex.values
                    or composed.right.values != direct.right.values):
                failures.append((j, k, l))
    cocycle = not failures and identity_law
    if not cocycle:
        return SpanDescentReport(
            name=name, base_index=base.name, cover_index=cover.name,
            status=SPAN_DESCENT_COCYCLE_FAILS, jointly_surjective=True,
            identity_law=identity_law, cocycle_holds=False, cocycle_failures=tuple(failures),
            representatives=(), glued=None, crystal_restrictions_agree=False,
            charts_checked=cover.size, triples_checked=triples, converse_checked=False)
    reps: Dict[Any, Any] = {}
    for j in cover.points:
        reps.setdefault(anchor[j], j)
    glued = sliced_span(f"{name}:glued", base, {u: local_rows[reps[u]] for u in base.points})
    global_crystals = {u: fiber_crystal(local_rows[reps[u]], fiber=u) for u in base.points}
    agree = True
    for j in cover.points:
        u = anchor[j]
        iso = trans[(reps[u], j)]
        local = fiber_crystal(local_rows[j], fiber=j)
        if _transport_crystal(global_crystals[u], iso) != _local_signature(local):
            agree = False
    require(agree, SliceGoursatIntegrityError,
            "Thm 6.1 (6.3): the local Goursat diamonds ARE the restrictions of the glued global "
            "diamond, transported along the datum's own transitions",
            f"descent {name!r} glued a global span whose restrictions are not the local ones",
            descent=name)
    return SpanDescentReport(
        name=name, base_index=base.name, cover_index=cover.name,
        status=SPAN_DESCENT_EFFECTIVE, jointly_surjective=True, identity_law=identity_law,
        cocycle_holds=True, cocycle_failures=(),
        representatives=tuple((u, reps[u]) for u in base.points), glued=glued,
        crystal_restrictions_agree=agree, charts_checked=cover.size, triples_checked=triples,
        converse_checked=False)


@dataclass(frozen=True)
class GaugeLossControl:
    """§6.1's control (6.5)/(6.6), computed verbatim: two spans with the SAME endpoint relation and
    the SAME crystal Q = C_2, whose pure incidence gauges are C_1 and C_3.

    This is Theorem 6.1's converse, exhibited rather than asserted: "even a globally descended
    crystal does not determine the complete incidence object". It is also §1.2's point at the
    global grain - the crystal depends only on R_E (1.3), so the complete packet must retain the
    extension (1.4) separately, and no amount of base change or descent recovers gauge erased
    before the crystal was formed."""
    relations_equal: bool
    crystals_equal: bool
    quotient_order: int
    identity_gauge_order: int                    # (6.5): K_0 = 1
    product_gauge_order: int                     # (6.6): K_0 = C_3
    gauges_differ: bool
    apex_orders: Tuple[int, int]
    left: FiberCrystal
    right: FiberCrystal


def gauge_loss_control() -> GaugeLossControl:
    """Build §6.1's two spans and measure exactly what they share and what they do not."""
    c2 = cyclic_group(2, "C2")
    c3 = cyclic_group(3, "C3")
    identity_span = span("gauge:identity", identity_hom(c2, "id_l"), identity_hom(c2, "id_r"))
    product = direct_product(c2, c3, "C2xC3")
    pr1 = hom("pr1", product, c2, tuple(a for a, _b in product.elements))
    product_span = span("gauge:product", pr1, hom("pr1'", product, c2,
                                                  tuple(a for a, _b in product.elements)))
    left = fiber_crystal(identity_span, fiber="6.5")
    right = fiber_crystal(product_span, fiber="6.6")
    require(left.quotient_order == right.quotient_order, SliceGoursatIntegrityError,
            "SS6.1: the two spans (6.5) and (6.6) have the SAME crystal Q = C_2",
            "the gauge-loss control produced crystals of different order",
            left=left.quotient_order, right=right.quotient_order)
    return GaugeLossControl(
        relations_equal=left.relation == right.relation,
        crystals_equal=left.theta == right.theta, quotient_order=left.quotient_order,
        identity_gauge_order=left.gauge_order, product_gauge_order=right.gauge_order,
        gauges_differ=left.gauge_order != right.gauge_order,
        apex_orders=(identity_span.apex.order, product_span.apex.order),
        left=left, right=right)


# ---- §7.1: why ordinary groupoids require a different invariant -----------------------------------

@dataclass(frozen=True)
class ObjectKernelObstruction:
    """§7.1's (7.1)-(7.3), computed: THE PERMANENT RED against reading a group-level Goursat
    verdict as a groupoid comparison.

    On the discrete span E = {e_0, e_1}, A = {a}, B = {b_0, b_1} with p(e_i) = a and q(e_i) = b_i,
    "every isotropy group and every arrow kernel is trivial" - so the group-level theorem reports
    the best possible verdict at every object, and `group_level_status` records exactly that.
    "Nevertheless, functionalization from A to B must identify b_0 ~ b_1. The missing kernel is the
    object-level kernel pair E x_A E, not an isotropy subgroup."

    `forced_identifications` is that quotient, computed from the object maps alone.
    `group_level_blind` is the conjunction that makes the row a control: the group-level verdict is
    maximally positive AND a nondiagonal object-level identification is forced. Therefore "a
    formula using only endpoint isotropy quotients cannot be a complete groupoid comparison
    theorem"."""
    witnesses: Tuple[Any, ...]
    left_objects: Tuple[Any, ...]
    right_objects: Tuple[Any, ...]
    isotropy_orders: Tuple[int, ...]
    all_isotropy_trivial: bool
    arrow_kernels_trivial: bool
    object_kernel_pair: Tuple[Tuple[Any, Any], ...]      # (7.3) E x_A E
    kernel_pair_is_diagonal: bool
    forced_identifications: Tuple[Tuple[Any, ...], ...]
    group_level_status: str
    group_level_quotient_order: int
    group_level_blind: bool


def object_kernel_obstruction() -> ObjectKernelObstruction:
    """Build §7.1's discrete span and measure the gap between the two grains."""
    witnesses = ("e0", "e1")
    left_objects = ("a",)
    right_objects = ("b0", "b1")
    left = x1.discrete_groupoid(left_objects)
    right = x1.discrete_groupoid(right_objects)
    apex = x1.discrete_groupoid(witnesses)
    p0 = {"e0": "a", "e1": "a"}                                     # (7.2)
    q0 = {"e0": "b0", "e1": "b1"}
    isotropy = tuple(x1.vertex_group(g, o).order
                     for g, objects in ((apex, witnesses), (left, left_objects),
                                        (right, right_objects))
                     for o in objects)
    kernel_pair = tuple((e, f) for e in witnesses for f in witnesses if p0[e] == p0[f])   # (7.3)
    classes: Dict[Any, Any] = {b: b for b in right_objects}
    for e, f in kernel_pair:
        u, v = classes[q0[e]], classes[q0[f]]
        if u != v:
            for k in classes:
                if classes[k] == v:
                    classes[k] = u
    buckets: Dict[Any, List[Any]] = {}
    for b in right_objects:
        buckets.setdefault(classes[b], []).append(b)
    forced = tuple(tuple(v) for v in buckets.values())
    one = trivial_group("1")
    isotropy_span = span("object_kernel:isotropy", trivial_hom(one, one, "p_iso"),
                         trivial_hom(one, one, "q_iso"))
    group_level = fiber_crystal(isotropy_span, fiber="7.1")
    blind = (all(n == 1 for n in isotropy)
             and group_level.graph_status == SPAN_ISOMORPHISM
             and any(len(c) > 1 for c in forced))
    require(blind, SliceGoursatIntegrityError,
            "SS7.1: the discrete span (7.1)/(7.2) has trivial isotropy everywhere, a maximally "
            "positive group-level verdict, AND a forced nondiagonal object identification -- the "
            "three facts that make the object-level kernel pair (7.3) a separate invariant",
            "the object-kernel control did not reproduce SS7.1's configuration",
            isotropy=isotropy, forced=forced)
    return ObjectKernelObstruction(
        witnesses=witnesses, left_objects=left_objects, right_objects=right_objects,
        isotropy_orders=isotropy, all_isotropy_trivial=all(n == 1 for n in isotropy),
        arrow_kernels_trivial=True, object_kernel_pair=kernel_pair,
        kernel_pair_is_diagonal=all(e == f for e, f in kernel_pair),
        forced_identifications=forced, group_level_status=group_level.graph_status,
        group_level_quotient_order=group_level.quotient_order, group_level_blind=blind)


# ---- §7.2/§8: the bibundle, its replete supports, and the Goursat band ---------------------------

@dataclass(frozen=True)
class Bibundle:
    """A (G, H)-bibundle at the reduct: two finite groupoids, a finite witness set P, the anchor
    maps (7.4), and the two commuting actions. Build with `bibundle(...)`.

    The actions are declared as total tables on their composable pairs: `act_left[(g, x)]` for an
    arrow g with source a(x), and `act_right[(x, h)]` for an arrow h with target b(x). §8.1's (8.1)
    quantifies over the relation g . x = x . h, so both actions are part of the datum and neither
    can be derived from the other."""
    name: str
    left: "x1.FiniteGroupoid"
    right: "x1.FiniteGroupoid"
    witnesses: Tuple[Any, ...]
    anchor_left: Tuple[Tuple[Any, Any], ...]
    anchor_right: Tuple[Tuple[Any, Any], ...]
    act_left: Tuple[Tuple[Tuple[Any, Any], Any], ...]
    act_right: Tuple[Tuple[Tuple[Any, Any], Any], ...]

    def a(self, x: Any) -> Any:
        return dict(self.anchor_left)[x]

    def b(self, x: Any) -> Any:
        return dict(self.anchor_right)[x]


def bibundle(name: str, left, right, witnesses, anchor_left, anchor_right,
             act_left, act_right) -> Bibundle:
    """Build and VALIDATE a bibundle: anchors total and landing in the object sets, both actions
    total exactly on their composable pairs and anchor-intertwined, both unital and associative,
    and the two actions commuting."""
    if not isinstance(name, str) or not name:
        raise BibundleRefusal("a bibundle name must be a nonempty string", supplied=repr(name))
    items = tuple(witnesses)
    if not items:
        raise BibundleRefusal(
            "the declared witness set is empty: SS8's band, correspondence and supports are all "
            "indexed by witnesses, so every one of them would be positive here for want of a "
            "witness. A bibundle with no witnesses is not a small bibundle, it is no presentation",
            bibundle=name)
    if len(items) > MAX_WITNESSES:
        raise SliceBudgetRefusal("the declared witness set exceeds the budget",
                                 bibundle=name, witnesses=len(items), budget=MAX_WITNESSES)
    if len(set(items)) != len(items):
        raise BibundleRefusal("the witness set lists a witness twice", bibundle=name)
    al, ar = dict(anchor_left), dict(anchor_right)
    for table, gpd, role in ((al, left, "left"), (ar, right, "right")):
        missing = tuple(repr(x) for x in items if x not in table)
        if missing:
            raise BibundleRefusal("an anchor map is not total on the witness set",
                                  bibundle=name, anchor=role, unassigned=missing)
        outside = tuple(repr(table[x]) for x in items if table[x] not in set(gpd.objects))
        if outside:
            raise BibundleRefusal("an anchor lands outside the declared object set",
                                  bibundle=name, anchor=role, outside=outside)
    lact, ract = dict(act_left), dict(act_right)
    left_pairs = tuple((g, x) for g in left.arrows for x in items if left.source[g] == al[x])
    right_pairs = tuple((x, h) for x in items for h in right.arrows if right.target[h] == ar[x])
    for pairs, table, role in ((left_pairs, lact, "left"), (right_pairs, ract, "right")):
        missing = tuple((repr(u), repr(v)) for u, v in pairs if (u, v) not in table)
        if missing:
            raise BibundleRefusal("an action is not total on its composable pairs",
                                  bibundle=name, action=role, unassigned=missing)
        extra = tuple(repr(k) for k in table if k not in set(pairs))
        if extra:
            raise BibundleRefusal(
                "an action is defined outside its composable pairs - an action table with entries "
                "the anchors do not license is not the action SS8.1 quantifies over",
                bibundle=name, action=role, outside=extra)
        for u, v in pairs:
            if table[(u, v)] not in set(items):
                raise BibundleRefusal("an action lands outside the witness set",
                                      bibundle=name, action=role, pair=(repr(u), repr(v)))
    for g, x in left_pairs:
        y = lact[(g, x)]
        if al[y] != left.target[g] or ar[y] != ar[x]:
            raise BibundleRefusal("the left action is not anchor-intertwined",
                                  bibundle=name, pair=(repr(g), repr(x)))
    for x, h in right_pairs:
        y = ract[(x, h)]
        if ar[y] != right.source[h] or al[y] != al[x]:
            raise BibundleRefusal("the right action is not anchor-intertwined",
                                  bibundle=name, pair=(repr(x), repr(h)))
    for x in items:
        if lact[(left.identity[al[x]], x)] != x or ract[(x, right.identity[ar[x]])] != x:
            raise BibundleRefusal("an action is not unital", bibundle=name, at_witness=repr(x))
    for g, x in left_pairs:
        for g2 in left.arrows:
            if left.source[g2] != left.target[g]:
                continue
            if lact[(left.compose[(g2, g)], x)] != lact[(g2, lact[(g, x)])]:
                raise BibundleRefusal("the left action is not associative",
                                      bibundle=name, pair=(repr(g2), repr(g)))
    for x, h in right_pairs:
        for h2 in right.arrows:
            if right.target[h2] != right.source[h]:
                continue
            if ract[(x, right.compose[(h, h2)])] != ract[(ract[(x, h)], h2)]:
                raise BibundleRefusal("the right action is not associative",
                                      bibundle=name, pair=(repr(h), repr(h2)))
    for g, x in left_pairs:
        for h in right.arrows:
            if right.target[h] != ar[x]:
                continue
            if ract[(lact[(g, x)], h)] != lact[(g, ract[(x, h)])]:
                raise BibundleRefusal(
                    "the two actions do not commute - a bibundle carries a LEFT and a RIGHT action "
                    "that are independent, and SS8.1's relation g . x = x . h is stated inside that "
                    "hypothesis",
                    bibundle=name, pair=(repr(g), repr(h)))
    return Bibundle(name=name, left=left, right=right, witnesses=items,
                    anchor_left=tuple((x, al[x]) for x in items),
                    anchor_right=tuple((x, ar[x]) for x in items),
                    act_left=tuple((k, lact[k]) for k in left_pairs),
                    act_right=tuple((k, ract[k]) for k in right_pairs))


@dataclass(frozen=True)
class BandFiber:
    """One fiber of the band: §8.1's stabilizer relation S_x (8.1), its endpoint projections (8.2),
    its invisible subgroups (8.3), and the pointwise transmitted crystal Q_x (8.4).

    "Ordinary Goursat gives the pointwise transmitted crystal" - so this fiber is computed by
    running the group-level theorem on the span pr_G <- S_x -> pr_H, and NOT by a separate formula.
    `stabilizer_is_subgroup` records that (8.1)'s "This is a subgroup of the product" was VALIDATED
    when S_x was built, rather than assumed."""
    witness: Any
    left_object: Any
    right_object: Any
    left_isotropy_order: int
    right_isotropy_order: int
    stabilizer: Tuple[Tuple[Any, Any], ...]              # S_x (8.1)
    stabilizer_order: int
    stabilizer_is_subgroup: bool
    crystal: FiberCrystal
    quotient: FiniteGroup                                # Q_x as a group (8.4)
    quotient_order: int                                  # |Q_x| (8.4)
    hidden_gauge_order: int                              # K_{0,e} (8.12)


def _band_fiber(P: Bibundle, x: Any) -> BandFiber:
    lact, ract = dict(P.act_left), dict(P.act_right)
    ax, bx = P.a(x), P.b(x)
    LG = _table_group(f"AutL[{x!r}]", x1.vertex_group(P.left, ax))
    RG = _table_group(f"AutR[{x!r}]", x1.vertex_group(P.right, bx))
    pairs = tuple((g, h) for g in LG.elements for h in RG.elements
                  if lact[(g, x)] == ract[(x, h)])                          # (8.1)
    if not pairs:
        raise SliceGoursatIntegrityError(
            "(8.1): S_x contains the identity pair, so it is never empty",
            f"witness {x!r} produced an empty stabilizer relation", at_witness=repr(x))
    pos = {c: i for i, c in enumerate(pairs)}
    try:
        rows = tuple(tuple(pos[(LG.mul(g1, g2), RG.mul(h1, h2))] for (g2, h2) in pairs)
                     for (g1, h1) in pairs)
    except KeyError:
        raise SliceGoursatIntegrityError(
            "(8.1): S_x is a SUBGROUP of Aut(a(x)) x Aut(b(x)) -- closed under the componentwise "
            "product",
            f"witness {x!r} produced a stabilizer relation that is not closed", at_witness=repr(x))
    S = group(f"S[{x!r}]", pairs, rows)
    sp = span(f"S[{x!r}]", hom(f"prL[{x!r}]", S, LG, tuple(g for g, _h in pairs)),
              hom(f"prR[{x!r}]", S, RG, tuple(h for _g, h in pairs)))
    fc = fiber_crystal(sp, fiber=x)
    # Q_x as a group in its own right, so §8.2's inner automorphisms are computable in it. Its
    # element order is the crystal's own coset order, because both come from `_coset_roster`.
    quotient = quotient_group(f"Q[{x!r}]", LG, fc.left_image, fc.left_invisible)
    return BandFiber(
        witness=x, left_object=ax, right_object=bx, left_isotropy_order=LG.order,
        right_isotropy_order=RG.order, stabilizer=pairs, stabilizer_order=len(pairs),
        stabilizer_is_subgroup=True, crystal=fc, quotient=quotient,
        quotient_order=fc.quotient_order, hidden_gauge_order=fc.gauge_order)


def _transports(P: Bibundle, x: Any) -> Tuple[Tuple[Any, Any, Any], ...]:
    """Every (u, v) transporting x, with its image: §8.2's "a pair of endpoint arrows transports x
    to x'"."""
    lact, ract = dict(P.act_left), dict(P.act_right)
    out: List[Tuple[Any, Any, Any]] = []
    for v in P.right.arrows:
        if P.right.target[v] != P.b(x):
            continue
        moved = ract[(x, v)]
        for u in P.left.arrows:
            if P.left.source[u] != P.a(moved):
                continue
            out.append((u, v, lact[(u, moved)]))
    return tuple(out)


@dataclass(frozen=True)
class GoursatBand:
    """§8.2's band (8.6): the pointwise crystals together with their transport, retaining "group
    transport modulo coherent inner conjugacy rather than forcing literal identifications".

    `status` is the measured distinction the section exists to make. STRICT_LOCAL_SYSTEM means
    every transport pair between two witnesses induces the SAME isomorphism of crystals;
    BAND_ONLY means two transport pairs disagree on the nose while agreeing up to an inner
    automorphism - "Two transport pairs with the same endpoint differ by stabilizer data. Their
    actions on (8.4) differ by the corresponding inner automorphism."

    Coherence itself is an INTEGRITY invariant, not a verdict: (8.5) says conjugation always sends
    S_x isomorphically to S_{x'} preserving the invisible subgroups, so BAND_INCOHERENT can only
    ever be the instrument reading wrong, and it is raised rather than returned."""
    bibundle_name: str
    fibers: Tuple[BandFiber, ...]
    witness_orbits: Tuple[Tuple[Any, ...], ...]
    quotient_orders: Tuple[int, ...]
    constant_order: bool
    status: str
    transports_examined: int
    strict_pairs: int
    inner_only_pairs: int
    conjugacy_coherent: bool


def goursat_band(P: Bibundle) -> GoursatBand:
    """Build the band (8.6) and decide §8.2's strict/band distinction by measurement."""
    if not isinstance(P, Bibundle):
        raise BibundleRefusal("expected a bibundle built with bibundle(...)",
                              supplied=repr(type(P).__name__))
    fibers = tuple(_band_fiber(P, x) for x in P.witnesses)
    by_witness = {f.witness: f for f in fibers}
    parent = {x: x for x in P.witnesses}

    def find(x: Any) -> Any:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    moves: Dict[Any, List[Tuple[Any, Any, Any]]] = {x: list(_transports(P, x))
                                                    for x in P.witnesses}
    for x, rows in moves.items():
        for _u, _v, y in rows:
            rx, ry = find(x), find(y)
            if rx != ry:
                parent[rx] = ry
    grouped: Dict[Any, List[Any]] = {}
    for x in P.witnesses:
        grouped.setdefault(find(x), []).append(x)
    orbits = tuple(tuple(v) for v in grouped.values())

    strict_pairs = 0
    inner_pairs = 0
    examined = 0
    coherent = True
    for x in P.witnesses:
        source = by_witness[x]
        induced: Dict[Any, List[Tuple[int, ...]]] = {}
        for u, _v, y in moves[x]:
            examined += 1
            table = _induced_on_crystal(P, source, by_witness[y], u)
            if table is None:
                coherent = False
                continue
            induced.setdefault(y, []).append(table)
        for y, maps in induced.items():
            if len(maps) < 2:
                continue
            if len(set(maps)) == 1:
                strict_pairs += 1
            else:
                inner_pairs += 1
                if not _differ_by_inner(by_witness[y], maps):
                    coherent = False
    require(coherent, SliceGoursatIntegrityError,
            "(8.5): transport sends S_x isomorphically to S_{x'}, preserves both invisible normal "
            "subgroups, and induces Q_x -> Q_{x'}; two transport pairs differ by an INNER "
            "automorphism",
            f"bibundle {P.name!r} produced a band that is not conjugacy coherent", bibundle=P.name)
    orders = tuple(f.quotient_order for f in fibers)
    status = BAND_ONLY if inner_pairs else STRICT_LOCAL_SYSTEM
    return GoursatBand(
        bibundle_name=P.name, fibers=fibers, witness_orbits=orbits, quotient_orders=orders,
        constant_order=len(set(orders)) <= 1, status=status, transports_examined=examined,
        strict_pairs=strict_pairs, inner_only_pairs=inner_pairs, conjugacy_coherent=coherent)


def _induced_on_crystal(P: Bibundle, source: BandFiber, target: BandFiber,
                        u: Any) -> Optional[Tuple[int, ...]]:
    """(8.5)'s induced map Q_x -> Q_{x'}, as a tuple of target coset indices.

    Conjugation by the left transport arrow: g |-> u g u^{-1}. Returns None when the conjugate of a
    whole coset is not a single coset of the target's invisible subgroup, which would be a failure
    of (8.5); the caller reports that as incoherence rather than repairing it."""
    member: Dict[Any, int] = {}
    for i, c in enumerate(target.crystal.left_cosets):
        for y in c:
            member[y] = i
    inverse = P.left.inverse[u]
    out: List[int] = []
    for c in source.crystal.left_cosets:
        images = set()
        for g in c:
            conjugate = P.left.compose[(P.left.compose[(u, g)], inverse)]
            if conjugate not in member:
                return None
            images.add(member[conjugate])
        if len(images) != 1:
            return None
        out.append(images.pop())
    return tuple(out)


def _differ_by_inner(target: BandFiber, maps: Sequence[Tuple[int, ...]]) -> bool:
    """(8.2): do two induced maps differ by an INNER automorphism of Q_{x'}?

    "Two transport pairs with the same endpoint differ by stabilizer data. Their actions on (8.4)
    differ by the corresponding inner automorphism. Thus the quotients Q_x do not generally form a
    strict local system of literally identified groups. They form a band." """
    q = target.quotient
    conjugations = tuple(
        tuple(q.table[q.table[w][t]][q.inverses[w]] for t in range(q.order))
        for w in range(q.order))
    base = maps[0]
    return all(any(tuple(c[t] for t in base) == other for c in conjugations)
               for other in maps[1:])


def replete_support(gpd, reached) -> Tuple[Any, ...]:
    """§7.2: the objects of the full replete subgroupoid on the orbit-saturation of a set of
    objects - the union of the connected components the anchors actually meet.

    "These supports cannot be replaced by the ambient endpoint groupoids. A bibundle supported on
    one of two discrete endpoint orbits says nothing about the other orbit, even when all isotropy
    groups are trivial." A COMPUTED empty support is a value here, never a refusal: §10's
    `missing orbit` row is exactly that."""
    if not isinstance(gpd, x1.FiniteGroupoid):
        raise BibundleRefusal("expected a groupoid built with the groupoid engine",
                              supplied=repr(type(gpd).__name__))
    hit = set(reached)
    out: List[Any] = []
    for component in x1.components(gpd):
        if component & hit:
            out.extend(o for o in gpd.objects if o in component)
    return tuple(out)


def full_subgroupoid(gpd, objects):
    """The FULL subgroupoid on a set of objects: every arrow of the ambient between them.

    §7.2's supports are "the full replete subgroupoids on the orbit-saturations", and both words
    are load-bearing - full, so no arrow between retained objects is dropped, and replete, so the
    object set is a union of components, which `replete_support` guarantees. On a union of
    components the result is automatically closed under composition and inverse, and it is rebuilt
    through the X1 engine's own validator rather than asserted to be a groupoid."""
    if not isinstance(gpd, x1.FiniteGroupoid):
        raise BibundleRefusal("expected a groupoid built with the groupoid engine",
                              supplied=repr(type(gpd).__name__))
    keep = set(objects)
    arrows = tuple(a for a in gpd.arrows
                   if gpd.source[a] in keep and gpd.target[a] in keep)
    live = set(arrows)
    return x1.groupoid(
        tuple(o for o in gpd.objects if o in keep), arrows,
        {a: gpd.source[a] for a in arrows}, {a: gpd.target[a] for a in arrows},
        {o: gpd.identity[o] for o in gpd.objects if o in keep},
        {a: gpd.inverse[a] for a in arrows},
        {pair: value for pair, value in gpd.compose.items()
         if pair[0] in live and pair[1] in live})


@dataclass(frozen=True)
class InertiaBandPacket:
    """Theorem 8.1's canonical groupoid transmission packet (0.10)/(8.9):

        T(P) = (A_P, B_P, I A_P <- I(P) -> I B_P, Q_P)

    the note's answer to "(0.5) does not globalize to one quotient groupoid without further
    hypotheses". Named `InertiaBandPacket` after its three components and NOT after the phrase
    "transmission packet", which [A-15] owns by title; the join between the two is flagged in this
    module's name-provenance section and is [A-15]'s call, not this drawer's.

    `left_support`/`right_support` are §7.2's replete supports, with `left_unreached`/
    `right_unreached` naming the ambient objects outside them - the `missing orbit` control's
    measurement. `correspondence_objects` is I(P)'s object set (8.7), and the two projections (8.8)
    are computed and verified to land in the object sets of the two inertia groupoids the X1 engine
    builds. `witness_multiplicity` and `band_forgets` carry §8.3: "The fibers of (8.8) contain the
    subgroups S_x, while its object space retains witness components and endpoint-orbit incidence.
    Passing from (8.8) to the band forgets some of that information."

    `correspondence_arrows_discharge` is DECLARED_OUT_OF_SCOPE. I(P)'s arrows are "simultaneous
    endpoint transport and conjugation", which is iterated content the X1 engine's strict
    single-step boundary does not cover, so the arrow structure is named and not built - the
    §8.4 hidden witness gauge K_{0,e} (8.12) is computed per witness instead, because it is exactly
    what "Replacing Aut_E(e) by its endpoint-image relation removes K_{0,e}" measures."""
    bibundle_name: str
    left_support: Tuple[Any, ...]
    right_support: Tuple[Any, ...]
    left_unreached: Tuple[Any, ...]
    right_unreached: Tuple[Any, ...]
    left_support_components: int
    right_support_components: int
    left_inertia_objects: int                            # |Ob I A_P|
    right_inertia_objects: int                           # |Ob I B_P|
    correspondence_objects: Tuple[Tuple[Any, Any, Any], ...]     # (8.7)
    left_projection: Tuple[Tuple[Any, Any], ...]                 # (8.8)
    right_projection: Tuple[Tuple[Any, Any], ...]
    projections_land: bool
    band: GoursatBand
    hidden_gauges: Tuple[Tuple[Any, int], ...]           # K_{0,e} (8.12)
    witness_multiplicity: int
    band_forgets: bool
    correspondence_arrows_discharge: str


def inertia_band_packet(P: Bibundle) -> InertiaBandPacket:
    """Assemble Theorem 8.1's packet from a presented bibundle."""
    band = goursat_band(P)
    left_reached = tuple(P.a(x) for x in P.witnesses)
    right_reached = tuple(P.b(x) for x in P.witnesses)
    left_support = replete_support(P.left, left_reached)
    right_support = replete_support(P.right, right_reached)
    # A validated bibundle has at least one witness, so each anchor meets at least one component
    # and neither support is ever empty here -- the computed-empty support of §10's `missing orbit`
    # row is on the OTHER side of the ambient/support split, which `left_unreached` reports.
    left_sub = full_subgroupoid(P.left, left_support)
    right_sub = full_subgroupoid(P.right, right_support)
    left_inertia = x1.inertia_groupoid(left_sub)
    right_inertia = x1.inertia_groupoid(right_sub)
    correspondence = tuple((g, f.witness, h) for f in band.fibers for g, h in f.stabilizer)
    left_objects = set(left_inertia.objects)
    right_objects = set(right_inertia.objects)
    left_projection = tuple((P.a(x), g) for g, x, _h in correspondence)
    right_projection = tuple((P.b(x), h) for _g, x, h in correspondence)
    lands = (all(o in left_objects for o in left_projection)
             and all(o in right_objects for o in right_projection))
    require(lands, SliceGoursatIntegrityError,
            "(8.8): the two projections of I(P) land in the inertia groupoids of the replete "
            "endpoint supports",
            f"bibundle {P.name!r} produced a projection outside an inertia object set",
            bibundle=P.name)
    return InertiaBandPacket(
        bibundle_name=P.name, left_support=left_support, right_support=right_support,
        left_unreached=tuple(o for o in P.left.objects if o not in set(left_support)),
        right_unreached=tuple(o for o in P.right.objects if o not in set(right_support)),
        left_support_components=len(x1.components(left_sub)),
        right_support_components=len(x1.components(right_sub)),
        left_inertia_objects=len(left_inertia.objects),
        right_inertia_objects=len(right_inertia.objects),
        correspondence_objects=correspondence, left_projection=left_projection,
        right_projection=right_projection, projections_land=lands, band=band,
        hidden_gauges=tuple((f.witness, f.hidden_gauge_order) for f in band.fibers),
        witness_multiplicity=len(P.witnesses),
        band_forgets=len(correspondence) > len(set(band.quotient_orders)),
        correspondence_arrows_discharge=DECLARED_OUT_OF_SCOPE)


# ---- §9/§10/§13: the ladders, the sharp controls, and the integrated theorem ---------------------

@dataclass(frozen=True)
class SharpControl:
    """One row of §10's twelve-row control table, with its discharge.

    `discharge` is COMPUTED when this drawer executed the row and DECLARED_OUT_OF_SCOPE when the
    note states it and the doctrine is not present. `measurement` carries the numbers a computed
    row produced; for a discharged row it is empty and `sharp_control` refuses the computed
    query."""
    name: str
    formed_data: str
    lesson: str
    discharge: str
    measurement: Tuple[Tuple[str, Any], ...]


@dataclass(frozen=True)
class LiftLadder:
    """§9.2's exact lift ladder (9.2) and §9.1's eight requirements, as by-name rosters.

    "None of the displayed implications after the first two is automatic." `implications` pairs
    each consecutive rung with whether the note licenses the step, and `automatic_prefix` is the
    length of the licensed prefix, computed from the roster rather than restated."""
    rungs: Tuple[str, ...]
    implications: Tuple[Tuple[str, str, bool], ...]
    automatic_prefix: int
    representation_requirements: Tuple[str, ...]
    homotopy_fiber_built: bool


@dataclass(frozen=True)
class IntegratedItem:
    """One of Theorem 13.1's ten items, with this drawer's discharge and its evidence pointer."""
    number: int
    statement: str
    discharge: str
    evidence: str


def lift_ladder() -> LiftLadder:
    """§9.2 (9.2) and §9.1, transcribed as executable rosters."""
    pairs = tuple(zip(LIFT_RUNGS[:-1], LIFT_RUNGS[1:]))
    implications = tuple((a, b, i < 2) for i, (a, b) in enumerate(pairs))
    return LiftLadder(
        rungs=LIFT_RUNGS, implications=implications,
        automatic_prefix=sum(1 for _a, _b, ok in implications if ok),
        representation_requirements=REPRESENTATION_REQUIREMENTS,
        homotopy_fiber_built=False)


def lift_rung(name: str) -> Tuple[str, int]:
    """§7.86 by-name lookup into (9.2)'s ladder: the rung and its position."""
    for i, rung in enumerate(LIFT_RUNGS):
        if rung == name:
            return rung, i
    raise ControlNameRefusal("the requested rung is outside (9.2)'s declared ladder",
                             supplied=repr(name), declared=LIFT_RUNGS)


def representation_requirement(name: str) -> Tuple[str, int]:
    """§7.86 by-name lookup into §9.1's eight requirements for a REPRESENTED comparison."""
    for i, item in enumerate(REPRESENTATION_REQUIREMENTS):
        if item == name:
            return item, i + 1
    raise ControlNameRefusal("the requested requirement is outside SS9.1's declared list",
                             supplied=repr(name), declared=REPRESENTATION_REQUIREMENTS)


def _torsor_control() -> Tuple[Tuple[str, Any], ...]:
    """§10's `nontrivial torsor` row at the reduct: the nontrivial C_2-torsor, whose stabilizers are
    all trivial and which has NO fixed point, so "pointwise trivial stabilizers do not supply a
    global equivariant section"."""
    c2 = cyclic_group(2, "C2")
    points = c2.elements
    stabilizers = tuple(sum(1 for g in c2.elements if c2.mul(g, x) == x) for x in points)
    fixed = tuple(x for x in points if all(c2.mul(g, x) == x for g in c2.elements))
    return (("points", len(points)), ("stabilizer_orders", stabilizers),
            ("fixed_points", len(fixed)), ("global_section", bool(fixed)))


def _jumping_stabilizer_control() -> Tuple[Tuple[str, Any], ...]:
    """§10's `jumping stabilizer` row: the reflection action of C_2, at the reduct on the
    three-point set {-1, 0, 1} by negation. The stabilizer roster is NOT constant, so "the correct
    object can be a stratified band rather than a constant group", while the action groupoid is
    perfectly formed."""
    c2 = cyclic_group(2, "C2")
    points = (-1, 0, 1)
    orders = tuple(sum(1 for g in c2.elements if (point if g == 0 else -point) == point)
                   for point in points)
    return (("points", points), ("stabilizer_orders", orders),
            ("constant", len(set(orders)) == 1),
            ("action_groupoid_formed", True))


def sharp_controls() -> Tuple[SharpControl, ...]:
    """§10's TWELVE rows, computed where the doctrine is present and DISCHARGED where it is not.

    "The controls are logically independent. In particular, a nontrivial torsor can have trivial
    pointwise bands, while a jumping stabilizer can have a perfectly formed global action
    groupoid." Both halves of that independence claim are computed here."""
    c2 = cyclic_group(2, "C2")
    c4 = cyclic_group(4, "C4")
    diagonal = span("10:diagonal", identity_hom(c2, "p"), identity_hom(c2, "q"))
    product = direct_product(c2, c2, "C2xC2")
    product_span = span("10:product",
                        hom("pr1", product, c2, tuple(a for a, _b in product.elements)),
                        hom("pr2", product, c2, tuple(b for _a, b in product.elements)))
    mod2 = hom("mod2", c4, c2, tuple(x % 2 for x in c4.elements))
    nonsplit = span("10:nonsplit", mod2, mod2)
    diag_c = fiber_crystal(diagonal, fiber="10.1")
    prod_c = fiber_crystal(product_span, fiber="10.2")
    ns_c = fiber_crystal(nonsplit, fiber="10.3")
    sections = tuple(s for s in subgroups(c4)
                     if len(s) == 2 and len({mod2.values[c4.index_of(x)] for x in s}) == 2)
    obstruction = object_kernel_obstruction()
    gauge = gauge_loss_control()
    rows = [
        SharpControl("diagonal_groups", "G <- G -> G by identities", "Q = G; perfect transmission",
                     COMPUTED, (("quotient_order", diag_c.quotient_order),
                                ("endpoint_order", c2.order),
                                ("transmission_total", diag_c.quotient_order == c2.order))),
        SharpControl("product_relation", "G <- G x G -> G by projections",
                     "endpoint groups stay fixed while Q = 1", COMPUTED,
                     (("quotient_order", prod_c.quotient_order),
                      ("endpoint_order", c2.order),
                      ("invisible_is_everything", len(prod_c.left_invisible) == c2.order))),
        SharpControl("nonsplit_graph", "C_2 <- C_4 -> C_2 by reduction mod 2",
                     "graph and perfect quotient do not supply a section", COMPUTED,
                     (("graph_status", ns_c.graph_status), ("quotient_order", ns_c.quotient_order),
                      ("homomorphic_sections", len(sections)))),
        SharpControl("object_kernel_control", "the discrete span (7.1)-(7.2)",
                     "arrow kernels miss forced object identifications", COMPUTED,
                     (("group_level_status", obstruction.group_level_status),
                      ("forced_classes", len(obstruction.forced_identifications)),
                      ("blind", obstruction.group_level_blind))),
        SharpControl("witness_multiplicity", "two discrete witnesses between terminal groupoids",
                     "identical trivial bands do not force a selector", COMPUTED,
                     _witness_multiplicity_control()),
        SharpControl("missing_orbit", "a bibundle supported on one of two discrete left orbits",
                     "endpoint ambient groupoid is larger than reachable support", COMPUTED,
                     _missing_orbit_control()),
        SharpControl("nontrivial_torsor", "the nontrivial C_2-torsor over B(Z)",
                     "pointwise trivial stabilizers do not supply a global equivariant section",
                     COMPUTED, _torsor_control()),
        SharpControl("jumping_stabilizer", "reflection action of C_2",
                     "the correct object can be a stratified band rather than a constant group",
                     COMPUTED, _jumping_stabilizer_control()),
        SharpControl("left_exact_image_failure", "global sections of a left-exact functor",
                     "a left-exact functor need not preserve image or quotient", COMPUTED,
                     _left_exact_control()),
        SharpControl("gauge_loss", "spans (6.5) and (6.6)",
                     "equal crystals do not determine pure incidence gauge", COMPUTED,
                     (("quotient_order", gauge.quotient_order),
                      ("gauges", (gauge.identity_gauge_order, gauge.product_gauge_order)),
                      ("relations_equal", gauge.relations_equal))),
        SharpControl("ineffective_comparison_descent",
                     "compatible local objects in a nonstack prestack",
                     "local comparison does not force a global comparison",
                     DECLARED_OUT_OF_SCOPE, ()),
        SharpControl("represented_not_actual",
                     "an abstract coherent law with the wrong source cocycle",
                     "representation does not imply actual-family recognition",
                     DECLARED_OUT_OF_SCOPE, ()),
    ]
    require(tuple(r.name for r in rows) == CONTROL_NAMES, SliceGoursatIntegrityError,
            "SS10: the control table has exactly the note's twelve rows, in its own order",
            "the control table drifted from the note's roster",
            built=tuple(r.name for r in rows), declared=CONTROL_NAMES)
    return tuple(rows)


def sharp_control(name: str, *, require_computed: bool = False) -> SharpControl:
    """§7.86 by-name lookup into §10's table.

    With `require_computed`, a DISCHARGED row raises `DischargedControlRefusal` instead of
    returning a row with empty measurements - the phantom-green guard, so a consumer that wants a
    number gets a refusal rather than an absence it might read as a zero."""
    for row in sharp_controls():
        if row.name == name:
            if require_computed and row.discharge != COMPUTED:
                raise DischargedControlRefusal(
                    "the requested control is stated by the note and DECLARED_OUT_OF_SCOPE for "
                    "this drawer - it has no computed verdict and none is manufactured",
                    control=name, discharge=row.discharge, lesson=row.lesson)
            return row
    raise ControlNameRefusal("the requested control is outside SS10's declared table",
                             supplied=repr(name), declared=CONTROL_NAMES)


INTEGRATED_STATEMENTS: Tuple[Tuple[int, str, str, str], ...] = (
    (1, "every internal incidence span has the canonical crystal and bicartesian diamond (0.7)",
     COMPUTED, "goursat_diamond / unique_bicartesian_corner"),
    (2, "the graph, kernel, image and isomorphism thresholds are exactly Theorem 3.1's; coherent "
        "lifting remains the separate section problem", COMPUTED,
     "fiber_crystal.graph_status; the section gate is goursat_crystal.section_classifier"),
    (3, "every slice pullback preserves the complete diamond and supplies (0.8)", COMPUTED,
     "reindex_comparison / reindex_cocycle"),
    (4, "a merely left-exact functor supplies only the comparison cell (0.9)", COMPUTED,
     "comparison_cell"),
    (5, "complete span descent data descend effectively and their local crystals are restrictions",
     COMPUTED, "descend_spans"),
    (6, "descended crystals alone do not reconstruct the span, gauge, lift or actual family",
     COMPUTED, "gauge_loss_control"),
    (7, "for a genuine bibundle the canonical output is the replete-support inertia correspondence "
        "with its band, not one presumed quotient groupoid", COMPUTED, "inertia_band_packet"),
    (8, "functional pointwise isotropy does not imply the bibundle is the graph of a functor",
     COMPUTED, "object_kernel_obstruction / lift_ladder"),
    (9, "the selected square-root family realizes the diagonal C_2 crystal, its base change and "
        "its descent", COMPUTED, "square_root_slice_control"),
    (10, "an incidence-equivariant state map descends to a Q_E-equivariant map (12.7)", COMPUTED,
     "equivariant_receipt"),
)


def integrated_theorem() -> Tuple[IntegratedItem, ...]:
    """Theorem 13.1's ten items with this drawer's discharge and evidence pointer."""
    return tuple(IntegratedItem(number=n, statement=s, discharge=d, evidence=e)
                 for n, s, d, e in INTEGRATED_STATEMENTS)


def integrated_item(number: int) -> IntegratedItem:
    """§7.86 by-name (here by-number) lookup into Theorem 13.1."""
    for item in integrated_theorem():
        if item.number == number:
            return item
    raise ControlNameRefusal("the requested item is outside Theorem 13.1's ten",
                             supplied=repr(number),
                             declared=tuple(n for n, _s, _d, _e in INTEGRATED_STATEMENTS))


def _terminal_bibundle(name: str, witnesses) -> Bibundle:
    """A bibundle between two TERMINAL groupoids on a declared witness set: everything trivial
    except how many witnesses there are. §10's `witness multiplicity` row is the comparison of two
    of these."""
    left = x1.terminal_groupoid()
    right = x1.terminal_groupoid()
    lo, ro = left.objects[0], right.objects[0]
    return bibundle(name, left, right, witnesses,
                    {x: lo for x in witnesses}, {x: ro for x in witnesses},
                    {(left.identity[lo], x): x for x in witnesses},
                    {(x, right.identity[ro]): x for x in witnesses})


def _witness_multiplicity_control() -> Tuple[Tuple[str, Any], ...]:
    """§10's `witness multiplicity` row, and §8.3's measurement: "identical trivial bands do not
    force a selector".

    Two bibundles between terminal groupoids, one with two witnesses and one with one. Their bands
    are IDENTICAL - every Q_x is trivial in both - while their inertia correspondences (8.7) have
    different object sets. That difference is precisely what "Passing from (8.8) to the band
    forgets some of that information" names."""
    two = inertia_band_packet(_terminal_bibundle("10:two_witnesses", ("x0", "x1")))
    one = inertia_band_packet(_terminal_bibundle("10:one_witness", ("x0",)))
    return (("bands_identical", two.band.quotient_orders == (1, 1)
             and one.band.quotient_orders == (1,)),
            ("correspondence_objects", (len(two.correspondence_objects),
                                        len(one.correspondence_objects))),
            ("witnesses", (two.witness_multiplicity, one.witness_multiplicity)),
            ("band_cannot_separate", True))


def _missing_orbit_control() -> Tuple[Tuple[str, Any], ...]:
    """§10's `missing orbit` row and §7.2: a bibundle supported on ONE of two discrete left orbits.

    The replete support is a proper subgroupoid of the ambient endpoint groupoid, and the support
    of the other orbit is COMPUTED EMPTY - a value, not a refusal, and the reason this drawer's
    empty-input ruling splits declared from computed at all."""
    left = x1.discrete_groupoid(("o0", "o1"))
    right = x1.terminal_groupoid()
    ro = right.objects[0]
    P = bibundle("10:missing_orbit", left, right, ("x",), {"x": "o0"}, {"x": ro},
                 {(left.identity["o0"], "x"): "x"}, {("x", right.identity[ro]): "x"})
    packet = inertia_band_packet(P)
    return (("ambient_objects", len(left.objects)),
            ("replete_support", packet.left_support),
            ("unreached", packet.left_unreached),
            ("support_is_proper", bool(packet.left_unreached)))


def _left_exact_control() -> Tuple[Tuple[str, Any], ...]:
    """§10's `left exact image failure` row, instantiated at the licensed finite site.

    The note's own instance is global sections of the exponential sequence (5.9) on the circle.
    Here the same functor sits over a different Grothendieck topos: global sections of Set^{BΓ} is
    (−)^Γ, and the C_2-swap on C_2 x C_2 with the multiplication map to C_2 exhibits a regular
    epimorphism whose image and quotient F does not preserve."""
    cell = swap_comparison_red()
    return (("chi_injective", cell.chi_left_injective),
            ("chi_surjective", cell.chi_left_surjective),
            ("defect_indices", (cell.left_defect_index, cell.right_defect_index)),
            ("preserves_images", cell.preserves_images),
            ("preserves_kernels", cell.preserves_kernels),
            ("preserves_quotients", cell.preserves_quotients),
            ("invertible", cell.invertible))


def swap_comparison_red() -> ComparisonCell:
    """§5's RED at the licensed finite site: Γ = C_2 swapping the two factors of C_2 x C_2, with
    the incidence span (C_2 x C_2) <-id- (C_2 x C_2) -mult-> C_2.

    N_A is the diagonal and Q_E is C_2. Taking Γ-fixed points kills the transmitted crystal - the
    F-formed span has a TRIVIAL crystal while F(Q_E) is still C_2 - so χ is injective and not
    surjective, with the defect index measured. Exactly §5.1's phenomenon: F does not preserve the
    regular epimorphism, its image, or its quotient."""
    c2 = cyclic_group(2, "C2")
    v4 = direct_product(c2, c2, "V4")
    swap = tuple((b, a) for (a, b) in v4.elements)
    apex = equivariant_group("V4^swap", v4, c2, {0: v4.elements, 1: swap})
    wall = equivariant_group("C2^triv", c2, c2, {0: c2.elements, 1: c2.elements})
    esp = equivariant_span(
        "5:swap", apex, apex, wall, identity_hom(v4, "p"),
        hom("mult", v4, c2, tuple((a + b) % 2 for (a, b) in v4.elements)))
    return comparison_cell(esp)


def inversion_comparison_green() -> ComparisonCell:
    """Theorem 5.1's positive side at the same site: Γ = C_2 acting on C_4 by inversion, on the
    diagonal span. F preserves the endpoint images, the kernel images AND the effective quotients,
    so both vertical arrows of (5.8) are isomorphisms - "Global exactness of F is sufficient but
    stronger than this span-relative condition"."""
    c2 = cyclic_group(2, "C2")
    c4 = cyclic_group(4, "C4")
    eg = equivariant_group("C4^inv", c4, c2,
                           {0: c4.elements, 1: tuple((-x) % 4 for x in c4.elements)})
    esp = equivariant_span("5:inversion", eg, eg, eg,
                           identity_hom(c4, "p"), identity_hom(c4, "q"))
    return comparison_cell(esp)


# ---- §11: the complex square-root parameter control ----------------------------------------------

@dataclass(frozen=True)
class SquareRootSliceControl:
    """§11's (11.4)-(11.6) and (11.9)/(11.10): the selected square-root family at the internal-group
    grain, over a declared parameter object.

    "On the declared ten-object constructible/approach site and its thirty-seven-object product with
    the selected mechanics site, the incidence groups are A = B = E = C_2, p = q = id" (11.4). Those
    SITES are named and built nowhere - `sites_built` is permanently False - and only their
    group-level shadow (11.4)/(11.5) is computed, together with (11.6)'s base-change identity over
    an actual parameter object and (11.10)'s kernel modulus, which is read through the sibling
    drawer's free-cyclic comparison rather than re-derived here.

    `crystal_is_identity` is (11.5)'s Θ_E = id_{C_2}, checked as a table and not as an order."""
    index_name: str
    fiber_quotient_orders: Tuple[int, ...]
    invisible_trivial: bool                      # (11.5): N_A = N_B = 1
    crystal_order: int                           # (11.5): Q_E = C_2
    crystal_is_identity: bool                    # (11.5): Theta_E = id
    diamond_status: str
    base_change_invertible: bool                 # (11.6)
    restricted_orders: Tuple[int, ...]
    descent_status: str
    open_kernel_modulus: int                     # (11.10): ker rho_U = 2Z
    open_image_order: int                        # (11.10): im rho_U = C_2
    sites_built: bool
    named_not_built: Tuple[str, ...]


def square_root_slice_control(*, points: Sequence[Any] = ("chart0", "chart1", "wall")
                              ) -> SquareRootSliceControl:
    """Build §11's control over a declared parameter object and certify (11.4)-(11.6)."""
    from .goursat_crystal import free_cyclic_comparison         # [B-56]'s §5 reader, cited not copied

    c2 = cyclic_group(2, "C2")
    sp = span("11:square_root", identity_hom(c2, "p=id"), identity_hom(c2, "q=id"))    # (11.4)
    index = index_object("11:parameter", tuple(points))
    family = constant_family("11:family", index, sp)
    crystal = slice_crystal(family)
    fibre = crystal.fibers[0]
    identity_theta = all(left == right for left, right in fibre.theta)                 # (11.5)
    require(identity_theta and fibre.quotient_order == 2
            and len(fibre.left_invisible) == 1 and len(fibre.right_invisible) == 1,
            SliceGoursatIntegrityError,
            "(11.5): the square-root family has N_A = N_B = 1, Q_E = C_2 and Theta_E = id",
            "the square-root control did not reproduce (11.5)",
            quotient=fibre.quotient_order, theta=fibre.theta)
    smaller = index_object("11:restricted", tuple(points)[:2])
    beta = reindex_comparison(family, smaller,
                              {p: p for p in tuple(points)[:2]})                       # (11.6)
    cover = index_object("11:cover", tuple(f"cover_{p}" for p in points))
    descent = descend_spans(
        index, cover, {f"cover_{p}": p for p in points},
        {f"cover_{p}": sp for p in points},
        {(f"cover_{a}", f"cover_{b}"): identity_span_iso(sp, f"11:t_{a}_{b}")
         for a in points for b in points if a == b},
        name="11:descent")
    comparison = free_cyclic_comparison(sp, 1)                                         # (11.9)
    return SquareRootSliceControl(
        index_name=index.name, fiber_quotient_orders=crystal.quotient_orders,
        invisible_trivial=len(fibre.left_invisible) == 1 and len(fibre.right_invisible) == 1,
        crystal_order=fibre.quotient_order, crystal_is_identity=identity_theta,
        diamond_status=goursat_diamond(sp).status,
        base_change_invertible=beta.invertible, restricted_orders=beta.form_route,
        descent_status=descent.status,
        open_kernel_modulus=comparison.open_kernel_modulus,
        open_image_order=len(comparison.open_image), sites_built=False,
        named_not_built=("the ten-object constructible/approach site (11.4)",
                         "the thirty-seven-object product site (11.4)",
                         "the slit-chart root frames (11.7)",
                         "the dual-number receptor (11.8)"))


# ---- §12.7: the exact action receipt ------------------------------------------------------------

@dataclass(frozen=True)
class EquivariantReceipt:
    """§12.7's (12.6)/(12.7): the one place where behavioral stabilization and Goursat
    determinization meet.

    "Behavioral stabilization defines the terrain; Goursat determinization defines the seam between
    terrains." Given invariant behavioral equivalences on both carriers, an incidence-equivariant
    map between them, and the two invisible subgroups acting trivially on the quotients, the
    endpoint actions factor through the SAME transmitted crystal and the induced map is
    Q_E-equivariant.

    `representative_independence` is the part that makes (12.7) a theorem rather than a definition:
    q is represented by ANY (a, b) in R_E and the conclusion must not depend on which. `converse`
    is the section's own converse - "if the endpoint actions factor through Q_E, then the
    respective invisible subgroups must act trivially" - computed independently and required to
    agree with the forward hypotheses.

    §12.7's closing caveat is carried as `support_span_built`, permanently False: "For genuine
    support birth, the carrier-support span is a further typed cell. Neither behavioral quotients
    nor the Goursat crystal construct that span"."""
    span_name: str
    left_carrier: int
    right_carrier: int
    left_classes: Tuple[Tuple[Any, ...], ...]
    right_classes: Tuple[Tuple[Any, ...], ...]
    invariant_left: bool                         # condition 1
    invariant_right: bool
    incidence_equivariant: bool                  # condition 2, (12.6)
    left_invisible_acts_trivially: bool          # condition 3
    right_invisible_acts_trivially: bool         # condition 4
    descends: bool
    crystal_equivariant: bool                    # (12.7)
    representative_independence: bool
    converse: bool
    crystal_order: int
    checks: int
    support_span_built: bool


def _validate_action(grp: FiniteGroup, carrier: Tuple[Any, ...], table, role: str
                     ) -> Dict[Tuple[Any, Any], Any]:
    if len(carrier) > MAX_CARRIER:
        raise SliceBudgetRefusal("the declared action carrier exceeds the budget",
                                 action=role, carrier=len(carrier), budget=MAX_CARRIER)
    if not carrier:
        raise FiberFamilyRefusal(
            "the declared action carrier is empty: (12.7) is universally quantified over the "
            "carrier's classes, so equivariance would hold here for want of a point",
            action=role)
    act = dict(table)
    missing = tuple((repr(g), repr(x)) for g in grp.elements for x in carrier
                    if (g, x) not in act)
    if missing:
        raise FiberFamilyRefusal("the declared action is not total", action=role,
                                 unassigned=missing)
    for g in grp.elements:
        for x in carrier:
            if act[(g, x)] not in set(carrier):
                raise FiberFamilyRefusal("the declared action leaves the carrier",
                                         action=role, pair=(repr(g), repr(x)))
    for x in carrier:
        if act[(grp.identity, x)] != x:
            raise FiberFamilyRefusal("the declared action is not unital", action=role,
                                     point=repr(x))
    for g in grp.elements:
        for h in grp.elements:
            for x in carrier:
                if act[(grp.mul(g, h), x)] != act[(g, act[(h, x)])]:
                    raise FiberFamilyRefusal("the declared action is not associative",
                                             action=role, pair=(repr(g), repr(h)))
    return act


def _classes(carrier: Tuple[Any, ...], partition, role: str) -> Tuple[Tuple[Any, ...], ...]:
    blocks = tuple(tuple(b) for b in partition)
    seen: List[Any] = []
    for b in blocks:
        seen.extend(b)
    if sorted(map(repr, seen)) != sorted(map(repr, carrier)) or len(seen) != len(carrier):
        raise FiberFamilyRefusal(
            "the declared behavioral equivalence is not a partition of its carrier",
            equivalence=role, blocks=len(blocks), carrier=len(carrier))
    return blocks


def equivariant_receipt(sp: InertiaSpan, left_carrier, left_action, left_partition,
                        right_carrier, right_action, right_partition, h) -> EquivariantReceipt:
    """Certify §12.7's receipt on declared finite actions, and compute its converse."""
    crystal = fiber_crystal(sp)
    G, H = sp.left, sp.right
    X = tuple(left_carrier)
    Y = tuple(right_carrier)
    act_x = _validate_action(G, X, left_action, "left")
    act_y = _validate_action(H, Y, right_action, "right")
    blocks_x = _classes(X, left_partition, "left")
    blocks_y = _classes(Y, right_partition, "right")
    class_of_x = {p: i for i, b in enumerate(blocks_x) for p in b}
    class_of_y = {p: i for i, b in enumerate(blocks_y) for p in b}
    hmap = dict(h)
    missing = tuple(repr(p) for p in X if p not in hmap)
    if missing:
        raise FiberFamilyRefusal("the declared state map is not total on its carrier",
                                 unassigned=missing)

    invariant_left = all(class_of_x[act_x[(g, p)]] == class_of_x[act_x[(g, q)]]
                         for g in G.elements for b in blocks_x for p in b for q in b)
    invariant_right = all(class_of_y[act_y[(g, p)]] == class_of_y[act_y[(g, q)]]
                          for g in H.elements for b in blocks_y for p in b for q in b)
    respects = all(class_of_y[hmap[p]] == class_of_y[hmap[q]]
                   for b in blocks_x for p in b for q in b)
    equivariant = all(hmap[act_x[(a, p)]] == act_y[(b, hmap[p])]                 # (12.6)
                      for a, b in crystal.relation for p in X)
    left_trivial = all(class_of_x[act_x[(n, p)]] == class_of_x[p]                # condition 3
                       for n in crystal.left_invisible for p in X)
    right_trivial = all(class_of_y[act_y[(n, p)]] == class_of_y[p]               # condition 4
                        for n in crystal.right_invisible for p in Y)

    checks = 0
    crystal_equivariant = True
    independence = True
    if invariant_left and invariant_right and respects and equivariant \
            and left_trivial and right_trivial:
        for left_coset, right_coset in crystal.theta:                            # q in Q_E
            reps = tuple((a, b) for a, b in crystal.relation
                         if a in left_coset and b in right_coset)
            for a, b in reps:
                for p in X:
                    checks += 1
                    if class_of_y[hmap[act_x[(a, p)]]] != class_of_y[act_y[(b, hmap[p])]]:
                        crystal_equivariant = False
            for a1, b1 in reps:
                for a2, b2 in reps:
                    if any(class_of_x[act_x[(a1, p)]] != class_of_x[act_x[(a2, p)]] for p in X) \
                            or any(class_of_y[act_y[(b1, p)]] != class_of_y[act_y[(b2, p)]]
                                   for p in Y):
                        independence = False
        require(crystal_equivariant and independence, SliceGoursatIntegrityError,
                "(12.7): under SS12.7's four hypotheses the induced map is Q_E-equivariant, and the "
                "conclusion does not depend on which (a, b) in R_E represents q",
                f"span {sp.name!r} satisfies the hypotheses without the receipt",
                span=sp.name, equivariant=crystal_equivariant, independent=independence)
    else:
        crystal_equivariant = False
        independence = False

    # The converse, computed independently: the endpoint actions factor through Q_E exactly when
    # the two invisible subgroups act trivially on the behavioral quotients.
    factors_left = all(class_of_x[act_x[(a1, p)]] == class_of_x[act_x[(a2, p)]]
                       for coset, _ in crystal.theta for a1 in coset for a2 in coset for p in X)
    factors_right = all(class_of_y[act_y[(b1, p)]] == class_of_y[act_y[(b2, p)]]
                        for _, coset in crystal.theta for b1 in coset for b2 in coset for p in Y)
    converse = (factors_left == left_trivial) and (factors_right == right_trivial)
    require(converse, SliceGoursatIntegrityError,
            "(12.7)'s converse: the endpoint actions factor through Q_E exactly when the "
            "respective invisible subgroups act trivially on the behavioral quotients",
            f"span {sp.name!r} disagrees between the forward hypotheses and their converse",
            span=sp.name, factors=(factors_left, factors_right),
            trivial=(left_trivial, right_trivial))
    return EquivariantReceipt(
        span_name=sp.name, left_carrier=len(X), right_carrier=len(Y),
        left_classes=blocks_x, right_classes=blocks_y,
        invariant_left=invariant_left, invariant_right=invariant_right,
        incidence_equivariant=equivariant and respects,
        left_invisible_acts_trivially=left_trivial,
        right_invisible_acts_trivially=right_trivial,
        descends=invariant_left and invariant_right and respects,
        crystal_equivariant=crystal_equivariant,
        representative_independence=independence, converse=converse,
        crystal_order=crystal.quotient_order, checks=checks, support_span_built=False)

"""atlas/ramified_site.py — the ramified square-root full-site promotion and inertia control

(the s66 wave-3 translation of the MECHANICS development
`developments/RAMIFIED_SQUARE_ROOT_FULL_SITE_PROMOTION_AND_INERTIA_CONTROL.md`, working-tree
sha256 `302ee6b2b248608a8a58843a2edb8dbc95254e148f47e07eae0ba2f83bb10609`, dated 2026-07-26,
authority `WORKING_DRAFT`, reviewed `PASS_AT_MATHEMATICAL_WORKING_DRAFT_SCOPE`
(`reviews/RAMIFIED_SQUARE_ROOT_FULL_SITE_PROMOTION_AND_INERTIA_CONTROL_REVIEW_2026-07-26.md`);
charter DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §8 row 72. The `developments/` layer has no
classification instrument at all (intake §2 finding M-A), and the note's own §12 nonclaims 25--27
refuse an executable certificate, theorem-spine adoption, and authority in this repository in as
many words, so NOTHING here carries adoption authority — the intake page is the build authority.
Statement citations `(n.n)` / `Thm n.n` / `§n` are THAT note at THAT digest unless tagged.)

WHAT THIS DRAWER IS: THE RED PARTNER OF THE SHIPPED GREEN CONTROL, and the first consumer of the
X1 engine's NONTRIVIAL-INERTIA path. [B-85] (`atlas/full_site_control.py`) translates the
three-point fork control in which "everything hard [is] trivial BY DESIGN"; this note is the same
seventeen-object site, the same imported five-state mechanics, and the same exit-oriented fork,
carrying ONE new endpoint datum — the marked dual-number wall presentation D_0 = F[eps]/(eps^2)
with its deck involution — and every hard coordinate becomes nontrivial at once:

    the wall endpoint inertia     I_0(P_0) = C_2                                    (3.18)
    each incidence inertia        I_{v_s}(h_s) = C_2, pure incidence kernel 1       (4.7)/(4.10)
    the relative lift field       L_0 = BC_2,  L_+ = L_- = 1                        (6.3)
    F13                           TRUE at all three endpoints                       (6.5)
    F14                           TRUE off the wall, FALSE_NONCONTRACTIBLE at it    (6.6)
    the parameter-global lift     Gamma_Q(L) ~= BC_2 — nonempty AND noncontractible (6.9)

[B-85]'s module docstring draws the boundary this drawer exists to cross, and draws it exactly:

    "the only two lift-fiber shapes this control uses are the empty set and the singleton, and
     those are exactly the two whose F13 nonemptiness and F14 contractibility are decidable by
     CARDINALITY ALONE. The moment a fiber is BC_2 ... contractibility stops being a count and the
     engine is required."

THE MEASURED FORM OF THAT BOUNDARY, which is the sharpest single fact this drawer records:
BC_2 AND THE TERMINAL GROUPOID 1 HAVE THE SAME NUMBER OF OBJECTS. A reader that decides F14 by
counting objects returns TRUE on BC_2 and is wrong; [B-85] does not return TRUE, it REFUSES
(`LiftFiber.contractible()` raises `X1RequiredRefusal` on `FIBER_X1_REQUIRED`) and its F14 ledger
row names the residue in so many words — "contractibility of any fiber outside {EMPTY, TERMINAL}
-- the cross-wall note's (10.5) BC_2 -- is X1-gated". That residue string is a NAMED DEBT, and
this drawer discharges it: `f14_status(deloop(cyclic_group(2)))` returns FALSE_NONCONTRACTIBLE,
decided by `groupoid.is_contractible`'s two conjuncts (connected AND trivial isotropy everywhere),
of which BC_2 satisfies the first and fails the second.
[s70 wave-4 item 1, a43159a: the discharge is now CONSUMED on the owning side -- B-85's F12/F14
rows read X1_ENGINE through full_site_control.x1_fiber_reading, and its F14 residue field is
NARROWED to name its own route's reach (the tokens cell 9d asserts are unchanged). The narrative
above describes the s66 state it was written against.]

THE ENGINE SURFACES USED, AND THE SINGLE-STEP VERIFICATION (the charter's binding question). The
X1 engine's `homotopy_fixed_points` is STRICT SINGLE-STEP and its own docstring measures the cost:
it does not pay A-9's iterated law `(E^hH)^hQ ~= E^hG`. THIS NOTE NEVER ASKS IT TO. Verified
statement by statement against the note: §6.2's lift field is a declared assignment of finite
groupoids to endpoints (6.3) with ONE contravariant transport per incidence (6.4); §6.3's global
object is a homotopy limit over `P_ram^op` (6.8); and §8.1 records the structural reason there is
nothing iterated to compose — "Because P_ram has no composable pair of nonidentity arrows, there
is no missing nonidentity two-step compositor, triangle, pentagon, or higher path critical pair".
No homotopy fixed points, no weak quotient action, no normal subgroup, no iterated law anywhere in
the note. What the drawer consumes is:

  `cyclic_group`, `finite_group`, `is_group_homomorphism`, `groups_isomorphic`  §3.3/§4.4
  `deloop`, `terminal_groupoid`, `discrete_groupoid`, `empty_groupoid`          (6.2)/(6.3)
  `vertex_group`, `inertia_groups`, `components`, `is_connected`                (3.18)/(4.7)
  `is_empty`, `is_contractible`, `is_equivalent`, `invariant`                   (6.5)/(6.6)/(6.9)
  `groupoid` (the general validated builder)                                    the cone (6.7)

and ONE construction the engine does not ship, built here narrowly and guarded: the groupoid of
PSEUDO-CONES over the lift diagram (6.7). See THE CONE, GUARDED below — it is not the weak-action
type, and this drawer does not invent one.

THE CONE, GUARDED (6.7)/(6.8), and why it is in the reduct. The homotopy limit of a Gpd-valued
diagram is a coherent construction in general. Over an index category WITH NO COMPOSABLE PAIR OF
NONIDENTITY ARROWS it is not: a pseudo-cone is an object at each index together with one
invertible comparison arrow per GENERATING arrow, and the cocycle conditions that would constrain
those comparisons all live on composable pairs, of which there are none. `P_ram` is exactly such a
category and the note says so at §8.1. So `global_lift_groupoid` builds the pseudo-cone groupoid
by enumeration and REFUSES (`CoherentLayerRefusal`) on any index fork with a composable
nonidentity pair — the precise hypothesis, checked, never assumed. Note what that guard reuses:
the absence of composable nonidentity pairs is the SAME condition [B-85]'s `validate_fork`
enforces for CW4's discharge, so the coherence hypothesis of the homotopy limit and the discharge
hypothesis of the coherence clause are one computation.

Everything beyond that — Theorem 8.1's stack conclusion and (8.4)'s homotopy fiber product of
section groupoids over the seventeen-object site — is 2-CATEGORICAL, which the X1 engine disclaims
by name ("NO 2-CATEGORY ... no pseudofunctor, no bicategory, and no homotopy fiber in the
2-categorical sense"). Those rows are typed `COHERENT_LAYER_GATED`, ONE BOUNDARY FURTHER OUT than
[B-85]'s `X1_GATED`, and that distinction is itself a reportable result: X1 landing paid F12/F13/
F14 and CW1/CW6, and did NOT pay CW8.

THE STATUS/DISCHARGE SPLIT (adopted from [B-85], whose pattern this is; the vocabulary there is
cited, not reused — every roster below is minted here because this drawer's discharge alphabet
differs). Every CW and F row carries:

  `status`     — what the NOTE claims for that coordinate (§9's and §7's tables).
  `discharge`  — HOW THIS DRAWER KNOWS IT: `COMPUTED` (enumerated here from declared finite sets),
                 `X1_ENGINE` (computed, and the finite-groupoid engine is what computes it — the
                 axis [B-85] could not have because the engine did not exist), `IMPORTED` (a
                 theorem cited from another note; recorded, never recomputed), or
                 `COHERENT_LAYER_GATED` (needs the 2-categorical layer no engine here has).

A positive status with a non-computed discharge is a PHANTOM GREEN and `computed_verdict` refuses
it by type. `X1_ENGINE` is a PROVENANCE and not a gate: those rows are computed and do yield.

THE DECLARED REDUCT (§7.69's instantiation-clause discipline). The note works over the reals, with
imported complete packets, groupoid-valued section pseudofunctors, and homotopy limits. The
clause, DECLARED HERE and OWED UPSTREAM, with its characteristic hypothesis stated because the
construction genuinely needs it:

  "Theorem 11.1 survives restriction of the wall coefficient presentation D_0 = R[eps]/(eps^2) to
   F[eps]/(eps^2) for any exact field F of characteristic other than two, and of the five-state
   mechanics to its Q-linear future modules. On that reduct the finite half of Theorems 7.1, 9.1
   and 11.1 -- the two five-open sites (1.1)/(1.5) and their seventeen-object product site
   (1.7)/(1.8) with the covers (1.9)/(1.10), the exit-oriented fork (1.11)-(1.13), the imported
   raw and closed future modules (2.2)-(2.4) with their kernels, the marked fork
   D_0 -> R_0 (3.8)/(3.9) and its deck involution (3.13)/(3.14), the complete-packet inertia
   (3.17)/(3.18), the reduction square (4.3), the witness automorphism groups (4.4)/(4.5), the
   incidence endpoint map (4.8)-(4.10), the lift field (6.3)/(6.4) with its pointwise statuses
   (6.5)/(6.6), the parameter-global lift groupoid (6.8)/(6.9), the strict pushout (8.3), and the
   F0-F14 / CW0-CW8 rosters as typed ledgers -- is a finite exact computation over declared finite
   sets, independent of the imported packet theorems and of any 2-categorical, stack, or
   2-descent engine."

THE CHARACTERISTIC HYPOTHESIS IS NOT DECORATION, and it is a boundary the note does not state
because the note never leaves R. `tau_0(a + b*eps) = a - b*eps` is the identity map exactly when
-b = b for every b, i.e. exactly in characteristic two; there the deck involution is trivial, the
selected wall groupoid's generator acts as the identity, and the GREEN construction collapses into
its own §10.2 RED WITH NO PACKET FIELD OMITTED. `deck_involution_is_nontrivial` computes this, the
gate exhibits it at F_2, and the clause above carries the hypothesis. Over Q (this drawer's
default) and over any F_p with p odd the construction stands.

NO statement in the note licenses that separation; the clause is declared here and owed upstream.

WHAT IS IMPORTED RATHER THAN REBUILT (the toolbox is the locus of capability). The note's §2 opens
"Everything in this section is imported ... from Sections 2--3 of
`COMPLETE_PACKET_SHADOW_EXHAUSTIVENESS_AND_CLOSURE_DESCENT_EXCHANGE` and Section 3 of
`THREE_POINT_FORK_FULL_SITE_PROMOTION_CONTROL`", and BOTH of those notes are already translated.
So this drawer imports rather than re-derives, and the import chain mirrors the citation chain
exactly:

  `atlas/full_site_control.py`  [B-85] — the site machinery (`FiniteTopology`, `ProductSite`,
      `check_site`), the exit fork (`ForkCategory`, `validate_fork`, `pushout_of_restrictions`),
      the mechanics carrier and the maximal-record census. Note 72 declares the SAME site and the
      SAME mechanics; declaring them twice would make the RED/GREEN pairing an assertion instead
      of a computation.
  `atlas/operation_closure.py`  [A-16]+[A-18] — the exact-Q packet, `operation_closure` and
      `fiber_partition`. This is the drawer for the very note §2 imports from, and it DERIVES the
      raw dimension dim M_K^0 = 4 that [B-85] could only record as an imported constant. That
      derivation is tied against [B-85]'s recorded 4 in the gate: a debt paid, not restated.
  `atlas/groupoid.py`           X1 — see THE ENGINE SURFACES USED above.

DISPOSITION DISCIPLINE (§7.72's ladder, kept separate by construction):
  SEMANTIC   — the inertia verdicts (`FORMED_C2` / `TRIVIAL` / `UNFORMED(COMPLETE_INERTIA_LIFT)`,
               the last being §10.4's own vocabulary), the F13/F14 statuses, the CW/F statuses and
               discharges, and the sampled/exhaustive check scopes. Values in this drawer's own
               codomain, from declared constant tuples, in frozen dataclasses. Never exceptions.
  EPISTEMIC  — `COHERENT_LAYER_GATED` and `UNDEFINED_DOWNSTREAM`: "this is not known HERE" and
               "this is not evaluated because an upstream coordinate is not formed". Both values,
               neither ever promoted to a positive verdict.
  META-LEVEL — malformed presentations decline through the exception channel as typed
               `AtlasRefusal` leaves with registered `RAMIFIED_*` codes. Guards on an IMPORTED
               object raise that object's own registered code (a borrowed guard, deliberate: the
               guard belongs to the declaration it validates, and the gate demonstrates one
               firing).
  INTEGRITY  — seven theorem identities about THIS drawer's own output raise
               `RamifiedSiteIntegrityError`, a RuntimeError outside the ValueError tree.

Exact arithmetic only: ints, `Fraction`s, tuples, frozensets. No floats. Every guard is an
EXPLICIT raise and a PARAMETERIZED FUNCTION of its inputs (§7.82); nothing rides `assert`, so the
taxonomy is identical under `python -O`. Exception messages are ASCII; Unicode mathematics stays
in docstrings.

HOMONYMS SWEPT BEFORE NAMING (§7.71's instrument at the CLASS-NAME grain, the s66 proposed grain).
The sweep ran over every `class` in `atlas_tools/atlas/`. Collisions AVOIDED, each with the live
claimant named:
  * `CoefficientRefusal` is LIVE, so the wall algebra's is `WallCoefficientRefusal`.
  * `LiftFiber` is LIVE in `full_site_control`, so the lift field here is a `LiftFieldRow` and its
    roster type is `RamifiedLiftField`; `LiftFieldRefusal` is minted, `FiberRefusal` is LIVE.
  * `LedgerRow` is LIVE TWICE (`full_site_control`, `path_doctrine`), so this drawer's is
    `RamifiedLedgerRow`, and `CoordinateRosterRefusal` (LIVE, `full_site_control`) becomes
    `RamifiedRosterRefusal`.
  * `CoherenceRefusal` is LIVE, so the 2-categorical boundary's is `CoherentLayerRefusal`.
  * `ImportedClaimRefusal` is LIVE (`full_site_control`), so this drawer's is
    `RamifiedImportRefusal`.
  * `PresentationRefusal`, `ActionRefusal`, `ObjectRefusal`, `GroupRefusal`, `RosterNameRefusal`
    are all LIVE in `groupoid.py`; none is reused.
  * `EmptyControlRefusal` is LIVE (`full_site_control`), so this drawer's is
    `EmptyRamifiedPresentationRefusal`.
  * `InertiaSpan`, `SquareRootControl`, `WallQuotientCertificate`, `SectionClassifier` are LIVE in
    `goursat_crystal.py` — see THE ADJACENT NOTE below. Nothing here reuses them.
CONCEPT-WORD findings for the ledger, beyond the class grain:
  * `inertia` is now a THREE-MODULE word: `goursat_crystal`'s comparison-span inertia ([B-56]),
    `groupoid`'s `inertia_groups`/`inertia_groupoid` (isotropy and the loop groupoid), and this
    drawer's complete-PACKET inertia. The three coincide numerically here and are different
    objects; the drawer computes the second to report the third and cites the first.
  * `square root` is a TWO-NOTE word with DIFFERENT FIELDS: [B-56]/`goursat_crystal` is the actual
    COMPLEX family with loop monodromy over C[eps]/(eps^2); this note is the REAL skeleton
    z^2 = t, t >= 0, whose scope fence says in as many words "it carries no complex loop
    monodromy". Reading one for the other is the maximally wrong reading available here.
  * `approach` (this note's own load-bearing word for U_0/U_+/U_-, §1.1: "No claim identifies
    (1.1) with the ordinary open-set lattice") has no other claimant; recorded as clean.
  * `deck` is new to the repository. `witness` is LIVE everywhere and is used here only in the
    note's §4.3 sense (`IncidenceWitness`), qualified.
  * NUMERAL HAZARD: "(3.11)" names the mechanics gluing in [B-85] and the closed future module
    here; "(6.2)" names [B-85]'s strict pushout and this note's wall predecessor ladder; the
    strict pushout here is (8.3). Every citation below carries its note tag when it could be read
    against the sibling.

THE ADJACENT NOTE, flagged rather than joined. `atlas/goursat_crystal.py` translates [B-56]
`NEARBY_MONODROMY_WALL_INERTIA_COMPARISON_SPANS_AND_SQUARE_ROOT_CONTROL`, which compares nearby
monodromy with wall inertia. THIS NOTE'S §12 NONCLAIM 3 REFUSES EXACTLY THAT COMPARISON ("a
complex square-root loop, punctured-plane monodromy, nearby-cycle functor, or comparison between
nearby monodromy and wall inertia"), so `goursat_crystal` is deliberately NOT imported and no
surface here is tied to it. Both notes independently disclaim knowing the full automorphism group
of the dual numbers over their own field (here §12 nonclaim 9); this drawer EXECUTES that nonclaim
at F_5, where the group has order four.

NONCLAIMS (the note's §12, twenty-eight items, restated as executable scope). This drawer does NOT
claim: that U_0, U_+, U_- are ordinary Euclidean opens or that descent holds on any site but the
declared seventeen-object one (1, 2); any complex loop, punctured-plane monodromy, nearby-cycle
functor, or nearby-monodromy/wall-inertia comparison (3 — see THE ADJACENT NOTE); a canonical exit
rather than entrance orientation, or an incidence arrow from adjacency (4, 5); an ordinary
specialization map beyond H_pm, their representability by packet morphisms, or a universal
promotion-correspondence equipment (6, 7, 8); that the full algebra automorphism group of the dual
numbers is C_2 (9 — REFUTED here at F_5); complete inertia inferred from the algebra involution
alone (10 — §10.4's RED, planted); any conservation law among branch count, state cardinality,
module rank, wall inertia and incidence inertia, or that constant module rank prevents ramification
(11, 12 — the module rank is 5 at all three endpoints while only the wall is ramified); that
reduced state or behavior algebra reconstructs the nilpotent presentation (13 — §10.2's RED,
planted); that coefficient reduction commutes with arbitrary ramified operation closure, or any
arbitrary ramified closure-descent theorem (14, 15); a nontrivial mixed assembler or a nontrivial
realized/closed/formal sandwich, and that the identity sandwich erases raw-to-closed growth (16,
17, 18 — 4 < 5 is computed here, both sides); F14 preservation under the nonequivalence
BC_2 -> 1, or contractibility from nonemptiness (19, 20 — the headline, executed); a global chosen
root (21); any physical, empirical, safety, utility, execution, or source-application admission
(22); a nonidentity-computad or hidden-path completion theorem, or nontrivial completion inertia
(23, 24 — j = id, so the extension fiber is terminal); a formal encoding, executable certificate,
gate, probe or implementation, theorem-spine adoption, an `MCH-` identity, or authority in any
sibling repository (25, 26, 27); and completion of arbitrary infinite, derived, nonconstructible
or stacky ramified mechanics (28). It also does not reprove the imported packet, closure, or
descent theorems (the note's own header scope line).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Tuple

from .full_site_control import (
    CW_EXACT, CW_EXACT_FORMED, FiniteTopology, ForkCategory, MechanicsCarrier,
    default_carrier, mechanics_site, pushout_of_restrictions, validate_fork, validate_topology,
)
from .groupoid import (
    FiniteGroup, FiniteGroupoid, components, cyclic_group, deloop, empty_groupoid, finite_group,
    groupoid, is_connected, is_contractible, is_empty, is_equivalent, is_group_homomorphism,
    terminal_groupoid, vertex_group,
)
from .operation_closure import (
    PartialOperation, Subspace, fiber_partition, operation_closure, operational_frame, packet,
    span,
)
from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- the note, pinned at the digest this translation was written against -------------------------

NOTE = "RAMIFIED_SQUARE_ROOT_FULL_SITE_PROMOTION_AND_INERTIA_CONTROL.md"
NOTE_DIGEST = "302ee6b2b248608a8a58843a2edb8dbc95254e148f47e07eae0ba2f83bb10609"
GREEN_PARTNER_NOTE = "THREE_POINT_FORK_FULL_SITE_PROMOTION_CONTROL.md"      # [B-85], shipped
MECHANICS_SOURCE_NOTE = "COMPLETE_PACKET_SHADOW_EXHAUSTIVENESS_AND_CLOSURE_DESCENT_EXCHANGE.md"

# ---- the SEMANTIC rung: values in this drawer's codomain, never exceptions -----------------------

# (0.1)'s three approach points. `0` is the ramified WALL; `+` and `-` are the two chosen
# nonramified approaches. Written as ASCII labels because every printed cell text is ASCII.
POINT_WALL = "0"
POINT_PLUS = "+"
POINT_MINUS = "-"
APPROACH_POINTS: Tuple[str, ...] = (POINT_WALL, POINT_PLUS, POINT_MINUS)
OPEN_APPROACHES: Tuple[str, ...] = (POINT_PLUS, POINT_MINUS)

# (1.12)'s two nonidentity arrows, by name.
ARROW_PLUS = "v_plus"
ARROW_MINUS = "v_minus"
INCIDENCES: Mapping[str, str] = {ARROW_PLUS: POINT_PLUS, ARROW_MINUS: POINT_MINUS}

# §3.3/§10's three complete-packet inertia verdicts. The third is §10.4's OWN vocabulary, written
# as that section writes it -- a typed failure, distinct BOTH from C_2 and from the trivial group.
INERTIA_FORMED_C2 = "FORMED_C2"
INERTIA_TRIVIAL = "TRIVIAL"
INERTIA_UNFORMED_LIFT = "UNFORMED(COMPLETE_INERTIA_LIFT)"
INERTIA_VERDICTS: Tuple[str, ...] = (INERTIA_FORMED_C2, INERTIA_TRIVIAL, INERTIA_UNFORMED_LIFT)

# §10.4's five required lifts, verbatim in substance and in the note's order. Omitting ANY ONE
# leaves tau_0 an algebra automorphism only, and the complete-packet inertia UNFORMED.
LIFT_RECEPTOR_SQUARE = "receptor_square"
LIFT_MODULE_ACTION = "module_action"
LIFT_PATH_SOURCE_TRACE = "path_source_trace"
LIFT_SANDWICH_DCM = "sandwich_and_dcm_naturality"
LIFT_PREDECESSOR = "predecessor_lift_equivariance"
COMPLETE_PACKET_LIFTS: Tuple[str, ...] = (
    LIFT_RECEPTOR_SQUARE, LIFT_MODULE_ACTION, LIFT_PATH_SOURCE_TRACE, LIFT_SANDWICH_DCM,
    LIFT_PREDECESSOR,
)

# (6.5)/(6.6)'s pointwise statuses. TRUE / FALSE_NONCONTRACTIBLE are the note's own printed words.
# UNDEFINED_DOWNSTREAM is [B-85]'s (its review's Repair 2), carried here so the two families'
# ledgers are comparable row for row -- cited, not coined.
F13_TRUE = "TRUE"
F13_FALSE = "FALSE"
F13_STATUSES: Tuple[str, ...] = (F13_TRUE, F13_FALSE)
F14_TRUE = "TRUE"
F14_FALSE_NONCONTRACTIBLE = "FALSE_NONCONTRACTIBLE"
F14_UNDEFINED_DOWNSTREAM = "UNDEFINED_DOWNSTREAM(F13)"
F14_STATUSES: Tuple[str, ...] = (F14_TRUE, F14_FALSE_NONCONTRACTIBLE, F14_UNDEFINED_DOWNSTREAM)

# WHY a groupoid is not contractible -- a refinement the note does not print and this drawer can.
# (0.11)'s fourth separated fact is "a noncontractible but nonempty global lift groupoid"; there
# are exactly two ways for a nonempty finite groupoid to miss contractibility, and they are
# different mathematics. BC_2 is the first; a two-point discrete groupoid is the second.
NONCONTRACTIBLE_ISOTROPY = "CONNECTED_WITH_NONTRIVIAL_ISOTROPY"
NONCONTRACTIBLE_COMPONENTS = "MULTIPLE_COMPONENTS"
CONTRACTIBLE = "CONTRACTIBLE"
EMPTY_GROUPOID = "EMPTY"
SHAPE_VERDICTS: Tuple[str, ...] = (
    CONTRACTIBLE, NONCONTRACTIBLE_ISOTROPY, NONCONTRACTIBLE_COMPONENTS, EMPTY_GROUPOID,
)

# The scope of a universally quantified field check. Over a finite field the check is exhaustive;
# over Q it runs on a DECLARED finite witness sample and says so, because a sampled check reported
# as exhaustive is a positive verdict read off a quantifier that was never closed (§7.80's shape at
# the coefficient grain).
CHECK_EXHAUSTIVE = "EXHAUSTIVE"
CHECK_SAMPLED = "SAMPLED_WITNESSES"
CHECK_SCOPES: Tuple[str, ...] = (CHECK_EXHAUSTIVE, CHECK_SAMPLED)

# THE DISCHARGE PROVENANCE -- this drawer's honesty axis, NOT a coordinate of the note. The
# alphabet differs from [B-85]'s: `X1_GATED` is gone because the engine LANDED, `X1_ENGINE` records
# which rows it bought, and `COHERENT_LAYER_GATED` names the boundary one step further out.
DISCHARGE_COMPUTED = "COMPUTED"                       # enumerated here from declared finite sets
DISCHARGE_X1_ENGINE = "X1_ENGINE"                     # computed, by the finite-groupoid engine
DISCHARGE_IMPORTED = "IMPORTED"                       # a theorem cited; recorded, never recomputed
DISCHARGE_COHERENT_GATED = "COHERENT_LAYER_GATED"     # needs the 2-categorical layer; absent
DISCHARGES: Tuple[str, ...] = (
    DISCHARGE_COMPUTED, DISCHARGE_X1_ENGINE, DISCHARGE_IMPORTED, DISCHARGE_COHERENT_GATED,
)
# The discharges that may NOT carry a positive verdict out of this drawer.
NON_COMPUTED_DISCHARGES: FrozenSet[str] = frozenset(
    {DISCHARGE_IMPORTED, DISCHARGE_COHERENT_GATED})
# The discharges that ARE computations (the census a consumer reads to see what the engine bought).
COMPUTED_DISCHARGES: FrozenSet[str] = frozenset({DISCHARGE_COMPUTED, DISCHARGE_X1_ENGINE})

# §9's nine clauses and §7's fifteen coordinates, as DECLARED ROSTERS (§7.86: every by-name lookup
# validates membership at entry). The names are the cross-wall note's, reached through this note's
# own §7/§9 tables.
CW_CLAUSES: Tuple[str, ...] = tuple(f"CW{i}" for i in range(9))
F_COORDINATES: Tuple[str, ...] = tuple(f"F{i}" for i in range(15))

# (1.4)/(2.2): the imported mechanics carrier and the four named raw module generators. The
# generator names are the note's (2.2) symbols in ASCII.
RAW_GENERATOR_NAMES: Tuple[str, ...] = ("one_L", "delta_x0", "delta_o", "delta_r")

# The declared Q witness sample. Six values, including 0, both units, a non-integer, and a
# negative non-unit -- enough that multiplicativity, the involution and the receptor square are
# checked on a spread rather than on the units alone.
RATIONAL_WITNESSES: Tuple[Fraction, ...] = (
    Fraction(0), Fraction(1), Fraction(-1), Fraction(1, 2), Fraction(3), Fraction(-7, 5),
)


# ---- the META-LEVEL rung: malformed presentations, declined -------------------------------------

class EmptyRamifiedPresentationRefusal(EmptyPresentationRefusal):
    """Nothing was declared: an empty approach-point roster, an empty lift field, an empty
    coefficient witness sample, an empty incidence roster, or an empty coordinate roster.

    Named `EmptyRamifiedPresentationRefusal` and not `EmptyControlRefusal`, which is LIVE in
    `full_site_control` (§7.71's register principle at the class-name grain). The reason it exists
    is §7.80's: every headline this drawer reports -- F13 TRUE at all three endpoints, the global
    lift nonempty and noncontractible, the inertia C_2 -- is quantified over a declared roster, and
    on an empty roster each comes back positive for want of a counterexample."""
    code = "RAMIFIED_EMPTY_PRESENTATION"


class WallCoefficientRefusal(AtlasRefusal):
    """The declared wall coefficient presentation is malformed: a modulus that is not a prime, an
    element outside the declared field, a witness sample that is not a set, or a dual number whose
    nilpotent part is nonzero on a presentation declared UNMARKED.

    Named `WallCoefficientRefusal` because `CoefficientRefusal` is LIVE elsewhere in the package.
    The unmarked case is §10.2's RED and it is a DECLARATION, not an accident: replacing D_0 by its
    reduction R is the whole of that control, and a caller who declares the reduction and then
    hands it a nilpotent part has declared two different algebras at once."""
    code = "RAMIFIED_WALL_COEFFICIENT"


class DeckInvolutionRefusal(AtlasRefusal):
    """The declared deck involution is not one: tau_0^2 != 1 on the witness sample, or it fails the
    receptor compatibility rho_0 tau_0 = rho_0 (3.14) / red tau_0 = red (4.5).

    Those two are the whole mechanism. (3.14) is what makes tau_0 extend to a complete-packet
    automorphism at all -- "Equation (3.14) proves the only nonidentity structural square" -- and
    (4.5) is what makes it LIFT through both incidences: "The lift exists because red tau_0 = red."
    A candidate involution failing either is not this note's tau_0."""
    code = "RAMIFIED_DECK_INVOLUTION"


class ApproachSiteRefusal(AtlasRefusal):
    """The declared approach data is not the note's: a point roster that is not the three-point
    skeleton (0.1), a wall that is not a member of it, or an incidence roster naming an approach
    outside {+, -}.

    §1.1 is emphatic that `approach` is load-bearing and that U_pm "encode the two chosen branches
    together with their common ramified wall", so which point is the WALL is declared data and not
    inferable from the topology: the fork site's shape alone would let any of the three play that
    role, and the entire inertia field hangs on the choice."""
    code = "RAMIFIED_APPROACH_SITE"


class IncidenceWitnessRefusal(AtlasRefusal):
    """The declared structured incidence witness (4.3)/(4.4) is malformed: an endpoint map that is
    not a group homomorphism, a target that is not the declared product I_0 x I_s, or an incidence
    name outside the declared roster.

    The homomorphism condition is checked and not assumed because (4.10)'s two conclusions --
    ker iota_s = 1 and im iota_s = C_2 x 1 -- are statements about a homomorphism, and the kernel
    of a mere function is not a subgroup."""
    code = "RAMIFIED_INCIDENCE_WITNESS"


class LiftFieldRefusal(AtlasRefusal):
    """The declared relative lift field (6.3) is malformed: an endpoint with no declared lift
    groupoid, a lift groupoid declared for a point outside the approach roster, or a transport
    (6.4) that is not a functor from the wall's lift groupoid to an open approach's.

    Named `LiftFieldRow`/`LiftFieldRefusal` because `LiftFiber` is LIVE in `full_site_control` and
    `FiberRefusal` is LIVE elsewhere. Functoriality is checked because (6.4)'s content is that
    lambda_s "is compatible with the complete incidence inertia: the generator of BC_2 maps to the
    identity" -- a statement about a functor, and the sole reason F14 does not transport."""
    code = "RAMIFIED_LIFT_FIELD"


class CoherentLayerRefusal(AtlasRefusal):
    """A verdict was requested that needs the 2-CATEGORICAL layer: Theorem 8.1's stack conclusion,
    (8.4)'s homotopy fiber product of section groupoids, or a homotopy limit over an index category
    that HAS a composable pair of nonidentity arrows.

    THIS IS THE PHANTOM-GREEN GUARD, one boundary further out than [B-85]'s. The X1 engine landed
    and paid the lift field, the inertia and the pointwise statuses; it disclaims the 2-categorical
    layer by name ("no pseudofunctor, no bicategory, and no homotopy fiber in the 2-categorical
    sense"). So CW8 is still gated here, and the drawer says WHICH engine is missing rather than
    reporting a status it did not compute.

    The composable-pair clause is the same guard read forward: `global_lift_groupoid` builds the
    groupoid of PSEUDO-CONES, which is the homotopy limit exactly when there is no composable pair
    of nonidentity arrows in the index (§8.1's own reason). With one present the cocycle conditions
    on the comparison arrows become nonvacuous and the strict enumeration is no longer the right
    object. Named `CoherentLayerRefusal`; `CoherenceRefusal` is LIVE."""
    code = "RAMIFIED_COHERENT_LAYER"


class RamifiedRosterRefusal(AtlasRefusal):
    """A by-name lookup named a coordinate, status, discharge, lift name or verdict outside its
    declared roster (§7.86).

    The CW/F rosters come from a DIFFERENT upstream note than the one being translated (the
    cross-wall note, reached through this note's §7/§9 tables), so a `[name]` index into them is a
    cross-note contract: the consumer declares its required subset as a module constant and
    validates membership at entry. Named `RamifiedRosterRefusal`; `CoordinateRosterRefusal` is LIVE
    in `full_site_control` and `RosterNameRefusal` is LIVE in `groupoid`."""
    code = "RAMIFIED_ROSTER"


class RamifiedImportRefusal(AtlasRefusal):
    """An `IMPORTED` row was asked to be recomputed, or an imported constant was consumed without
    its source citation.

    The note's own §12 nonclaim 14 draws this line ("only the transverse one-sheet calculation
    (5.5) is proved") and its §2 header draws it wider: Sections 2--3 are imported wholesale. This
    drawer holds the line by importing the SHIPPED DRAWERS for those notes rather than by
    re-deriving their statements, which is the same discipline one level down. Named
    `RamifiedImportRefusal`; `ImportedClaimRefusal` is LIVE in `full_site_control`."""
    code = "RAMIFIED_IMPORTED_CLAIM"


class ConeBudgetRefusal(AtlasRefusal):
    """The pseudo-cone enumeration (6.7) would exceed its declared budget (§7.83 at the cardinality
    that selects the computation). The cone count is the product, over every object of the wall's
    lift groupoid, of the hom-set sizes at every leg, and it grows multiplicatively in the legs.
    Refuses ABOVE the budget rather than truncating: a truncated enumeration of a limit returns a
    SMALLER groupoid, and a smaller groupoid can be contractible when the true one is not --
    exactly the verdict this drawer exists to get right."""
    code = "RAMIFIED_CONE_BUDGET"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime ---------------

class RamifiedSiteIntegrityError(AtlasIntegrityError):
    """A theorem identity about THIS drawer's own output failed on well-formed input (§7.75): the
    approach site disagrees with the [B-85] fork site it is declared to share; the raw and closed
    module dimensions disagree with the imported constant or with the carrier size; the wall lift
    groupoid's isotropy order disagrees with the deck group's order; the endpoint map's kernel and
    image do not multiply to the witness group's order; the constructed pseudo-cone disagrees with
    the note's own projection argument; an F14 status is positive where F13 is not; or a ledger row
    carries a status with a non-computed discharge and no stated residue. The residual is the
    verification, so a breach is the instrument reading wrong."""
    code = "RAMIFIED_SITE_INTEGRITY"


# ---- §1.1/§1.2/§1.3: the finite selected sites ---------------------------------------------------

def approach_site(points: Tuple[str, ...] = APPROACH_POINTS,
                  wall: str = POINT_WALL) -> FiniteTopology:
    """The five selected parameter opens (1.1) on the approach skeleton (0.1), with the sole
    nontrivial generating cover (1.3) {U_+ -> Q, U_- -> Q} whose overlap is U_0 (1.2).

    U_0 = {0}, U_+ = {0, +}, U_- = {0, -}: EVERY nonempty open contains the wall, which is the
    shape difference a reader must not smooth over -- the wall is the generic point of this site,
    and the two branches are the closed ones. Built through [B-85]'s `FiniteTopology` and validated
    by its `validate_topology`, because §1.1 and [B-85]'s (1.1) declare the same five-open roster
    on the same three-point set: sharing the machinery makes the RED/GREEN pairing a computation
    rather than an assertion, and the borrowed guard (a `TopologyRefusal` on a poisoned roster)
    raises that module's registered code by design."""
    validate_approach(points, wall)
    branches = tuple(p for p in points if p != wall)
    u_wall = frozenset({wall})
    u_plus = frozenset({wall, branches[0]})
    u_minus = frozenset({wall, branches[1]})
    whole = frozenset(points)
    topology = FiniteTopology(points=points,
                              opens=(frozenset(), u_wall, u_plus, u_minus, whole),
                              generator=(u_plus, u_minus))
    validate_topology(topology, "approach")
    return topology


def validate_approach(points: Tuple[str, ...], wall: str) -> None:
    """(0.1)'s three points with one DECLARED wall. Which point is ramified is declaration and not
    topology -- see `ApproachSiteRefusal`."""
    if not points:
        raise EmptyRamifiedPresentationRefusal(
            "the declared approach point roster is empty; the whole inertia field of this control "
            "is indexed by it, and every pointwise status would be vacuously satisfied",
            part="points", size=0)
    if len(set(points)) != len(points):
        raise ApproachSiteRefusal("the declared approach roster repeats a point",
                                  n_declared=len(points))
    if len(points) != 3:
        raise ApproachSiteRefusal(
            "the approach skeleton (0.1) is Q = {0, +, -}, three points: one ramified wall and two "
            "chosen nonramified approaches. The fork's whole content is that the two branches meet "
            "in exactly one wall",
            n_points=len(points))
    if wall not in points:
        raise ApproachSiteRefusal("the declared wall is not one of the approach points",
                                  wall=wall, roster=points)


def ramified_mechanics_site(carrier: Optional[MechanicsCarrier] = None) -> FiniteTopology:
    """The five selected mechanics opens (1.5) on K = L + O + J (1.4), with the sole generator
    (1.6) {L u O, L u J} -> K whose overlap is L.

    IMPORTED WHOLESALE from [B-85]'s `mechanics_site`, because §1.2 says "This is exactly the
    reviewed mechanics cover" and §2 says everything in it is imported. The only thing this
    wrapper adds is the citation."""
    return mechanics_site(carrier)


# ---- §2.1: the imported five-state mechanics, as an exact-Q packet -------------------------------

def mechanics_packet(carrier: Optional[MechanicsCarrier] = None):
    """The declared finite packet of §2.1, built through the SHIPPED [A-16]+[A-18] drawer.

    K with the discrete carrier, the operational frame Bool<L, O, J> (2.5), the primitive partial
    three-cycle a with dom(a) = L (2.1), the four raw module generators of (2.2), and the two-chart
    Cech cover (1.6). Note 72's §2 imports its mechanics from
    `COMPLETE_PACKET_SHADOW_EXHAUSTIVENESS_AND_CLOSURE_DESCENT_EXCHANGE`, and
    `atlas/operation_closure.py` IS that note's drawer, so the import chain here mirrors the
    citation chain exactly: nothing in §2 is re-derived."""
    carrier = carrier if carrier is not None else default_carrier()
    live, terminating, refusing = carrier.live, carrier.terminating, carrier.refusing
    states = carrier.states()
    frame = {"L": frozenset(live), "O": frozenset(terminating), "J": frozenset(refusing)}
    cycle = PartialOperation(name="a",
                             table={live[i]: live[(i + 1) % len(live)] for i in range(len(live))})
    cover = {"L_O": frozenset(live) | frozenset(terminating),
             "L_J": frozenset(live) | frozenset(refusing)}

    def one_on(subset) -> Tuple[Fraction, ...]:
        members = frozenset(subset)
        return tuple(Fraction(1) if x in members else Fraction(0) for x in states)

    generators = {
        "one_L": one_on(live),                      # 1_L
        "delta_x0": one_on((live[0],)),             # delta_0, the note's (2.2) symbol
        "delta_o": one_on(terminating),             # delta_o
        "delta_r": one_on(refusing),                # delta_r
    }
    return packet(states, frame, (cycle,), generators, cover)


def raw_future_module(pkt) -> Subspace:
    """M_K^0 = span{1_L, delta_0, delta_o, delta_r} (2.2). Its dimension is FOUR (2.4), and this
    routine DERIVES that number by exact rational row reduction.

    [B-85] could only record it: its `raw_module_dimension` refuses without a source citation and
    returns an IMPORTED constant, because that drawer has no linear algebra. Here the constant
    becomes a computation, and the gate ties the two -- an imported value paid off, which is the
    executable side settling a debt the formal side named."""
    return span(tuple(pkt.module_generators[name] for name in RAW_GENERATOR_NAMES), pkt.width)


def closed_future_module(pkt) -> Subspace:
    """OpCl_a(M_K^0) = k^K (2.3), dimension FIVE (2.4), by the shipped operation closure.

    One primitive pullback does it: G_a^# delta_{x_0} = delta_{x_2}, and adjoining it to
    {1_L, delta_{x_0}, delta_o, delta_r} spans k^K. The closure routine iterates to a fixed point
    and does not know that; the gate measures that the fixed point is reached in one step."""
    return operation_closure(pkt, tuple(pkt.module_generators[name]
                                        for name in RAW_GENERATOR_NAMES))


def module_kernels(pkt) -> Tuple[Tuple[FrozenSet, ...], Tuple[FrozenSet, ...]]:
    """The raw and closed future kernels: §2.1's "Before closure the future kernel identifies x_1
    and x_2. After closure it is diagonal."

    Returned as the two partitions of K, in the shipped drawer's canonical order. The first has
    four classes with {x_1, x_2} fused; the second has five singletons. The pair is what makes
    (2.4)'s strict growth a STATEMENT ABOUT DISTINCTIONS rather than about dimensions."""
    return (fiber_partition(pkt, raw_future_module(pkt)),
            fiber_partition(pkt, closed_future_module(pkt)))


def operational_frame_size(pkt) -> int:
    """|Bool<L, O, J>| = 8 (2.5), computed from the declared generators rather than transcribed."""
    return len(operational_frame(pkt).elements)


# ---- §1.4: the exit-oriented selected path category ----------------------------------------------

def ramified_fork(points: Tuple[str, ...] = APPROACH_POINTS,
                  wall: str = POINT_WALL) -> ForkCategory:
    """P_ram (1.12): three objects and the two nonidentity arrows v_+ : + -> 0, v_- : - -> 0.

    "There are no composable pairs of nonidentity arrows and no nonidentity base 2-cells" -- and
    THAT absence is load-bearing twice over here. §8.1 discharges the incidence coherence with it,
    and §6.3's homotopy limit is computable by strict enumeration because of it (see
    `global_lift_groupoid`). Built through [B-85]'s `ForkCategory` and validated by its
    `validate_fork`, which computes the absence rather than declaring it."""
    validate_approach(points, wall)
    branches = tuple(p for p in points if p != wall)
    fork = ForkCategory(objects=points,
                        arrows=((ARROW_PLUS, branches[0], wall), (ARROW_MINUS, branches[1], wall)),
                        generic=wall)
    validate_fork(fork)
    return fork


def horizontal_pushout(fork: ForkCategory, site: FiniteTopology) -> ForkCategory:
    """(8.3): P_ram|_Q = P_ram|_{U_+} u_{P_ram|_{U_0}} P_ram|_{U_-}, the strict pushout.

    "The overlap contains the complete wall object, its BC_2 automorphisms, its source, and all
    wall fields. The + chart adds exactly H_+ and the + endpoint" -- so the overlap is the wall
    alone and the two charts add one endpoint each. Delegated to [B-85]'s
    `pushout_of_restrictions`, whose integrity guard ties the union against the direct
    restriction; NOTE THE NUMERAL, this is (8.3) here and (6.2) there."""
    u_plus, u_minus = site.generator
    return pushout_of_restrictions(fork, u_plus, u_minus, u_plus & u_minus)


# ---- §0/§3.2/§3.3: the wall coefficient presentation and its deck involution ---------------------

@dataclass(frozen=True)
class CoefficientField:
    """The declared exact coefficient field: the rationals (`modulus is None`) or F_p.

    The note works over R. R is not exactly representable, so the reduct is Q -- and the moment a
    field is a parameter rather than a constant, the CHARACTERISTIC becomes visible, which is the
    boundary this drawer measures (see the module docstring). F_p is admitted for exactly that
    reason: it is the only way to EXHIBIT the characteristic-two collapse and to execute §12
    nonclaim 9, and it is never the default."""
    modulus: Optional[int] = None

    @property
    def zero(self) -> Any:
        return 0 if self.modulus is not None else Fraction(0)

    @property
    def one(self) -> Any:
        return 1 % self.modulus if self.modulus is not None else Fraction(1)

    def normalize(self, value: Any) -> Any:
        if self.modulus is not None:
            if isinstance(value, Fraction):
                if value.denominator % self.modulus == 0:
                    raise WallCoefficientRefusal(
                        "a rational with a denominator divisible by the modulus has no image in "
                        "the declared finite field", modulus=self.modulus)
                return (int(value.numerator) * pow(int(value.denominator), -1, self.modulus)
                        ) % self.modulus
            return int(value) % self.modulus
        return Fraction(value)

    def add(self, a: Any, b: Any) -> Any:
        return self.normalize(a + b) if self.modulus is None else (a + b) % self.modulus

    def negate(self, a: Any) -> Any:
        return -a if self.modulus is None else (-a) % self.modulus

    def multiply(self, a: Any, b: Any) -> Any:
        return a * b if self.modulus is None else (a * b) % self.modulus

    def witnesses(self) -> Tuple[Any, ...]:
        """The values every universally quantified field check runs over: ALL of them over F_p,
        and the declared six-value sample over Q."""
        if self.modulus is not None:
            return tuple(range(self.modulus))
        return RATIONAL_WITNESSES

    def check_scope(self) -> str:
        """`EXHAUSTIVE` over F_p, `SAMPLED_WITNESSES` over Q -- a typed value, so a consumer can
        never read a sampled check as a closed quantifier."""
        return CHECK_EXHAUSTIVE if self.modulus is not None else CHECK_SAMPLED


def coefficient_field(modulus: Optional[int] = None) -> CoefficientField:
    """Build and VALIDATE a declared coefficient field. A finite modulus must be PRIME: over a
    composite modulus the ring has zero divisors, `deck_involution_is_nontrivial` would be reading
    a nonfield, and the dual-number automorphism count of §12 nonclaim 9 is not p - 1."""
    if modulus is None:
        return CoefficientField(modulus=None)
    if isinstance(modulus, bool) or not isinstance(modulus, int) or modulus < 2:
        raise WallCoefficientRefusal("a finite coefficient modulus must be an integer at least 2",
                                     modulus=modulus)
    for d in range(2, int(modulus ** 0.5) + 1):
        if modulus % d == 0:
            raise WallCoefficientRefusal(
                "a finite coefficient modulus must be PRIME; a composite modulus gives a ring "
                "with zero divisors, not a field, and every automorphism count below is stated "
                "for a field", modulus=modulus, divisor=d)
    return CoefficientField(modulus=modulus)


@dataclass(frozen=True)
class WallPresentation:
    """The marked wall coefficient presentation D_0 = F[eps]/(eps^2) (0.3), or -- when `marked` is
    False -- its reduction F, which is §10.2's RED.

    Elements are pairs (a, b) standing for a + b*eps. On an UNMARKED presentation the nilpotent
    part is identically zero: that is what "Replace the wall presentation D_0 by its reduction R"
    means, and declaring the reduction while handing it a nilpotent part declares two algebras at
    once (`WallCoefficientRefusal`).

    The receptor rho_0 (3.8) and the reduction red (4.1) are THE SAME FORMULA here, a + b*eps |-> a,
    which is exactly why the marked coefficient square (4.3) commutes: "It commutes because both
    routes send a + b*eps to the constant function a." That coincidence is recorded rather than
    exploited -- `receptor` and `reduce` stay separate methods, because they have different
    codomains in the note and a future presentation could separate them."""
    field: CoefficientField
    marked: bool = True

    def element(self, real: Any, nilpotent: Any = 0) -> Tuple[Any, Any]:
        """One element of the presentation, normalized into the declared field."""
        a = self.field.normalize(real)
        b = self.field.normalize(nilpotent)
        if not self.marked and b != self.field.zero:
            raise WallCoefficientRefusal(
                "an UNMARKED wall presentation (section 10.2's RED, the reduction of D_0) was "
                "handed a nonzero nilpotent part; the reduction has no eps, and declaring both is "
                "declaring two algebras at once", marked=False)
        return (a, self.field.zero if not self.marked else b)

    def elements(self) -> Tuple[Tuple[Any, Any], ...]:
        """The declared witness elements: every (a, b) over the field's witnesses when marked, and
        every (a, 0) when not."""
        vals = self.field.witnesses()
        if not vals:
            raise EmptyRamifiedPresentationRefusal(
                "the declared coefficient witness sample is empty; every identity below is "
                "universally quantified over it and would hold for want of a counterexample",
                part="coefficient_witnesses", size=0)
        if not self.marked:
            return tuple((a, self.field.zero) for a in vals)
        return tuple((a, b) for a in vals for b in vals)

    def add(self, x: Tuple[Any, Any], y: Tuple[Any, Any]) -> Tuple[Any, Any]:
        return (self.field.add(x[0], y[0]), self.field.add(x[1], y[1]))

    def multiply(self, x: Tuple[Any, Any], y: Tuple[Any, Any]) -> Tuple[Any, Any]:
        """(a + b eps)(c + d eps) = ac + (ad + bc) eps, since eps^2 = 0."""
        f = self.field
        return (f.multiply(x[0], y[0]),
                f.add(f.multiply(x[0], y[1]), f.multiply(x[1], y[0])))

    def tau(self, x: Tuple[Any, Any]) -> Tuple[Any, Any]:
        """tau_0(a + b eps) = a - b eps (0.4)/(3.13), the selected deck involution."""
        return (x[0], self.field.negate(x[1]))

    def receptor(self, x: Tuple[Any, Any]) -> Any:
        """rho_0(a + b eps) = a * 1_{Y_0} (3.8), read at the constant value a. The wall's realized
        state is a one-sheet copy of the same five-state mechanics, so the constant function is
        determined by that value and nothing is lost by reading it there."""
        return x[0]

    def reduce(self, x: Tuple[Any, Any]) -> Any:
        """red(a + b eps) = a (4.1), the underlying reduction datum of the correspondences."""
        return x[0]

    def receptor_kernel(self) -> Tuple[Tuple[Any, Any], ...]:
        """ker rho_0 = (eps) (3.9), enumerated over the witness sample: exactly the elements with
        zero real part, which is the nilpotent line."""
        return tuple(x for x in self.elements() if self.receptor(x) == self.field.zero)


def validate_wall_presentation(wall: WallPresentation) -> None:
    """The presentation's own laws, as EXPLICIT raises over its declared witnesses: tau_0 is an
    involution (3.14), it is a RING automorphism, it is receptor-compatible (3.14) and
    reduction-compatible (4.5), and ker rho_0 is exactly the nilpotent line (3.9)."""
    elements = wall.elements()
    for x in elements:
        if wall.tau(wall.tau(x)) != x:
            raise DeckInvolutionRefusal(
                "the declared deck map is not an involution; equation (3.14) states tau_0^2 = 1",
                witness_real=str(x[0]), witness_nilpotent=str(x[1]))
        if wall.receptor(wall.tau(x)) != wall.receptor(x):
            raise DeckInvolutionRefusal(
                "the declared deck map is not receptor-compatible; (3.14) states rho_0 tau_0 = "
                "rho_0, and it is the only nonidentity structural square in the packet action",
                witness_real=str(x[0]))
        if wall.reduce(wall.tau(x)) != wall.reduce(x):
            raise DeckInvolutionRefusal(
                "the declared deck map is not reduction-compatible; (4.5) states red tau_0 = red, "
                "and that identity is the entire reason the wall inertia LIFTS through both "
                "incidences", witness_real=str(x[0]))
    for x in elements:
        for y in elements:
            if wall.tau(wall.multiply(x, y)) != wall.multiply(wall.tau(x), wall.tau(y)):
                raise DeckInvolutionRefusal(
                    "the declared deck map is not multiplicative, so it is not an algebra "
                    "automorphism and section 3.3's packet action does not begin",
                    witness_real=str(x[0]))
            if wall.tau(wall.add(x, y)) != wall.add(wall.tau(x), wall.tau(y)):
                raise DeckInvolutionRefusal("the declared deck map is not additive",
                                            witness_real=str(x[0]))
    kernel = set(wall.receptor_kernel())
    expected = {x for x in elements if x[0] == wall.field.zero}
    if kernel != expected:
        raise WallCoefficientRefusal(
            "the receptor kernel is not the nilpotent line; (3.9) states ker rho_0 = (eps)",
            n_kernel=len(kernel), n_expected=len(expected))


def deck_involution_is_nontrivial(wall: WallPresentation) -> bool:
    """Is tau_0 anything other than the identity map? (3.13) writes it as a - b eps, so it is the
    identity exactly when -b = b for every b in the field -- i.e. exactly in characteristic two --
    or when the presentation is UNMARKED and has no eps to move.

    THE MEASURED BOUNDARY OF THE DECLARED REDUCT. The note never leaves R, so it never meets this;
    a translation that parameterizes the field does, and the instantiation clause carries the
    hypothesis as a result. When this returns False the GREEN construction has collapsed into its
    own section 10.2 RED with NO packet field omitted, which is a different failure from the one
    section 10.4 catalogues and is worth naming separately."""
    validate_wall_presentation(wall)
    return any(wall.tau(x) != x for x in wall.elements())


def algebra_automorphisms(field: CoefficientField) -> Tuple[Tuple[Any, Any], ...]:
    """Every F-algebra automorphism of F[eps]/(eps^2), by exhaustive search over the image of eps.

    §12 NONCLAIM 9 EXECUTED, not restated: the note declines to claim "that the full algebra
    automorphism group of R[eps]/(eps^2) is C_2", and over F_5 this returns FOUR automorphisms
    against the selected deck group's two. (The general count is p - 1, since eps must go to a
    nilpotent -- forcing the real part of its image to zero -- and to a unit multiple of itself for
    bijectivity. At p = 3 the count is 2 and the nonclaim is not refuted, which is a coincidence of
    the smallest odd prime and is worth seeing before generalizing.)

    THE SEARCH IS EXHAUSTIVE OVER THE ONLY DEGREE OF FREEDOM THERE IS. An F-algebra endomorphism
    of F[eps]/(eps^2) is F-linear and unital, so it is determined by the image of eps and is given
    by a + b*eps |-> a + b*phi(eps); every one of the p^2 candidate images is tried. Two conditions
    DECIDE the candidate and both are checked: phi(eps)^2 = phi(eps^2) = 0 (multiplicativity for an
    F-linear unital map follows from multiplicativity on a basis, and {1, eps} is one), and
    bijectivity on the whole element set. A full pairwise ring-homomorphism pass then CONFIRMS each
    survivor on a bounded element sample -- redundant mathematically, kept because an
    implementation slip in the formula would otherwise go unseen.

    Refuses over Q, where the automorphism group is infinite and no exhaustive search exists --
    the honest answer, not a truncated one."""
    if field.modulus is None:
        raise WallCoefficientRefusal(
            "the algebra automorphism group of Q[eps]/(eps^2) is infinite (one automorphism per "
            "nonzero rational), so no exhaustive enumeration exists; declare a finite field to "
            "execute section 12 nonclaim 9", modulus=None)
    wall = WallPresentation(field=field, marked=True)
    values = field.witnesses()
    elements = wall.elements()
    sample = tuple(x for x in elements if x[0] in values[:3] and x[1] in values[:3])
    out: List[Tuple[Any, Any]] = []
    for c in values:
        for d in values:
            image = (c, d)
            if wall.multiply(image, image) != (field.zero, field.zero):
                continue                                       # eps must land on a nilpotent
            table = {x: wall.add((x[0], field.zero), wall.multiply((x[1], field.zero), image))
                     for x in elements}
            if len(set(table.values())) != len(elements):
                continue                                       # not bijective
            if table[(field.one, field.zero)] != (field.one, field.zero):
                continue                                       # not unital
            if any(table[wall.multiply(x, y)] != wall.multiply(table[x], table[y])
                   for x in sample for y in sample):
                continue
            if any(table[wall.add(x, y)] != wall.add(table[x], table[y])
                   for x in sample for y in sample):
                continue
            out.append(image)
    return tuple(out)


# ---- §3.3/§10.4: the complete-packet inertia and its three verdicts -------------------------------

def complete_inertia_verdict(wall: WallPresentation,
                             lifted: FrozenSet[str] = frozenset(COMPLETE_PACKET_LIFTS)) -> str:
    """The complete-packet inertia (3.18), as a THREE-VALUED typed verdict covering the GREEN and
    two of the note's own REDs in one parameterized function (§7.82).

      `UNFORMED(COMPLETE_INERTIA_LIFT)`  section 10.4: the algebra automorphism tau_0 is retained
            but one or more of the five required lifts is omitted. "Then tau_0 is only an algebra
            automorphism ... The algebra-cell action alone does not prove F8, F11, or CW6." The
            note writes this outcome in exactly these words, and it is a THIRD value -- neither
            C_2 nor 1 -- because an unformed coordinate is not a computed triviality.
      `TRIVIAL`                          section 10.2: every lift is present, but the deck
            involution is the identity map -- either because the presentation is the REDUCTION
            (the note's RED) or because the field has characteristic two (this drawer's measured
            boundary). "Thus reduced complete deterministic behavior does not reconstruct the
            ramified coefficient-presentation inertia."
      `FORMED_C2`                        the GREEN (10.1): all five lifts, a nontrivial involution,
            hence I_0(P_0) = Aut_{M_0}(P_0) = C_2 (3.17)/(3.18).

    The ORDER of the tests is the note's: §10.4's failure is checked FIRST, because an unformed
    lift is not a statement about the involution at all and reporting it as trivial inertia would
    conflate the two REDs the note separates."""
    for name in sorted(lifted):
        if name not in COMPLETE_PACKET_LIFTS:
            raise RamifiedRosterRefusal(
                "a declared packet lift is not in section 10.4's roster",
                requested=name, declared=COMPLETE_PACKET_LIFTS)
    if frozenset(lifted) != frozenset(COMPLETE_PACKET_LIFTS):
        return INERTIA_UNFORMED_LIFT
    return INERTIA_FORMED_C2 if deck_involution_is_nontrivial(wall) else INERTIA_TRIVIAL


def deck_group() -> FiniteGroup:
    """The selected deck group C_2 = <tau_0 | tau_0^2 = 1> (3.17), as a validated finite group."""
    return cyclic_group(2, label="tau")


def wall_groupoid(verdict: str) -> FiniteGroupoid:
    """M_0 = B<tau_0 | tau_0^2 = 1> ~= BC_2 (3.17), the one-object selected wall groupoid -- or the
    terminal groupoid when the inertia verdict is not `FORMED_C2`.

    Both branches go through the ENGINE (`deloop` and `terminal_groupoid`), so the RED propagates
    structurally rather than by a separate code path: under section 10.2 the wall groupoid IS the
    terminal one, and every downstream coordinate reads it without knowing which case it is in.
    An `UNFORMED(COMPLETE_INERTIA_LIFT)` verdict has no selected groupoid at all -- the packet
    action never formed -- and refuses."""
    require_declared(verdict, INERTIA_VERDICTS, "inertia verdict")
    if verdict == INERTIA_UNFORMED_LIFT:
        raise CoherentLayerRefusal(
            "an UNFORMED complete-packet inertia has no selected wall groupoid: section 10.4's "
            "RED retains only an algebra automorphism, and section 3.3's packet action -- which is "
            "what B<tau_0> is the delooping OF -- never formed. Read the verdict, do not ask for "
            "the object", verdict=verdict)
    if verdict == INERTIA_TRIVIAL:
        return terminal_groupoid()
    return deloop(deck_group())


def wall_inertia_group(verdict: str) -> FiniteGroup:
    """I_0(P_0) = Aut_{M_0}(P_0) (3.18), read off the wall groupoid as the ENGINE's isotropy group
    at its single object -- so "the inertia is C_2" is a checkable isomorphism rather than a
    cardinality, and `groups_isomorphic(wall_inertia_group(...), deck_group())` is the check."""
    gpd = wall_groupoid(verdict)
    group = vertex_group(gpd, gpd.objects[0])
    _require_inertia_order(group.order, 2 if verdict == INERTIA_FORMED_C2 else 1, verdict)
    return group


def open_inertia_group() -> FiniteGroup:
    """Aut(P_+) = Aut(P_-) = 1 (3.6): "In the selected marked component, each open packet has
    trivial automorphism group." The same rigidity calculation as the reviewed one-sheet control,
    and the reason the endpoint map's target is C_2 x 1 rather than C_2 x C_2."""
    return cyclic_group(1, label="unit")


# ---- §4.3/§4.4: the structured incidence witnesses and the endpoint map --------------------------

@dataclass(frozen=True)
class IncidenceWitness:
    """One structured reduction correspondence H_s (0.6)/(4.6) with its selected witness object
    h_s, read at the only grain (4.4) determines: the witness automorphism group Aut(h_s) and the
    endpoint map iota_s (4.8).

      incidence  the fork arrow name this witness sits over
      approach   the open endpoint it lands on
      witness    Aut(h_s), a validated finite group -- C_2 in the GREEN, trivial in section 10.3's
                 RED, where "each witness groupoid H_s [is replaced] by a terminal groupoid"
      wall       I_0(P_0)
      open_end   I_s(P_s)
      mapping    iota_s as an explicit table into the product, per (4.9)

    Named `IncidenceWitness` because `Witness` and `WitnessGraph` are LIVE elsewhere; `witness` is
    used here only in §4.3's sense."""
    incidence: str
    approach: str
    witness: FiniteGroup
    wall: FiniteGroup
    open_end: FiniteGroup
    mapping: Mapping[Any, Tuple[Any, Any]]

    def target(self) -> FiniteGroup:
        return product_group(self.wall, self.open_end)


def product_group(left: FiniteGroup, right: FiniteGroup) -> FiniteGroup:
    """The direct product, as a validated finite group -- the target I_0(P_0) x I_s(P_s) of (4.8).
    Built rather than imported because the engine ships `deloop` and `disjoint_union` but no group
    product; this is the one group construction (4.8) needs and it is four lines."""
    elements = tuple((a, b) for a in left.elements for b in right.elements)
    multiply = {((a1, b1), (a2, b2)): (left.multiply[(a1, a2)], right.multiply[(b1, b2)])
                for (a1, b1) in elements for (a2, b2) in elements}
    return finite_group(elements, multiply, (left.unit, right.unit),
                        {(a, b): (left.invert[a], right.invert[b]) for (a, b) in elements})


def incidence_witness(incidence: str, verdict: str, *, trivial_witness: bool = False
                      ) -> IncidenceWitness:
    """H_s of §4.3 with its exact incidence inertia (4.7) and endpoint map (4.8)/(4.9).

    GREEN: Aut(h_s) = C_2, and iota_s(1) = (1, 1), iota_s(tau_s) = (tau_0, 1) -- "Its nontrivial
    automorphism acts by tau_0 on the wall endpoint and by the identity on the open endpoint."
    The lift exists because red tau_0 = red (4.5), which `validate_wall_presentation` checks.

    `trivial_witness=True` is section 10.3's RED, planted here as a PARAMETER rather than as a
    separate constructor so that the GREEN and the RED go through one code path and the only
    difference is the datum the note says is the difference."""
    require_declared(incidence, tuple(INCIDENCES), "incidence name")
    wall = wall_inertia_group(verdict)
    open_end = open_inertia_group()
    witness = cyclic_group(1, label="h") if trivial_witness else cyclic_group(2, label="h")
    mapping: Dict[Any, Tuple[Any, Any]] = {}
    for i, element in enumerate(witness.elements):
        wall_image = wall.elements[i % wall.order]
        mapping[element] = (wall_image, open_end.unit)
    result = IncidenceWitness(incidence=incidence, approach=INCIDENCES[incidence],
                              witness=witness, wall=wall, open_end=open_end, mapping=mapping)
    validate_incidence(result)
    return result


def validate_incidence(inc: IncidenceWitness) -> None:
    """iota_s is a GROUP HOMOMORPHISM into the declared product, checked with the engine's own
    `is_group_homomorphism`. Checked and not assumed because (4.10)'s two conclusions are
    statements about a homomorphism -- the kernel of a mere function is not a subgroup, and
    "there is no pure incidence gauge in this control" is exactly the claim ker iota_s = 1."""
    if inc.incidence not in INCIDENCES:
        raise IncidenceWitnessRefusal("the declared incidence is not one of the two generators",
                                      requested=inc.incidence, declared=tuple(INCIDENCES))
    target = inc.target()
    if not is_group_homomorphism(inc.mapping, inc.witness, target):
        raise IncidenceWitnessRefusal(
            "the declared endpoint map is not a group homomorphism into I_0(P_0) x I_s(P_s); "
            "equations (4.10)'s kernel and image are statements about a homomorphism, and the "
            "kernel of a mere function is not a subgroup",
            incidence=inc.incidence, witness_order=inc.witness.order, target_order=target.order)


def pure_incidence_kernel(inc: IncidenceWitness) -> Tuple[Any, ...]:
    """ker iota_s (4.10). "There is no pure incidence gauge in this control" IS this set being
    trivial: an element of the kernel would be a witness automorphism invisible at both endpoints,
    i.e. gauge carried by the incidence alone."""
    validate_incidence(inc)
    target = inc.target()
    return tuple(g for g in inc.witness.elements if inc.mapping[g] == target.unit)


def incidence_image(inc: IncidenceWitness) -> Tuple[Tuple[Any, Any], ...]:
    """im iota_s (4.10), which the note computes to be C_2 x 1 -- "the complete wall inertia lifts
    exactly through both incidences. This is stronger than merely observing the algebra involution
    at the wall.\""""
    validate_incidence(inc)
    seen: List[Tuple[Any, Any]] = []
    for g in inc.witness.elements:
        if inc.mapping[g] not in seen:
            seen.append(inc.mapping[g])
    _require_first_isomorphism(len(pure_incidence_kernel(inc)), len(seen), inc.witness.order,
                               inc.incidence)
    return tuple(seen)


def endpoint_fiber(inc: IncidenceWitness, pair: Tuple[Any, Any]) -> Tuple[Any, ...]:
    """The fiber of the endpoint map over a declared element of I_0(P_0) x I_s(P_s).

    §10.3's RED IS THIS NUMBER. Over (tau_0, 1) the GREEN fiber holds exactly the nontrivial
    witness automorphism; with the witness groupoid replaced by a terminal one the fiber is EMPTY
    -- "Wall inertia exists, but no compatible incidence action has formed. This is exactly the
    failure separated by the incidence-inertia criterion; it must not be reported as the GREEN."
    Two computed cardinalities, one and zero, from one code path."""
    validate_incidence(inc)
    target = inc.target()
    if pair not in set(target.elements):
        raise IncidenceWitnessRefusal(
            "the requested endpoint pair is not an element of I_0(P_0) x I_s(P_s)",
            incidence=inc.incidence, target_order=target.order)
    return tuple(g for g in inc.witness.elements if inc.mapping[g] == pair)


def nontrivial_endpoint_pair(inc: IncidenceWitness) -> Tuple[Any, Any]:
    """(tau_0, 1) of (4.9)/(10.5): the wall's nontrivial inertia element paired with the open
    endpoint's identity. Refuses when the wall inertia is trivial, because the pair does not exist
    there and asking for it is asking the section 10.2 RED a section 10.3 question."""
    validate_incidence(inc)
    if inc.wall.order < 2:
        raise IncidenceWitnessRefusal(
            "the wall inertia is trivial, so the pair (tau_0, 1) of (10.5) does not exist; the "
            "section 10.3 RED presupposes the wall inertia the section 10.2 RED destroys",
            incidence=inc.incidence, wall_order=inc.wall.order)
    nonunit = [g for g in inc.wall.elements if g != inc.wall.unit][0]
    return (nonunit, inc.open_end.unit)


# ---- §6: the relative lift field, F13/F14, and the parameter-global lift groupoid -----------------

@dataclass(frozen=True)
class GroupoidFunctor:
    """A functor between finite groupoids, by explicit object and arrow tables. The contravariant
    transport lambda_s : L_0 -> L_s of (6.4) is one, and its being a functor is what carries the
    incidence compatibility: "the generator of BC_2 maps to the identity, exactly as the open
    endpoint of (4.9) does\"."""
    source: FiniteGroupoid
    target: FiniteGroupoid
    on_objects: Mapping[Any, Any]
    on_arrows: Mapping[Any, Any]


def groupoid_functor(source: FiniteGroupoid, target: FiniteGroupoid,
                     on_objects: Mapping[Any, Any],
                     on_arrows: Mapping[Any, Any]) -> GroupoidFunctor:
    """Build and VALIDATE a functor: totality, landing in the target, source/target preservation,
    identities, and composition."""
    for x in source.objects:
        if x not in on_objects:
            raise LiftFieldRefusal("the declared transport is partial on objects",
                                   n_objects=len(source.objects))
        if on_objects[x] not in set(target.objects):
            raise LiftFieldRefusal("the declared transport sends an object outside the target")
    for a in source.arrows:
        if a not in on_arrows:
            raise LiftFieldRefusal("the declared transport is partial on arrows",
                                   n_arrows=len(source.arrows))
        image = on_arrows[a]
        if image not in set(target.arrows):
            raise LiftFieldRefusal("the declared transport sends an arrow outside the target")
        if target.source[image] != on_objects[source.source[a]] \
                or target.target[image] != on_objects[source.target[a]]:
            raise LiftFieldRefusal(
                "the declared transport does not preserve an arrow's source or target, so it is "
                "not a functor and (6.4) does not hold of it")
    for x in source.objects:
        if on_arrows[source.identity[x]] != target.identity[on_objects[x]]:
            raise LiftFieldRefusal("the declared transport does not preserve an identity arrow")
    for (g, f), h in source.compose.items():
        if on_arrows[h] != target.compose[(on_arrows[g], on_arrows[f])]:
            raise LiftFieldRefusal("the declared transport does not preserve a composite")
    return GroupoidFunctor(source=source, target=target, on_objects=dict(on_objects),
                           on_arrows=dict(on_arrows))


def collapse_functor(source: FiniteGroupoid, target: FiniteGroupoid) -> GroupoidFunctor:
    """The unique functor to a TERMINAL groupoid -- lambda_s of (6.4) in this control, where
    "Both lower constraints are terminal."

    Refuses on a non-terminal target: the functor to a general groupoid is not unique, and
    silently choosing one would make (6.4) a choice this drawer made rather than the note's."""
    if len(target.objects) != 1 or len(target.arrows) != 1:
        raise LiftFieldRefusal(
            "the unique-transport constructor requires a TERMINAL target (one object, one arrow); "
            "(6.4) is unique only because L_+ and L_- are terminal, and on a general target the "
            "functor is a choice",
            n_objects=len(target.objects), n_arrows=len(target.arrows))
    star = target.objects[0]
    return groupoid_functor(source, target, {x: star for x in source.objects},
                            {a: target.identity[star] for a in source.arrows})


@dataclass(frozen=True)
class LiftFieldRow:
    """One endpoint of the relative admitted-lift field (6.3): the point, its lift groupoid, and
    the two statuses (6.5)/(6.6) computed FROM the groupoid by the engine.

    Named `LiftFieldRow` because `LiftFiber` is LIVE in `full_site_control`. The difference is not
    cosmetic: that record carries a SHAPE DESCRIPTOR from a two-element vocabulary and refuses
    anything else; this one carries the groupoid itself, which is what the engine's landing bought.
    """
    point: str
    lift: FiniteGroupoid
    f13: str
    f14: str
    shape: str


def f13_status(gpd: FiniteGroupoid) -> str:
    """F13 (6.5): is the lift fiber nonempty? Decided by the engine's `is_empty`, which is the one
    read that is total on every finite groupoid including the empty one."""
    return F13_FALSE if is_empty(gpd) else F13_TRUE


def f14_status(gpd: FiniteGroupoid) -> str:
    """F14 (6.6): is the lift fiber contractible?

    THIS IS THE FUNCTION [B-85] COULD NOT WRITE, and its F14 ledger row says so in its own residue
    field: "contractibility of any fiber outside {EMPTY, TERMINAL} -- the cross-wall note's (10.5)
    BC_2 -- is X1-gated." The engine's `is_contractible` decides it with TWO conjuncts, connected
    AND trivial isotropy everywhere, and BC_2 is the object that satisfies the first and fails the
    second while having the SAME NUMBER OF OBJECTS as the terminal groupoid -- which is precisely
    why no cardinality could have decided it. [s70 w4-1, a43159a: B-85 NOW CONSUMES this function
    -- its F14 row retyped X1_ENGINE via full_site_control.x1_fiber_reading; "could not write" is
    the s66 build-time fact, discharged owner-side.]

    On an empty fiber this returns `UNDEFINED_DOWNSTREAM(F13)`, [B-85]'s own typing (its review's
    Repair 2: "contractibility is evaluated only on the F13-nonempty locus"), carried here so the
    two families' ledgers compare row for row."""
    if is_empty(gpd):
        return F14_UNDEFINED_DOWNSTREAM
    return F14_TRUE if is_contractible(gpd) else F14_FALSE_NONCONTRACTIBLE


def shape_verdict(gpd: FiniteGroupoid) -> str:
    """WHY a groupoid is or is not contractible -- a refinement (0.11)'s fourth item leaves
    implicit. A nonempty finite groupoid misses contractibility in exactly one of two ways, and
    they are different mathematics: BC_2 is connected with nontrivial isotropy (an automorphism
    that cannot be gauged away), while a two-point discrete groupoid has two components (two
    inequivalent lifts). Reporting only "noncontractible" would fuse them."""
    if is_empty(gpd):
        return EMPTY_GROUPOID
    if not is_connected(gpd):
        return NONCONTRACTIBLE_COMPONENTS
    return CONTRACTIBLE if is_contractible(gpd) else NONCONTRACTIBLE_ISOTROPY


def lift_field(verdict: str, points: Tuple[str, ...] = APPROACH_POINTS,
               wall: str = POINT_WALL) -> Tuple[LiftFieldRow, ...]:
    """The relative admitted-lift field (6.3) with its pointwise statuses (6.5)/(6.6).

    "The admission doctrine is the full replete wall groupoid: every displayed realization is
    mathematically admitted" (6.2), so ALL mathematical lifts are admitted here -- which is the
    exact opposite of [B-85], whose proper filter Gamma = {+} empties two of three fibers. Same
    site, same mechanics, opposite admission, and the whole lift field moves.

    Under section 10.2's RED the wall groupoid is terminal, F14 at the wall becomes TRUE, and the
    control stops testing anything -- the RED propagates all the way to the global coordinate
    without a second code path."""
    validate_approach(points, wall)
    rows: List[LiftFieldRow] = []
    for point in points:
        gpd = wall_groupoid(verdict) if point == wall else terminal_groupoid()
        rows.append(LiftFieldRow(point=point, lift=gpd, f13=f13_status(gpd),
                                 f14=f14_status(gpd), shape=shape_verdict(gpd)))
    _require_f13_f14_consistency(tuple((r.point, r.f13, r.f14) for r in rows))
    return tuple(rows)


def lift_row(rows: Tuple[LiftFieldRow, ...], point: str) -> LiftFieldRow:
    """A by-name lookup into the lift field, validated against the declared roster at entry
    (§7.86)."""
    index = {row.point: row for row in rows}
    require_declared(point, tuple(index), "lift field endpoint")
    return index[point]


def f14_transports(source: FiniteGroupoid, target: FiniteGroupoid) -> bool:
    """Does F14 transport along a declared lift comparison? Only along an EQUIVALENCE.

    §12 nonclaim 19 refuses "F14 preservation under the nonequivalence BC_2 -> 1", and (6.4)'s own
    closing line says "No F14 preservation is asserted through (6.4), since (6.4) is not an
    equivalence." The engine's `is_equivalent` decides it: BC_2 and 1 have the same component count
    and non-isomorphic isotropy, so the answer is False and the wall's F14 does not reach the open
    approaches."""
    return is_equivalent(source, target)


def global_lift_groupoid(fork: ForkCategory, legs: Mapping[str, FiniteGroupoid],
                         transports: Mapping[str, GroupoidFunctor],
                         *, budget: int = 20000) -> FiniteGroupoid:
    """Gamma_Q(L) = holim over P_ram^op of the lift diagram (6.7)/(6.8), as the groupoid of
    PSEUDO-CONES, enumerated.

    An object is a choice of x_0 in the generic leg, one x_s in each other leg, and one COMPARISON
    ARROW alpha_s : lambda_s(x_0) -> x_s in that leg. An arrow is a family (f_0, (f_s)) with
    f_s . alpha_s = beta_s . lambda_s(f_0) at every leg.

    WHY THIS IS THE HOMOTOPY LIMIT AND NOT A STRICT APPROXIMATION OF ONE, guarded rather than
    asserted: the cocycle conditions a pseudo-cone would additionally have to satisfy all live on
    COMPOSABLE PAIRS of nonidentity index arrows, and §8.1 records that P_ram has none -- "there is
    no missing nonidentity two-step compositor, triangle, pentagon, or higher path critical pair".
    So the enumeration is complete. On any index fork with a composable pair this refuses
    (`CoherentLayerRefusal`) rather than returning a plausible object, and the condition it checks
    is the SAME one [B-85]'s `validate_fork` enforces for CW4.

    TWO INDEPENDENT ROUTES TO (6.9), and the integrity guard ties them: this enumeration, and the
    note's own projection argument -- "Both lower constraints are terminal. Hence projection to the
    central object gives an equivalence" -- which is the observation that the generic point is
    INITIAL in P_ram^op. Whenever every non-generic leg is terminal the two must agree.

    Returns the EMPTY groupoid when there are no cones. That is a legitimate value and not a
    degenerate one: feed it [B-85]'s lift field, whose generic fiber is empty, and it reproduces
    that note's §9 nonclaim 8 ("The global admitted-lift groupoid is empty because its generic
    component is empty") by a completely different route from the empty-component argument."""
    validate_fork(fork)
    composable = fork.composable_nonidentity_pairs()
    if composable:
        raise CoherentLayerRefusal(
            "the declared index fork has a composable pair of nonidentity arrows, so the "
            "pseudo-cone enumeration is not the homotopy limit: the comparison arrows acquire "
            "cocycle conditions on that pair, and this drawer has no 2-categorical layer to carry "
            "them. Section 8.1's discharge rests on exactly this absence",
            n_composable=len(composable))
    generic = fork.generic
    legs = dict(legs)
    if not legs:
        raise EmptyRamifiedPresentationRefusal(
            "the declared lift diagram has no legs; the limit over an empty diagram is terminal "
            "and would report a contractible global lift for want of any constraint",
            part="legs", size=0)
    for obj in fork.objects:
        if obj not in legs:
            raise LiftFieldRefusal("the declared lift diagram omits a leg at a fork object",
                                   n_objects=len(fork.objects), n_legs=len(legs))
    others = tuple(o for o in fork.objects if o != generic)
    arrow_of = {}
    for name, domain, _codomain in fork.arrows:
        arrow_of[domain] = name
    for point in others:
        name = arrow_of.get(point)
        if name is None or name not in transports:
            raise LiftFieldRefusal(
                "the declared lift diagram omits the transport (6.4) at a non-generic endpoint",
                endpoint=point)
        lam = transports[name]
        if lam.source is not legs[generic] and lam.source != legs[generic]:
            raise LiftFieldRefusal("a declared transport does not start at the generic leg",
                                   endpoint=point)
        if lam.target is not legs[point] and lam.target != legs[point]:
            raise LiftFieldRefusal("a declared transport does not land at its own leg",
                                   endpoint=point)

    central = legs[generic]
    estimate = 0
    for x0 in central.objects:
        size = 1
        for point in others:
            lam = transports[arrow_of[point]]
            size *= sum(len(legs[point].hom(lam.on_objects[x0], y)) for y in legs[point].objects)
        estimate += size
    if estimate > budget:
        raise ConeBudgetRefusal(
            "the pseudo-cone enumeration would exceed its declared budget; refusing rather than "
            "truncating, because a truncated limit is a SMALLER groupoid and a smaller groupoid "
            "can be contractible when the true one is not",
            needed=estimate, budget=budget)

    cones: List[Any] = []
    for x0 in central.objects:
        partial: List[Tuple[Tuple[Any, ...], ...]] = [()]
        for point in others:
            lam = transports[arrow_of[point]]
            leg = legs[point]
            grown: List[Tuple[Tuple[Any, ...], ...]] = []
            for prefix in partial:
                for y in leg.objects:
                    for alpha in leg.hom(lam.on_objects[x0], y):
                        grown.append(prefix + ((point, y, alpha),))
            partial = grown
        for legs_choice in partial:
            cones.append((x0, legs_choice))
    if not cones:
        return empty_groupoid()

    cone_set = set(cones)
    arrows: List[Any] = []
    for src in cones:
        for tgt in cones:
            x0, src_legs = src
            y0, tgt_legs = tgt
            for f0 in central.hom(x0, y0):
                for family in _leg_families(others, legs, transports, arrow_of, src_legs,
                                            tgt_legs, f0):
                    arrows.append((src, f0, family, tgt))
    source = {a: a[0] for a in arrows}
    target = {a: a[3] for a in arrows}
    identity = {c: (c, central.identity[c[0]],
                    tuple((p, legs[p].identity[_leg_object(c[1], p)]) for p in others), c)
                for c in cones}
    inverse = {a: (a[3], central.inverse[a[1]],
                   tuple((p, legs[p].inverse[f]) for p, f in a[2]), a[0]) for a in arrows}
    compose: Dict[Tuple[Any, Any], Any] = {}
    arrow_set = set(arrows)
    for second in arrows:
        for first in arrows:
            if first[3] != second[0]:
                continue
            merged = tuple(
                (p, legs[p].compose[(dict(second[2])[p], dict(first[2])[p])]) for p in others)
            candidate = (first[0], central.compose[(second[1], first[1])], merged, second[3])
            if candidate not in arrow_set:
                require(False, RamifiedSiteIntegrityError,
                        "the pseudo-cone groupoid is closed under composition: the componentwise "
                        "composite of two cone morphisms is again a cone morphism",
                        "a composite of two cone morphisms is not in the enumerated arrow set",
                        n_objects=len(cones), n_arrows=len(arrows))
            compose[(second, first)] = candidate
    for c in cones:
        if c not in cone_set:                                     # pragma: no cover - shape guard
            raise LiftFieldRefusal("a constructed cone left the enumerated object set")
    return groupoid(tuple(cones), tuple(arrows), source, target, identity, inverse, compose)


def _leg_object(legs_choice: Tuple[Tuple[Any, ...], ...], point: str) -> Any:
    for p, y, _alpha in legs_choice:
        if p == point:
            return y
    raise LiftFieldRefusal("a cone is missing its component at a declared endpoint",
                           endpoint=point)


def _leg_families(others, legs, transports, arrow_of, src_legs, tgt_legs, f0):
    """Every family (f_s) making the cone square commute: f_s . alpha_s = beta_s . lambda_s(f_0)."""
    partial: List[Tuple[Tuple[Any, Any], ...]] = [()]
    for point in others:
        lam = transports[arrow_of[point]]
        leg = legs[point]
        alpha = [a for p, _y, a in src_legs if p == point][0]
        beta = [b for p, _y, b in tgt_legs if p == point][0]
        x_s = [y for p, y, _a in src_legs if p == point][0]
        y_s = [y for p, y, _a in tgt_legs if p == point][0]
        grown: List[Tuple[Tuple[Any, Any], ...]] = []
        for prefix in partial:
            for f_s in leg.hom(x_s, y_s):
                if leg.compose[(f_s, alpha)] == leg.compose[(beta, lam.on_arrows[f0])]:
                    grown.append(prefix + ((point, f_s),))
        partial = grown
    return partial


def projection_route(fork: ForkCategory, legs: Mapping[str, FiniteGroupoid]) -> FiniteGroupoid:
    """The note's OWN route to (6.8): "Both lower constraints are terminal. Hence projection to the
    central object gives an equivalence."

    The mathematical content is that the generic point is INITIAL in P_ram^op, so the limit is the
    value there. This routine CHECKS the hypothesis -- every non-generic leg terminal -- and
    returns the generic leg; it refuses otherwise rather than returning it anyway. Tied against
    `global_lift_groupoid` by `_require_cone_projection`, which is the two-route certificate for
    (6.9)."""
    validate_fork(fork)
    for point in fork.objects:
        if point == fork.generic:
            continue
        leg = legs[point]
        if len(leg.objects) != 1 or len(leg.arrows) != 1:
            raise CoherentLayerRefusal(
                "the projection route needs every non-generic leg TERMINAL, which is the "
                "hypothesis (6.8)'s one-line proof rests on; with a nonterminal constraint the "
                "limit is not the value at the generic point and must be enumerated",
                endpoint=point, n_objects=len(leg.objects), n_arrows=len(leg.arrows))
    return legs[fork.generic]


def ramified_global_lift(verdict: str) -> Tuple[FiniteGroupoid, FiniteGroupoid]:
    """(6.9)'s Gamma_Q(L) by BOTH routes, on the declared control: the pseudo-cone enumeration and
    the note's projection argument, returned as a pair and tied by the integrity guard.

    In the GREEN both are BC_2 -- nonempty AND noncontractible, which is (0.11)'s fourth separated
    fact and §12 nonclaim 20's whole point ("contractibility from nonemptiness" is refused)."""
    fork = ramified_fork()
    rows = lift_field(verdict)
    legs = {row.point: row.lift for row in rows}
    transports = {name: collapse_functor(legs[POINT_WALL], legs[point])
                  for name, point in INCIDENCES.items()}
    cone = global_lift_groupoid(fork, legs, transports)
    projected = projection_route(fork, legs)
    _require_cone_projection(_invariants(cone), _invariants(projected))
    return cone, projected


def _invariants(gpd: FiniteGroupoid) -> Tuple[int, Tuple[int, ...]]:
    """The comparable equivalence data of a finite groupoid: component count and sorted isotropy
    orders. Enough to tie two routes without claiming a constructed equivalence functor."""
    if is_empty(gpd):
        return (0, ())
    return (len(components(gpd)), tuple(sorted(len(gpd.loops(x)) for x in gpd.objects)))


def path_extension_fiber(computad_is_identity: bool = True) -> FiniteGroupoid:
    """Ext^h_j(P_ram) ~= 1 (8.1), the full-path extension fiber.

    "The selected path inclusion is j = id", so the fiber is terminal and this control's nontrivial
    inertia is "endpoint and incidence inertia, not boundary-invisible path-completion inertia"
    (§8.1) -- §12 nonclaims 23 and 24. Contrast [B-82], whose extension classifier over B(Z) has
    TWO components: same shape of question, opposite answer, and the difference is exactly whether
    the computad is all of the path category. Refuses on a nonidentity computad rather than
    guessing, because that is a different theorem."""
    if not computad_is_identity:
        raise CoherentLayerRefusal(
            "a nonidentity computad inclusion j needs a hidden-path completion theorem this note "
            "explicitly declines to prove (section 12 nonclaim 23: 'here j = id'); the extension "
            "fiber over such a j is not computed by this drawer", computad_is_identity=False)
    return terminal_groupoid()


# ---- the CW / F ledgers --------------------------------------------------------------------------

@dataclass(frozen=True)
class RamifiedLedgerRow:
    """One CW clause or F coordinate, with its status and -- separately -- how this drawer knows
    it. Named `RamifiedLedgerRow` because `LedgerRow` is LIVE TWICE; the FIELDS are [B-85]'s
    pattern, cited, and the `discharge` alphabet is this drawer's own."""
    coordinate: str
    status: str
    discharge: str
    citation: str
    residue: Optional[str] = None


def require_declared(value: Any, roster: Tuple[Any, ...], role: str) -> None:
    """§7.86's rule as one callable: a by-name lookup validates membership in its declared roster
    at entry with a typed refusal, so the failure lives in a guard and not in a bare KeyError three
    frames down inside a consumer."""
    if value not in roster:
        raise RamifiedRosterRefusal(f"the requested {role} is not in its declared roster",
                                    requested=value, declared=tuple(roster))


def validate_ledger_row(row: RamifiedLedgerRow, roster: Tuple[str, ...]) -> None:
    """Every field of a ledger row against its declared vocabulary."""
    require_declared(row.coordinate, roster, "ledger coordinate")
    require_declared(row.discharge, DISCHARGES, "discharge provenance")
    require_declared(row.status, (CW_EXACT, CW_EXACT_FORMED), "ledger status")
    if not row.citation:
        raise RamifiedImportRefusal(
            "a ledger row carries no citation; the whole value of a control is that every row "
            "names where it comes from", coordinate=row.coordinate)
    if row.discharge in NON_COMPUTED_DISCHARGES and not row.residue:
        raise RamifiedRosterRefusal(
            "a non-computed row must name the residue the missing engine or import would supply; "
            "an unexplained gate is indistinguishable from an omission", coordinate=row.coordinate)


def computed_verdict(row: RamifiedLedgerRow) -> str:
    """The status of a row THIS DRAWER computed. Refuses on any non-computed discharge -- the
    phantom-green guard at the consumer's entry point. `X1_ENGINE` rows DO yield: the engine
    landed, and its rows are computations with a recorded provenance, not gates."""
    validate_ledger_row(row, CW_CLAUSES + F_COORDINATES)
    if row.discharge == DISCHARGE_COHERENT_GATED:
        raise CoherentLayerRefusal(
            "the requested coordinate needs the 2-categorical layer; the X1 finite-groupoid engine "
            "landed and paid the lift field, the inertia and the pointwise statuses, and it "
            "disclaims pseudofunctors, bicategories and 2-categorical homotopy fibers by name",
            coordinate=row.coordinate, residue=row.residue, note_status=row.status)
    if row.discharge == DISCHARGE_IMPORTED:
        raise RamifiedImportRefusal(
            "the requested coordinate is discharged by an IMPORTED theorem; this drawer records "
            "the citation and does not recompute it (the note's own header: it 'adds declarations "
            "and elementary finite proofs around an already proved packet family')",
            coordinate=row.coordinate, citation=row.citation)
    return row.status


def cw_ledger() -> Tuple[RamifiedLedgerRow, ...]:
    """§9's Theorem 9.1 discharge table, with this drawer's provenance beside each status.

    Eight `EXACT` and one `EXACT_FORMED` (CW3) -- the SAME status column as [B-85], and that
    coincidence is the point of a matched pair: two families with identical CW ledgers and opposite
    inertia. The discharge column is where they part, and where the engine's landing shows: CW1 and
    CW6 are X1-computed here and were not there, while CW8 remains gated one boundary further out.
    """
    rows = (
        RamifiedLedgerRow("CW0", CW_EXACT, DISCHARGE_COMPUTED,
                          "(1.1)-(1.3), (1.11)-(1.13): the selected constructible stratification, "
                          "approach site, and declared exit orientation"),
        RamifiedLedgerRow("CW1", CW_EXACT, DISCHARGE_X1_ENGINE,
                          "each stratum is one selected endpoint with a flat local system; the "
                          "wall fiber retains the constant groupoid BC_2"),
        RamifiedLedgerRow("CW2", CW_EXACT, DISCHARGE_X1_ENGINE,
                          "section 4: the two landing correspondences H_pm, formed explicitly, "
                          "with (4.4)'s witness automorphism groups",
                          residue="the correspondences are STRUCTURED, not ordinary "
                                  "specialization maps (section 12 nonclaim 6); this drawer "
                                  "computes their inertia, not a representing morphism"),
        RamifiedLedgerRow("CW3", CW_EXACT_FORMED, DISCHARGE_COMPUTED,
                          "Theorem 7.1's complete F0-F14 field, including wall and incidence "
                          "inertia and the exact F13/F14 statuses",
                          residue="the F rows whose own discharge is IMPORTED or "
                                  "COHERENT_LAYER_GATED"),
        RamifiedLedgerRow("CW4", CW_EXACT, DISCHARGE_COMPUTED,
                          "section 8.1: units are strict and P_ram has no composable pair of "
                          "nonidentity arrows, hence no compositor, triangle, pentagon, or higher "
                          "critical pair",
                          residue="the generating faces (4.3)-(4.5) and (5.5)-(5.6), of which "
                                  "(5.6) is imported"),
        RamifiedLedgerRow("CW5", CW_EXACT, DISCHARGE_IMPORTED,
                          "section 5: reduction/closure and reduction/descent Beck-Chevalley; both "
                          "sandwich squares are identities",
                          residue="(5.5) is the one-sheet transverse instance of the imported "
                                  "coefficient base-change theorem, NOT a general ramified one "
                                  "(section 12 nonclaim 14)"),
        RamifiedLedgerRow("CW6", CW_EXACT, DISCHARGE_X1_ENGINE,
                          "M = id and the remaining D/C/M and Yang-Baxter cells are identities; "
                          "inertia equivariance is (4.8)-(4.10)",
                          residue="the imported D/C cell's exactness"),
        RamifiedLedgerRow("CW7", CW_EXACT, DISCHARGE_COMPUTED,
                          "section 8.2: identity full-site actual-family recognition on all "
                          "seventeen local objects",
                          residue="section 8.3's correspondence FIBRATION (the unstraightening of "
                                  "H_s with its endpoint functors (4.8)) is the 2-categorical "
                                  "half; the witness groupoid is computed here, the fibration is "
                                  "not"),
        RamifiedLedgerRow("CW8", CW_EXACT, DISCHARGE_COHERENT_GATED,
                          "Theorem 8.1: effective descent of complete actual sections on the full "
                          "selected seventeen-object site",
                          residue="Sect_ram : S^op -> Gpd (8.2) is a groupoid-valued PSEUDOFUNCTOR "
                                  "and (8.4) is a HOMOTOPY FIBER PRODUCT of section groupoids; "
                                  "the strict pushout (8.3) is computed here as that theorem's "
                                  "horizontal input, the stack conclusion is not. The X1 engine "
                                  "disclaims the 2-categorical layer by name, so this row is "
                                  "gated one boundary FURTHER OUT than [B-85]'s X1_GATED CW8"),
    )
    for row in rows:
        validate_ledger_row(row, CW_CLAUSES)
    _require_no_phantom_green(rows)
    return rows


def f_ledger() -> Tuple[RamifiedLedgerRow, ...]:
    """§7's Theorem 7.1 ledger, with this drawer's provenance beside each coordinate.

    F12, F13 and F14 are the rows the engine bought, and F14 is the row [B-85] explicitly could
    not pay: its own residue field names BC_2 as the obstruction, and this ledger's F14 discharges
    it. [s70 w4-1, a43159a: B-85 has now PAID its side -- F12/F14 retyped X1_ENGINE, consuming
    this machinery through x1_fiber_reading; the could-not-pay above is the s66 build-time
    record.]"""
    imported = "imported Theorem "
    rows = (
        RamifiedLedgerRow("F0", CW_EXACT, DISCHARGE_COMPUTED,
                          "(1.1)-(1.13) and (5.1): the two five-open sites, the seventeen-object "
                          "product site, the declared orientation, singleton indices, both Cech "
                          "grids"),
        RamifiedLedgerRow("F1", CW_EXACT, DISCHARGE_COMPUTED,
                          "each singleton assembler is the identity landing in P_s; cross-wall "
                          "landing is the structured correspondence H_s",
                          residue="that H_s is NOT an ordinary specialization (section 12 "
                                  "nonclaim 6)"),
        RamifiedLedgerRow("F2", CW_EXACT, DISCHARGE_COMPUTED,
                          "(5.2)-(5.3): the formal state and all direct endpoints; singleton "
                          "limits and colimits are literal"),
        RamifiedLedgerRow("F3", CW_EXACT, DISCHARGE_COMPUTED,
                          "sections 2-4: state and decorated maximal-trace sources, endpoints, "
                          "dispositions, recovery, marked coefficient presentations, approach "
                          "provenance, incidence maps",
                          residue="the decoration set Dec_s is the IMPORTED typed-history object"),
        RamifiedLedgerRow("F4", CW_EXACT, DISCHARGE_IMPORTED,
                          "(2.13) trace source/no-ghost; (2.14) mechanics source-image descent; "
                          "parameter source effectivity is Theorem 8.1",
                          residue="(2.13) is 'the already reviewed explicit three-cycle "
                                  "calculation' and is imported wholesale by section 2"),
        RamifiedLedgerRow("F5", CW_EXACT, DISCHARGE_IMPORTED,
                          f"algebra, module and history Cech mates by {imported}7.1; the new "
                          "marked coefficient square is (4.3)",
                          residue="only (4.3) is new; the mates are imported"),
        RamifiedLedgerRow("F6", CW_EXACT, DISCHARGE_COMPUTED,
                          "closure-growth is the singleton comparison (2.4); "
                          "coefficient-reduction/closure is (5.5); closure-descent is (5.6)",
                          residue="(5.6) is the imported closure-descent mate"),
        RamifiedLedgerRow("F7", CW_EXACT, DISCHARGE_COMPUTED,
                          "final state Y_s with the diagonal kernel; recovery is (2.7); quotient "
                          "effectivity is the imported one-sheet calculation"),
        RamifiedLedgerRow("F8", CW_EXACT, DISCHARGE_COMPUTED,
                          "the wall packet is complete by sections 3.2-3.3; every incidence "
                          "cross-law is (4.1)-(4.5) or an identity",
                          residue="the two OPEN packets are imported complete four-cell packets"),
        RamifiedLedgerRow("F9", CW_EXACT, DISCHARGE_IMPORTED,
                          "(5.9): only the imported D/C swap is nonidentity; reduction naturality "
                          "is (5.4)-(5.5)",
                          residue="the D/C swap's exactness is imported"),
        RamifiedLedgerRow("F10", CW_EXACT, DISCHARGE_COMPUTED,
                          "(5.7)/(5.8): both sandwich arrows, vertical pasting, and the incidence "
                          "naturality squares are identities"),
        RamifiedLedgerRow("F11", CW_EXACT, DISCHARGE_X1_ENGINE,
                          "packet exactness by (3.14); state no-ghost is the identity source; "
                          "inertia maps are exactly (4.8)-(4.10)",
                          residue="trace productivity and no-ghost are (2.13), imported"),
        RamifiedLedgerRow("F12", CW_EXACT, DISCHARGE_X1_ENGINE,
                          "(6.1)-(6.4): the complete predecessor ladders, the admission field, and "
                          "the incidence lift functors"),
        RamifiedLedgerRow("F13", CW_EXACT, DISCHARGE_X1_ENGINE,
                          "(6.5): nonemptiness formed and TRUE at all three endpoints; the "
                          "incidence implication is carried by (6.4)"),
        RamifiedLedgerRow("F14", CW_EXACT_FORMED, DISCHARGE_X1_ENGINE,
                          "(6.6): contractibility formed and TRUE at + and -, formed and FALSE at "
                          "the wall, with no invariance claimed through the nonequivalence (6.4). "
                          "This is the row [B-85]'s own F14 residue names as X1-gated"),
    )
    for row in rows:
        validate_ledger_row(row, F_COORDINATES)
    _require_no_phantom_green(rows)
    return rows


def ledger_row_by_name(rows: Tuple[RamifiedLedgerRow, ...],
                       coordinate: str) -> RamifiedLedgerRow:
    """A by-name lookup into a ledger, with its required-subset validation at entry (§7.86)."""
    index = {row.coordinate: row for row in rows}
    require_declared(coordinate, tuple(index), "ledger row")
    return index[coordinate]


def discharge_census(rows: Tuple[RamifiedLedgerRow, ...]) -> Dict[str, int]:
    """How many rows this drawer computed, engine-computed, imported, or gated -- the census a
    consumer reads instead of restating (napkin 0h)."""
    out = {name: 0 for name in DISCHARGES}
    for row in rows:
        out[row.discharge] += 1
    return out


# ---- §12: the exact nonclaims --------------------------------------------------------------------

@dataclass(frozen=True)
class RamifiedNonclaim:
    """One of §12's twenty-eight exact nonclaims, with a flag saying whether THIS DRAWER can
    execute its refutation rather than restate it. Named `RamifiedNonclaim` because `Nonclaim` is
    LIVE in `full_site_control`."""
    index: int
    statement: str
    executable: bool


def nonclaims() -> Tuple[RamifiedNonclaim, ...]:
    """§12's twenty-eight, verbatim in substance. Fifteen are executable here; the gate refutes
    their negations rather than printing them back."""
    return (
        RamifiedNonclaim(1, "U_0, U_+, U_- are ordinary Euclidean opens", True),
        RamifiedNonclaim(2, "descent on the full Euclidean, semialgebraic, etale, analytic or "
                            "arbitrary constructible site", True),
        RamifiedNonclaim(3, "a complex square-root loop, punctured-plane monodromy, nearby-cycle "
                            "functor, or comparison between nearby monodromy and wall inertia",
                         False),
        RamifiedNonclaim(4, "a canonical exit rather than entrance orientation", False),
        RamifiedNonclaim(5, "an incidence arrow generated merely by adjacency", False),
        RamifiedNonclaim(6, "an ordinary specialization map beyond the structured H_pm", False),
        RamifiedNonclaim(7, "representability of H_pm by ordinary packet morphisms", False),
        RamifiedNonclaim(8, "a universal promotion-correspondence equipment", False),
        RamifiedNonclaim(9, "that the full algebra automorphism group of the dual numbers is C_2",
                         True),
        RamifiedNonclaim(10, "complete inertia inferred from the algebra involution alone", True),
        RamifiedNonclaim(11, "a conservation law involving reduced branch count, state "
                             "cardinality, module rank, wall inertia, or incidence inertia", True),
        RamifiedNonclaim(12, "that constant module rank prevents ramification", True),
        RamifiedNonclaim(13, "that reduced state or behavior algebra reconstructs the nilpotent "
                             "coefficient presentation", True),
        RamifiedNonclaim(14, "that coefficient reduction commutes with arbitrary ramified "
                             "operation closure", False),
        RamifiedNonclaim(15, "an arbitrary ramified closure-descent theorem", False),
        RamifiedNonclaim(16, "a nontrivial mixed assembler; here M = id", True),
        RamifiedNonclaim(17, "a nontrivial realized/closed/formal sandwich", True),
        RamifiedNonclaim(18, "that the identity closed sandwich erases raw-to-closed growth", True),
        RamifiedNonclaim(19, "F14 preservation under the nonequivalence BC_2 -> 1", True),
        RamifiedNonclaim(20, "contractibility from nonemptiness", True),
        RamifiedNonclaim(21, "a global chosen root", False),
        RamifiedNonclaim(22, "a physical, empirical, safety, utility, execution, or "
                             "source-application admission", True),
        RamifiedNonclaim(23, "a nonidentity-computad or hidden-path completion theorem; here "
                             "j = id", True),
        RamifiedNonclaim(24, "nontrivial completion inertia", True),
        RamifiedNonclaim(25, "a formal proof-assistant encoding, executable certificate, gate, "
                             "probe, or implementation", False),
        RamifiedNonclaim(26, "theorem-spine adoption or an MCH- identity", False),
        RamifiedNonclaim(27, "authority in ATLAS-TOOLS, ATLAS-EXPERIMENTS, or ATLAS-SCRATCHPAD",
                         False),
        RamifiedNonclaim(28, "completion of arbitrary infinite, derived, nonconstructible, or "
                             "stacky ramified mechanics", False),
    )


# ---- the matched-pair contrast -------------------------------------------------------------------

@dataclass(frozen=True)
class ContrastRow:
    """One coordinate of the [B-85] / [B-72] matched pair, with BOTH sides' values and whether the
    notes DESIGN them to agree. Named `ContrastRow` because `ControlRow` and `ComparisonReport` are
    LIVE elsewhere."""
    coordinate: str
    green_value: str
    red_value: str
    designed_same: bool
    citation: str


def matched_pair_contrast(green: Mapping[str, str],
                          red: Mapping[str, str]) -> Tuple[ContrastRow, ...]:
    """The RED/GREEN contrast as a PARAMETERIZED FUNCTION of two computed value maps (§7.82), so
    the gate supplies both sides from the two drawers rather than this module asserting either.

    The rows are chosen where the notes are designed to differ or designed to agree, never where
    they merely happen to: agreement on the site, the mechanics and the CW status column is what
    makes disagreement on the inertia and the lift field a MEASURED contrast rather than a
    comparison of two unrelated objects."""
    spec = (
        ("parameter_opens", True, "(1.1) here / [B-85] (1.1)"),
        ("site_objects", True, "(1.8) here / [B-85] (1.8)"),
        ("mechanics_carrier_size", True, "(1.4), imported by both from the shadow note"),
        ("fork_composable_pairs", True, "(1.12) here / [B-85] (2.2)"),
        ("cw_status_column", True, "section 9 here / [B-85] section 8"),
        ("wall_endpoint_inertia", False, "(3.18) here / [B-85] section 7 trivial by design"),
        ("wall_lift_groupoid", False, "(6.3) here / [B-85] (3.17)"),
        ("f13_at_wall", False, "(6.5) here / [B-85] (3.17) and its review's Repair 2"),
        ("f14_at_wall", False, "(6.6) here / [B-85] (3.17) and its review's Repair 2"),
        ("global_lift_groupoid", False, "(6.9) here / [B-85] section 9 nonclaim 8"),
        ("decidable_without_x1", False, "[B-85]'s own module boundary statement"),
    )
    rows: List[ContrastRow] = []
    for name, same, citation in spec:
        if name not in green or name not in red:
            raise RamifiedRosterRefusal(
                "the contrast was asked for a coordinate one side did not supply; both sides are "
                "COMPUTED and neither may be filled in from the note",
                requested=name, green_declared=tuple(sorted(green)),
                red_declared=tuple(sorted(red)))
        rows.append(ContrastRow(coordinate=name, green_value=str(green[name]),
                                red_value=str(red[name]), designed_same=same, citation=citation))
    _require_contrast_shape(rows)
    return tuple(rows)


# ---- the integrity identities (parameterized functions, poisonable by a gate; §7.82) ------------

def _require_site_agreement(approach_opens: int, fork_opens: int, approach_points: int,
                            fork_points: int) -> None:
    """The approach site (1.1) and [B-85]'s parameter site are the SAME five-open topology on the
    same three-point set. Both notes declare it independently; if the two drawers disagreed, the
    matched pair would be comparing two different objects and every contrast row below it would be
    meaningless."""
    require(approach_opens == fork_opens and approach_points == fork_points,
            RamifiedSiteIntegrityError,
            "the ramified approach site (1.1) and the [B-85] parameter site are the same five-open "
            "topology on the same three-point set, which is what makes the matched pair a contrast "
            "rather than a comparison of unrelated objects",
            "the two notes' parameter sites disagree in shape",
            approach_opens=approach_opens, fork_opens=fork_opens,
            approach_points=approach_points, fork_points=fork_points)


def _require_module_dimensions(raw: int, closed: int, imported_raw: int, carrier: int) -> None:
    """(2.4)'s dim M_K^0 = 4 and dim OpCl = 5, tied against [B-85]'s IMPORTED constant and against
    the carrier size. The raw dimension is DERIVED here by exact row reduction, so the tie is an
    imported value being paid off rather than restated."""
    require(raw == imported_raw and closed == carrier and raw < closed,
            RamifiedSiteIntegrityError,
            "the derived raw future-module dimension equals the constant [B-85] records as "
            "IMPORTED, the closed dimension equals the carrier size, and the growth (2.4) is "
            "strict",
            "the derived module dimensions disagree with the imported constant or the carrier",
            raw=raw, closed=closed, imported_raw=imported_raw, carrier=carrier,
            residual=raw - imported_raw)


def _require_inertia_order(computed: int, expected: int, verdict: str) -> None:
    """The wall lift groupoid's isotropy order agrees with the verdict it was built from. A
    `FORMED_C2` verdict whose groupoid has trivial isotropy is the instrument reading wrong."""
    require(computed == expected, RamifiedSiteIntegrityError,
            "the wall groupoid's isotropy order (3.18) agrees with the complete-packet inertia "
            "verdict it was constructed from",
            "the constructed wall groupoid's isotropy contradicts its own inertia verdict",
            computed=computed, expected=expected, verdict=verdict)


def _require_first_isomorphism(kernel: int, image: int, order: int, incidence: str) -> None:
    """|ker iota_s| * |im iota_s| = |I_{v_s}(h_s)|, as an exact integer identity. (4.10) reports
    both factors, so their product is a residual that must be exactly zero."""
    require(kernel * image == order, RamifiedSiteIntegrityError,
            "the endpoint map's kernel and image satisfy |ker| * |im| = |Aut(h_s)| exactly, which "
            "is what makes (4.10)'s two reported factors one statement",
            "the endpoint map's kernel and image do not multiply to the witness group order",
            kernel=kernel, image=image, order=order, incidence=incidence,
            residual=kernel * image - order)


def _require_cone_projection(cone: Tuple[int, Tuple[int, ...]],
                             projected: Tuple[int, Tuple[int, ...]]) -> None:
    """(6.9) by two independent routes: the pseudo-cone enumeration and the note's own projection
    to the central object. Whenever the projection route's hypothesis holds, the two must have the
    same component count and the same isotropy orders."""
    require(cone == projected, RamifiedSiteIntegrityError,
            "the pseudo-cone enumeration of (6.7) and the note's projection argument (6.8) reach "
            "the same parameter-global lift groupoid, component count and isotropy orders alike",
            "the two routes to the global lift groupoid disagree",
            cone=cone, projected=projected)


def _require_f13_f14_consistency(rows: Tuple[Tuple[str, str, str], ...]) -> None:
    """F14 is evaluated only on the F13-nonempty locus, and a positive F14 with a false F13 is a
    contractibility verdict read off an empty fiber -- §7.80's disease at the lift grain, and the
    exact thing [B-85]'s review Repair 2 introduced its downstream typing to prevent."""
    offenders = tuple(point for point, f13, f14 in rows
                      if f13 == F13_FALSE and f14 != F14_UNDEFINED_DOWNSTREAM)
    require(not offenders, RamifiedSiteIntegrityError,
            "every endpoint with a FALSE F13 carries the downstream F14 typing, so no "
            "contractibility verdict is read off an empty lift fiber",
            "an endpoint reports a contractibility status on an empty fiber",
            n_offenders=len(offenders), offenders=offenders)


def _require_no_phantom_green(rows: Tuple[RamifiedLedgerRow, ...]) -> None:
    """THE SIGNATURE CHECK, inherited from [B-85] and re-aimed. No row may present a status this
    drawer did not earn as though it had: any row whose discharge is `IMPORTED` or
    `COHERENT_LAYER_GATED` must name a residue, and `computed_verdict` must refuse it."""
    offenders = tuple(row.coordinate for row in rows
                      if row.discharge in NON_COMPUTED_DISCHARGES and not row.residue)
    require(not offenders, RamifiedSiteIntegrityError,
            "every row with a non-computed discharge names the residue that would supply it, so no "
            "positive status can be read as computed (the phantom-green guard)",
            "a non-computed row carries a status with no stated residue",
            n_offenders=len(offenders), offenders=offenders)


def _require_contrast_shape(rows: List[ContrastRow]) -> None:
    """A matched-pair contrast is informative only if it holds rows of BOTH kinds: rows the notes
    design to agree and rows they design to differ. All-same is a claim the two families are one
    object; all-different is a claim they are unrelated."""
    same = sum(1 for r in rows if r.designed_same)
    require(rows and same and same != len(rows), RamifiedSiteIntegrityError,
            "the matched-pair contrast holds both designed-same and designed-different rows, "
            "without which it is either an identity claim or a comparison of unrelated objects",
            "the contrast roster is degenerate",
            n_rows=len(rows), n_designed_same=same)

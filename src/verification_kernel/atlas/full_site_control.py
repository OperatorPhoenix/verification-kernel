"""atlas/full_site_control.py — the three-point fork full-site promotion control

(the s66 wave-2 translation of the MECHANICS development
`developments/THREE_POINT_FORK_FULL_SITE_PROMOTION_CONTROL.md`, digest 21b63301f64acf79, dated
2026-07-26, reviewed `PASS_AT_MATHEMATICAL_WORKING_DRAFT_SCOPE`
(`reviews/THREE_POINT_FORK_FULL_SITE_PROMOTION_CONTROL_REVIEW_2026-07-26.md`); charter
DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §8 row 85. The note is WORKING_DRAFT — its own §9
nonclaim 12 says "a construction packet, not ratified theorem-spine authority" — and the
`developments/` layer has no classification instrument at all (intake §2 M-A), so NOTHING here
carries adoption authority.)

WHAT THIS DRAWER IS: THE PROGRAM'S REFERENCE GREEN CONTROL. The intake row reads "first reviewed
actual full-site family CW0–CW8; 17 objects, everything hard trivial BY DESIGN; finite enumeration
only — no engine needed". The by-design triviality IS the point. A control whose sandwich, mixed
assembler, full-path extension, and inertia are all deliberately strict is the fixed reference
against which a NONTRIVIAL family's coordinates can be read as nontrivial. This module certifies
that family on its enumerable half, and the note is explicit (§8) about which parts are strict by
design and which carry real content:

    "The control is nontrivial in parameter descent, mechanics descent, operation closure, state
     refinement, coefficient support loss, and the proper admission filter. Its sandwich, mixed
     assembler, and inertia are deliberately strict controls."

THE STATUS/DISCHARGE SPLIT (this module's central design move; §7.74's typed-field principle at the
engine boundary, and §7.70's meet read one level down). Every CW and F row carries TWO fields that
must never merge:

  `status`     — what the NOTE claims for that coordinate (`EXACT`, `EXACT_FORMED`,
                 `UNDEFINED_DOWNSTREAM`, and the cross-wall note's typed failures).
  `discharge`  — HOW THIS DRAWER KNOWS IT: `COMPUTED` (enumerated here), `X1_ENGINE` (computed, and
                 the finite-groupoid engine is what computes it — the axis this drawer could not
                 have when it shipped, because the engine did not exist yet), `IMPORTED` (a theorem
                 cited from another note; recorded, never recomputed), `X1_GATED` (a verdict this
                 drawer still cannot reach), or `UNDEFINED_DOWNSTREAM`.

`X1_ENGINE` is a PROVENANCE AND NOT A GATE — the vocabulary is [B-72]'s, cited rather than coined,
so the two families' ledgers stay comparable row for row. Those rows are computed and DO yield a
verdict; what the label buys is that a reader can see which rows a sibling landing paid for, and
`discharge_census` reports it as its own column.

A positive status with an `X1_GATED` discharge is a PHANTOM GREEN, and `computed_verdict` refuses
it by type. This is §7.80's inhabitation discipline transposed to the engine boundary: a verdict
this drawer cannot compute must not be reported as one it did. The retype pass that paid F12, F14
and §7 did NOT relax that guard by one clause: CW8 is still gated, still names its residue, and
still refuses.

THE X1 BOUNDARY, DRAWN EXACTLY, AND NOW TWO THIRDS PAID (intake §1: "X1 … (+parts of B-85)"). When
this drawer shipped, the finite-groupoid engine was being built CONCURRENTLY by a sibling lane, so
the module named three gated coordinates and refused to import anything. THE ENGINE LANDED, and two
of the three sibling drawers built on it — `atlas/ramified_site.py` [B-72] and
`atlas/provenance_kan.py` [B-71] — carry exactly the machinery those coordinates were waiting for.
This module now IMPORTS AND CALLS them. The boundary as it stands today:

  * Theorem 6.1's STACK conclusion — `Sect : 𝔖^op → Gpd` (6.1) is groupoid-valued and (6.3) is a
    HOMOTOPY fiber product; the drawer computes (6.2)'s strict pushout of path categories, which is
    that theorem's horizontal input, and types the stack conclusion itself `X1_GATED`. STILL GATED,
    and gated on a DIFFERENT thing than the other two were: not the finite-groupoid engine (which
    exists) but the strict finite-functor / homotopy-fiber type above it, which no drawer ships.
    [B-72] reaches the same wall from the other side and names it `COHERENT_LAYER_GATED`, one step
    further out than this row's `X1_GATED`; the two names denote the same missing layer reached from
    two different distances, and neither is promoted here.
  * §7's inertia — Prop 7.1's automorphism groups and Prop 7.2's `Ext^h_j ≃ 1`. PAID, and now
    carried as TYPED ROWS (`inertia_ledger`) rather than as a sentence in this docstring, which is
    where a named debt goes to be forgotten. Prop 7.1's autoequivalence half is the isotropy of the
    lift groupoids, read by the engine; Prop 7.2 is [B-71]'s iso-comma model of `Ext^h`, CONSTRUCTED
    and read with `is_contractible`. See THE SIBLING DISCHARGES below.
  * the GROUPOID STRUCTURE of the lift fibers (3.17), as distinct from their cardinality. PAID: the
    two shapes this control uses are now built as actual finite groupoids and read by [B-72]'s
    `f13_status` / `f14_status` / `shape_verdict`, so F12 and F14 move from `COMPUTED` to
    `X1_ENGINE`.

And the reason row 85 was realizable BEFORE the engine, which is unchanged and is still the sharpest
statement of what this control is: **the only two lift-fiber shapes this control uses are ∅ and 1,
and those are exactly the two whose F13 nonemptiness and F14 contractibility are decidable by
CARDINALITY ALONE.** The moment a fiber is `BC₂` — the cross-wall note's own (10.5) counterexample —
contractibility stops being a count and the engine is required. That is what "everything hard
trivial BY DESIGN" means, stated as a boundary rather than as a mood. Its RED partner [B-72]
(`RAMIFIED_SQUARE_ROOT_FULL_SITE_PROMOTION_AND_INERTIA_CONTROL`, nontrivial complete-packet inertia
C₂, global lift groupoid BC₂) has since SHIPPED, and the measured form of the boundary is its
headline: BC₂ AND THE TERMINAL GROUPOID HAVE THE SAME NUMBER OF OBJECTS, so what separates them is
ISOTROPY and no cardinality could ever have done it.

THE SIBLING DISCHARGES (the wave-4 item-1 retype; "import and call, never copy"). What is borrowed,
from where, and where the authority stays:

  `atlas/groupoid.py`         X1 — `empty_groupoid`, `terminal_groupoid`, `deloop`, `cyclic_group`,
      `inertia_groups`. The two lift-fiber SHAPES become actual groupoids (`fiber_groupoid`), which
      is the whole enabling move: [B-72]'s readers take a groupoid, and a shape DESCRIPTOR is a
      string. Imported at module scope; no cycle.
  `atlas/provenance_kan.py`   [B-71] — `restriction_functor`, `extension_groupoid`,
      `extension_status`, `classify_extension`. Prop 7.2's `Ext^h_j(𝔓|_𝔠) ≃ 1` is CONSTRUCTED as the
      iso-comma model (4.4)-(4.7) and read, not restated. Imported at module scope; no cycle.
  `atlas/ramified_site.py`    [B-72] — `f13_status`, `f14_status`, `shape_verdict`. Imported
      FUNCTION-LOCALLY, and the deferral is forced, not stylistic: `ramified_site` imports THIS
      module at ITS top level (it declares the same site and the same mechanics, and declaring them
      twice would make the RED/GREEN pairing an assertion instead of a computation), so a top-level
      back-import here is a genuine cycle. The one import site says so in place.

THE BORROWED-GUARD RULING, held. A guard on an imported object raises THAT object's registered code,
not one of this module's: feed `full_path_extension_fiber` an assignment outside its declared
groupoid and `PROVENANCE_KAN_BOUNDARY_OBJECT` fires, because the guard belongs to the declaration it
validates and the authority stays with the owning module. The gate demonstrates that firing rather
than describing it.

THE DECLARED REDUCT (§7.69's instantiation-clause discipline). The note works with an imported
complete packet family, an imported typed-history object H_S, groupoid-valued sections, and
homotopy limits:

  "The finite enumeration half of Theorem 8.1 — the two five-open sites (1.1)/(1.5), their
   seventeen-object product site (1.7)/(1.8) with the covers (1.9)/(1.10), the three-object exit
   fork (2.2), the state row S×K (3.3), the maximal-record classification of Proposition 3.1 for
   the displayed deterministic three-cycle with typed termination and refusal, the mechanics
   gluing (3.11), the admission filter (3.16), the lift-fiber CARDINALITIES (3.17), the strict
   pushout (6.2), and the CW0–CW8 / F0–F14 rosters as typed ledgers — is a finite exact
   computation over declared finite sets, independent of the imported packet theorems and of any
   groupoid, homotopy-limit, or 2-descent engine."

NO statement in the note licenses that separation; the clause is DECLARED here and OWED upstream.

THE LAWS IMPLEMENTED (each cites the note's own numbering):

  (1.1)/(1.2)   the five selected parameter opens on the fork X_Ω = {I_Ω, I_+, I_-}, with
                U_+ ∩ U_- = U_0 — the intersection the generating cover (1.3) FORCES.
  (1.4)/(1.5)   the five selected mechanics opens on K = L ⊔ O ⊔ J, |L| = 3, |O| = |J| = 1.
  (1.7)/(1.8)   𝔖 = O_X × O_K with every empty-coordinate pair identified to ONE initial object:
                1 + 4·4 = 17 objects, and the minimality argument of §1.3.
  (1.9)/(1.10)  the two generating cover families, their pullbacks (each identity-containing, so
                §1.1's "the only nontrivial generator" is a computation, not an assertion).
  (2.2)/(2.3)   the exit-oriented fork P: three objects, two nonidentity arrows v_± : I_± → I_Ω,
                NO composable pair of nonidentity arrows, and the contravariant specialization
                direction (2.4).
  (3.3)         Y^form_S = S × K and dim k^{S×K} = 5|S|.
  (3.5)/(3.6)   the productive live traces ω_{s,i}(n) = (s, x_{i+n mod 3}) and the two typed
                nonlive records θ_{s,o} (TERMINATION), θ_{s,r} (REFUSAL).
  Prop 3.1      the maximal-record classification and the trivial complete-prefix kernel —
                "an explicit periodic calculation … NOT inferred from finite-word descent".
  (3.11)        the mechanics gluing across {L∪O, L∪J} with overlap L.
  (3.12)/(3.13) the identity R/C/F sandwich, WITHOUT erasing the imported strict growth
                dim F^0_S = 4|S| < 5|S| (§9 nonclaim 4).
  (3.16)/(3.17) the admission filter Adm_Γ(R_S) ⟺ S ⊆ Γ with Γ = {+}, and the lift-fiber
                cardinalities L_Ω = ∅, L_+ = 1, L_- = ∅.
  (6.2)         the strict pushout P|_{X_Ω} = P|_{U_+} ∪_{P|_{U_0}} P|_{U_-}.
  §4 / §8       the F0–F14 and CW0–CW8 rosters as typed ledgers, with the cross-wall note's own
                declared failure vocabulary (`UNFORMED(STRATIFIED_BASE)`, … ,
                `FORMED_PRESTACK_NOT_STACK`) and its ladder law: "A later gate is undefined
                downstream when an earlier required gate is unformed. A formed defect is not
                relabeled `UNFORMED`."
  §9            the twelve exact nonclaims as a typed roster, seven of them EXECUTABLE — the gate
                refutes their negations rather than restating them in prose.

DISPOSITION DISCIPLINE (§7.72's ladder, kept separate by construction):
  SEMANTIC   — the CW/F statuses, the discharge provenances, the lift-fiber shapes, the (10.4)
               directional-implication classes. Values in this drawer's own codomain, from
               declared constant tuples, in frozen dataclasses. Never exceptions.
  EPISTEMIC  — `X1_GATED` and `UNDEFINED_DOWNSTREAM`: "this is not known HERE" and "this is not
               evaluated because an upstream coordinate is not formed". Both values, never
               defaults, and neither is ever promoted to a positive verdict.
  META-LEVEL — malformed presentations decline through the exception channel as typed
               `AtlasRefusal` leaves with registered `FULL_SITE_*` codes.
  INTEGRITY  — five theorem identities about THIS drawer's own output raise
               `FullSiteIntegrityError`, a RuntimeError outside the ValueError tree.

Exact arithmetic only: ints, tuples, frozensets. No floats. Every guard is an EXPLICIT raise and a
PARAMETERIZED FUNCTION of its inputs (§7.82); nothing rides `assert`, so the taxonomy is identical
under `python -O`. Exception messages are ASCII; Unicode mathematics stays in docstrings.

INDEPENDENT EVIDENCE. The note's review of record was read for its printed controls — in
particular Repair 2's explicit endpoint ledger (I_Ω / I_+ / I_- against F13 / F14), which this
module recomputes from (3.16)/(3.17) rather than transcribing. Per the §2 M-C rule the verdict was
taken from the LAST SUPERSEDING SECTION ("Final disposition"), which confirms both local repairs
landed and agrees with the front matter — no stale-header trap on this note.

HOMONYMS SWEPT BEFORE NAMING (§7.71's instrument). FOUR live class-name collisions were avoided:
`CarrierRefusal` is live in FOUR drawers already (`pair_ideals`, `realized_image`, `safety_kernel`,
`finite_separation` — four distinct codes, one name), so this module's is
`MechanicsCarrierRefusal`; `AdmissionRefusal` is live at `admission/schema.py:430`, so this
module's is `AdmissionFilterRefusal`; `LadderRefusal` and `EmptyFamilyRefusal` are both live in
`normal_forms.py`, so this module's are `CoordinateRosterRefusal` and `EmptyControlRefusal`.
`site`, `cover`, `stratum`, and `section` are all used here in the note's senses only.

NONCLAIMS (the note's §9, restated as executable scope). This module does NOT claim: any descent
theorem for the full powerset topology or an arbitrary external site (§9.2 — only the seventeen
selected rectangular opens); that Proposition 3.1 promotes finite histories to maximal traces in
any family other than the displayed three-cycle (§9.3); a nontrivial horizon/growth assembly
theorem (§9.5); cross-wall invariance of lift existence or canonicity (§9.7); any C₂ ramification
inertia or nearby-monodromy comparison (§9.9 — that is [B-72], which has since SHIPPED; this module
now calls three of its readers and claims NONE of its results, and the gate exhibits the separation
by computing trivial inertia on this control's own fibers beside C₂ on the wall's); a density,
pseudo-Kan, or hidden-path completion theorem (§9.10 — the drawer now EXECUTES the first half of
that nonclaim, that (7.2)'s contractibility uses j = id, by computing the extension fiber over a
NON-identity restriction and finding it noncontractible; the second half, that no completion
theorem is proved, stays a scope refusal and is not executed); and — §9.11, the one that matters
most for a toolbox — "No physical,
empirical, application, safety, utility, execution, or adoption claim is made." Admission here is
exactly the mathematical Γ = {+} filter and means nothing else. It also does not reprove the
imported packet, closure, or descent theorems (the note's own header scope line).
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Tuple

from .groupoid import (
    FiniteGroup, FiniteGroupoid, cyclic_group, deloop, discrete_groupoid, empty_groupoid,
    inertia_groups, terminal_groupoid,
)
from .provenance_kan import (
    EXT_COHERENTLY_FORCED, ExtensionClassification, classify_extension, extension_groupoid,
    extension_status, restriction_functor, terminal_bc2_plant,
)
from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# `atlas/ramified_site.py` [B-72] is imported FUNCTION-LOCALLY, inside `x1_fiber_reading` alone, and
# the deferral is forced rather than stylistic: that module imports THIS one at its top level (it
# reuses this drawer's site, fork and mechanics carrier rather than redeclaring them, so that the
# RED/GREEN pairing is a computation and not an assertion), and a top-level back-import here would
# be a genuine cycle. `groupoid` and `provenance_kan` import neither, so they enter at module scope
# above, and the asymmetry is the import graph's shape rather than a preference.

# ---- the SEMANTIC rung: values in this drawer's codomain, never exceptions ----------------------

# The CW ladder's declared statuses. The four failure forms are the cross-wall note's OWN
# vocabulary (`CONSTRUCTIBLE_CROSS_WALL_PROMOTION_CORRESPONDENCES_AND_INERTIA.md` §12), not coined
# here; `EXACT` and `EXACT_FORMED` are the note's discharge labels in its §8 table.
CW_EXACT = "EXACT"
CW_EXACT_FORMED = "EXACT_FORMED"
CW_UNFORMED = "UNFORMED"
CW_FORMED_DEFECT = "FORMED_DEFECT"
CW_PRESTACK_NOT_STACK = "FORMED_PRESTACK_NOT_STACK"
CW_UNDEFINED_DOWNSTREAM = "UNDEFINED_DOWNSTREAM"
CW_STATUSES: Tuple[str, ...] = (
    CW_EXACT, CW_EXACT_FORMED, CW_UNFORMED, CW_FORMED_DEFECT, CW_PRESTACK_NOT_STACK,
    CW_UNDEFINED_DOWNSTREAM,
)

# The nine CW clauses, in ladder order, with the UNFORMED reason each declares (§12's table). This
# is a DECLARED ROSTER and every by-name lookup below validates against it (§7.86).
CW_CLAUSES: Tuple[str, ...] = ("CW0", "CW1", "CW2", "CW3", "CW4", "CW5", "CW6", "CW7", "CW8")
CW_UNFORMED_REASONS: Mapping[str, str] = {
    "CW0": "STRATIFIED_BASE",
    "CW1": "STRATUM_TRANSPORT",
    "CW2": "CROSS_WALL_LANDING",
    "CW3": "INCIDENCE_FIELD",
    "CW4": "INCIDENCE_COMPOSITION",
    "CW5": "CROSS_WALL_EXCHANGE",
    "CW6": "CROSS_WALL_COHERENCE",
    "CW7": "ACTUAL_FAMILY_RECOGNITION",
    "CW8": "PRESTACK_NOT_STACK",
}

# The fifteen F coordinates (the cross-wall note §3.1's incidence roster).
F_COORDINATES: Tuple[str, ...] = tuple(f"F{i}" for i in range(15))

# THE DISCHARGE PROVENANCE — this drawer's own honesty axis, NOT a coordinate of the note. It
# records HOW a status is known here, which is a different question from WHAT the status is.
DISCHARGE_COMPUTED = "COMPUTED"                  # enumerated by this drawer, from declared sets
DISCHARGE_X1_ENGINE = "X1_ENGINE"                # computed, BY the finite-groupoid engine
DISCHARGE_IMPORTED = "IMPORTED"                  # a theorem cited from another note; not recomputed
DISCHARGE_X1_GATED = "X1_GATED"                  # a verdict this drawer still cannot reach
DISCHARGE_DOWNSTREAM = "UNDEFINED_DOWNSTREAM"    # an upstream coordinate is not formed
DISCHARGES: Tuple[str, ...] = (
    DISCHARGE_COMPUTED, DISCHARGE_X1_ENGINE, DISCHARGE_IMPORTED, DISCHARGE_X1_GATED,
    DISCHARGE_DOWNSTREAM,
)
# The discharges that may NOT carry a positive verdict out of this drawer.
NON_COMPUTED_DISCHARGES: FrozenSet[str] = frozenset({DISCHARGE_X1_GATED, DISCHARGE_DOWNSTREAM})
# The discharges that ARE computations. `X1_ENGINE` sits here and not above: it is a PROVENANCE, not
# a gate ([B-72]'s ruling, whose vocabulary this is). The census a consumer reads to see which rows
# a sibling landing bought is `discharge_census`, never a restatement of these counts (napkin 0h).
COMPUTED_DISCHARGES: FrozenSet[str] = frozenset({DISCHARGE_COMPUTED, DISCHARGE_X1_ENGINE})

# §7's two propositions, as a THIRD declared roster beside CW and F. They are not CW or F
# coordinates — the note carries them as free-standing propositions — but they were this module's
# longest-lived named debt, and a debt named only in a module docstring is a debt on its way to
# being forgotten. Typed as rows, they are censused, validated, and refused like every other row.
INERTIA_P71 = "P7.1"
INERTIA_P72 = "P7.2"
INERTIA_COORDINATES: Tuple[str, ...] = (INERTIA_P71, INERTIA_P72)

# The three maximal-record kinds (3.5)/(3.6). TERMINATION and REFUSAL are DISTINCT typed outcomes;
# §9's whole point is that they are not aliases, and neither is a live trace.
RECORD_PRODUCTIVE = "PRODUCTIVE"
RECORD_TERMINATION = "TERMINATION"
RECORD_REFUSAL = "REFUSAL"
RECORD_KINDS: Tuple[str, ...] = (RECORD_PRODUCTIVE, RECORD_TERMINATION, RECORD_REFUSAL)

# The lift-fiber shapes this control uses, and the one it cannot decide. EMPTY and TERMINAL are
# exactly the two shapes whose F13/F14 statuses are decidable by cardinality; anything else needs
# the groupoid engine (the cross-wall note's (10.5) BC_2 is the canonical witness).
FIBER_EMPTY = "EMPTY"
FIBER_TERMINAL = "TERMINAL"
FIBER_X1_REQUIRED = "X1_REQUIRED"
FIBER_SHAPES: Tuple[str, ...] = (FIBER_EMPTY, FIBER_TERMINAL, FIBER_X1_REQUIRED)

# The cross-wall note's (10.4) directional ledger: what a lift comparison of each class implies.
COMPARISON_CORRESPONDENCE = "CORRESPONDENCE"
COMPARISON_FUNCTOR = "FUNCTOR"
COMPARISON_EQUIVALENCE = "EQUIVALENCE"
COMPARISON_CLASSES: Tuple[str, ...] = (
    COMPARISON_CORRESPONDENCE, COMPARISON_FUNCTOR, COMPARISON_EQUIVALENCE,
)
IMPLICATION_NONE = "NO_AUTOMATIC_IMPLICATION"
IMPLICATION_DIRECTIONAL = "SOURCE_IMPLIES_TARGET"
IMPLICATION_BOTH = "PRESERVED_AND_REFLECTED"
IMPLICATIONS: Tuple[str, ...] = (IMPLICATION_NONE, IMPLICATION_DIRECTIONAL, IMPLICATION_BOTH)

# The F13/F14 endpoint statuses (the review's Repair-2 ledger vocabulary, verbatim).
F13_NONEMPTY = "TRUE / NONEMPTY"
F13_EMPTY = "FALSE / EMPTY"
F14_CONTRACTIBLE = "TRUE / CONTRACTIBLE"
F14_DOWNSTREAM = "UNDEFINED_DOWNSTREAM(F13)"

# The imported constants this drawer records and never recomputes. Each names its source note.
IMPORTED_RAW_MODULE_DIMENSION_PER_SHEET = 4      # dim F^0_S = 4|S| (imported strict growth)
IMPORTED_SOURCE_NOTE = "COMPLETE_PACKET_SHADOW_EXHAUSTIVENESS_AND_CLOSURE_DESCENT_EXCHANGE.md"


# ---- the META-LEVEL rung: malformed presentations, declined -------------------------------------

class EmptyControlRefusal(EmptyPresentationRefusal):
    """Nothing was declared: an empty point set, an empty selected-open roster, an empty mechanics
    carrier, an empty sheet roster Ω, or an empty stratum roster.

    Named `EmptyControlRefusal` and not `EmptyFamilyRefusal` because the latter is LIVE in
    `normal_forms.py` (§7.71's register principle at the class-name grain). Every count this drawer
    reports — 5, 5, 17, 16, 3, 2, 5|S| — is a cardinality of a declared roster, and on an empty
    roster each collapses to a number that says nothing while still typechecking (§7.80)."""
    code = "FULL_SITE_EMPTY_PRESENTATION"


class TopologyRefusal(AtlasRefusal):
    """A declared finite topology is not one: it omits the empty set or the whole space, holds an
    "open" that is not a subset of the declared points, or — the load-bearing case — is NOT CLOSED
    under the intersections its own generating cover forces.

    §1.3's minimality argument is exactly this: "pullback forces U_0 and L". A roster
    {∅, U_+, U_-, X_Ω} that omits U_0 is not a site on which (1.9) has pullbacks, and every descent
    statement below reads those pullbacks."""
    code = "FULL_SITE_TOPOLOGY"


class SiteShapeRefusal(AtlasRefusal):
    """The product site 𝔖 (1.7) is malformed: a requested object is not a selected rectangular
    open, a cover family does not cover its target, or the empty-coordinate identification was not
    performed.

    That last one is §7.83's cardinality-consuming site in this drawer. (1.8) is 1 + 4·4 = 17
    ONLY because "every pair having an empty coordinate [is] identified with one initial object";
    without the identification the same construction gives 25, and every per-object claim below —
    §6.1's "defined on all seventeen site objects" recognition in particular — silently ranges over
    eight phantom objects."""
    code = "FULL_SITE_SITE_SHAPE"


class ForkShapeRefusal(AtlasRefusal):
    """The stratified-path category P (2.2) is not the declared exit-oriented fork: an arrow with
    the wrong orientation, a composable pair of nonidentity arrows, or a nonidentity 2-cell.

    Both matter and for different reasons. The ORIENTATION is what makes the specialization (2.4)
    contravariant, `Sp_{v_±} : Prom_Ω → Prom_{±}`, which the CW theorem requires. The ABSENCE of
    composable nonidentity pairs is CW4's whole discharge: §5 says "since P has no composable pair
    of nonidentity arrows, there is no undeclared two-step cross-wall compositor, triangle,
    pentagon, or higher path critical pair" — plant one and CW4 is no longer discharged by
    enumeration, it is owed a proof."""
    code = "FULL_SITE_FORK_SHAPE"


class MechanicsCarrierRefusal(AtlasRefusal):
    """The mechanics carrier K (1.4) is malformed: L, O and J are not pairwise disjoint, L is not
    the declared three-element live part, or a named state lies outside K.

    Named `MechanicsCarrierRefusal` because `CarrierRefusal` is LIVE in FOUR drawers already
    (`pair_ideals`, `realized_image`, `safety_kernel`, `finite_separation`) — four distinct
    registered codes under one class name. The register cures the CODE grain; the class-name grain
    is uncured, and this module declines to be the fifth."""
    code = "FULL_SITE_CARRIER"


class AdmissionFilterRefusal(AtlasRefusal):
    """The admission filter Γ (3.16) is not a PROPER filter on the declared sheet roster: empty,
    or the whole roster, or holding a sheet the roster never declared.

    §8's closing sentence lists "the proper admission filter" among the things this control is
    NONTRIVIAL in, and it is right: with Γ = Ω every fiber is admitted and (3.17) becomes
    (1, 1, 1); with Γ = ∅ every fiber is empty and it becomes (0, 0, 0). Either way F13 is constant
    across the fork and the control stops testing anything — §7.83's guard at the count that
    selects the route. Named `AdmissionFilterRefusal`; `AdmissionRefusal` is live at
    `admission/schema.py:430`."""
    code = "FULL_SITE_ADMISSION"


class X1RequiredRefusal(AtlasRefusal):
    """A verdict was asked for and the object needed to compute it is not present. Two cases, and
    the retype pass sharpened the difference between them rather than erasing it:

      (a) A coordinate whose discharge is still `X1_GATED` — CW8, whose conclusion is a STACK
          statement about a groupoid-valued pseudofunctor (6.1) with a HOMOTOPY fiber product (6.3).
          The finite-groupoid engine has landed and this module now calls it, so the missing thing
          is no longer the engine: it is the strict finite-functor / homotopy-fiber type ABOVE the
          engine, which no drawer ships. The class kept its name and its code because the refusal is
          the same refusal; what changed is which layer it points at.
      (b) A `LiftFiber` whose shape is `X1_REQUIRED` was asked to decide F13 or F14 from the SHAPE
          ALONE. `X1_REQUIRED` is a descriptor string meaning "not one of the two shapes a count
          decides", and a string carries no groupoid — so there is nothing for the engine to read.
          The route that works is `x1_fiber_reading(fiber, witness=<the groupoid>)`, which hands an
          actual finite groupoid to [B-72]'s readers; the refusal names it.

    THIS IS STILL THE PHANTOM-GREEN GUARD, and paying two of the three gated coordinates did not
    weaken it by one clause. The note's §8 table reports `EXACT` at CW8 and that status is faithfully
    recorded — but the STATUS is what the note claims and the DISCHARGE is how this drawer knows it.
    The drawer computes (6.2)'s strict pushout, that theorem's horizontal input, and refuses the
    conclusion."""
    code = "FULL_SITE_X1_REQUIRED"


class CoordinateRosterRefusal(AtlasRefusal):
    """A by-name lookup named a coordinate or status outside its declared roster: a CW clause not in
    `CW_CLAUSES`, an F coordinate not in `F_COORDINATES`, a status not in `CW_STATUSES`, or a
    discharge not in `DISCHARGES`.

    §7.86's rule, and this drawer is exactly its shape: the CW/F rosters come from a DIFFERENT
    upstream note than the one being translated, so a `[name]` index into them is a cross-note
    contract. The consumer declares its required subset as a constant and validates membership at
    entry. Named `CoordinateRosterRefusal`; `LadderRefusal` is live in `normal_forms.py`."""
    code = "FULL_SITE_COORDINATE_ROSTER"


class ImportedClaimRefusal(AtlasRefusal):
    """An `IMPORTED` row was asked to be recomputed, or an imported constant was consumed without
    its source citation.

    The note's own header draws this line — "This note adds declarations and elementary finite
    proofs around an already proved packet family. It does not reprove that family's packet,
    closure, or descent theorems" — and the drawer holds it. `dim F^0_S = 4|S|` is an imported
    value; the drawer records it with its source and computes only the CONSEQUENCE (§9 nonclaim 4's
    strict inequality), never the value."""
    code = "FULL_SITE_IMPORTED_CLAIM"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime ---------------

class FullSiteIntegrityError(AtlasIntegrityError):
    """A theorem identity about THIS drawer's own output failed on well-formed input (§7.75): the
    site cardinality computed two ways disagrees; the mechanics gluing (3.11) disagrees with direct
    enumeration; the pushout (6.2) disagrees with direct restriction; the CW ladder's own
    downstream-typing law is violated; or a row carries a positive status with a non-computed
    discharge (the phantom green). The residual is the verification, so a breach is the instrument
    reading wrong."""
    code = "FULL_SITE_INTEGRITY"


# ---- §1: the two finite sites -------------------------------------------------------------------

@dataclass(frozen=True)
class FiniteTopology:
    """A finite selected-open roster with its generating cover of the whole space.

      points      the underlying finite point set
      opens       the selected opens, in declaration order, including ∅ and the whole space
      generator   the covering family of the whole space (1.3)/(1.6), or () for none

    "Selected" is load-bearing: §9 nonclaim 2 says "No descent theorem for the full powerset
    topology or an arbitrary external site is asserted", so this object carries the DECLARED roster
    and never silently completes it."""
    points: Tuple[Any, ...]
    opens: Tuple[FrozenSet[Any], ...]
    generator: Tuple[FrozenSet[Any], ...]

    def whole(self) -> FrozenSet[Any]:
        return frozenset(self.points)

    def proper_opens(self) -> Tuple[FrozenSet[Any], ...]:
        whole = self.whole()
        return tuple(u for u in self.opens if u and u != whole)

    def has_nontrivial_cover(self) -> bool:
        """Is there a cover of the whole space by PROPER opens?

        §9 nonclaim 1's exact test: "A two-point Sierpiński wall cannot replace (0.1): every cover
        of its whole space contains the whole space, so it has no nontrivial parameter descent
        test." On the fork this is True (U_+ ∪ U_- = X_Ω, neither is X_Ω); on Sierpiński it is
        False, and the control would test nothing."""
        union: FrozenSet[Any] = frozenset()
        for u in self.proper_opens():
            union = union | u
        return union == self.whole()

    def forced_intersections(self) -> FrozenSet[FrozenSet[Any]]:
        """The pairwise intersections the generating cover forces to be open — §1.3's "pullback
        forces U_0 and L", computed rather than asserted."""
        out = set()
        for i, left in enumerate(self.generator):
            for right in self.generator[i + 1:]:
                out.add(left & right)
        return frozenset(out)


def validate_topology(topology: FiniteTopology, role: str) -> None:
    """A declared finite topology is closed under finite intersection and union, contains ∅ and the
    whole space, and contains every intersection its generating cover forces."""
    if not topology.points:
        raise EmptyControlRefusal(
            f"the declared {role} point set is empty; every cover, intersection and descent test "
            "below is quantified over its points", role=role, size=0)
    if not topology.opens:
        raise EmptyControlRefusal(f"the declared {role} open roster is empty", role=role, size=0)
    whole = topology.whole()
    selected = set(topology.opens)
    for u in topology.opens:
        if not u <= whole:
            raise TopologyRefusal(f"a declared {role} open is not a subset of the point set",
                                  role=role, size=len(u))
    if frozenset() not in selected:
        raise TopologyRefusal(f"the declared {role} roster omits the empty open", role=role)
    if whole not in selected:
        raise TopologyRefusal(f"the declared {role} roster omits the whole space", role=role)
    if len(selected) != len(topology.opens):
        raise TopologyRefusal(f"the declared {role} roster repeats an open", role=role,
                              n_declared=len(topology.opens))
    for i, left in enumerate(topology.opens):
        for right in topology.opens[i:]:
            if (left & right) not in selected:
                raise TopologyRefusal(
                    f"the declared {role} roster is not closed under intersection",
                    role=role, left_size=len(left), right_size=len(right))
            if (left | right) not in selected:
                raise TopologyRefusal(
                    f"the declared {role} roster is not closed under union",
                    role=role, left_size=len(left), right_size=len(right))
    for u in topology.generator:
        if u not in selected:
            raise TopologyRefusal(
                f"a {role} generating cover member is not a selected open", role=role,
                size=len(u))
    if topology.generator:
        union: FrozenSet[Any] = frozenset()
        for u in topology.generator:
            union = union | u
        if union != whole:
            raise TopologyRefusal(
                f"the declared {role} generating family does not cover the whole space",
                role=role, covered=len(union), total=len(whole))
        for forced in topology.forced_intersections():
            if forced not in selected:
                raise TopologyRefusal(
                    f"the declared {role} roster omits an intersection its own generating cover "
                    "forces; section 1.3's minimality argument reads exactly these pullbacks",
                    role=role, forced_size=len(forced))


I_OMEGA, I_PLUS, I_MINUS = "I_Omega", "I_plus", "I_minus"
SHEET_PLUS, SHEET_MINUS = "+", "-"


def parameter_site() -> FiniteTopology:
    """The five selected opens (1.1) on the three-point fork (0.1), with the sole nontrivial
    generating cover (1.3) {U_+ → X_Ω, U_- → X_Ω} whose pullback forces U_0 (1.2)."""
    u_plus = frozenset({I_OMEGA, I_PLUS})
    u_minus = frozenset({I_OMEGA, I_MINUS})
    u_zero = u_plus & u_minus
    whole = frozenset({I_OMEGA, I_PLUS, I_MINUS})
    topology = FiniteTopology(
        points=(I_OMEGA, I_PLUS, I_MINUS),
        opens=(frozenset(), u_zero, u_plus, u_minus, whole),
        generator=(u_plus, u_minus))
    validate_topology(topology, "parameter")
    return topology


def sierpinski_site() -> FiniteTopology:
    """The two-point Sierpiński wall of §9 nonclaim 1 — the family the fork CANNOT be replaced by.

    Built here so the gate can EXECUTE the nonclaim rather than restate it: its only proper
    nonempty open is the generic point, so no family of proper opens covers it and
    `has_nontrivial_cover` is False."""
    generic = frozenset({"a"})
    whole = frozenset({"a", "b"})
    topology = FiniteTopology(points=("a", "b"), opens=(frozenset(), generic, whole),
                              generator=(whole,))
    validate_topology(topology, "sierpinski")
    return topology


@dataclass(frozen=True)
class MechanicsCarrier:
    """K = L ⊔ O ⊔ J (1.4): the live three-cycle L, the terminating part O, the refusing part J."""
    live: Tuple[Any, ...]
    terminating: Tuple[Any, ...]
    refusing: Tuple[Any, ...]

    def states(self) -> Tuple[Any, ...]:
        return self.live + self.terminating + self.refusing

    def size(self) -> int:
        return len(self.states())


def validate_carrier(carrier: MechanicsCarrier) -> None:
    """(1.4)'s three parts are nonempty and PAIRWISE DISJOINT, and L is the declared three-cycle."""
    parts = (("live", carrier.live), ("terminating", carrier.terminating),
             ("refusing", carrier.refusing))
    for name, part in parts:
        if not part:
            raise EmptyControlRefusal(
                f"the declared {name} part of K is empty; (1.4) declares K = L (disjoint) O "
                "(disjoint) J with all three inhabited, and the maximal-record census counts one "
                "typed nonlive record per sheet per nonlive part", part=name, size=0)
    seen: Dict[Any, str] = {}
    for name, part in parts:
        for state in part:
            if state in seen:
                raise MechanicsCarrierRefusal(
                    "the declared parts of K are not pairwise disjoint; (1.4) is a DISJOINT union "
                    "and section 3.3 reads o in Z and r in Z as independent membership tests",
                    state=state, parts=(seen[state], name))
            seen[state] = name
    if len(carrier.live) != 3:
        raise MechanicsCarrierRefusal(
            "the live part L is not the declared three-element cycle; Proposition 3.1 is an "
            "explicit periodic calculation for Z/3Z and section 9 nonclaim 3 says it does not "
            "promote finite histories to maximal traces in any other family",
            n_live=len(carrier.live))


def default_carrier() -> MechanicsCarrier:
    """L = {x_0, x_1, x_2}, O = {o}, J = {r} (1.4)."""
    carrier = MechanicsCarrier(live=("x0", "x1", "x2"), terminating=("o",), refusing=("r",))
    validate_carrier(carrier)
    return carrier


def mechanics_site(carrier: Optional[MechanicsCarrier] = None) -> FiniteTopology:
    """The five selected opens (1.5) on K, with the sole generator (1.6) {L∪O, L∪J} → K whose
    overlap is L — "precisely the two-chart cover used in the imported Theorems 7.1--7.2"."""
    carrier = carrier if carrier is not None else default_carrier()
    validate_carrier(carrier)
    live = frozenset(carrier.live)
    with_o = live | frozenset(carrier.terminating)
    with_j = live | frozenset(carrier.refusing)
    whole = frozenset(carrier.states())
    topology = FiniteTopology(points=carrier.states(),
                              opens=(frozenset(), live, with_o, with_j, whole),
                              generator=(with_o, with_j))
    validate_topology(topology, "mechanics")
    return topology


# ---- §1.3: the full selected product site -------------------------------------------------------

INITIAL_OBJECT = ("EMPTY", "EMPTY")


@dataclass(frozen=True)
class ProductSite:
    """𝔖 = O_X × O_K (1.7), "with every pair having an empty coordinate identified with one initial
    object". By (1.8) that leaves 1 + 4·4 = 17 objects."""
    parameter: FiniteTopology
    mechanics: FiniteTopology

    def objects(self) -> Tuple[Tuple[Any, ...], ...]:
        """The seventeen selected rectangular opens, the initial object first.

        Objects are keyed by (frozen parameter open, frozen mechanics open); every pair with an
        empty coordinate collapses to `INITIAL_OBJECT`. That collapse is the whole of (1.8) — see
        `SiteShapeRefusal` for why skipping it is a phantom-object defect, not a rounding."""
        out: List[Tuple[Any, ...]] = [INITIAL_OBJECT]
        for v in self.parameter.opens:
            if not v:
                continue
            for z in self.mechanics.opens:
                if not z:
                    continue
                out.append((v, z))
        return tuple(out)

    def nonempty_products(self) -> int:
        """The sixteen nonempty products §1.3's minimality argument names."""
        return len(self.parameter.proper_opens() + (self.parameter.whole(),)) * \
            len(self.mechanics.proper_opens() + (self.mechanics.whole(),))

    def closed_form_cardinality(self) -> int:
        """(1.8) as written: 1 + 4·4."""
        n_parameter = sum(1 for u in self.parameter.opens if u)
        n_mechanics = sum(1 for u in self.mechanics.opens if u)
        return 1 + n_parameter * n_mechanics

    def parameter_covers(self) -> Tuple[Tuple[Tuple[Any, ...], ...], ...]:
        """(1.9): {(U_+,Z),(U_-,Z)} → (X_Ω,Z) for every nonempty Z ∈ O_K."""
        whole = self.parameter.whole()
        return tuple(
            ((whole, z), tuple((u, z) for u in self.parameter.generator))
            for z in self.mechanics.opens if z)

    def mechanics_covers(self) -> Tuple[Tuple[Tuple[Any, ...], ...], ...]:
        """(1.10): {(V,L∪O),(V,L∪J)} → (V,K) for every nonempty V ∈ O_X."""
        whole = self.mechanics.whole()
        return tuple(
            ((v, whole), tuple((v, z) for z in self.mechanics.generator))
            for v in self.parameter.opens if v)

    def pullback(self, left: Tuple[Any, ...], right: Tuple[Any, ...]) -> Tuple[Any, ...]:
        """The coordinatewise intersection, with the empty-coordinate identification applied."""
        if left == INITIAL_OBJECT or right == INITIAL_OBJECT:
            return INITIAL_OBJECT
        v, z = left[0] & right[0], left[1] & right[1]
        return (v, z) if v and z else INITIAL_OBJECT


def validate_site(site: ProductSite) -> None:
    """𝔖 holds exactly the objects (1.8) counts, the identification is performed, and every
    generating cover covers its target."""
    validate_topology(site.parameter, "parameter")
    validate_topology(site.mechanics, "mechanics")
    objects = site.objects()
    if len(set(objects)) != len(objects):
        raise SiteShapeRefusal("the product site repeats an object", n_objects=len(objects))
    if len(objects) != site.closed_form_cardinality():
        raise SiteShapeRefusal(
            "the enumerated product site does not have the (1.8) cardinality; the empty-coordinate "
            "identification is what makes 1 + 4*4 = 17 rather than 25, and without it every "
            "per-object claim ranges over phantom objects",
            enumerated=len(objects), closed_form=site.closed_form_cardinality())
    for target, family in site.parameter_covers() + site.mechanics_covers():
        if target not in objects:
            raise SiteShapeRefusal("a generating cover names a target outside the site",
                                   target_declared=False)
        covered_v: FrozenSet[Any] = frozenset()
        covered_z: FrozenSet[Any] = frozenset()
        for member in family:
            if member not in objects:
                raise SiteShapeRefusal("a generating cover names a member outside the site",
                                       member_declared=False)
            covered_v = covered_v | member[0]
            covered_z = covered_z | member[1]
        if (covered_v, covered_z) != (target[0], target[1]):
            raise SiteShapeRefusal(
                "a generating cover does not cover its declared target",
                n_members=len(family))


def check_site(site: ProductSite) -> Tuple[Tuple[Any, ...], ...]:
    """Validate 𝔖 and enforce (1.8)'s cardinality as an INTEGRITY identity across three
    independent counts — the closed form 1 + 4·4, the direct enumeration with the empty-coordinate
    identification, and the sixteen nonempty products of §1.3's minimality argument.

    `validate_site` alone is meta-level: it declines a caller's malformed site. This is the other
    rung — the drawer's own three routes to one number, which is where a silent change to the
    identification would show up. Returns the seventeen objects."""
    validate_site(site)
    objects = site.objects()
    _require_site_cardinality(len(objects), site.closed_form_cardinality(),
                              site.nonempty_products())
    return objects


def pullback_is_identity_containing(site: ProductSite, family: Tuple[Tuple[Any, ...], ...],
                                    along: Tuple[Any, ...]) -> bool:
    """§1.1's claim, computed: pulling a generating cover back to a member of the other chart
    "produces an identity-containing cover", which is why (1.3)/(1.6) are the ONLY nontrivial
    generators. True exactly when `along` itself appears among the pullbacks."""
    return any(site.pullback(member, along) == along for member in family)


# ---- §2: the exit-oriented stratified-path category ---------------------------------------------

@dataclass(frozen=True)
class ForkCategory:
    """P (2.2): three objects and two nonidentity arrows v_± : I_± → I_Ω.

    "There are no composable pairs of nonidentity arrows and no nonidentity 2-cells." That absence
    is not incidental — it is CW4's entire discharge (§5), so it is computed rather than declared."""
    objects: Tuple[Any, ...]
    arrows: Tuple[Tuple[Any, Any, Any], ...]      # (name, domain, codomain)
    generic: Any

    def composable_nonidentity_pairs(self) -> Tuple[Tuple[Any, Any], ...]:
        """Pairs (f, g) with cod(f) = dom(g), both nonidentity — §5's "no undeclared two-step
        cross-wall compositor" as an enumeration."""
        return tuple((f[0], g[0]) for f in self.arrows for g in self.arrows
                     if f[2] == g[1])

    def restrict(self, open_set: FrozenSet[Any]) -> "ForkCategory":
        """P|_V, the full subcategory on the objects lying in V (§6.1's local endpoint roster)."""
        objects = tuple(o for o in self.objects if o in open_set)
        arrows = tuple(a for a in self.arrows if a[1] in open_set and a[2] in open_set)
        return ForkCategory(objects=objects, arrows=arrows, generic=self.generic)

    def specialization_direction(self, arrow_name: Any) -> Tuple[Any, Any]:
        """(2.4): the represented specialization is CONTRAVARIANT, so an arrow I_± → I_Ω induces
        `Sp : Prom_Ω → Prom_{±}`. Returned as (source of Sp, target of Sp) — the reverse of the
        arrow, which is exactly what the exit orientation buys."""
        for name, domain, codomain in self.arrows:
            if name == arrow_name:
                return (codomain, domain)
        raise ForkShapeRefusal("the requested arrow is not declared in the fork",
                               arrow_name=arrow_name)


def validate_fork(fork: ForkCategory) -> None:
    """§2's shape: nonempty, the generic object declared, every arrow EXIT-oriented into the
    generic object, and no composable pair of nonidentity arrows."""
    if not fork.objects:
        raise EmptyControlRefusal("the declared path category has no objects", part="objects",
                                  size=0)
    if fork.generic not in fork.objects:
        raise ForkShapeRefusal("the declared generic object is not an object of the fork")
    names = set()
    for name, domain, codomain in fork.arrows:
        if name in names:
            raise ForkShapeRefusal("an arrow name is repeated", arrow_name=name)
        names.add(name)
        if domain not in fork.objects or codomain not in fork.objects:
            raise ForkShapeRefusal("an arrow has an endpoint outside the object roster",
                                   arrow_name=name)
        if domain == codomain:
            raise ForkShapeRefusal(
                "a nonidentity arrow is a loop; the exit-oriented fork (2.2) has none, and a loop "
                "would immediately create a composable nonidentity pair", arrow_name=name)
        if codomain != fork.generic:
            raise ForkShapeRefusal(
                "an arrow is not EXIT-oriented into the generic object. The frontier relation "
                "(2.3) is Sigma_pm inside the closure of Sigma_0, so the arrows run from the wall "
                "strata to the generic stratum; reversing one inverts the specialization (2.4) and "
                "the CW theorem's required direction with it",
                arrow_name=name, domain=domain, codomain=codomain, generic=fork.generic)
    composable = fork.composable_nonidentity_pairs()
    if composable:
        raise ForkShapeRefusal(
            "the declared fork has a composable pair of nonidentity arrows. Section 5 discharges "
            "CW4 by their ABSENCE -- 'no undeclared two-step cross-wall compositor, triangle, "
            "pentagon, or higher path critical pair' -- so with one present CW4 is no longer "
            "discharged by enumeration and is owed a proof",
            n_composable=len(composable), first_pair=composable[0])


def fork_category() -> ForkCategory:
    """The declared three-point fork (2.2), "all of P, not a proper skeleton" (§2)."""
    fork = ForkCategory(
        objects=(I_OMEGA, I_PLUS, I_MINUS),
        arrows=(("v_plus", I_PLUS, I_OMEGA), ("v_minus", I_MINUS, I_OMEGA)),
        generic=I_OMEGA)
    validate_fork(fork)
    return fork


def pushout_of_restrictions(fork: ForkCategory, left: FrozenSet[Any], right: FrozenSet[Any],
                            overlap: FrozenSet[Any]) -> ForkCategory:
    """(6.2): P|_{U_+} ∪_{P|_{U_0}} P|_{U_-}, the strict pushout of selected path categories.

    "Objects glue by union of the two diagrams, and arrows glue componentwise. No missing +-to--
    incidence or face must be supplied." Computed as the union over the overlap and tied against
    the direct restriction by `_require_pushout`."""
    l_part, r_part = fork.restrict(left), fork.restrict(right)
    o_part = fork.restrict(overlap)
    objects = tuple(o for o in fork.objects if o in set(l_part.objects) | set(r_part.objects))
    arrows = tuple(a for a in fork.arrows if a in set(l_part.arrows) | set(r_part.arrows))
    _require_pushout(objects, arrows, l_part, r_part, o_part)
    return ForkCategory(objects=objects, arrows=arrows, generic=fork.generic)


# ---- §3.2: maximal records and the periodic classification --------------------------------------

@dataclass(frozen=True)
class MaximalRecord:
    """A maximal thread of the declared partial operation a_S (§3.2).

    Either a productive live trace ω_{s,i} (3.5), determined by its sheet and its starting index in
    Z/3Z, or one of the two TYPED nonlive records (3.6) — θ_{s,o} carrying TERMINATION and θ_{s,r}
    carrying REFUSAL. The kinds are distinct by type: §9's whole discipline is that termination and
    refusal are not aliases and neither is a live trace."""
    sheet: Any
    kind: str
    start: Any

    def vertex(self, step: int, carrier: MechanicsCarrier) -> Tuple[Any, Any]:
        """ω_{s,i}(n) = (s, x_{i+n mod 3}) (3.5); a nonlive record sits at its own state forever
        because no later operation is run on it."""
        if self.kind != RECORD_PRODUCTIVE:
            return (self.sheet, self.start)
        index = carrier.live.index(self.start)
        return (self.sheet, carrier.live[(index + step) % len(carrier.live)])

    def prefix(self, length: int, carrier: MechanicsCarrier) -> Tuple[Any, ...]:
        """The typed finite prefix of the given length: the vertex sequence, tagged with the kind,
        so a live prefix can never be confused with a nonlive record's."""
        if length < 0:
            raise CoordinateRosterRefusal("a prefix length must be a natural number",
                                          length=length)
        return (self.kind,) + tuple(self.vertex(n, carrier) for n in range(length + 1))

    def disposition(self) -> str:
        return self.kind


def maximal_records(sheets: Tuple[Any, ...], carrier: MechanicsCarrier) -> Tuple[MaximalRecord, ...]:
    """W^max_S (3.8): three productive traces plus two typed nonlive records per sheet, hence
    5|S| in total on the declared carrier."""
    if not sheets:
        raise EmptyControlRefusal(
            "the declared sheet roster S is empty; the maximal-record census 5|S| collapses to 0 "
            "and Proposition 3.1's bijection holds between two empty sets, which is not the "
            "periodic classification it states", part="sheets", size=0)
    validate_carrier(carrier)
    out: List[MaximalRecord] = []
    for sheet in sheets:
        for state in carrier.live:
            out.append(MaximalRecord(sheet, RECORD_PRODUCTIVE, state))
        for state in carrier.terminating:
            out.append(MaximalRecord(sheet, RECORD_TERMINATION, state))
        for state in carrier.refusing:
            out.append(MaximalRecord(sheet, RECORD_REFUSAL, state))
    return tuple(out)


def records_present_in(records: Tuple[MaximalRecord, ...], open_set: FrozenSet[Any],
                       carrier: MechanicsCarrier) -> Tuple[MaximalRecord, ...]:
    """W^max_S(Z) (§3.3): "Every nonempty selected Z contains L, so all ω_{s,i} restrict to it;
    θ_{s,o} is present exactly when o ∈ Z, and θ_{s,r} exactly when r ∈ Z"."""
    live = frozenset(carrier.live)
    out: List[MaximalRecord] = []
    for record in records:
        if record.kind == RECORD_PRODUCTIVE:
            if live <= open_set:
                out.append(record)
        elif record.start in open_set:
            out.append(record)
    return tuple(out)


def glue_records(left: Tuple[MaximalRecord, ...], right: Tuple[MaximalRecord, ...],
                 overlap: Tuple[MaximalRecord, ...]) -> Tuple[MaximalRecord, ...]:
    """(3.11)'s gluing across the mechanics generator {L∪O, L∪J} with overlap L.

    NOTATION NOTE, recorded rather than silently resolved. (3.11) is displayed with a fiber-product
    symbol, `W(K) ≅ W(L∪O) ×_{W(L)} W(L∪J)`, while the operation its own cardinalities realize is
    the UNION OVER THE OVERLAP: 4|S| + 4|S| − 3|S| = 5|S|. A set-level fiber product of the two
    restriction maps cannot be meant, because those maps are PARTIAL (θ_{s,o} has no restriction to
    L at all). §3.3's own closing sentence names the covariant reading — "State effectivity is the
    corresponding finite-set UNION identity" — and that is what is implemented here. The direction
    is the only thing at stake; every displayed cardinality is unaffected."""
    seen = list(left)
    known = set(left)
    for record in overlap:
        if record not in known:
            raise SiteShapeRefusal(
                "the declared overlap holds a record absent from the left chart, so the two charts "
                "do not glue along it", n_left=len(left), n_overlap=len(overlap))
    for record in right:
        if record not in known:
            seen.append(record)
            known.add(record)
    return tuple(seen)


def separation_depth(records: Tuple[MaximalRecord, ...], carrier: MechanicsCarrier,
                     bound: int = 6) -> Optional[int]:
    """The least prefix length at which EVERY pair of distinct maximal records is distinguished —
    Proposition 3.1's "Two source traces with the same typed finite prefixes are equal", measured.

    The note proves triviality of the complete-prefix kernel; this returns the exact depth at which
    it becomes trivial, which the note does not print. Returns None if the bound is reached without
    separation (which on a valid presentation would be an instrument fault, not a fact)."""
    for depth in range(bound + 1):
        prefixes = [record.prefix(depth, carrier) for record in records]
        if len(set(prefixes)) == len(records):
            return depth
    return None


def iterated_operation_is_partial_identity(carrier: MechanicsCarrier, power: int) -> Tuple[bool, bool]:
    """§3.2's decoration field 5: "the global-empty versus partial-identity distinction for a^{3m}".

    Returns (identity_on_live, defined_everywhere). On the declared three-cycle a^{3m} IS the
    identity on S×L and is UNDEFINED on S×O and S×J, so the pair is (True, False): a PARTIAL
    identity, never the global one. Reading it as global identity is the adversary the field
    exists to name."""
    if power < 0:
        raise CoordinateRosterRefusal("an iteration power must be a natural number", power=power)
    identity_on_live = power % len(carrier.live) == 0
    defined_everywhere = not (carrier.terminating or carrier.refusing)
    return (identity_on_live, defined_everywhere)


def recovery_power(carrier: MechanicsCarrier) -> int:
    """§3.2's decoration field 6: "the recovery a² of a on S×L". On a cycle of length n the inverse
    of a is a^{n-1}, which is a² for n = 3."""
    return len(carrier.live) - 1


# ---- §3.5: admission and the lift fibers --------------------------------------------------------

@dataclass(frozen=True)
class LiftFiber:
    """A relative admitted-lift fiber (3.17), described ONLY by what is decidable without a
    finite-groupoid engine.

    `EMPTY` and `TERMINAL` are exactly the two shapes whose F13 nonemptiness and F14
    contractibility follow from cardinality. `X1_REQUIRED` is every other shape — the cross-wall
    note's (10.5) `BC₂` is the canonical one — and this drawer refuses to report its F14."""
    endpoint: Any
    shape: str

    def nonempty(self) -> bool:
        """F13. Decidable for both shapes this control uses."""
        _require_declared(self.shape, FIBER_SHAPES, "lift-fiber shape")
        if self.shape == FIBER_X1_REQUIRED:
            raise X1RequiredRefusal(
                "the nonemptiness of a general lift groupoid is not decidable from its shape "
                "descriptor; only the EMPTY and TERMINAL shapes are, and those are the only two "
                "this control uses. Since the engine landed there IS a route, and it needs the "
                "object rather than the label: x1_fiber_reading(fiber, witness=<the groupoid>) "
                "hands an actual finite groupoid to the imported readers",
                endpoint=self.endpoint, shape=self.shape)
        return self.shape == FIBER_TERMINAL

    def contractible(self) -> str:
        """F14, typed. `UNDEFINED_DOWNSTREAM(F13)` on an empty fiber — the review's Repair 2:
        "contractibility is evaluated only on the F13-nonempty locus"."""
        if not self.nonempty():
            return F14_DOWNSTREAM
        return F14_CONTRACTIBLE


def admits(sheets: FrozenSet[Any], filter_gamma: FrozenSet[Any]) -> bool:
    """(3.16): Adm_Γ(R_S) ⟺ S ⊆ Γ. A pure finite Boolean, and §9 nonclaim 11 is emphatic that it
    means nothing else: "No physical, empirical, application, safety, utility, execution, or
    adoption claim is made"."""
    return sheets <= filter_gamma


def validate_admission(filter_gamma: FrozenSet[Any], roster: FrozenSet[Any]) -> None:
    """Γ is a PROPER nonempty filter on the declared sheet roster (§7.83 at the count that selects
    the route — see `AdmissionFilterRefusal`)."""
    if not roster:
        raise EmptyControlRefusal("the declared sheet roster is empty", part="roster", size=0)
    unknown = tuple(sorted(str(s) for s in filter_gamma - roster))
    if unknown:
        raise AdmissionFilterRefusal(
            "the admission filter names a sheet the roster never declared",
            unknown_sheets=unknown, roster_size=len(roster))
    if not filter_gamma:
        raise AdmissionFilterRefusal(
            "the admission filter is empty, so no endpoint is admitted and every lift fiber is "
            "empty; F13 is then constant across the fork and the control tests nothing",
            roster_size=len(roster))
    if filter_gamma == roster:
        raise AdmissionFilterRefusal(
            "the admission filter is the whole sheet roster, so every endpoint is admitted and "
            "every lift fiber is terminal; F13 is again constant across the fork. Section 8 lists "
            "'the proper admission filter' among the things this control is NONTRIVIAL in",
            roster_size=len(roster))


def lift_fibers(strata: Mapping[Any, FrozenSet[Any]],
                filter_gamma: FrozenSet[Any]) -> Tuple[LiftFiber, ...]:
    """(3.17): the homotopy fiber of (3.15)'s classifier over ADMITTED, at each endpoint — read at
    the CARDINALITY grain, which is all (3.16) determines and all this drawer claims.

    On the declared control this returns EMPTY at I_Ω, TERMINAL at I_+, EMPTY at I_-, reproducing
    L_Ω = ∅, L_+ = 1, L_- = ∅ from the admission predicate rather than transcribing them."""
    if not strata:
        raise EmptyControlRefusal("the declared stratum roster is empty", part="strata", size=0)
    roster: FrozenSet[Any] = frozenset()
    for sheets in strata.values():
        roster = roster | sheets
    validate_admission(filter_gamma, roster)
    return tuple(
        LiftFiber(endpoint=endpoint,
                  shape=FIBER_TERMINAL if admits(sheets, filter_gamma) else FIBER_EMPTY)
        for endpoint, sheets in strata.items())


def global_lift_is_empty(fibers: Tuple[LiftFiber, ...], generic: Any) -> bool:
    """§9 nonclaim 8: "The global admitted-lift groupoid is empty because its generic component is
    empty."

    Decidable WITHOUT the groupoid engine, and that is the point: an empty component forces an
    empty limit whatever the groupoid structure of the others. This control therefore realizes the
    pointwise-vs-global F13 gap (the cross-wall note's §13.12) by the EMPTY-COMPONENT route; §13.12's
    own route — a C₂ loop transposing two discrete lift objects, every pointwise fiber nonempty and
    the homotopy-fixed-point groupoid empty — is the X1-gated one, and is [B-72]'s territory."""
    for fiber in fibers:
        if fiber.endpoint == generic:
            return not fiber.nonempty()
    raise CoordinateRosterRefusal("the declared generic endpoint has no lift fiber",
                                  generic=generic)


def directional_implication(comparison_class: str) -> Tuple[str, str]:
    """The cross-wall note's (10.4) ledger, as a typed lookup: what a lift comparison of each class
    implies for F13 and for F14.

        correspondence only   -> no automatic implication, no automatic implication
        functor L_y -> L_x    -> y implies x,                not preserved in general
        equivalence           -> preserved and reflected,    preserved and reflected

    The incidence functors (3.18) are FUNCTORS and not equivalences (∅ → 1 is not one), so they
    give the directional F13 implication and NO F14 transport — §9 nonclaims 6/7 and the review's
    §1.5, as a computation rather than a caveat."""
    _require_declared(comparison_class, COMPARISON_CLASSES, "lift-comparison class")
    if comparison_class == COMPARISON_CORRESPONDENCE:
        return (IMPLICATION_NONE, IMPLICATION_NONE)
    if comparison_class == COMPARISON_FUNCTOR:
        return (IMPLICATION_DIRECTIONAL, IMPLICATION_NONE)
    return (IMPLICATION_BOTH, IMPLICATION_BOTH)


def classify_comparison(source: LiftFiber, target: LiftFiber) -> str:
    """Which (10.4) row a declared incidence lift comparison sits in, at the cardinality grain.

    Two fibers of the same decidable shape give an equivalence; ∅ → 1 is a functor and not an
    equivalence. A shape this drawer cannot decide refuses rather than guessing downward."""
    for fiber in (source, target):
        _require_declared(fiber.shape, FIBER_SHAPES, "lift-fiber shape")
        if fiber.shape == FIBER_X1_REQUIRED:
            raise X1RequiredRefusal(
                "classifying a lift comparison at the CARDINALITY grain needs a shape a count "
                "decides, and the two are EMPTY and TERMINAL. This read is deliberately NOT "
                "rerouted through the engine: (10.4)'s ledger is indexed by the comparison class, "
                "and promoting a general groupoid to a class here would decide the note's "
                "correspondence/functor/equivalence trichotomy on the drawer's own authority",
                endpoint=fiber.endpoint, shape=fiber.shape)
    return COMPARISON_EQUIVALENCE if source.shape == target.shape else COMPARISON_FUNCTOR


def endpoint_f13_f14(fiber: LiftFiber) -> Tuple[str, str]:
    """The review's Repair-2 endpoint ledger, recomputed from the fiber shape:

        I_Ω  FALSE / EMPTY            UNDEFINED_DOWNSTREAM(F13)
        I_+  TRUE / NONEMPTY          TRUE / CONTRACTIBLE
        I_-  FALSE / EMPTY            UNDEFINED_DOWNSTREAM(F13)
    """
    nonempty = fiber.nonempty()
    return (F13_NONEMPTY if nonempty else F13_EMPTY, fiber.contractible())


# ---- the sibling discharges: the lift fibers as GROUPOIDS, and §7 ------------------------------
#
# Everything above this line is what the drawer could compute BEFORE the finite-groupoid engine
# existed, and none of it changed. Everything below is the wave-4 item-1 retype: the same
# coordinates, reached through machinery two sibling drawers now ship. The old routes are kept
# beside the new ones on purpose — where both apply they must AGREE, and `_require_engine_agrees`
# makes that an integrity identity rather than a hope.


def fiber_groupoid(fiber: LiftFiber) -> FiniteGroupoid:
    """A lift fiber's SHAPE DESCRIPTOR resolved to an actual finite groupoid.

    This is the whole enabling move of the retype, and it is small: [B-72]'s readers take a
    groupoid, `LiftFiber.shape` is a string, and until something built the object there was nothing
    for an engine to read. `EMPTY` and `TERMINAL` name their groupoids uniquely, so the resolution
    is a fact and not a choice.

    `X1_REQUIRED` refuses, and that refusal is CORRECT rather than residual: the descriptor says
    only "not one of the two a count decides", which does not determine a groupoid — BC₂ and a
    two-point discrete groupoid are both `X1_REQUIRED` and they are different objects with different
    F14. A caller holding the actual groupoid passes it to `x1_fiber_reading` as `witness`."""
    _require_declared(fiber.shape, FIBER_SHAPES, "lift-fiber shape")
    if fiber.shape == FIBER_EMPTY:
        return empty_groupoid()
    if fiber.shape == FIBER_TERMINAL:
        return terminal_groupoid()
    raise X1RequiredRefusal(
        "the X1_REQUIRED shape descriptor does not determine a groupoid -- BC_2 and a two-point "
        "discrete groupoid both carry it and their F14 differ -- so there is no object to resolve. "
        "Supply the groupoid itself: x1_fiber_reading(fiber, witness=<the groupoid>)",
        endpoint=fiber.endpoint, shape=fiber.shape)


def wall_fiber_witness() -> FiniteGroupoid:
    """BC₂ — the cross-wall note's (10.5) counterexample, and [B-72]'s wall lift groupoid (6.3).

    Built here so this drawer's OWN gate can exhibit the separation its §9 nonclaim 9 refuses to
    claim: this control's fibers carry trivial inertia, BC₂ carries C₂, and the drawer computes both
    and claims only the first. It is a WITNESS, never a coordinate of this note — no ledger row
    reads it and no verdict here depends on it."""
    return deloop(cyclic_group(2))


@dataclass(frozen=True)
class X1FiberReading:
    """One lift fiber read by the engine, in [B-72]'s vocabulary, with the two integers that make
    the boundary measurable.

      endpoint         the fiber's endpoint
      shape            the declared shape descriptor it came in with
      f13              [B-72]'s `f13_status`: TRUE / FALSE
      f14              [B-72]'s `f14_status`: TRUE / FALSE_NONCONTRACTIBLE / UNDEFINED_DOWNSTREAM
      structure        [B-72]'s `shape_verdict`: WHY, not just whether
      n_objects        |Ob| — the number a cardinality reader would have used
      isotropy_order   the largest automorphism group order, 0 on the empty groupoid

    THE LAST TWO FIELDS ARE THE POINT. The terminal groupoid is (1, 1) and BC₂ is (1, 2): equal
    object counts, different isotropy. That pair is the measured form of the sentence this module
    shipped with — "contractibility stops being a count" — and printing it beside the verdict is
    what makes the discharge checkable instead of asserted."""
    endpoint: Any
    shape: str
    f13: str
    f14: str
    structure: str
    n_objects: int
    isotropy_order: int


def x1_fiber_reading(fiber: LiftFiber,
                     witness: Optional[FiniteGroupoid] = None) -> X1FiberReading:
    """F13, F14 and the contractibility STRUCTURE of a lift fiber, computed by [B-72]'s readers.

    THIS PAYS THE F14 RESIDUE this module shipped with, verbatim: "contractibility of any fiber
    outside {EMPTY, TERMINAL} -- the cross-wall note's (10.5) BC_2 -- is X1-gated". It is no longer
    gated. `ramified_site.f14_status` decides it through the engine's `is_contractible`, whose two
    conjuncts are CONNECTED and TRIVIAL ISOTROPY EVERYWHERE — BC₂ satisfies the first and fails the
    second — and `shape_verdict` reports which conjunct failed, a refinement neither note prints.

    THE IMPORT IS FUNCTION-LOCAL AND THE DEFERRAL IS FORCED. `ramified_site` imports this module at
    its top level, so a module-scope back-import here is a cycle, not a style question. Authority
    stays where it belongs: these three readers are [B-72]'s, this drawer calls them and does not
    reimplement them, and if they change their answers this drawer's answers change with them.

    On the two shapes a count already decided, the engine's reading is TIED against this drawer's
    own `endpoint_f13_f14` by an integrity identity. That tie is the evidence: a new route that
    agreed with the old one nowhere would be a second opinion, not a discharge."""
    from .ramified_site import (           # noqa: PLC0415 - see the module docstring's import note
        F13_TRUE, F14_TRUE, F14_UNDEFINED_DOWNSTREAM, f13_status, f14_status, shape_verdict,
    )
    _require_declared(fiber.shape, FIBER_SHAPES, "lift-fiber shape")
    if witness is not None:
        gpd = witness
    else:
        gpd = fiber_groupoid(fiber)
    engine_f13, engine_f14 = f13_status(gpd), f14_status(gpd)
    orders = tuple(group.order for group in inertia_groups(gpd).values())
    reading = X1FiberReading(
        endpoint=fiber.endpoint, shape=fiber.shape, f13=engine_f13, f14=engine_f14,
        structure=shape_verdict(gpd), n_objects=len(gpd.objects),
        isotropy_order=max(orders) if orders else 0)
    if witness is None and fiber.shape in (FIBER_EMPTY, FIBER_TERMINAL):
        cardinality = endpoint_f13_f14(fiber)
        translated = (F13_NONEMPTY if engine_f13 == F13_TRUE else F13_EMPTY,
                      F14_CONTRACTIBLE if engine_f14 == F14_TRUE else
                      F14_DOWNSTREAM if engine_f14 == F14_UNDEFINED_DOWNSTREAM else engine_f14)
        _require_engine_agrees(fiber.shape, cardinality, translated)
    return reading


def lift_fiber_inertia(fibers: Tuple[LiftFiber, ...]) -> Dict[Any, int]:
    """Proposition 7.1's autoequivalence half, computed: the isotropy order at each lift fiber.

    The note's own proof reduces endpoint inertia to exactly this — "The empty and terminal lift
    groupoids have only their identity autoequivalences in this marked component. Thus endpoint
    inertia is terminal." — so the step being computed here is the note's step, not a proxy for it.
    On the declared control every order is trivial (0 at the two empty fibers, 1 at L_+).

    WHAT THIS DOES NOT PAY, and the P7.1 row says so in its residue: the rigidity of the promotion
    OBJECTS and incidence witnesses themselves is the note's marked-receptor argument over the
    IMPORTED packet structure ("An endpoint automorphism must commute with the fixed coefficient
    receptor"), and this drawer holds no packet. The engine pays the autoequivalence half; the other
    half stays imported and stays named."""
    if not fibers:
        raise EmptyControlRefusal(
            "the declared lift field is empty; an inertia census over no fibers is trivially "
            "trivial, which is the vacuous positive verdict section 7.80 exists to refuse",
            part="fibers", size=0)
    out: Dict[Any, int] = {}
    for fiber in fibers:
        reading = x1_fiber_reading(fiber)
        out[fiber.endpoint] = reading.isotropy_order
    _require_trivial_inertia(out)
    return out


def selected_promotion_groupoid(fork: Optional[ForkCategory] = None) -> FiniteGroupoid:
    """N, the groupoid of selected endpoint promotion objects, as (7.2) needs it.

    DISCRETE, and that is Proposition 7.1 rather than a modelling convenience: "Every selected
    endpoint promotion object and both selected incidence witnesses have trivial automorphism
    group", so the groupoid of selected objects has no nonidentity arrows at all. The two
    propositions are used in the order the note proves them."""
    fork = fork if fork is not None else fork_category()
    validate_fork(fork)
    return discrete_groupoid(fork.objects)


def full_path_extension_fiber(assignment: Optional[Any] = None, *,
                              promotion: Optional[FiniteGroupoid] = None) -> FiniteGroupoid:
    """Ext^h_j(𝔓|_𝔠) for j = id (7.1), CONSTRUCTED as [B-71]'s iso-comma model (4.4)-(4.7).

    Proposition 7.2 in full is: let 𝔠 = P and j : 𝔠 → P the identity; then Ext^h_j(𝔓|_𝔠) ≃ 1. Its
    proof is two sentences — "The restriction functor along j = id is the identity. Its homotopy
    fiber over the displayed assignment is contractible." — and until [B-71] landed there was no
    homotopy fiber in this repository to compute, so the drawer recorded the proposition as gated.

    [B-71] builds `Ext^h` as the iso-comma groupoid: objects (λ, θ) with θ : ρ(λ) → α INVERTIBLE,
    arrows the invertible Ξ : λ ⇒ μ with ψ ∘ ρ(Ξ) = θ. With ρ = id_N this drawer's fiber is built,
    validated by the engine's own groupoid builder, and read — never asserted.

    A borrowed guard rides in with the borrowed machinery: an `assignment` outside the declared
    groupoid raises [B-71]'s `PROVENANCE_KAN_BOUNDARY_OBJECT`, not one of this module's codes. That
    is the ruling working as intended — the guard belongs to the declaration it validates."""
    promotion = promotion if promotion is not None else selected_promotion_groupoid()
    rho = restriction_functor(promotion, promotion,
                              {x: x for x in promotion.objects},
                              {a: a for a in promotion.arrows})
    alpha = promotion.objects[0] if assignment is None else assignment
    return extension_groupoid(rho, alpha)


def prop_7_2_verdict(assignment: Optional[Any] = None, *,
                     promotion: Optional[FiniteGroupoid] = None) -> ExtensionClassification:
    """(7.2) read off the constructed fiber: [B-71]'s (4.12) status and (4.14) coordinates.

    On the declared control the fiber is terminal, so the status is `COHERENTLY_FORCED` — [B-71]'s
    name for "≃ 1", which is (7.2)'s conclusion in that drawer's vocabulary — with one component and
    trivial gauge. The integrity rung ties the two readings, because `contractible` and
    `COHERENTLY_FORCED` are computed by different routes through [B-71] and disagreement would be
    this drawer reporting wrong, not an input disposition."""
    promotion = promotion if promotion is not None else selected_promotion_groupoid()
    rho = restriction_functor(promotion, promotion,
                              {x: x for x in promotion.objects},
                              {a: a for a in promotion.arrows})
    alpha = promotion.objects[0] if assignment is None else assignment
    verdict = classify_extension(rho, alpha)
    fiber = full_path_extension_fiber(assignment, promotion=promotion)
    _require_extension_forced(verdict.status, extension_status(fiber), verdict.contractible)
    return verdict


def identity_hypothesis_control() -> ExtensionClassification:
    """§9 nonclaim 10's executable half: "Contractibility of (7.2) uses j = id."

    Drop the identity hypothesis and keep everything else, and the conclusion fails. [B-71] ships
    the control at minimum cardinality — `terminal_bc2_plant`, ρ : BC₂ → 1, a restriction that is
    emphatically not an identity — whose extension fiber is BC₂ itself: ONE component, isotropy C₂,
    `GAUGE_AMBIGUOUS`, NOT contractible. So the hypothesis is load-bearing and the nonclaim moves
    from a sentence this drawer restated to a computation it runs.

    Note which object appears again: the fiber that defeats (7.2) without j = id is BC₂, the same
    groupoid that defeats a cardinality reading of F14. One object, both boundaries."""
    rho, alpha = terminal_bc2_plant()
    return classify_extension(rho, alpha)


def inertia_ledger() -> Tuple[LedgerRow, ...]:
    """§7's two propositions as typed rows — the roster that did not exist before this retype.

    Both were named as X1-gated in this module's docstring and carried nowhere else, which is the
    failure mode a status/discharge split exists to prevent: a debt in prose is a debt with no
    census, no validation, and no guard. Typed here, they are `discharge_census`-visible and go
    through `validate_row` like every CW and F row."""
    rows = (
        LedgerRow(INERTIA_P71, CW_EXACT, DISCHARGE_X1_ENGINE,
                  "Prop 7.1 via the engine's isotropy read on the lift groupoids -- the note's own "
                  "proof step ('the empty and terminal lift groupoids have only their identity "
                  "autoequivalences in this marked component')",
                  residue="the rigidity of the promotion OBJECTS and incidence witnesses is the "
                          "note's marked-receptor argument over the IMPORTED packet structure; "
                          "this drawer holds no packet and computes only the autoequivalence half"),
        LedgerRow(INERTIA_P72, CW_EXACT, DISCHARGE_X1_ENGINE,
                  "Prop 7.2 (7.1)/(7.2): Ext^h_j = 1 with j = id, CONSTRUCTED as [B-71]'s "
                  "iso-comma model (4.4)-(4.7) and read as COHERENTLY_FORCED; the j = id "
                  "hypothesis is exercised by a non-identity control that is NOT contractible"),
    )
    for row in rows:
        validate_row(row, INERTIA_COORDINATES)
    _require_no_phantom_green(rows)
    return rows


# ---- §3.3/§3.4: the state row, the sandwich, and the imported growth ----------------------------

def state_row_size(n_sheets: int, carrier: MechanicsCarrier) -> int:
    """|Y^form_S| = |S × K| = 5|S| (3.3), on the declared carrier."""
    if n_sheets < 1:
        raise EmptyControlRefusal(
            "the state row is quantified over a nonempty sheet roster", part="sheets",
            size=n_sheets)
    return n_sheets * carrier.size()


def closed_module_dimension(n_sheets: int, carrier: MechanicsCarrier) -> int:
    """dim F^dir_S = dim k^{S×K} = 5|S| (3.4) — COMPUTED from the declared carrier."""
    return state_row_size(n_sheets, carrier)


def raw_module_dimension(n_sheets: int, *, citation: str = "") -> int:
    """dim F^0_S = 4|S| — an IMPORTED value (§3.4 cites the imported strict growth). Recorded with
    its source, never derived here; the note's own header says it does not reprove the imported
    family's theorems."""
    if not citation:
        raise ImportedClaimRefusal(
            "an imported constant was consumed without its source citation; dim F^0_S = 4|S| is "
            f"imported from {IMPORTED_SOURCE_NOTE} and this drawer records it rather than "
            "deriving it", constant="raw_module_dimension_per_sheet")
    if n_sheets < 1:
        raise EmptyControlRefusal("the raw module dimension is per nonempty sheet roster",
                                  part="sheets", size=n_sheets)
    return n_sheets * IMPORTED_RAW_MODULE_DIMENSION_PER_SHEET


def sandwich_erases_growth(n_sheets: int, carrier: MechanicsCarrier) -> bool:
    """§9 nonclaim 4: "The identity R/C/F sandwich is a closed-endpoint control. It does not erase
    or trivialize the strict raw-to-closed OpCl growth."

    Returns False on any valid presentation, because 4|S| < 5|S| strictly. The identity sandwich
    (3.12)/(3.13) identifies the three CLOSED endpoints with each other; it says nothing about the
    RAW packet P^0_S, and §3.4 says so in as many words."""
    raw = raw_module_dimension(n_sheets, citation=IMPORTED_SOURCE_NOTE)
    closed = closed_module_dimension(n_sheets, carrier)
    return raw >= closed


# ---- the CW / F ledgers -------------------------------------------------------------------------

@dataclass(frozen=True)
class LedgerRow:
    """One CW clause or F coordinate, with its status and — separately — how this drawer knows it.

      coordinate  the name, validated against its declared roster (§7.86)
      status      what the NOTE claims (CW_STATUSES / the F-row labels)
      discharge   how THIS DRAWER knows it (DISCHARGES)
      citation    the note's own equation or theorem reference
      residue     what this discharge does NOT cover, when anything

    The two middle fields must never merge. A row may be `EXACT` in the note and `X1_GATED` here;
    that is not a contradiction, it is the honest report."""
    coordinate: str
    status: str
    discharge: str
    citation: str
    residue: Optional[str] = None


def _require_declared(value: Any, roster: Tuple[Any, ...], role: str) -> None:
    """§7.86's rule as one callable: a by-name lookup validates membership in its declared roster
    at entry, with a typed refusal, so the failure lives in a guard and not in a bare KeyError
    three frames down inside a consumer."""
    if value not in roster:
        raise CoordinateRosterRefusal(
            f"the requested {role} is not in its declared roster",
            requested=value, declared=tuple(roster))


def validate_row(row: LedgerRow, roster: Tuple[str, ...]) -> None:
    """Every field of a ledger row against its declared vocabulary."""
    _require_declared(row.coordinate, roster, "ledger coordinate")
    _require_declared(row.discharge, DISCHARGES, "discharge provenance")
    if not row.citation:
        raise ImportedClaimRefusal(
            "a ledger row carries no citation; the whole value of this control is that every row "
            "names where it comes from", coordinate=row.coordinate)
    if row.discharge == DISCHARGE_X1_GATED and not row.residue:
        raise CoordinateRosterRefusal(
            "an X1_GATED row must name the residue the engine would supply; an unexplained gate is "
            "indistinguishable from an omission", coordinate=row.coordinate)


def computed_verdict(row: LedgerRow) -> str:
    """The status of a row THIS DRAWER computed. Refuses on any non-computed discharge.

    The phantom-green guard at the consumer's entry point: a caller that wants a verdict gets one
    only where the drawer earned it, and gets a typed refusal naming the missing engine otherwise."""
    validate_row(row, CW_CLAUSES + F_COORDINATES + INERTIA_COORDINATES)
    if row.discharge in NON_COMPUTED_DISCHARGES:
        raise X1RequiredRefusal(
            "the requested coordinate's status is not computed by this drawer; its discharge names "
            "what would be needed. Read the row's status and discharge together, or supply the "
            "engine",
            coordinate=row.coordinate, discharge=row.discharge, residue=row.residue,
            note_status=row.status)
    if row.discharge == DISCHARGE_IMPORTED:
        raise ImportedClaimRefusal(
            "the requested coordinate is discharged by an IMPORTED theorem; this drawer records "
            "the citation and does not recompute it (the note's own header: it 'does not reprove "
            "that family's packet, closure, or descent theorems')",
            coordinate=row.coordinate, citation=row.citation)
    return row.status


def cw_ledger() -> Tuple[LedgerRow, ...]:
    """§8's Theorem 8.1 discharge table, with this drawer's provenance beside each status.

    Eight `EXACT` and one `EXACT_FORMED` (CW3), exactly as the note's table reads. CW8 is the row
    where status and discharge part company: the note proves it, and this drawer types it
    `X1_GATED` because the conclusion is a stack statement about a groupoid-valued pseudofunctor."""
    rows = (
        LedgerRow("CW0", CW_EXACT, DISCHARGE_COMPUTED,
                  "(0.2), (2.2), (2.3): frontier-compatible stratification and exit orientation"),
        LedgerRow("CW1", CW_EXACT, DISCHARGE_COMPUTED,
                  "each stratum is a point, so its local system is flat with identity transport"),
        LedgerRow("CW2", CW_EXACT, DISCHARGE_IMPORTED,
                  "(5.1) represented companions of imported Theorem 6.1",
                  residue="the strict complete-packet restriction j*_{R,Omega}"),
        LedgerRow("CW3", CW_EXACT_FORMED, DISCHARGE_COMPUTED,
                  "Theorem 4.1's complete F0-F14 field, incl. the exact F13 and downstream F14",
                  residue="the F rows whose own discharge is IMPORTED -- read the count from "
                          "`discharge_census(f_ledger())` rather than from this string (napkin "
                          "0h); no F row is X1_GATED any more, F12 and F14 having moved to "
                          "X1_ENGINE in the wave-4 retype"),
        LedgerRow("CW4", CW_EXACT, DISCHARGE_COMPUTED,
                  "section 5: no composable pair of nonidentity arrows, hence no compositor, "
                  "triangle, pentagon, or higher critical pair",
                  residue="the mixed faces, which are imported Theorem 7.2"),
        LedgerRow("CW5", CW_EXACT, DISCHARGE_IMPORTED,
                  "imported Theorems 6.1 and 7.2; both sandwich squares are identities"),
        LedgerRow("CW6", CW_EXACT, DISCHARGE_IMPORTED,
                  "imported Theorem 7.1 for D/C; all M-swaps and Yang-Baxter are identities"),
        LedgerRow("CW7", CW_EXACT, DISCHARGE_COMPUTED,
                  "section 6.1: identity recognition supplied on all seventeen site objects"),
        LedgerRow("CW8", CW_EXACT, DISCHARGE_X1_GATED,
                  "Theorem 6.1: effective descent of complete actual sections on the full site",
                  residue="Sect : S^op -> Gpd (6.1) is groupoid-valued and (6.3) is a HOMOTOPY "
                          "fiber product; the strict pushout (6.2) is computed here as that "
                          "theorem's horizontal input, the stack conclusion is not"),
    )
    for row in rows:
        validate_row(row, CW_CLAUSES)
    _require_ladder_downstream(rows)
    _require_no_phantom_green(rows)
    return rows


def f_ledger() -> Tuple[LedgerRow, ...]:
    """§4's Theorem 4.1 ledger, with this drawer's provenance beside each coordinate."""
    imported = "imported Theorem "
    rows = (
        LedgerRow("F0", CW_EXACT, DISCHARGE_COMPUTED,
                  "(1.7)-(1.10) site, (3.2) singleton indices, three-point roster, Cech grids"),
        LedgerRow("F1", CW_EXACT, DISCHARGE_IMPORTED,
                  f"identity singleton assembler; branch restriction by {imported}6.1"),
        LedgerRow("F2", CW_EXACT, DISCHARGE_COMPUTED,
                  "(3.3)-(3.9): the formal inverse and direct endpoints; singleton limits literal"),
        LedgerRow("F3", CW_EXACT, DISCHARGE_COMPUTED,
                  "(3.9)/(3.10) state and trace sources with endpoints and dispositions",
                  residue="the seven decoration fields are the IMPORTED typed-history object H_S "
                          "(the review's Repair 1)"),
        LedgerRow("F4", CW_EXACT, DISCHARGE_COMPUTED,
                  "Proposition 3.1 (an explicit periodic calculation, NOT finite-word descent); "
                  "(3.11) mechanics source-image descent; section 6 parameter descent"),
        LedgerRow("F5", CW_EXACT, DISCHARGE_IMPORTED, f"separate Cech mates of {imported}7.1"),
        LedgerRow("F6", CW_EXACT, DISCHARGE_IMPORTED,
                  f"closure-growth is the singleton comparison; closure-descent is {imported}7.1"),
        LedgerRow("F7", CW_EXACT, DISCHARGE_IMPORTED,
                  f"final state S x K with diagonal kernel; recovery/quotient by {imported}7.1"),
        LedgerRow("F8", CW_EXACT, DISCHARGE_IMPORTED,
                  f"complete four-cell packet and cross-laws by {imported}3.3"),
        LedgerRow("F9", CW_EXACT, DISCHARGE_IMPORTED,
                  "(3.14): the only nonidentity swap is the imported exact D/C cell"),
        LedgerRow("F10", CW_EXACT, DISCHARGE_COMPUTED,
                  "both sandwich arrows and their incidence naturality squares are identities"),
        LedgerRow("F11", CW_EXACT, DISCHARGE_IMPORTED,
                  "packet exactness imported; (3.10) state no-ghost and Prop 3.1 computed here"),
        LedgerRow("F12", CW_EXACT, DISCHARGE_X1_ENGINE,
                  "(3.15)-(3.18): the predecessor classifier and the lift-fiber cardinalities; the "
                  "homotopy-fiber GROUPOID structure is now BUILT (`fiber_groupoid`) and read by "
                  "[B-72]'s `shape_verdict`, which reports WHY each fiber is or is not "
                  "contractible",
                  residue="the homotopy-fiber GROUPOID structure of (3.17), as distinct from its "
                          "cardinality, is beyond this row's OWN enumeration route and is "
                          "SUPPLIED by the engine through `x1_fiber_reading` -- the CW2/CW4 shape, "
                          "where the residue names the reach of the row's own machinery and the "
                          "discharge names who covers the rest"),
        LedgerRow("F13", CW_EXACT, DISCHARGE_COMPUTED,
                  "(3.16)/(3.17): nonemptiness at each endpoint, and the one-way implication, "
                  "vacuous from the empty generic fiber. Stays COMPUTED: nonemptiness IS a "
                  "cardinality question, the engine adds nothing to it, and relabelling a row the "
                  "count already decided would inflate what the sibling landing bought"),
        LedgerRow("F14", CW_EXACT_FORMED, DISCHARGE_X1_ENGINE,
                  "contractible at L_+ only; UNDEFINED_DOWNSTREAM(F13) at both empty fibers, and "
                  "no transport through the nonequivalence (3.18). Decided by [B-72]'s "
                  "`f14_status` through the engine's `is_contractible` (connected AND trivial "
                  "isotropy everywhere), and TIED against this drawer's cardinality route on the "
                  "two shapes both can reach",
                  residue="contractibility of any fiber outside {EMPTY, TERMINAL} -- the "
                          "cross-wall note's (10.5) BC_2 -- is X1-gated for this row's OWN "
                          "cardinality route, which is why the row shipped naming it; it is "
                          "SUPPLIED by [B-72]'s `f14_status` through `x1_fiber_reading`, and the "
                          "residue records the reach of the route rather than an open debt"),
    )
    for row in rows:
        validate_row(row, F_COORDINATES)
    _require_no_phantom_green(rows)
    return rows


def row_by_name(rows: Tuple[LedgerRow, ...], coordinate: str) -> LedgerRow:
    """A by-name lookup into a ledger, with its required-subset validation at entry (§7.86)."""
    index = {row.coordinate: row for row in rows}
    _require_declared(coordinate, tuple(index), "ledger row")
    return index[coordinate]


def discharge_census(rows: Tuple[LedgerRow, ...]) -> Dict[str, int]:
    """How many rows this drawer computed, imported, or gated — the census a consumer reads instead
    of restating (napkin 0h)."""
    out = {name: 0 for name in DISCHARGES}
    for row in rows:
        out[row.discharge] += 1
    return out


# ---- §9: the exact nonclaims --------------------------------------------------------------------

@dataclass(frozen=True)
class Nonclaim:
    """One of §9's twelve exact nonclaims, with a flag saying whether THIS DRAWER can execute its
    refutation rather than restate it."""
    index: int
    statement: str
    executable: bool


def nonclaims() -> Tuple[Nonclaim, ...]:
    """§9's twelve, verbatim in substance. Seven are executable here; the gate refutes their
    negations rather than printing them back."""
    return (
        Nonclaim(1, "a two-point Sierpinski wall cannot replace the three-point fork: every cover "
                    "of its whole space contains the whole space", True),
        Nonclaim(2, "the site is only the seventeen-object selected product site; no powerset or "
                    "arbitrary-site descent theorem is asserted", True),
        Nonclaim(3, "Proposition 3.1 is special to the displayed deterministic three-cycle with "
                    "typed termination and refusal", False),
        Nonclaim(4, "the identity R/C/F sandwich does not erase the strict raw-to-closed OpCl "
                    "growth", True),
        Nonclaim(5, "M = id proves only the strict mixed-assembler control", False),
        Nonclaim(6, "F13 and F14 are not universally GREEN", True),
        Nonclaim(7, "CW3 records the exact statuses; it does not assert cross-wall invariance of "
                    "lift existence or canonicity", True),
        Nonclaim(8, "the global admitted-lift groupoid is empty, and this does not obstruct stack "
                    "descent", True),
        Nonclaim(9, "trivial inertia is proved only for the fully marked selected objects; no C_2 "
                    "ramification inertia or nearby-monodromy comparison is claimed", False),
        Nonclaim(10, "contractibility of the full-path extension fiber uses j = id; it is not a "
                     "density, pseudo-Kan, or hidden-path completion theorem", True),
        Nonclaim(11, "admission is exactly the mathematical Gamma = {+} filter; no physical, "
                     "empirical, application, safety, utility, execution, or adoption claim", True),
        Nonclaim(12, "the document remains a reviewed WORKING_DRAFT construction packet", False),
    )


# ---- the integrity identities (parameterized functions, poisonable by a gate; §7.82) ------------

def _require_site_cardinality(enumerated: int, closed_form: int, nonempty_products: int) -> None:
    """(1.8) computed two ways: the closed form 1 + 4·4 against the enumeration with the
    empty-coordinate identification, with the sixteen nonempty products beside them."""
    require(enumerated == closed_form == nonempty_products + 1, FullSiteIntegrityError,
            "the product site's cardinality agrees between the closed form 1 + 4*4 of (1.8), the "
            "direct enumeration with the empty-coordinate identification, and the sixteen nonempty "
            "products of section 1.3",
            "the two routes to the site cardinality disagree",
            enumerated=enumerated, closed_form=closed_form,
            nonempty_products=nonempty_products)


def _require_gluing(whole: Tuple[MaximalRecord, ...], glued: Tuple[MaximalRecord, ...]) -> None:
    """(3.11) as an integrity identity: the records enumerated directly over K equal the records
    glued from the two charts over their overlap."""
    require(set(whole) == set(glued) and len(whole) == len(glued), FullSiteIntegrityError,
            "the maximal records over K agree between direct enumeration and the (3.11) gluing "
            "across the mechanics generator {L+O, L+J} with overlap L",
            "the two routes to the maximal-record set over K disagree",
            n_direct=len(whole), n_glued=len(glued))


def _require_pushout(objects: Tuple[Any, ...], arrows: Tuple[Any, ...], left: ForkCategory,
                     right: ForkCategory, overlap: ForkCategory) -> None:
    """(6.2) as an integrity identity: the pushout's objects and arrows are the union of the two
    restrictions, and the overlap is exactly their intersection."""
    union_objects = set(left.objects) | set(right.objects)
    union_arrows = set(left.arrows) | set(right.arrows)
    meet_objects = set(left.objects) & set(right.objects)
    require(set(objects) == union_objects and set(arrows) == union_arrows
            and set(overlap.objects) == meet_objects and not overlap.arrows,
            FullSiteIntegrityError,
            "the strict pushout (6.2) P|_X = P|_U+ glued over P|_U0 with P|_U- has the union of "
            "the two restrictions' objects and arrows, and the overlap restriction is exactly "
            "their intersection with no arrows",
            "the pushout of restricted path categories is not the union over the overlap",
            n_objects=len(objects), n_union=len(union_objects), n_arrows=len(arrows),
            n_overlap_objects=len(overlap.objects), n_overlap_arrows=len(overlap.arrows))


def _require_ladder_downstream(rows: Tuple[LedgerRow, ...]) -> None:
    """The cross-wall note §12's ladder law, enforced on this drawer's own output:

        "A later gate is undefined downstream when an earlier required gate is unformed. A formed
         defect is not relabeled `UNFORMED`."

    So: no row may be `UNFORMED` while a later row carries a positive status, and no row may be
    both `FORMED_DEFECT` and relabeled."""
    unformed_at: Optional[int] = None
    for position, row in enumerate(rows):
        if row.status == CW_UNFORMED and unformed_at is None:
            unformed_at = position
        elif unformed_at is not None and row.status in (CW_EXACT, CW_EXACT_FORMED):
            require(False, FullSiteIntegrityError,
                    "the CW ladder's downstream-typing law holds: a later gate is "
                    "UNDEFINED_DOWNSTREAM when an earlier required gate is UNFORMED",
                    "a later clause carries a positive status below an unformed one",
                    unformed_position=unformed_at, positive_coordinate=row.coordinate)


def _require_no_phantom_green(rows: Tuple[LedgerRow, ...]) -> None:
    """THE SIGNATURE CHECK. No row may present a status this drawer did not earn as though it had.

    Concretely: any row whose discharge is `X1_GATED` or `UNDEFINED_DOWNSTREAM` must name a
    residue, and `computed_verdict` must refuse it. This is §7.80's inhabitation discipline moved
    from the empty domain to the missing ENGINE — the same disease (a positive verdict read off
    something that was never evaluated) at a different boundary."""
    offenders = tuple(row.coordinate for row in rows
                      if row.discharge in NON_COMPUTED_DISCHARGES and not row.residue)
    require(not offenders, FullSiteIntegrityError,
            "every row with a non-computed discharge names the residue that would supply it, so no "
            "positive status can be read as computed (the phantom-green guard)",
            "a non-computed row carries a status with no stated residue",
            n_offenders=len(offenders), offenders=offenders)


def _require_engine_agrees(shape: str, cardinality: Tuple[str, str],
                           engine: Tuple[str, str]) -> None:
    """THE RETYPE'S OWN LOAD-BEARING IDENTITY. On the two lift-fiber shapes a CARDINALITY decides,
    the imported engine reading must agree with the reading this drawer already had.

    Both routes are kept and tied rather than one replacing the other, because a discharge that
    agreed with the shipped route nowhere would be a second opinion, not a payment. The engine's
    vocabulary is [B-72]'s and this drawer's is the review's Repair-2 wording, so the comparison is
    made after an explicit translation — TRUE/FALSE against TRUE-NONEMPTY/FALSE-EMPTY, with
    UNDEFINED_DOWNSTREAM(F13) shared verbatim between them because [B-72] adopted it from here.

    Nothing ties on `X1_REQUIRED`: there the old route has no answer at all, which is the whole
    reason the row was gated."""
    require(cardinality == engine, FullSiteIntegrityError,
            "on the EMPTY and TERMINAL shapes the imported [B-72] reading of F13/F14 agrees with "
            "this drawer's own cardinality route, so the retype paid a residue rather than "
            "substituting a second opinion for a first",
            "the engine reading and the cardinality reading of one fiber disagree",
            shape=shape, cardinality_route=cardinality, engine_route=engine)


def _require_trivial_inertia(orders: Mapping[Any, int]) -> None:
    """Proposition 7.1 on THIS control's own lift field: every isotropy order is trivial.

    "Thus endpoint inertia is terminal." An order above 1 anywhere would make this the RED partner
    [B-72] rather than the reference GREEN control — same site, same mechanics, C₂ at the wall — so
    a breach here is not a disposition of the input, it is this drawer having become a different
    note. 0 is the empty groupoid's order and passes: it has no objects to carry isotropy."""
    offenders = tuple(sorted((str(k), v) for k, v in orders.items() if v > 1))
    require(not offenders, FullSiteIntegrityError,
            "Proposition 7.1's autoequivalence half holds on the declared lift field: every fiber's "
            "isotropy is trivial, which is what makes this the GREEN control and [B-72] -- C_2 at "
            "the wall -- the RED one",
            "a lift fiber of the reference control carries nontrivial inertia",
            n_offenders=len(offenders), offenders=offenders)


def _require_extension_forced(classified: str, read: str, contractible: bool) -> None:
    """Proposition 7.2 read two ways through [B-71], tied: `classify_extension`'s status, a direct
    `extension_status` of the constructed fiber, and the `is_contractible` flag.

    (7.2) says Ext^h_j ≃ 1, and [B-71]'s name for that is `COHERENTLY_FORCED`. The three readings
    traverse the iso-comma construction independently; two of them agreeing while the third does not
    is the instrument reading wrong."""
    require(classified == read == EXT_COHERENTLY_FORCED and contractible is True,
            FullSiteIntegrityError,
            "Proposition 7.2's fiber is COHERENTLY_FORCED by [B-71]'s classification, by a direct "
            "status read of the constructed iso-comma groupoid, and by its contractibility flag -- "
            "three routes through the imported machinery to the one conclusion Ext^h_j = 1",
            "the two status routes or the contractibility flag disagree at (7.2)",
            classified=classified, read=read, contractible=contractible)

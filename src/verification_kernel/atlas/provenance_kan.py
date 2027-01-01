"""atlas/provenance_kan.py — the provenance-bearing completion and extension-groupoid drawer

(the s66 wave-3 translation of the MECHANICS development
`developments/PROVENANCE_BEARING_PSEUDO_KAN_COMPLETION_AND_EXTENSION_GROUPOIDS.md`, working-tree
digest bb9cd012e4ed91e4, dated 2026-07-23, reviewed; charter
DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §8 row 71, whose own text says the note's "§5 finite
controls [are] gate-ready when X1 lands". X1 landed as `atlas/groupoid.py`, and this drawer is its
first downstream consumer. The note is WORKING_DRAFT — its §9 nonclaim 22 refuses adoption and a
stable `MCH-` identifier in as many words, and the `developments/` layer has no classification
instrument at all (intake §2 M-A) — so NOTHING here carries adoption authority. Nonclaim 21 ("this
working draft changes an ATLAS-TOOLS mechanism") is a statement about what the NOTE claims, not a
prohibition on this drawer; the intake page is the build authority.)

THE ONE SENTENCE. The note's headline (0.5) is

    coherently forced  ⟺  Ext^h_s(α) ≃ 1,

and its partner (0.6) is that |π₀ Ext^h_s(α)| = 1 does NOT imply it. Both sides of that pair are
finite-groupoid facts the moment the extension groupoid is CONSTRUCTED rather than described, and
constructing it is what this drawer does: §4.2's iso-comma model, built object by object and arrow
by arrow out of a declared restriction functor, handed to the X1 engine for axiom re-validation,
and then read with `is_contractible`. The engine's own `codiscrete_groupoid` docstring already
names this note ("the shape B-71's coherent forcedness = contractibility controls take"); this
module supplies the controls.

THE SECOND SENTENCE, which is the finding worth carrying upstream. CONTRACTIBILITY OF A HOM-OBJECT
IS THE SINGLE CRITERION ON BOTH SIDES OF THE NOTE. On the extension side it is (4.11). On the
SUPPORT side, §5.3's nonexistence verdict is reached by exactly the same read — "the
support-extension hom-category is not contractible, hence there is no biinitial completion" (5.10)
— and §2.5/Theorem 2.4's biinitiality is the same statement in the positive direction ("the
hom-category from (2.15) to every object (2.14) is contractible"). So `support_completion_status`
and `extension_status` in this module run the SAME engine read on two different hom-objects, and
§5.1's Proposition 5.1 and §5.5's GREEN are one theorem applied twice. The note does not say this
in one place; it is visible only once both halves are executable.

AN ENGINE IS JUDGED BY ITS CONSUMERS, and this drawer is judged by which of the note's statements
it pays. The map, statement by statement:

  SURFACE                              PAYS (note statement)
  ProvenanceSupport / provenance_support   (1.1) the finite provenance support with its ledger
  SupportFunctor / preserves_labels        (1.3) ℓ_S F = ℓ_R on the nose; §1.2's field preservation
  is_fully_faithful                        (1.8) and its four consequences; (5.6)
  boolean_shadow / image_shadow            (1.10) and §1.3: the Boolean shadow does NOT determine
  comma_objects / comma_terminal           (2.8)/(2.12) — Corollary 2.3's own hypothesis
  two_route_* plants                       (5.1)-(5.6) the free two-route support completion
  mediating_functors                       Prop 5.1's initiality, forced-and-unique, BY ENUMERATION
  completion_hom_groupoid                  §2.5/§5.3's support-extension hom-category
  support_completion_status                (1.12)/(5.10) UNDEFINED(NONTHIN_SUPPORT_COMPLETION)
  erasure_quotient                         §5.2 (5.7)/(5.8) the provenance-erasure RED
  RestrictionFunctor                       (4.2) ρ_s
  extension_groupoid                       (4.4)-(4.7) the iso-comma model of the homotopy fiber
  extension_status                         (4.12) the exact formation/ambiguity table
  extension_coordinates                    (4.14) the two independent low-dimensional coordinates
  residual_gauge                           (4.10), computed by TWO routes and tied
  pointed_sequence                         (4.13) the pointed exact sequence, exactness CHECKED
  strict_extension_set / strict_recovery   (4.16)/(4.17), Theorem 4.2, and (4.18)'s one-way failure
  select                                   (4.12a) and Theorem 4.1 items 5-7
  distributor_closure / ordered_middle_*   §3.4 (3.11)-(3.15) and (3.17)'s boxed nonimplication
  pentagon_holds / pentagon_census         §3.8 (3.10) and (3.38)'s boxed nonimplication
  coherent_sections / monodromy_*          §6.3 (6.7)-(6.10) and Theorem 6.1's necessary condition
  parameter_wall                           §6.4's three wall kinds, the third invisible pointwise
  packet_ledger / computed_verdict         (8.3)'s fourteen-coordinate status packet, (3.35)'s split
  nonclaim_row                             §9's twenty-three exact nonclaims, eight of them RED-able

WHAT THIS DRAWER DOES NOT HAVE, stated where a reader will trip over it. THE WEAK/COHERENT LAYER.
The X1 engine is STRICT — its own docstring measures the cost on A-9's iterated law — and this
drawer inherits that boundary exactly. Everything in the note above the 1-groupoid line is OUT OF
REDUCT and is typed, never approximated:

  * §2's packet bicolimits (Hypothesis 2.1), the pseudo-left-Kan universal property (2.6), and
    Theorem 2.2 — bicolimits in a horizontal bicategory, which nothing here models.
  * §2.5's Hypothesis 2.5 and Theorem 2.4's variable-support biinitiality, whose hom-objects are
    CATEGORIES of pseudonatural transformations and modifications, not the finite groupoids
    `completion_hom_groupoid` builds. What this drawer computes is the note's own §5.3 shadow of
    that statement: the hom-object of MEDIATORS in a locally discrete selected doctrine, which
    §5.1's closing paragraph explicitly declares locally discrete for exactly this reason.
  * §3.6/§3.7's homwise reflections, packet mates, and the mixed distributive modification (3.29a).
  * §7's mate recognition (7.5) and the pasted (7.8).
  * §5.4's Proposition 5.2, whose plant is the reviewed equipment of a DIFFERENT note
    (`FINITE_REALIZED_COMPARISON_EQUIPMENT_AND_MIXED_CELL.md`, §10's first dependency). It is
    recorded IMPORTED and not recomputed; the one piece of it stated self-containedly here —
    (5.15)'s E_0 = [2] against the truth-valued companions of the proof's last sentence — is
    computed as `nonrepresented_by_cardinality`.

Each of those is a `KanCoordinate` row in `packet_ledger()` carrying the discharge
`WEAK_LAYER_GATED`, and `computed_verdict` REFUSES a positive status on such a row by type. That
guard is the whole reason the ledger has two fields: a status this drawer cannot compute must not
be reported as one it did. (The pattern is `full_site_control.py`'s, whose `X1_GATED` discharge
named the engine boundary the same way one lane earlier; here the engine exists and the boundary
has moved up one level, to the weak layer.)

THE DECLARED REDUCT (§7.69's instantiation-clause discipline — the note quantifies over selected
(2,1)-categories of provenance supports, replete cell-restricted actual packet equipments,
pseudo-left-Kan extensions and homotopy fibers of transformation categories; the executable works
on a strictly smaller declared object, and NO statement in the note licenses the restriction, so
the clause is DECLARED here and OWED upstream):

  "On finite provenance supports presented as an explicit finite category (object set, arrow set,
   source/target, identities, composition table) together with a ledger realized as a pair of
   LABELLINGS of objects and arrows — the specialization of (1.1) in which the typing category P
   and the field category Λ are carried only through the values a selected 1-cell must preserve on
   the nose, which is the whole of (1.3)'s content at every use the note's finite controls make of
   it — and on finite groupoids N_glob, N_loc presented by explicit tables with ρ_s a strict
   functor between them, the iso-comma groupoid (4.4)-(4.7), its π₀, its isotropy, the (4.12)
   status, the (4.13) pointed exact sequence, the (4.16) strict fiber, Theorem 4.2's criterion,
   §5.1's initiality, §5.3's nonexistence verdict, §3.4's ordered-middle comparison, §3.8's
   associativity equation (3.10), and §6.3's section set are exact finite computations, and every
   verdict is decided by exhaustive enumeration."

Two riders on that clause, both load-bearing. FIRST: §5.1's own text declares the selected
completion category LOCALLY DISCRETE ("Regard this selected completion category as locally
discrete"), so the support half of the reduct is the note's own hypothesis, not a weakening — this
is the one place the note licenses its own finite realization. SECOND: §4.2's closing sentence
("In a general 2-category, first retain the selected extension category ... then take its declared
equivalence core or localization before applying (4.4)") is the note's own instruction for how to
descend to the groupoid case, and this drawer enters at the far end of it: the maximal subgroupoids
(4.1) are the DECLARED INPUTS here, not computed from a 2-category.

DISPOSITION DISCIPLINE (§7.72's ladder, kept separate by construction):
  SEMANTIC   — the (4.12) extension statuses, the (4.12a) selection coordinates, the (3.35) packet
               statuses, the §6.4 wall kinds, and the Theorem 4.2 clause values. Values in this
               drawer's codomain, drawn from declared constant tuples, never exceptions. An
               extension groupoid that is EMPTY is `IMPOSSIBLE` — a formed nonexistence result and
               the note's own (4.8), not malformed input.
  EPISTEMIC  — `WEAK_LAYER_GATED`, `IMPORTED` and `UNDEFINED_DOWNSTREAM`: "this is not known
               HERE", "this is recorded from elsewhere and not recomputed", and "this is not
               evaluated because an upstream coordinate is not formed". All three are values,
               never defaults, and none is ever promoted to a positive verdict.
  META-LEVEL — malformed presentations decline through the exception channel as typed
               `AtlasRefusal` leaves with registered `PROVENANCE_KAN_*` codes.
  INTEGRITY  — five theorem identities this drawer asserts about its OWN output raise
               `ProvenanceKanIntegrityError`, a RuntimeError outside the ValueError tree: the
               iso-comma lands in its own codomain, (4.10)'s two routes agree, (4.13) is exact at
               the automorphism spot, a mediating functor is functorial and label-preserving when
               re-verified from scratch, and the (4.12) status agrees with `is_contractible`.

THE DECLARED-vs-COMPUTED EMPTY SPLIT (§7.80 and the s66 refinements). This drawer consumes the
engine's split rather than re-deciding it: `groupoid(...)` refuses an empty DECLARATION, while
`empty_groupoid()` is a legitimate constructed VALUE. `extension_groupoid` therefore returns the
empty groupoid when α is outside the essential image of ρ_s — that is (4.8)'s IMPOSSIBLE row and
refusing it would make the drawer unable to state the note's own first classification item — and
every DECLARATION path (`provenance_support`, `support_functor`, `restriction_functor`) refuses an
empty presentation instead. A clause whose quantifier would come back positive on nothing at all
is reported `VACUOUS_ON_EMPTY` rather than `True` (see `strict_recovery`).

Every guard is an EXPLICIT raise and a PARAMETERIZED FUNCTION of its inputs (§7.82), so a gate can
feed it poison; nothing rides `assert`, so the taxonomy is identical under `python -O` (§4 ruling
5). Budgets refuse ABOVE the budget (§7.83). By-name lookups are governed by declared rosters
(§7.86). Exception messages are ASCII; Unicode mathematics lives in docstrings only. Exact
arithmetic only — this drawer is entirely combinatorial: ints, tuples, frozensets, no floats and no
rationals anywhere.

HOMONYMS SWEPT BEFORE NAMING (§7.71's instrument, at the CLASS-NAME grain the s66 wave proposed).
`ProvenanceRefusal` is live at `nonthin_comparison.py:239` and `Provenance`/`DeclaredProvenance`
are live classes, so nothing here is named bare `Provenance*` except the qualified
`ProvenanceSupport` (the note's own §1.1 term) and `ProvenanceKanIntegrityError`.
`SupportRefusal` (safety_kernel) and `SupportCellRefusal` (linear_packets) are live, so this
module's are `SupportShapeRefusal` and `SupportCompositionRefusal`. `SearchBudgetRefusal` is live
in `groupoid.py`, so this module's budget leaf is `KanBudgetRefusal`. Verified live at their
declarations before naming: `LedgerRow` (`full_site_control.py:1085`,
`execution_saturation.py:1476`), `Nonclaim` (`full_site_control.py:1257`,
`transmission_packets.py:1496`), `ExtensionFiber` (`linear_packets.py:1136`), `ExtensionReport`
(`finite_separation.py:1174`), `Restriction` (`path_doctrine.py:1252`), `RestrictionPresentation`
(`linear_packets.py:1075`), `Comparison` (`path_doctrine.py:1517`), `Component`
(`amalgamate.py:198`), `Skeleton` (`safety_kernel.py:333`), `FaithfulnessVerdict`
(`transcript.py:559`), and the `Packet*` family -- so this module's are `KanCoordinate`,
`NonclaimRow`,
`ExtensionClassification`, `RestrictionFunctor`, `MiddleComparison`, `GaugeSequence`,
`StrictRecovery` and `TwoRouteCompletion`. At the CONCEPT grain: "extension groupoid" is the
[A-22] and [B-82] phrase too — B-82's sense is `groupoid.py`'s and is CITED, never shadowed (this
module imports the engine and adds the iso-comma construction the engine's NONCLAIMS decline to
have); "Kan" collides with [B-24]'s DISTRIBUTOR_SUPPORT_REFLECTION_AND_SELECTED_PACKET_KAN_
COMPLETION, which is this note's §10 predecessor and is cited as such; "support" is an intake §4
INTRA-repo homonym (formed matrix cells / compact resolvers / Green-ring transport) and is used
here in §1.1's sense ONLY; "provenance" is live in `declaration_graph.py`'s witness-multiplicity
vocabulary, a genuinely different object (there it is a carried witness list, here a protected
ledger label); "section" is the intake's sixth ledger entry and is used here in Theorem 6.1's
sense (a section of a fibration), never `realized_image`'s polynomial section; "selector" is
`linear_packets.SelectorRefusal`'s word and this module's is `coherent_sections`.

NONCLAIMS. Beyond the note's own §9 list (23 items, none of which this drawer contradicts, and 8
of which its gate REFUTES as negations rather than restating), the declared reduct adds these:
  - NO BICATEGORY, NO PSEUDOFUNCTOR, NO BICOLIMIT, AND THEREFORE NO PSEUDO-KAN EXTENSION. Nothing
    here constructs PsLan_s T or verifies (2.6). §2 and §3.5-§3.7 are recorded, typed, and not
    computed. In particular `packet_ledger()`'s `PktPsLan` row is IMPORTED, and the word "Kan" in
    this module's name refers to the note it translates, not to an implemented Kan extension.
  - NO HOMOTOPY FIBER IN THE 2-CATEGORICAL SENSE. `extension_groupoid` builds §4.2's ISO-COMMA
    MODEL, which the note gives as an explicit model "for groupoids"; it does not construct
    hofib(ρ_s) in a general 2-category, and the note's own §4.1 explains why the two can differ
    when ρ_s is not an isofibration. `is_isofibration` is supplied so a consumer can check the
    hypothesis rather than assume it.
  - NO PARAMETER FAMILIES BEYOND A FINITE LOCAL SYSTEM. §6.1's cartesian fibration is realized only
    as a strict finite group action (the §6.3 plant); §6.4's wall kinds are computed by comparing
    two declared fibers and their transports, not by traversing a stratified base. The note's own
    "immediate next boundary" (§10) is the semialgebraic promotion, which is intake X3 and is not
    attempted.
  - NO π_k FOR k ≥ 2. (4.15) is named and not computed; finite groupoids have none.
  - NO CLAIM THAT THE TWO-ROUTE PLANT GENERALIZES. §9 nonclaim 19 in the note's own words, and
    §5.4's closing sentence: the finite GREEN "does not prove the existence of the support
    bireflection (3.19) in every provenance doctrine". `support_completion_status` is a verdict
    about a declared hom-object, never about a doctrine.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Tuple

from .groupoid import (COMPOSITION_ORDER, FiniteGroup, FiniteGroupoid, GroupoidAction, action,
                       codiscrete_groupoid, components, cyclic_group, deloop, discrete_groupoid,
                       empty_groupoid, groupoid, is_contractible, is_empty, is_equivalent,
                       homotopy_fixed_points, terminal_groupoid, vertex_group)
from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- typed conventions (§7.74: a convention rides as a field of the object it governs) ----------

SUPPORT_COMPOSITION_ORDER = COMPOSITION_ORDER
# `compose[(g, f)]` is g . f, the SAME convention the X1 engine carries, imported rather than
# restated so the two cannot drift. A support category and a groupoid built here compose alike.

IDENTITY_FIELD = "id"
# The reserved ledger field every identity arrow carries. §1.1 says the ledger "retains ... source
# and target actions, identities, composites"; making the identity field RESERVED is what turns
# "retains identities" into something a validator can fail, and it is the reason a completion
# cannot smuggle a new arrow in by labelling it as an identity.


# ---- the SEMANTIC rung: values in this drawer's codomain, never exceptions ----------------------

# (4.12): the exact formation/ambiguity table. The order below is the table's own row order, and
# `extension_status` evaluates it in that order because the note says so in as many words:
# "Formation is prior to every ambiguity row after the first."
EXT_UNFORMED = "UNFORMED"
EXT_IMPOSSIBLE = "IMPOSSIBLE"
EXT_COHERENTLY_FORCED = "COHERENTLY_FORCED"
EXT_GAUGE_AMBIGUOUS = "GAUGE_AMBIGUOUS"
EXT_COMPONENT_AMBIGUOUS = "COMPONENT_AMBIGUOUS"
EXTENSION_STATUSES: Tuple[str, ...] = (
    EXT_UNFORMED, EXT_IMPOSSIBLE, EXT_COHERENTLY_FORCED, EXT_GAUGE_AMBIGUOUS,
    EXT_COMPONENT_AMBIGUOUS)

# (4.12a): selection is an INDEPENDENT provenance coordinate, which is why it is a separate roster
# rather than four more rows above. The note is explicit that `SELECTED_EXTENSION` "can coexist
# with either GAUGE_AMBIGUOUS or COMPONENT_AMBIGUOUS".
SEL_NONE = "NONE"
SEL_COMPONENT = "SELECTED_COMPONENT"
SEL_EXTENSION = "SELECTED_EXTENSION"
SEL_RIGIDIFIED = "RIGIDIFIED"
SELECTION_COORDINATES: Tuple[str, ...] = (SEL_NONE, SEL_COMPONENT, SEL_EXTENSION, SEL_RIGIDIFIED)

# (3.35): the exact status split of the nonthin branch. Every string is the note's own, transcribed
# from its displayed table; `PS_UNFORMED` is (4.12)'s first row reused for a coordinate with no
# formation datum at all, which §8's dependency order (8.1) licenses ("No answer in (8.2)
# retroactively supplies an earlier missing datum").
PS_UNDEFINED_SUPPORT = "UNDEFINED(NONTHIN_SUPPORT_COMPLETION)"
PS_UNDEFINED_PACKET = "UNDEFINED(PACKET_ASSEMBLY)"
PS_DEFECT_COMPOSITOR = "DEFECT(COMPLETION_COMPOSITOR)"
PS_DEFECT_COHERENCE = "DEFECT(PROVENANCE_COHERENCE)"
PS_DEFECT_MIXED = "DEFECT(MIXED_DISTRIBUTIVE_LAW)"
PS_UNDEFINED_TOTAL_KZ = "UNDEFINED(TOTAL_KZ_COMPLETION)"
PS_EXACT = "EXACT"
PS_UNFORMED = "UNFORMED"
PACKET_STATUSES: Tuple[str, ...] = (
    PS_UNDEFINED_SUPPORT, PS_UNDEFINED_PACKET, PS_DEFECT_COMPOSITOR, PS_DEFECT_COHERENCE,
    PS_DEFECT_MIXED, PS_UNDEFINED_TOTAL_KZ, PS_EXACT, PS_UNFORMED)

# (3.35)'s left column, as a by-name roster (§7.86): missing datum -> status. Read it, never
# restate it; `status_of_missing_datum` is the only supported lookup.
MISSING_DATUM_STATUS: Mapping[str, str] = {
    "support_bireflection": PS_UNDEFINED_SUPPORT,
    "packet_lift_or_cross_law_creation": PS_UNDEFINED_PACKET,
    "formed_noninvertible_kappa": PS_DEFECT_COMPOSITOR,
    "invertible_pairwise_failed_associativity": PS_DEFECT_COHERENCE,
    "vertical_horizontal_failed_mixed_law": PS_DEFECT_MIXED,
    "no_total_bireflection": PS_UNDEFINED_TOTAL_KZ,
    "all_selected_hypotheses": PS_EXACT,
}

# THE DISCHARGE PROVENANCE — this drawer's own honesty axis, NOT a coordinate of the note. It
# records HOW a row is known, which is a different question from WHAT it says.
DISCHARGE_COMPUTED = "COMPUTED"                  # enumerated here, from declared finite sets
DISCHARGE_VIA_X1 = "COMPUTED_VIA_X1"             # computed here THROUGH the finite-groupoid engine
DISCHARGE_IMPORTED = "IMPORTED"                  # cited from another note; recorded, not recomputed
DISCHARGE_WEAK_LAYER = "WEAK_LAYER_GATED"        # needs the coherent/pseudo layer nothing here has
DISCHARGE_DOWNSTREAM = "UNDEFINED_DOWNSTREAM"    # an upstream coordinate is not formed
DISCHARGES: Tuple[str, ...] = (
    DISCHARGE_COMPUTED, DISCHARGE_VIA_X1, DISCHARGE_IMPORTED, DISCHARGE_WEAK_LAYER,
    DISCHARGE_DOWNSTREAM)

# The discharges that are NOT a computation performed here. `computed_verdict` refuses a status on
# any row carrying one: a positive status with a non-computed discharge is a phantom green.
NON_COMPUTED_DISCHARGES: FrozenSet[str] = frozenset(
    {DISCHARGE_IMPORTED, DISCHARGE_WEAK_LAYER, DISCHARGE_DOWNSTREAM})

# Theorem 4.2's clause values. `VACUOUS_ON_EMPTY` is §7.80 at this drawer's grain: clause 2 is
# "the strict vertical fiber has only identity arrows", universally quantified over its arrows, so
# on an empty fiber it would come back True for want of a counterexample.
CLAUSE_TRUE = "TRUE"
CLAUSE_FALSE = "FALSE"
CLAUSE_VACUOUS = "VACUOUS_ON_EMPTY"
CLAUSE_VALUES: Tuple[str, ...] = (CLAUSE_TRUE, CLAUSE_FALSE, CLAUSE_VACUOUS)

# §6.4's three kinds of parameter wall. The third is the one the note calls invisible to any
# pointwise extension census, and `parameter_wall` is what makes that word a computation.
WALL_COMPONENT = "COMPONENT_WALL"
WALL_GAUGE = "GAUGE_WALL"
WALL_MONODROMY = "MONODROMY_WALL"
WALL_NONE = "NO_WALL"
WALL_KINDS: Tuple[str, ...] = (WALL_COMPONENT, WALL_GAUGE, WALL_MONODROMY, WALL_NONE)

# (8.3)'s status packet, in the note's displayed order. §7.86's by-name roster for the ledger.
PACKET_COORDINATES: Tuple[str, ...] = (
    "SuppBiRef", "PktPointwiseCand", "PktCreate", "PktPsLan", "Ext_h", "pi0_Ext_h", "Aut_Ext",
    "SelComponent", "SelExtension", "kappa_h", "Pent", "MixedDist", "Mates", "Real")

# (5.15): E_0 = [2], with literal elements rho and beta. The only piece of §5.4 stated
# self-containedly in this note; the rest of Proposition 5.2 rides the reviewed equipment plant of
# `FINITE_REALIZED_COMPARISON_EQUIPMENT_AND_MIXED_CELL.md` and is IMPORTED, never recomputed here.
ROUTE_CELL_CARDINALITY = 2

# Default enumeration budgets (§7.83: refuse ABOVE the budget, never silently truncate).
COMMA_BUDGET = 100000
EXTENSION_BUDGET = 100000
MEDIATOR_BUDGET = 100000


# ---- the META-LEVEL rung: malformed presentations, declined -------------------------------------

class EmptyProvenanceSupportRefusal(EmptyPresentationRefusal):
    """A declared provenance support, functor, restriction, or roster is empty. §7.80 at this
    drawer's grain, and the reason is sharp: full faithfulness (1.8), label preservation (1.3),
    faithfulness, and Theorem 4.2's clause 2 are ALL universally quantified over arrows, so on an
    empty presentation each comes back positive for want of a counterexample. A consumer reading
    `is_fully_faithful=True` off a support with no objects has read the empty quantifier, not a
    conservative completion -- and the note's own conservativity claim (1.8) is about the four
    things a completion must not do to arrows that exist."""
    code = "PROVENANCE_KAN_EMPTY_PRESENTATION"


class SupportShapeRefusal(AtlasRefusal):
    """The declared provenance support does not hold together as a directed graph with identities:
    a repeated or unhashable object or arrow, a source/target landing outside the object set, an
    object with no declared identity or with more than one, an identity that is not an endo-arrow
    at its own object, or two objects sharing one identity. Checked before any composition law is
    read, so a malformed graph is refused as a malformed graph rather than surfacing as a KeyError
    inside associativity."""
    code = "PROVENANCE_KAN_SUPPORT_SHAPE"


class SupportCompositionRefusal(AtlasRefusal):
    """The composition table of a declared provenance support is partial on composable pairs,
    defines a non-composable pair, lands outside the arrow set, has the wrong source or target, or
    fails a unit or associativity law. A table written to the opposite composition convention
    typically fails at the non-composable-pair check, which is why SUPPORT_COMPOSITION_ORDER is a
    module constant imported from the engine rather than a comment."""
    code = "PROVENANCE_KAN_SUPPORT_COMPOSITION"


class LabelLedgerRefusal(AtlasRefusal):
    """The declared ledger (1.1) is not a labelling this doctrine can protect: an object or arrow
    with no declared label, a non-identity arrow carrying the reserved identity field, or an
    identity arrow carrying anything else.

    NOT raised when a FUNCTOR fails to preserve labels. That is (1.3) failing, which is a
    mathematical property of well-formed data -- exactly what the provenance-erasure quotient (5.7)
    is -- and it is reported by `preserves_labels` as a VALUE. A drawer that refused to build q
    could not state §5.2."""
    code = "PROVENANCE_KAN_LABEL_LEDGER"


class FunctorShapeRefusal(AtlasRefusal):
    """A declared functor between supports or between groupoids is not one: the object or arrow map
    is partial, lands outside the target, does not preserve source/target, does not send an
    identity to an identity, or does not preserve a composite. Deliberately the GENERAL surface, so
    a gate can feed it an adversary; a builder that could only produce functors could not be
    trusted to detect a non-functor."""
    code = "PROVENANCE_KAN_FUNCTOR_SHAPE"


class BoundaryObjectRefusal(AtlasRefusal):
    """A declared datum named an object, arrow, or value outside its carrier: the local
    transformation alpha (4.3) is not an object of N_loc, or a selected extension e is not an
    object of the extension groupoid. Named for the note's own word -- alpha is the BOUNDARY
    trivialization the whole of §4.4 is relative to -- because 'object not found' would hide which
    of the three carriers was meant."""
    code = "PROVENANCE_KAN_BOUNDARY_OBJECT"


class CompositorRefusal(AtlasRefusal):
    """A compositor assignment for (3.10) is not admissible: a value outside the declared
    coefficient group, a missing pair, or a NONABELIAN coefficient group.

    The last one is a reduct boundary stated as a refusal rather than a silent wrong answer. §3.8's
    plant takes every packet hom-groupoid to be BC_2 and every functor to be the identity, so both
    sides of (3.10) collapse to products in the coefficient group; with a nonabelian group the
    order of the two pastings stops being irrelevant and this reduct does not model the horizontal
    composition that would fix it."""
    code = "PROVENANCE_KAN_COMPOSITOR"


class OrderRefusal(AtlasRefusal):
    """A declared order for §3.4's distributor closure is not a partial order on its carrier:
    non-reflexive, non-transitive, non-antisymmetric, or naming a point outside the carrier. The
    closure (3.14) is computed FROM this order, so an unvalidated order would produce a closure
    that is not a distributor and an ordered-middle verdict about nothing."""
    code = "PROVENANCE_KAN_ORDER"


class CoordinateNameRefusal(AtlasRefusal):
    """A by-name lookup asked for a name outside its declared roster: a packet coordinate not in
    PACKET_COORDINATES, a missing datum not in MISSING_DATUM_STATUS, a status not in
    PACKET_STATUSES, a discharge not in DISCHARGES, or a nonclaim index outside §9's range. §7.86:
    a consumer can only be hardened against a roster if the roster is an object, so the refusal
    carries it."""
    code = "PROVENANCE_KAN_COORDINATE_NAME"


class KanBudgetRefusal(AtlasRefusal):
    """An exhaustive enumeration would exceed its declared budget (§7.83: refuse ABOVE the budget).
    Every search here is brute force by design -- the iso-comma object set, the comma category, the
    mediating-functor search -- and each is correct rather than clever. Silently truncating one
    would turn 'exactly one mediator' into 'one mediator was found', which is a different theorem."""
    code = "PROVENANCE_KAN_BUDGET"


class WeakLayerRefusal(AtlasRefusal):
    """A verdict was requested from a ledger row this drawer does not compute -- a row whose
    discharge is `WEAK_LAYER_GATED`, `IMPORTED`, or `UNDEFINED_DOWNSTREAM`. The phantom-green
    guard: the note's §2, §3.5-§3.7 and §7 live above the strict 1-groupoid line the X1 engine
    draws, and a positive status read off one of those rows would be this drawer claiming a
    bicategorical computation it never performed. Read `packet_ledger()` for the status; call
    `computed_verdict` only where the discharge says the drawer earned it."""
    code = "PROVENANCE_KAN_WEAK_LAYER"


# ---- the INTEGRITY rung: this drawer's own certified identities, failing at runtime --------------

class ProvenanceKanIntegrityError(AtlasIntegrityError):
    """A theorem invariant this drawer asserts about its OWN output did not hold on well-formed
    input. Five of them: the iso-comma construction lands in its own codomain, (4.10)'s two
    independent routes to the residual gauge agree, (4.13) is exact at the automorphism spot, a
    mediating functor re-verified from scratch is functorial and label-preserving, and the (4.12)
    status agrees with the engine's `is_contractible`. A RuntimeError outside the ValueError tree:
    a caller's malformed-input handler must not swallow the instrument reading wrong."""
    code = "PROVENANCE_KAN_INTEGRITY"


# ---- §1. the selected provenance-support doctrine ------------------------------------------------

@dataclass(frozen=True)
class ProvenanceSupport:
    """A finite provenance support (1.1): a finite category together with its ledger.

      objects, arrows          the carriers, in a declared order (sets, no repeats)
      source, target           arrow -> object, total
      identity                 object -> its identity arrow
      compose                  (g, f) -> g . f, total on composable pairs
      object_labels            the ledger's type coordinate on objects
      arrow_labels             the ledger's provenance/field coordinate on arrows
      composition_order        the convention this table is written to (§7.74)

    The ledger is the pair of labellings, per the module's declared reduct: (1.3)'s condition
    ell_S . F = ell_R on a selected 1-cell is exactly label preservation, which is the whole of
    what §5's finite controls use it for. §5.1's "The labels rho and beta are protected provenance"
    is this field, and §5.2's RED is a functor that does not preserve it.

    Build with `provenance_support(...)`; do not hand-construct, or the category axioms and the
    ledger conditions are unvalidated."""
    objects: Tuple[Any, ...]
    arrows: Tuple[Any, ...]
    source: Mapping[Any, Any]
    target: Mapping[Any, Any]
    identity: Mapping[Any, Any]
    compose: Mapping[Tuple[Any, Any], Any]
    object_labels: Mapping[Any, Any]
    arrow_labels: Mapping[Any, Any]
    composition_order: str = SUPPORT_COMPOSITION_ORDER

    def hom(self, x: Any, y: Any) -> Tuple[Any, ...]:
        """The arrows x -> y, in declared arrow order. (1.8) is a statement about these sets."""
        _require_support_object(self, x)
        _require_support_object(self, y)
        return tuple(a for a in self.arrows if self.source[a] == x and self.target[a] == y)

    def is_identity(self, a: Any) -> bool:
        return a in self.arrows and a == self.identity[self.source[a]]


def provenance_support(objects, arrows, source, target, identity, compose,
                       object_labels, arrow_labels) -> ProvenanceSupport:
    """Build and VALIDATE a finite provenance support: the graph shape, the identities, the
    composition table (totality on composable pairs, closure, source/target, unit laws,
    associativity), and the ledger (totality, and the reserved identity field in both directions).

    REFUSES THE EMPTY DECLARATION, for the reason in `EmptyProvenanceSupportRefusal`. Deliberately
    the GENERAL surface: a table that is associative with a wrong unit, or a ledger that labels a
    non-identity as an identity, is EXPRESSIBLE here so a gate can plant it."""
    obj, arr = tuple(objects), tuple(arrows)
    if not obj:
        raise EmptyProvenanceSupportRefusal(
            "a provenance support with no objects has no hom-sets, so full faithfulness, label "
            "preservation and faithfulness are all vacuously satisfied on it", n_objects=0)
    _require_distinct_carrier(obj, "support objects")
    _require_distinct_carrier(arr, "support arrows")
    obj_set, arr_set = set(obj), set(arr)

    for a in arr:
        for role, table in (("source", source), ("target", target)):
            if a not in table:
                raise SupportShapeRefusal(f"the {role} map is partial", arrow=a, role=role)
            if table[a] not in obj_set:
                raise SupportShapeRefusal(f"an arrow's {role} is not a declared object",
                                          arrow=a, role=role, value=table[a])
    for x in obj:
        if x not in identity:
            raise SupportShapeRefusal("an object has no declared identity arrow", object_name=x)
        e = identity[x]
        if e not in arr_set:
            raise SupportShapeRefusal("a declared identity is not a declared arrow",
                                      object_name=x, value=e)
        if source[e] != x or target[e] != x:
            raise SupportShapeRefusal("a declared identity is not an endo-arrow at its object",
                                      object_name=x, arrow=e)
    if len({identity[x] for x in obj}) != len(obj):
        raise SupportShapeRefusal("two objects share one identity arrow", n_objects=len(obj))

    composable = {(g, f) for f in arr for g in arr if target[f] == source[g]}
    declared = set(compose)
    missing, extra = composable - declared, declared - composable
    if missing:
        raise SupportCompositionRefusal(
            "the composition table is missing a composable pair; composability is "
            "target(f) == source(g) for the entry (g, f)",
            n_missing=len(missing), sample=tuple(sorted(missing, key=repr))[:3])
    if extra:
        raise SupportCompositionRefusal(
            "the composition table defines a NON-composable pair; a table written to the opposite "
            "composition convention typically fails here",
            n_extra=len(extra), sample=tuple(sorted(extra, key=repr))[:3])
    for (g, f), h in compose.items():
        if h not in arr_set:
            raise SupportCompositionRefusal("a composite is not a declared arrow", pair=(g, f),
                                            value=h)
        if source[h] != source[f] or target[h] != target[g]:
            raise SupportCompositionRefusal(
                "a composite has the wrong source or target; g . f must run source(f) -> target(g)",
                pair=(g, f), value=h, expected=(source[f], target[g]),
                actual=(source[h], target[h]))
    for f in arr:
        if compose[(identity[target[f]], f)] != f or compose[(f, identity[source[f]])] != f:
            raise SupportCompositionRefusal("a unit law fails at an arrow", arrow=f)
    for f in arr:
        for g in arr:
            if target[f] != source[g]:
                continue
            for h in arr:
                if target[g] != source[h]:
                    continue
                left = compose[(compose[(h, g)], f)]
                right = compose[(h, compose[(g, f)])]
                if left != right:
                    raise SupportCompositionRefusal("associativity fails at a composable triple",
                                                    triple=(h, g, f), left=left, right=right)

    for x in obj:
        if x not in object_labels:
            raise LabelLedgerRefusal("the object ledger is partial", object_name=x)
    for a in arr:
        if a not in arrow_labels:
            raise LabelLedgerRefusal("the arrow ledger is partial", arrow=a)
        is_id = a == identity[source[a]] and source[a] == target[a]
        if is_id and arrow_labels[a] != IDENTITY_FIELD:
            raise LabelLedgerRefusal(
                "an identity arrow carries a ledger field other than the reserved identity field",
                arrow=a, declared=arrow_labels[a], reserved=IDENTITY_FIELD)
        if not is_id and arrow_labels[a] == IDENTITY_FIELD:
            raise LabelLedgerRefusal(
                "a non-identity arrow carries the reserved identity field, which would let a born "
                "arrow enter the doctrine disguised as retained old data",
                arrow=a, reserved=IDENTITY_FIELD)

    return ProvenanceSupport(
        objects=obj, arrows=arr, source=dict(source), target=dict(target),
        identity=dict(identity), compose=dict(compose), object_labels=dict(object_labels),
        arrow_labels=dict(arrow_labels))


@dataclass(frozen=True)
class SupportFunctor:
    """A functor of provenance supports, with its source and target carried so every read is total.

    Label preservation (1.3) is NOT a field and NOT validated at construction: it is the property
    that distinguishes a SELECTED 1-cell of the doctrine (1.2) from a bare functor, it is exactly
    what §5.2's quotient q fails, and a drawer that refused to build q could not state the note's
    own provenance-erasure RED. Read it with `preserves_labels`."""
    source: ProvenanceSupport
    target: ProvenanceSupport
    on_objects: Mapping[Any, Any]
    on_arrows: Mapping[Any, Any]


def support_functor(source: ProvenanceSupport, target: ProvenanceSupport,
                    on_objects: Mapping[Any, Any],
                    on_arrows: Mapping[Any, Any]) -> SupportFunctor:
    """Build and VALIDATE a functor of provenance supports: totality, landing in the target,
    preservation of source/target, of identities, and of every composite."""
    _require_functor_tables(source.objects, source.arrows, set(target.objects),
                            set(target.arrows), on_objects, on_arrows, "support")
    for a in source.arrows:
        fa = on_arrows[a]
        if target.source[fa] != on_objects[source.source[a]] \
                or target.target[fa] != on_objects[source.target[a]]:
            raise FunctorShapeRefusal("a functor does not preserve the source or target of an "
                                      "arrow", arrow=a, image=fa)
    for x in source.objects:
        if on_arrows[source.identity[x]] != target.identity[on_objects[x]]:
            raise FunctorShapeRefusal("a functor does not send an identity to an identity",
                                      object_name=x)
    for (g, f), h in source.compose.items():
        if on_arrows[h] != target.compose[(on_arrows[g], on_arrows[f])]:
            raise FunctorShapeRefusal("a functor does not preserve a composite", pair=(g, f))
    return SupportFunctor(source=source, target=target, on_objects=dict(on_objects),
                          on_arrows=dict(on_arrows))


def compose_support_functors(outer: SupportFunctor, inner: SupportFunctor) -> SupportFunctor:
    """The composite `outer . inner`, re-validated as a functor from scratch. §5.2's whole content
    is a property of the COMPOSITE q . s_par, so building it is not a convenience."""
    if inner.target is not outer.source and inner.target != outer.source:
        raise FunctorShapeRefusal("the two functors are not composable: the inner target is not "
                                  "the outer source",
                                  inner_target_objects=len(inner.target.objects),
                                  outer_source_objects=len(outer.source.objects))
    return support_functor(
        inner.source, outer.target,
        {x: outer.on_objects[inner.on_objects[x]] for x in inner.source.objects},
        {a: outer.on_arrows[inner.on_arrows[a]] for a in inner.source.arrows})


def preserves_labels(functor: SupportFunctor, *, objects: Optional[Tuple[Any, ...]] = None,
                     arrows: Optional[Tuple[Any, ...]] = None) -> bool:
    """(1.3): ell_S . F = ell_R on the nose. This is what makes a functor a SELECTED 1-cell of the
    doctrine (1.2), and §5.2's q . s_par is the note's own witness that a functor can exist
    without it.

    The optional rosters restrict the check to a declared PROTECTED subset, which is what §5.1
    actually asks for: "The labels rho and beta are protected provenance", and the completion
    doctrine's item 4 asks for "strict preservation of all four chosen arrows and both labels" --
    the four chosen arrows as ARROWS, the two labels as LABELS. A mediator into a target that
    names its born legs differently is still a morphism of the doctrine; a mediator that loses
    which route is rho is not. Both rosters default to the whole carrier, which is the right
    reading for the erasure quotient, where the old arrows are the ones that collide."""
    obj_roster = functor.source.objects if objects is None else tuple(objects)
    arr_roster = functor.source.arrows if arrows is None else tuple(arrows)
    for x in obj_roster:
        _require_support_object(functor.source, x)
    for a in arr_roster:
        if a not in functor.source.arrows:
            raise BoundaryObjectRefusal("a protected-label roster named an arrow outside the "
                                        "functor's source", role="protected arrow", declared=a,
                                        n_arrows=len(functor.source.arrows))
    return (all(functor.target.object_labels[functor.on_objects[x]]
                == functor.source.object_labels[x] for x in obj_roster)
            and all(functor.target.arrow_labels[functor.on_arrows[a]]
                    == functor.source.arrow_labels[a] for a in arr_roster))


def protected_data(completion: TwoRouteCompletion) -> Tuple[Tuple[Any, ...], Tuple[Any, ...]]:
    """(the objects, the arrows) a mediator out of this completion must preserve the LABELS of:
    the two old endpoints and the arrows between them, identities included. §5.1's protected
    provenance, as an object rather than as a convention."""
    support = completion.support
    return ((completion.old_source, completion.old_target),
            (support.identity[completion.old_source], support.identity[completion.old_target],
             completion.rho_arrow, completion.beta_arrow))


def is_faithful(functor: SupportFunctor) -> bool:
    """Injective on each hom-set. (5.8) is exactly this failing: q . s_par sends rho and beta to
    one arrow."""
    seen: Dict[Tuple[Any, Any, Any], Any] = {}
    for a in functor.source.arrows:
        key = (functor.source.source[a], functor.source.target[a], functor.on_arrows[a])
        if key in seen and seen[key] != a:
            return False
        seen[key] = a
    return True


def is_full(functor: SupportFunctor) -> bool:
    """Surjective on each hom-set between objects in the image."""
    for x in functor.source.objects:
        for y in functor.source.objects:
            image = {functor.on_arrows[a] for a in functor.source.hom(x, y)}
            if set(functor.target.hom(functor.on_objects[x], functor.on_objects[y])) != image:
                return False
    return True


def is_fully_faithful(functor: SupportFunctor) -> bool:
    """(1.8): R(r, r') -> Rbar(sr, sr') is a bijection for all OLD objects. The note spells out the
    four consequences -- the completion creates no new arrow between old objects, identifies no old
    parallel arrows, changes no old equation, and forgets no old ledger value -- and the first two
    are exactly fullness and faithfulness. (5.6) is this predicate on the two-route plant."""
    return is_faithful(functor) and is_full(functor)


def boolean_shadow(support: ProvenanceSupport) -> FrozenSet[Tuple[Any, Any]]:
    """The truth-valued shadow (1.10)/(3.23): the set of ordered object pairs whose hom-set is
    inhabited. §1.3's point is that this does NOT determine the support -- two completions may
    share it and differ in parallel arrows, factorization witnesses, mixed squares, equations,
    automorphisms, or provenance labels -- and §5.2 exhibits the pair."""
    return frozenset((x, y) for x in support.objects for y in support.objects
                     if support.hom(x, y))


def image_shadow(functor: SupportFunctor,
                 objects: Optional[Tuple[Any, ...]] = None) -> FrozenSet[Tuple[Any, Any]]:
    """The truth-valued ENDPOINT support of a functor: the pairs of source objects whose images
    have an inhabited hom-set. §5.2 turns on "The composite q . s_par has the same truth-valued
    endpoint support as (5.5)", which is this frozenset being equal for the two functors."""
    roster = functor.source.objects if objects is None else tuple(objects)
    for x in roster:
        _require_support_object(functor.source, x)
    return frozenset((x, y) for x in roster for y in roster
                     if functor.target.hom(functor.on_objects[x], functor.on_objects[y]))


# ---- §2.3/§2.4: the comma category and its terminal object ---------------------------------------

def comma_objects(functor: SupportFunctor, x: Any, *,
                  budget: int = COMMA_BUDGET) -> Tuple[Tuple[Any, Any], ...]:
    """(2.8): the objects of (F down x), namely pairs (r, u) with u : F(r) -> x in the target."""
    _require_support_object(functor.target, x)
    total = len(functor.source.objects) * max(1, len(functor.target.arrows))
    _require_budget(total, budget, "comma-category objects")
    return tuple((r, u) for r in functor.source.objects
                 for u in functor.target.hom(functor.on_objects[r], x))


def comma_terminal(functor: SupportFunctor, x: Any, *,
                   budget: int = COMMA_BUDGET) -> Optional[Tuple[Any, Any]]:
    """The terminal object of (F down x) if it has one, else None.

    An arrow (r, u) -> (r', u') of the comma category is an h : r -> r' with u' . F(h) = u; a
    terminal object receives EXACTLY ONE arrow from every object. Corollary 2.3's proof rests on
    (2.12) -- that (r, 1_{sr}) is terminal in (s down sr) whenever s is fully faithful -- and this
    is that hypothesis made checkable. The corollary's CONCLUSION is a bicolimit statement and is
    out of reduct; its hypothesis is finite and is paid here."""
    objs = comma_objects(functor, x, budget=budget)
    for candidate in objs:
        r_prime, u_prime = candidate
        if all(sum(1 for h in functor.source.hom(r, r_prime)
                   if functor.target.compose[(u_prime, functor.on_arrows[h])] == u) == 1
               for (r, u) in objs):
            return candidate
    return None


# ---- §5.1-§5.3: the two-route support plants -----------------------------------------------------

def two_route_support() -> ProvenanceSupport:
    """(5.1): R_par -- two objects s, t, their identities, and two DISTINCT parallel arrows
    rho, beta : s => t whose labels are protected provenance."""
    obj = ("s", "t")
    ids = {"s": ("id", "s"), "t": ("id", "t")}
    arr = (ids["s"], ids["t"], "rho", "beta")
    src = {ids["s"]: "s", ids["t"]: "t", "rho": "s", "beta": "s"}
    tgt = {ids["s"]: "s", ids["t"]: "t", "rho": "t", "beta": "t"}
    comp = _unit_composites(arr, src, tgt, ids)
    return provenance_support(
        obj, arr, src, tgt, ids, comp,
        {"s": "S", "t": "T"},
        {ids["s"]: IDENTITY_FIELD, ids["t"]: IDENTITY_FIELD, "rho": "rho", "beta": "beta"})


@dataclass(frozen=True)
class TwoRouteCompletion:
    """A rigid two-route completion under R_par: §5.1's selected completion objects, whose data is
    "a declared rho-factorization object and its two arrows, a declared beta-factorization object
    and its two arrows, the equations that their composites are rho and beta, and strict
    preservation of all four chosen arrows and both labels".

    The declared data is carried EXPLICITLY because §5.1's closing caveat is that dropping it
    breaks initiality: "If completion objects merely assert that some factorizations exist but do
    not select them, the initiality conclusion need not hold." `mediating_functors(selected=False)`
    is that caveat, executable."""
    support: ProvenanceSupport
    old_source: Any
    old_target: Any
    rho_arrow: Any
    beta_arrow: Any
    rho_mid: Any
    rho_leg_in: Any
    rho_leg_out: Any
    beta_mid: Any
    beta_leg_in: Any
    beta_leg_out: Any


def two_route_completion_of(support: ProvenanceSupport, old_source: Any, old_target: Any,
                            rho_arrow: Any, beta_arrow: Any,
                            rho_mid: Any, rho_leg_in: Any, rho_leg_out: Any,
                            beta_mid: Any, beta_leg_in: Any, beta_leg_out: Any
                            ) -> TwoRouteCompletion:
    """Build and VALIDATE a rigid two-route completion: every named object and arrow is declared,
    the legs run s -> mid -> t, and (5.4)'s two equations hold in the target's own table.

    Deliberately PERMITS rho_arrow == beta_arrow, so §5.2's quotient is expressible as a completion
    object. That is not an oversight: the quotient IS a completion of the underlying category, and
    the note's point is that it is not a legal one IN THE PROVENANCE DOCTRINE -- a statement about
    labels, reported by `preserves_labels`, not about shape."""
    for role, item, carrier in (
            ("old source", old_source, support.objects), ("old target", old_target,
                                                          support.objects),
            ("rho midpoint", rho_mid, support.objects), ("beta midpoint", beta_mid,
                                                         support.objects),
            ("rho arrow", rho_arrow, support.arrows), ("beta arrow", beta_arrow, support.arrows),
            ("rho leg in", rho_leg_in, support.arrows), ("rho leg out", rho_leg_out,
                                                         support.arrows),
            ("beta leg in", beta_leg_in, support.arrows), ("beta leg out", beta_leg_out,
                                                           support.arrows)):
        if item not in carrier:
            raise BoundaryObjectRefusal(f"the declared {role} is not in the completion's carrier",
                                        role=role, declared=item)
    for label, leg_in, leg_out, mid, old in (
            ("rho", rho_leg_in, rho_leg_out, rho_mid, rho_arrow),
            ("beta", beta_leg_in, beta_leg_out, beta_mid, beta_arrow)):
        if support.source[leg_in] != old_source or support.target[leg_in] != mid:
            raise SupportShapeRefusal(f"the {label} in-leg does not run from the old source to "
                                      "the declared midpoint", role=label, arrow=leg_in)
        if support.source[leg_out] != mid or support.target[leg_out] != old_target:
            raise SupportShapeRefusal(f"the {label} out-leg does not run from the declared "
                                      "midpoint to the old target", role=label, arrow=leg_out)
        if support.compose[(leg_out, leg_in)] != old:
            raise SupportCompositionRefusal(
                f"the declared {label} factorization does not compose to the old arrow, so (5.4) "
                "fails in this target", role=label,
                composite=support.compose[(leg_out, leg_in)], expected=old)
    return TwoRouteCompletion(
        support=support, old_source=old_source, old_target=old_target, rho_arrow=rho_arrow,
        beta_arrow=beta_arrow, rho_mid=rho_mid, rho_leg_in=rho_leg_in, rho_leg_out=rho_leg_out,
        beta_mid=beta_mid, beta_leg_in=beta_leg_in, beta_leg_out=beta_leg_out)


def two_route_completion() -> TwoRouteCompletion:
    """(5.2)-(5.4): Rbar_par -- objects s, i, b, t; generating arrows a : s -> i, c : i -> t,
    d : s -> b, e : b -> t; the old arrows rho, beta; modulo EXACTLY c.a = rho and e.d = beta.

    "There is no relation identifying the two routes", and (5.6) records the consequence: the
    hom-set Rbar_par(s, t) is still {rho, beta}, so the endpoint inclusion is fully faithful and
    "the two new length-two words are equal to their own old provenance arrows, not to each
    other"."""
    obj = ("s", "i", "b", "t")
    ids = {x: ("id", x) for x in obj}
    arr = tuple(ids[x] for x in obj) + ("a", "c", "d", "e", "rho", "beta")
    src = dict({ids[x]: x for x in obj},
               **{"a": "s", "c": "i", "d": "s", "e": "b", "rho": "s", "beta": "s"})
    tgt = dict({ids[x]: x for x in obj},
               **{"a": "i", "c": "t", "d": "b", "e": "t", "rho": "t", "beta": "t"})
    comp = _unit_composites(arr, src, tgt, ids)
    comp[("c", "a")] = "rho"
    comp[("e", "d")] = "beta"
    support = provenance_support(
        obj, arr, src, tgt, ids, comp,
        {"s": "S", "i": "I", "b": "B", "t": "T"},
        dict({ids[x]: IDENTITY_FIELD for x in obj},
             **{"a": "a", "c": "c", "d": "d", "e": "e", "rho": "rho", "beta": "beta"}))
    return two_route_completion_of(support, "s", "t", "rho", "beta",
                                   "i", "a", "c", "b", "d", "e")


def two_route_inclusion() -> SupportFunctor:
    """(5.5): the endpoint inclusion s_par : R_par -> Rbar_par, on which (5.6) is a computation."""
    small, big = two_route_support(), two_route_completion().support
    return support_functor(
        small, big, {"s": "s", "t": "t"},
        {("id", "s"): ("id", "s"), ("id", "t"): ("id", "t"), "rho": "rho", "beta": "beta"})


def erasure_quotient() -> Tuple[TwoRouteCompletion, SupportFunctor]:
    """(5.7): the quotient Rbar_par / (rho = beta) and the quotient functor q.

    The returned completion is a legal rigid two-route completion of the underlying CATEGORY -- its
    two factorization objects and their equations are all present -- and that is the point: shape
    alone cannot see the erasure. (5.8) is `preserves_labels(q)` returning False and
    `is_faithful(compose_support_functors(q, s_par))` returning False, while `boolean_shadow` and
    `image_shadow` return the same values as for s_par."""
    big = two_route_completion().support
    obj = ("s", "i", "b", "t")
    ids = {x: ("id", x) for x in obj}
    arr = tuple(ids[x] for x in obj) + ("a", "c", "d", "e", "r")
    src = dict({ids[x]: x for x in obj},
               **{"a": "s", "c": "i", "d": "s", "e": "b", "r": "s"})
    tgt = dict({ids[x]: x for x in obj},
               **{"a": "i", "c": "t", "d": "b", "e": "t", "r": "t"})
    comp = _unit_composites(arr, src, tgt, ids)
    comp[("c", "a")] = "r"
    comp[("e", "d")] = "r"
    quotient = provenance_support(
        obj, arr, src, tgt, ids, comp,
        {"s": "S", "i": "I", "b": "B", "t": "T"},
        dict({ids[x]: IDENTITY_FIELD for x in obj},
             **{"a": "a", "c": "c", "d": "d", "e": "e", "r": "rho"}))
    completion = two_route_completion_of(quotient, "s", "t", "r", "r", "i", "a", "c", "b", "d", "e")
    q = support_functor(
        big, quotient, {x: x for x in obj},
        dict({ids[x]: ids[x] for x in obj},
             **{"a": "a", "c": "c", "d": "d", "e": "e", "rho": "r", "beta": "r"}))
    return completion, q


def merged_middle_completion() -> TwoRouteCompletion:
    """A rigid two-route completion whose two factorization objects COINCIDE: s -> m -> t with two
    distinct in-legs. A genuinely different target from Rbar_par -- fewer objects, and the two
    routes share their out-leg -- through which the mediating functor is still forced and unique,
    which is what makes Proposition 5.1's initiality a theorem rather than a tautology about the
    identity functor."""
    obj = ("s", "m", "t")
    ids = {x: ("id", x) for x in obj}
    arr = tuple(ids[x] for x in obj) + ("a", "d", "c", "rho", "beta")
    src = dict({ids[x]: x for x in obj},
               **{"a": "s", "d": "s", "c": "m", "rho": "s", "beta": "s"})
    tgt = dict({ids[x]: x for x in obj},
               **{"a": "m", "d": "m", "c": "t", "rho": "t", "beta": "t"})
    comp = _unit_composites(arr, src, tgt, ids)
    comp[("c", "a")] = "rho"
    comp[("c", "d")] = "beta"
    support = provenance_support(
        obj, arr, src, tgt, ids, comp,
        {"s": "S", "m": "M", "t": "T"},
        dict({ids[x]: IDENTITY_FIELD for x in obj},
             **{"a": "a", "d": "d", "c": "c", "rho": "rho", "beta": "beta"}))
    return two_route_completion_of(support, "s", "t", "rho", "beta", "m", "a", "c", "m", "d", "c")


def two_rho_completion() -> TwoRouteCompletion:
    """A completion with TWO candidate rho-factorization objects, m1 and m2, and one for beta.
    §5.1's caveat and §5.3's (5.9) in one object: the two born witnesses sit over the same Boolean
    support cell (both give an inhabited s -> mid -> t route), and only the SELECTED doctrine can
    choose between them. `mediating_functors(selected=False)` finds two mediators here, so the
    support-extension hom-groupoid is discrete on two objects, hence not contractible, hence
    (5.10)'s UNDEFINED(NONTHIN_SUPPORT_COMPLETION)."""
    obj = ("s", "m1", "m2", "n", "t")
    ids = {x: ("id", x) for x in obj}
    arr = tuple(ids[x] for x in obj) + ("a1", "c1", "a2", "c2", "d", "e", "rho", "beta")
    src = dict({ids[x]: x for x in obj},
               **{"a1": "s", "c1": "m1", "a2": "s", "c2": "m2", "d": "s", "e": "n",
                  "rho": "s", "beta": "s"})
    tgt = dict({ids[x]: x for x in obj},
               **{"a1": "m1", "c1": "t", "a2": "m2", "c2": "t", "d": "n", "e": "t",
                  "rho": "t", "beta": "t"})
    comp = _unit_composites(arr, src, tgt, ids)
    comp[("c1", "a1")] = "rho"
    comp[("c2", "a2")] = "rho"
    comp[("e", "d")] = "beta"
    support = provenance_support(
        obj, arr, src, tgt, ids, comp,
        {"s": "S", "m1": "W", "m2": "W", "n": "N", "t": "T"},
        dict({ids[x]: IDENTITY_FIELD for x in obj},
             **{"a1": "a", "c1": "c", "a2": "a", "c2": "c", "d": "d", "e": "e",
                "rho": "rho", "beta": "beta"}))
    return two_route_completion_of(support, "s", "t", "rho", "beta",
                                   "m1", "a1", "c1", "n", "d", "e")


def mediating_functors(target: TwoRouteCompletion, *, selected: bool = True,
                       budget: int = MEDIATOR_BUDGET) -> Tuple[SupportFunctor, ...]:
    """Every mediating functor Rbar_par -> target, by EXHAUSTIVE ENUMERATION.

    Proposition 5.1: "A morphism out of Rbar_par is forced on the four objects and four generating
    factor arrows by the declared target data. Relations (5.4) are exactly the required target
    equations, so the forced generator map descends to a functor. It is unique."

    Both halves are computed rather than assumed. EXISTENCE is the content -- the forced assignment
    has to be checked functorial, which is where (5.4) is consumed -- and uniqueness follows from
    the enumeration coming back with one element. With `selected=False` the declared factorization
    data is NOT imposed and neither is label preservation, which is §5.1's own caveat: on
    `two_rho_completion()` the count is then 2, and initiality fails."""
    source = two_route_completion()
    src_support, tgt_support = source.support, target.support
    protected_objects, protected_arrows = protected_data(source)
    fixed_objects = {source.old_source: target.old_source, source.old_target: target.old_target}
    fixed_arrows = {source.rho_arrow: target.rho_arrow, source.beta_arrow: target.beta_arrow}
    if selected:
        fixed_objects[source.rho_mid] = target.rho_mid
        fixed_objects[source.beta_mid] = target.beta_mid
        fixed_arrows[source.rho_leg_in] = target.rho_leg_in
        fixed_arrows[source.rho_leg_out] = target.rho_leg_out
        fixed_arrows[source.beta_leg_in] = target.beta_leg_in
        fixed_arrows[source.beta_leg_out] = target.beta_leg_out

    free_objects = [x for x in src_support.objects if x not in fixed_objects]
    free_arrows = [a for a in src_support.arrows
                   if a not in fixed_arrows and not src_support.is_identity(a)]

    # The EXACT candidate count, computed before any candidate is built: for each object
    # assignment, the product of the hom-set sizes the free arrows must be drawn from. Bounding by
    # |arrows|^|free arrows| instead would refuse plants the enumeration handles in milliseconds,
    # and truncating instead of refusing would turn "exactly one mediator" into "one was found".
    assignments = tuple(product(tgt_support.objects, repeat=len(free_objects)))
    exact = 0
    for obj_choice in assignments:
        on_objects = dict(fixed_objects, **dict(zip(free_objects, obj_choice)))
        size = 1
        for a in free_arrows:
            size *= len(tgt_support.hom(on_objects[src_support.source[a]],
                                        on_objects[src_support.target[a]]))
        exact += size
    _require_budget(max(1, exact), budget, "mediating-functor candidates")

    found: List[SupportFunctor] = []
    for obj_choice in assignments:
        on_objects = dict(fixed_objects)
        on_objects.update(dict(zip(free_objects, obj_choice)))
        legs = [tgt_support.hom(on_objects[src_support.source[a]],
                                on_objects[src_support.target[a]]) for a in free_arrows]
        if any(not choices for choices in legs):
            continue
        for arrow_choice in product(*legs) if legs else [()]:
            on_arrows = dict(fixed_arrows)
            on_arrows.update(dict(zip(free_arrows, arrow_choice)))
            on_arrows.update({src_support.identity[x]: tgt_support.identity[on_objects[x]]
                              for x in src_support.objects})
            try:
                candidate = support_functor(src_support, tgt_support, on_objects, on_arrows)
            except FunctorShapeRefusal:
                continue
            if not preserves_labels(candidate, objects=protected_objects,
                                    arrows=protected_arrows):
                continue
            found.append(candidate)
    for candidate in found:
        _require_mediator_verified(candidate, protected_objects, protected_arrows)
    return tuple(found)


def born_midpoint_witnesses(target: TwoRouteCompletion,
                            mediators: Tuple[SupportFunctor, ...]) -> Tuple[Any, ...]:
    """(5.9): the distinct BORN objects a mediator can send the rho-midpoint to -- the w_1, w_2 of
    §5.3, computed rather than posited.

    Born means outside the image of the old data: a factorization of rho through the old source or
    the old target is the trivial one every category has, and §5.3's hypothesis is two distinct
    BORN objects "over the same Boolean support cell". Two or more of these with no selected
    invertible 2-cell between the corresponding mediators is exactly (5.10)."""
    source = two_route_completion()
    old = {target.old_source, target.old_target}
    seen: List[Any] = []
    for m in mediators:
        image = m.on_objects[source.rho_mid]
        if image not in old and image not in seen:
            seen.append(image)
    return tuple(seen)


def completion_hom_groupoid(mediators: Tuple[SupportFunctor, ...], *,
                            identified: bool = False) -> FiniteGroupoid:
    """The support-extension hom-object as a finite groupoid, on the given mediators.

    §5.1 declares the selected completion category LOCALLY DISCRETE, so with `identified=False`
    this is the discrete groupoid on the mediator set -- (5.9)'s two born objects w_1, w_2 with "no
    selected invertible 2-cell" identifying them. With `identified=True` a selected invertible
    2-cell IS declared between every pair, giving the codiscrete groupoid: the GREEN twin, and the
    reason `support_completion_status` is a real test rather than a count."""
    if not mediators:
        return empty_groupoid()
    tags = tuple(("w", i) for i in range(len(mediators)))
    return codiscrete_groupoid(tags) if identified else discrete_groupoid(tags)


def support_completion_status(hom_groupoid: FiniteGroupoid) -> str:
    """(1.12)/(5.10) against Theorem 2.4: EXACT when the support-extension hom-object is
    CONTRACTIBLE, and UNDEFINED(NONTHIN_SUPPORT_COMPLETION) otherwise.

    This is the module's central observation made executable. §2.5's biinitiality proof ends "Hence
    the hom-category from (2.15) to every object (2.14) is contractible", and §5.3's nonexistence
    argument ends "the support-extension hom-category is not contractible. Hence there is no
    biinitial completion in that doctrine". One criterion, two directions -- and it is the SAME
    criterion (4.11) applies to the extension groupoid, which is why `extension_status` and this
    function call one engine read."""
    return PS_EXACT if is_contractible(hom_groupoid) else PS_UNDEFINED_SUPPORT


def nonrepresented_by_cardinality(cell_size: int) -> bool:
    """Proposition 5.2 item 6, by the cardinality argument its own proof gives: "a companion or
    conjoint between the endpoint posets is truth-valued, whereas E_G(0, 0) has two elements. Thus
    E_G is nonrepresented." A truth-valued cell has at most one element, so any cell with more is
    outside the representable image. (5.15) supplies the two.

    The ONLY piece of §5.4 computed here. The rest of Proposition 5.2 -- the two-sided pseudo-Kan
    identification (5.16), the conservative unit (5.17), the compositor (3.31), field descent, and
    the interchange cell -- rides the reviewed equipment plant of a DIFFERENT note and is recorded
    IMPORTED in `packet_ledger()`, never recomputed."""
    if isinstance(cell_size, bool) or not isinstance(cell_size, int) or cell_size < 0:
        raise BoundaryObjectRefusal("a route-cell cardinality must be a non-negative integer",
                                    declared=cell_size)
    return cell_size > 1


# ---- §4. the extension groupoid ------------------------------------------------------------------

@dataclass(frozen=True)
class RestrictionFunctor:
    """(4.2): rho_s : N_glob -> N_loc, a strict functor of finite groupoids.

    In the note N_glob and N_loc are the maximal subgroupoids (4.1) of categories of selected
    pseudonatural transformations, and rho_s is restriction along the support inclusion. At this
    drawer's reduct they are DECLARED finite groupoids -- §4.2's own closing instruction is to take
    the declared equivalence core BEFORE applying (4.4), and this drawer enters at the far end of
    that instruction."""
    source: FiniteGroupoid
    target: FiniteGroupoid
    on_objects: Mapping[Any, Any]
    on_arrows: Mapping[Any, Any]


def restriction_functor(source: FiniteGroupoid, target: FiniteGroupoid,
                        on_objects: Mapping[Any, Any],
                        on_arrows: Mapping[Any, Any]) -> RestrictionFunctor:
    """Build and VALIDATE a strict functor of finite groupoids. Inverse preservation is not checked
    separately: it follows from functoriality in a groupoid, and checking a consequence would make
    the validator look stronger than it is."""
    if not source.objects or not target.objects:
        raise EmptyProvenanceSupportRefusal(
            "a restriction functor needs inhabited source and target groupoids; on an empty one "
            "the extension groupoid, its components and its isotropy are all empty quantifiers",
            n_source_objects=len(source.objects), n_target_objects=len(target.objects))
    _require_functor_tables(source.objects, source.arrows, set(target.objects),
                            set(target.arrows), on_objects, on_arrows, "restriction")
    for a in source.arrows:
        fa = on_arrows[a]
        if target.source[fa] != on_objects[source.source[a]] \
                or target.target[fa] != on_objects[source.target[a]]:
            raise FunctorShapeRefusal("a restriction does not preserve the source or target of an "
                                      "arrow", arrow=a, image=fa)
    for x in source.objects:
        if on_arrows[source.identity[x]] != target.identity[on_objects[x]]:
            raise FunctorShapeRefusal("a restriction does not send an identity to an identity",
                                      object_name=x)
    for (g, f), h in source.compose.items():
        if on_arrows[h] != target.compose[(on_arrows[g], on_arrows[f])]:
            raise FunctorShapeRefusal("a restriction does not preserve a composite", pair=(g, f))
    return RestrictionFunctor(source=source, target=target, on_objects=dict(on_objects),
                              on_arrows=dict(on_arrows))


def is_isofibration(rho: RestrictionFunctor) -> bool:
    """Does every arrow out of rho(lambda) lift to an arrow out of lambda?

    §4.1's warning is that "Unless rho_s is an isofibration, it need not model the homotopy fiber",
    and Theorem 4.2's sufficient package leads with this. Supplied so a consumer can CHECK the
    hypothesis; the iso-comma model (4.4) is used unconditionally, precisely because it is correct
    without it."""
    return all(any(rho.on_arrows[xi] == t for xi in rho.source.arrows
                   if rho.source.source[xi] == lam)
               for lam in rho.source.objects
               for t in rho.target.arrows if rho.target.source[t] == rho.on_objects[lam])


def extension_groupoid(rho: RestrictionFunctor, alpha: Any, *,
                       budget: int = EXTENSION_BUDGET) -> FiniteGroupoid:
    """(4.4)-(4.7): the iso-comma model of Ext^h_s(alpha), CONSTRUCTED.

      objects   (lambda, theta) with lambda in N_glob and theta : rho_s(lambda) -> alpha invertible
      arrows    Xi : (lambda, theta) -> (mu, psi) is an invertible Xi : lambda => mu in N_glob
                satisfying psi . rho_s(Xi) = theta

    "An invertible theta is part of the object. Replacing it by a lax comparison defines a
    different lax-extension doctrine" -- so theta ranges over a hom-set of a GROUPOID, where every
    arrow is invertible, and the lax variant is not expressible here by construction.

    The result is handed to the X1 engine's own builder, so it is re-validated against the groupoid
    axioms by exactly the code a caller's declaration goes through; the empty case routes to
    `empty_groupoid()`, which is (4.8)'s IMPOSSIBLE row and a legitimate constructed value rather
    than a refusal."""
    _require_target_object(rho.target, alpha, "alpha")
    total = len(rho.source.objects) * max(1, len(rho.target.arrows))
    _require_budget(total, budget, "iso-comma objects")

    objs = tuple((lam, theta) for lam in rho.source.objects
                 for theta in rho.target.hom(rho.on_objects[lam], alpha))
    if not objs:
        return empty_groupoid()

    arr: List[Any] = []
    for left in objs:
        for right in objs:
            lam, theta = left
            mu, psi = right
            for xi in rho.source.hom(lam, mu):
                if rho.target.compose[(psi, rho.on_arrows[xi])] == theta:
                    arr.append((left, xi, right))
    ext = groupoid(
        objs, tuple(arr), {e: e[0] for e in arr}, {e: e[2] for e in arr},
        {o: (o, rho.source.identity[o[0]], o) for o in objs},
        {e: (e[2], rho.source.inverse[e[1]], e[0]) for e in arr},
        {(e2, e1): (e1[0], rho.source.compose[(e2[1], e1[1])], e2[2])
         for e2 in arr for e1 in arr if e1[2] == e2[0]})
    _require_iso_comma_typed(rho, alpha, ext)
    return ext


def extension_status(ext: FiniteGroupoid) -> str:
    """(4.12), evaluated in the table's own row order.

      Ext = empty                                 -> IMPOSSIBLE          (4.8)
      Ext ~= 1                                    -> COHERENTLY_FORCED   (4.11)
      |pi_0| = 1 and Aut_Ext(e) != 1              -> GAUGE_AMBIGUOUS
      |pi_0| > 1                                  -> COMPONENT_AMBIGUOUS

    UNFORMED is never returned from a FORMED extension groupoid: it is the status of a coordinate
    whose formation datum is missing, which is a ledger question, not a reading of this object. The
    integrity rung enforces that, and the (4.14) coordinates are reported separately by
    `extension_coordinates` so that a COMPONENT_AMBIGUOUS verdict does not silently discard gauge
    the note keeps as an independent number."""
    if is_empty(ext):
        return EXT_IMPOSSIBLE
    contractible = is_contractible(ext)
    blocks = components(ext)
    if contractible:
        status = EXT_COHERENTLY_FORCED
    elif len(blocks) > 1:
        status = EXT_COMPONENT_AMBIGUOUS
    else:
        status = EXT_GAUGE_AMBIGUOUS
    _require_status_agrees(status, contractible)
    return status


def extension_coordinates(ext: FiniteGroupoid, e: Any) -> Tuple[int, int]:
    """(4.14): the two independent low-dimensional coordinates
    (|pi_0 Ext^h_s(alpha)|, |Aut_Ext(e)|).

    Reported as a PAIR because the note is explicit that they are independent, and because (0.6)'s
    whole content is that the first alone does not decide forcedness. §5.5 and §5.6 both have
    |pi_0| = 1 and differ only in the second."""
    _require_target_object(ext, e, "selected extension")
    return len(components(ext)), vertex_group(ext, e).order


def residual_gauge(rho: RestrictionFunctor, alpha: Any, e: Any, *,
                   budget: int = EXTENSION_BUDGET) -> FiniteGroup:
    """(4.10): Aut_Ext(e) = { g in Aut(lambda) : theta . rho_s(g) = theta }, computed by TWO
    INDEPENDENT ROUTES and tied on the integrity rung.

      route A   the isotropy group of the CONSTRUCTED extension groupoid at e, via the engine's
                `vertex_group` -- the object's own automorphisms
      route B   the note's displayed set-builder, applied directly to Aut(lambda) in N_glob

    They are different computations over different carriers -- one enumerates arrows of the
    iso-comma groupoid, the other filters a hom-set of N_glob -- and a disagreement is the
    instrument reading wrong, not a disposition of the input. Route A's group is returned, because
    it is the one whose validation the engine performed."""
    ext = extension_groupoid(rho, alpha, budget=budget)
    _require_target_object(ext, e, "selected extension")
    lam, theta = e
    route_a = vertex_group(ext, e)
    route_b = tuple(g for g in rho.source.hom(lam, lam)
                    if rho.target.compose[(theta, rho.on_arrows[g])] == theta)
    _require_gauge_routes_agree(route_a, route_b, e)
    return route_a


@dataclass(frozen=True)
class ExtensionClassification:
    """Theorem 4.1 read off one declared (rho_s, alpha, e): the (4.12) status, the (4.14)
    coordinates, whether the extension groupoid is contractible, and the selection coordinate."""
    status: str
    n_components: int
    gauge_order: int
    contractible: bool
    selection: str
    n_objects: int


def classify_extension(rho: RestrictionFunctor, alpha: Any, e: Optional[Any] = None, *,
                       selection: str = SEL_NONE,
                       budget: int = EXTENSION_BUDGET) -> ExtensionClassification:
    """The whole of Theorem 4.1 on one plant. With `e` omitted, a representative object is chosen
    and the gauge order is read there -- legitimate because item 4's proof records that a groupoid
    is equivalent to 1 exactly when it is nonempty, connected, and has trivial isotropy "at one,
    hence every, object"; on a groupoid with several components the caller should name `e`."""
    if selection not in SELECTION_COORDINATES:
        raise CoordinateNameRefusal("a selection coordinate outside (4.12a)'s roster",
                                    requested=selection, roster=SELECTION_COORDINATES)
    ext = extension_groupoid(rho, alpha, budget=budget)
    if is_empty(ext):
        return ExtensionClassification(status=EXT_IMPOSSIBLE, n_components=0, gauge_order=0,
                                       contractible=False, selection=selection, n_objects=0)
    chosen = ext.objects[0] if e is None else e
    n_components, gauge_order = extension_coordinates(ext, chosen)
    return ExtensionClassification(
        status=extension_status(ext), n_components=n_components, gauge_order=gauge_order,
        contractible=is_contractible(ext), selection=selection, n_objects=len(ext.objects))


def select(ext: FiniteGroupoid, coordinate: str, e: Optional[Any] = None
           ) -> Tuple[str, int, int]:
    """(4.12a) and Theorem 4.1 items 5-7: apply a selection and report what it did NOT change.

    Returns (coordinate, retained component count, retained gauge order). The whole point is the
    second and third numbers being the ones the extension already had: item 5 -- "choosing only a
    component supplies a selected isomorphism class but does not form a particular global
    comparison"; item 6 -- "choosing an actual object supplies a selected extension with provenance
    but does not trivialize (4.10)"; item 7 -- "a rigid gauge fixing is additional doctrine data".
    §9 nonclaim 15 is the negation, and this function is what refutes it."""
    if coordinate not in SELECTION_COORDINATES:
        raise CoordinateNameRefusal("a selection coordinate outside (4.12a)'s roster",
                                    requested=coordinate, roster=SELECTION_COORDINATES)
    if is_empty(ext):
        raise BoundaryObjectRefusal(
            "there is nothing to select in an empty extension groupoid; (4.8) says the extension "
            "does not exist, and a selection coordinate on it would be a choice among no objects",
            coordinate=coordinate, n_objects=0)
    chosen = ext.objects[0] if e is None else e
    _require_target_object(ext, chosen, "selected extension")
    n_components = len(components(ext))
    gauge = vertex_group(ext, chosen).order
    if coordinate == SEL_RIGIDIFIED:
        # A declared gauge trivialization tau IS additional doctrine data (item 7). The pair it
        # would produce is (n_components, 1); reporting it here would mean this drawer supplied
        # the datum, so the retained numbers stay untouched and the coordinate records the ask.
        return coordinate, n_components, gauge
    return coordinate, n_components, gauge


@dataclass(frozen=True)
class GaugeSequence:
    """(4.13): the pointed exact sequence of the homotopy fiber at a chosen e = (lambda, theta),
    with the six orders and the exactness verdict at each of the four testable spots."""
    aut_ext_order: int
    aut_glob_order: int
    aut_loc_order: int
    pi0_ext: int
    pi0_glob: int
    pi0_loc: int
    exact_at_aut_ext: bool
    exact_at_aut_glob: bool
    exact_at_aut_loc: bool
    exact_at_pi0_ext: bool


def pointed_sequence(rho: RestrictionFunctor, alpha: Any, e: Any, *,
                     budget: int = EXTENSION_BUDGET) -> GaugeSequence:
    """(4.13), with exactness CHECKED at every spot the finite reduct can reach rather than cited.

    The note reads the sequence out in three sentences and this function is each of them:
      1. "residual gauge is precisely the kernel invisible at the boundary" -- exactness at
         Aut_glob(lambda), where the middle map is "restriction conjugated by theta";
      2. "a local automorphism that does not lift can change the boundary trivialization
         component" -- exactness at Aut_loc(alpha), i.e. the boundary map's fiber over the
         basepoint is exactly the image of Aut_glob(lambda);
      3. "a single global extension isomorphism class can still support several boundary-relative
         objects of the homotopy fiber" -- exactness at pi_0 Ext, i.e. the fiber of
         pi_0 Ext -> pi_0 N_glob over [lambda] is exactly the Aut_loc(alpha)-orbit.

    Exactness at Aut_Ext(e) is injectivity of a subgroup inclusion and is checked too, cheaply,
    because a construction that broke it would have broken (4.10) first."""
    ext = extension_groupoid(rho, alpha, budget=budget)
    _require_target_object(ext, e, "selected extension")
    lam, theta = e
    aut_glob = rho.source.hom(lam, lam)
    aut_loc = rho.target.hom(alpha, alpha)
    aut_ext = tuple(g for g in aut_glob
                    if rho.target.compose[(theta, rho.on_arrows[g])] == theta)

    # The middle map Aut_glob(lambda) -> Aut_loc(alpha): restriction conjugated by theta.
    def conjugate(g: Any) -> Any:
        return rho.target.compose[
            (rho.target.compose[(theta, rho.on_arrows[g])], rho.target.inverse[theta])]

    kernel = tuple(g for g in aut_glob if conjugate(g) == rho.target.identity[alpha])
    image_in_loc = {conjugate(g) for g in aut_glob}
    _require_sequence_exact(frozenset(aut_ext), frozenset(kernel))

    # The boundary map Aut_loc(alpha) -> pi_0 Ext sends h to the component of (lambda, h . theta).
    block_of = {x: i for i, block in enumerate(components(ext)) for x in block}
    base_block = block_of[e]
    boundary_fiber = {h for h in aut_loc
                      if block_of[(lam, rho.target.compose[(h, theta)])] == base_block}

    glob_block_of = {x: i for i, block in enumerate(components(rho.source)) for x in block}
    loc_blocks = components(rho.target)
    ext_blocks = components(ext)
    over_lambda = {i for i, block in enumerate(ext_blocks)
                   if all(glob_block_of[o[0]] == glob_block_of[lam] for o in block)
                   and any(glob_block_of[o[0]] == glob_block_of[lam] for o in block)}
    orbit_blocks = {block_of[(lam, rho.target.compose[(h, theta)])] for h in aut_loc}

    return GaugeSequence(
        aut_ext_order=len(aut_ext), aut_glob_order=len(aut_glob), aut_loc_order=len(aut_loc),
        pi0_ext=len(ext_blocks), pi0_glob=len(components(rho.source)), pi0_loc=len(loc_blocks),
        exact_at_aut_ext=len(set(aut_ext)) == len(aut_ext) and set(aut_ext) <= set(aut_glob),
        exact_at_aut_glob=frozenset(aut_ext) == frozenset(kernel),
        exact_at_aut_loc=boundary_fiber == {h for h in aut_loc if conjugate_lift(h, image_in_loc)},
        exact_at_pi0_ext=over_lambda == orbit_blocks)


def conjugate_lift(h: Any, image_in_loc: FrozenSet[Any]) -> bool:
    """Membership of a local automorphism in the image of the middle map of (4.13). Split out so
    the exactness test at Aut_loc(alpha) reads as the note states it -- the boundary map's fiber
    over the basepoint is exactly that image -- rather than as an inlined set comprehension."""
    return h in image_in_loc


def strict_extension_set(rho: RestrictionFunctor, alpha: Any) -> Tuple[Any, ...]:
    """(4.16): the literal-equality strict fiber used by the reviewed one-categorical theorem --
    the objects lambda with rho_s(lambda) EQUAL to alpha, not merely isomorphic to it."""
    _require_target_object(rho.target, alpha, "alpha")
    return tuple(lam for lam in rho.source.objects if rho.on_objects[lam] == alpha)


def strict_vertical_fiber(rho: RestrictionFunctor, alpha: Any) -> FiniteGroupoid:
    """The strict vertical fiber: the strict extension set with the arrows Xi satisfying
    rho_s(Xi) = 1_alpha on the nose. Theorem 4.2's clause 2 and the sufficient package's clause 2
    are both statements about this object being DISCRETE."""
    _require_target_object(rho.target, alpha, "alpha")
    objs = strict_extension_set(rho, alpha)
    if not objs:
        return empty_groupoid()
    keep = set(objs)
    arr = tuple(a for a in rho.source.arrows
                if rho.source.source[a] in keep and rho.source.target[a] in keep
                and rho.on_arrows[a] == rho.target.identity[alpha])
    arr_set = set(arr)
    return groupoid(
        objs, arr, {a: rho.source.source[a] for a in arr},
        {a: rho.source.target[a] for a in arr},
        {x: rho.source.identity[x] for x in objs},
        {a: rho.source.inverse[a] for a in arr},
        {(g, f): rho.source.compose[(g, f)] for (g, f) in rho.source.compose
         if g in arr_set and f in arr_set and rho.source.compose[(g, f)] in arr_set})


@dataclass(frozen=True)
class StrictRecovery:
    """Theorem 4.2 on one declared (rho_s, alpha): whether iota (4.17) is an equivalence, its two
    clauses, the sufficient package's two clauses, and (4.18)'s two sides."""
    iota_is_equivalence: bool
    essentially_surjective: str
    vertical_fiber_discrete: str
    is_isofibration: bool
    strict_set_size: int
    ext_contractible: bool
    forward_implication_holds: bool


def strict_recovery(rho: RestrictionFunctor, alpha: Any, *,
                    budget: int = EXTENSION_BUDGET) -> StrictRecovery:
    """Theorem 4.2 and (4.18), computed.

    iota : Disc(Ext^str) -> Ext^h sends lambda to (lambda, 1_alpha). It is an equivalence exactly
    when it is essentially surjective and fully faithful, and since its source is DISCRETE, full
    faithfulness is the statement that the images are pairwise non-isomorphic with trivial
    automorphisms -- which is clause 2, "the strict vertical fiber has only identity arrows",
    arriving from the other side.

    (4.18) -- "Ext^str is a singleton iff Ext^h ~= 1" -- holds ONLY under this theorem, and "Without
    it, the forward implication fails". `forward_implication_holds` is that biconditional evaluated
    on the plant, and §5.6 is the note's cardinality-minimal case where it comes back False.

    The empty strict fiber is reported VACUOUS_ON_EMPTY on clause 2 rather than True: "only
    identity arrows" is universally quantified, and a positive read off no arrows at all is the
    §7.80 failure this drawer exists downstream of."""
    ext = extension_groupoid(rho, alpha, budget=budget)
    strict_set = strict_extension_set(rho, alpha)
    fiber = strict_vertical_fiber(rho, alpha)

    if is_empty(fiber):
        vertical = CLAUSE_VACUOUS
    elif all(a == fiber.identity[fiber.source[a]] for a in fiber.arrows):
        vertical = CLAUSE_TRUE
    else:
        vertical = CLAUSE_FALSE

    identity_alpha = rho.target.identity[alpha]
    images = tuple((lam, identity_alpha) for lam in strict_set)
    if is_empty(ext):
        # Both sides empty is the one case where iota is an equivalence with nothing to check, and
        # it is reported VACUOUS rather than TRUE: the quantifier is empty, and (4.8) has already
        # said IMPOSSIBLE. A nonempty strict set over an empty Ext^h cannot happen (a strict
        # extension is an object of the iso-comma), so it reads FALSE and the gate poisons it.
        essential = CLAUSE_VACUOUS if not images else CLAUSE_FALSE
        faithful_ok = not images
        iota_equiv = not images
    else:
        block_of = {x: i for i, block in enumerate(components(ext)) for x in block}
        hit = {block_of[o] for o in images if o in block_of}
        essential = (CLAUSE_TRUE if images and len(hit) == len(components(ext))
                     else CLAUSE_FALSE)
        # Full faithfulness of iota. Its source is DISCRETE, so this says the images are pairwise
        # non-isomorphic with trivial automorphisms -- and hom_Ext((lambda,1),(mu,1)) is literally
        # the strict vertical fiber's hom-set, so this is clause 2 arriving from the other side.
        faithful_ok = all(
            len(ext.hom(p, q)) == (1 if p == q else 0) for p in images for q in images
            if p in block_of and q in block_of)
        iota_equiv = essential == CLAUSE_TRUE and faithful_ok
    contractible = (not is_empty(ext)) and is_contractible(ext)
    return StrictRecovery(
        iota_is_equivalence=iota_equiv, essentially_surjective=essential,
        vertical_fiber_discrete=vertical, is_isofibration=is_isofibration(rho),
        strict_set_size=len(strict_set), ext_contractible=contractible,
        forward_implication_holds=(len(strict_set) != 1) or contractible)


# ---- §5.5/§5.6 and the two further (4.12) rows: the declared extension plants ---------------------

def identity_bc2_plant() -> Tuple[RestrictionFunctor, Any]:
    """§5.5's nonthin coherent-forcedness GREEN (5.19)-(5.22): rho = 1_{BC_2} : BC_2 -> BC_2, with
    the unique object as alpha.

    "The iso-comma fiber has one object for each trivialization theta in C_2. Between any two
    trivializations, equation (4.7) forces the unique arrow g = psi^{-1} theta. Hence the fiber is
    the chaotic groupoid on two objects" -- so `extension_groupoid` on this plant must be
    equivalent to `codiscrete_groupoid` on two points, and hence to 1. The ambient transformation
    doctrine is nonthin (BC_2 has a nonidentity automorphism) and the extension is forced anyway,
    "because restriction detects and kills all gauge"."""
    bc2 = deloop(cyclic_group(2))
    rho = restriction_functor(bc2, bc2, {x: x for x in bc2.objects},
                              {a: a for a in bc2.arrows})
    return rho, bc2.objects[0]


def terminal_bc2_plant() -> Tuple[RestrictionFunctor, Any]:
    """§5.6's singleton-object RED with residual gauge (5.23)-(5.25): rho : BC_2 -> 1, with the
    unique local object as alpha.

    "The strict object-level extension set has one element. But the homotopy fiber is BC_2 ... one
    connected component and isotropy C_2. Therefore the extension exists and is unique up to
    isomorphism, but it is not coherently forced." This is (0.6) at minimum cardinality and the
    permanent RED against the strict singleton test."""
    bc2 = deloop(cyclic_group(2))
    one = terminal_groupoid()
    star = one.objects[0]
    rho = restriction_functor(bc2, one, {x: star for x in bc2.objects},
                              {a: one.identity[star] for a in bc2.arrows})
    return rho, star


def component_ambiguous_plant() -> Tuple[RestrictionFunctor, Any]:
    """A plant for (4.12)'s fourth row: N_glob discrete on two objects over the terminal N_loc, so
    the extension groupoid is discrete on two objects -- |pi_0| = 2, no gauge,
    COMPONENT_AMBIGUOUS. The shape B-82's classifier takes (its Disc{1, tau}), reached here for a
    different reason, and the row the two BC_2 controls cannot exercise."""
    glob = discrete_groupoid(("lambda1", "lambda2"))
    one = terminal_groupoid()
    star = one.objects[0]
    rho = restriction_functor(glob, one, {x: star for x in glob.objects},
                              {a: one.identity[star] for a in glob.arrows})
    return rho, star


def impossible_plant() -> Tuple[RestrictionFunctor, Any]:
    """A plant for (4.12)'s second row, and for the declared-vs-computed empty split: N_loc is
    discrete on two objects, rho hits only the first, and alpha is the second. Then alpha is
    outside the essential image of rho_s, (4.8) fails, and `extension_groupoid` returns the EMPTY
    groupoid -- a formed nonexistence result, not a refusal."""
    glob = discrete_groupoid(("lambda",))
    loc = discrete_groupoid(("alpha0", "alpha1"))
    rho = restriction_functor(glob, loc, {"lambda": "alpha0"},
                              {glob.identity["lambda"]: loc.identity["alpha0"]})
    return rho, "alpha1"


# ---- §3.4: the smallest ordered-middle RED -------------------------------------------------------

def validate_order(carrier: Tuple[Any, ...], order: FrozenSet[Tuple[Any, Any]], role: str) -> None:
    """A declared partial order, validated: carrier membership, reflexivity, antisymmetry,
    transitivity. §7.82's parameterized guard -- a gate feeds it a non-transitive relation and the
    closure it would have produced is refused rather than silently computed."""
    if not carrier:
        raise EmptyProvenanceSupportRefusal(
            "a declared order needs an inhabited carrier; the distributor closure over an empty "
            "one is empty and every comparison on it is vacuous", role=role, n_points=0)
    points = set(carrier)
    for (x, y) in order:
        if x not in points or y not in points:
            raise OrderRefusal("a declared order names a point outside its carrier", role=role,
                               pair=(x, y))
    for x in carrier:
        if (x, x) not in order:
            raise OrderRefusal("a declared order is not reflexive", role=role, point=x)
    for (x, y) in order:
        if x != y and (y, x) in order:
            raise OrderRefusal("a declared order is not antisymmetric", role=role, pair=(x, y))
    for (x, y) in order:
        for (u, v) in order:
            if y == u and (x, v) not in order:
                # `witness` would shadow the typed field classifying the exception, so the
                # violating chain names itself (SS7.74; the register principle one grain down).
                raise OrderRefusal("a declared order is not transitive", role=role,
                                   chain=(x, y, v))


def distributor_closure(pairs, left_carrier, left_order, right_carrier, right_order
                        ) -> FrozenSet[Tuple[Any, Any]]:
    """The distributor closure c(-) of §3.4: close DOWNWARD in the left variable and UPWARD in the
    right, which is what a monotone map (left)^op x (right) -> 2 must satisfy.

    (3.14) is this function on the plant: c(Omega) = {(i,0), (i,1)} closes upward in J from
    (i, 0), and c(Psi) = {(0,k), (1,k)} closes downward in J from (1, k). The two directions are
    the two variances, and running one of them the wrong way is exactly the mutation the gate
    plants."""
    validate_order(tuple(left_carrier), frozenset(left_order), "left")
    validate_order(tuple(right_carrier), frozenset(right_order), "right")
    left_set, right_set = set(left_carrier), set(right_carrier)
    for (x, y) in pairs:
        if x not in left_set or y not in right_set:
            raise OrderRefusal("a declared distributor entry is outside the carrier rectangle",
                               role="entry", pair=(x, y))
    return frozenset(
        (x2, y2) for (x, y) in pairs
        for x2 in left_carrier if (x2, x) in left_order
        for y2 in right_carrier if (y, y2) in right_order)


def relation_compose(left, right) -> FrozenSet[Tuple[Any, Any]]:
    """Relational composition: {(x, z) : exists y with (x, y) in left and (y, z) in right}. (3.13)
    is this on the raw supports and (3.15) on their closures."""
    right_pairs = tuple(right)
    return frozenset((x, z) for (x, y) in left for (y2, z) in right_pairs if y == y2)


@dataclass(frozen=True)
class MiddleComparison:
    """§3.4's ordered-middle comparison beta_{K,H} (3.8) on a declared finite plant, with the oplax
    direction (3.21)/(3.23) checked as an inclusion and its strictness measured."""
    raw_composite: FrozenSet[Tuple[Any, Any]]
    closed_raw_composite: FrozenSet[Tuple[Any, Any]]
    composed_closures: FrozenSet[Tuple[Any, Any]]
    oplax_inclusion_holds: bool
    is_equivalence: bool
    status: str


def ordered_middle_comparison(omega, psi, left_carrier, left_order, middle_carrier, middle_order,
                              right_carrier, right_order) -> MiddleComparison:
    """(3.8)-(3.17): does completing the two factors agree with completing their raw composite?

    The oplax cell (3.21) runs Q^h(Psi . Omega) -> Q^h Psi . Q^h Omega, and (3.23) says that on the
    truth-valued shadow it is exactly the inclusion this computes. When the inclusion is proper,
    beta_{K,H} is not an equivalence, "so pseudo-compositionality fails at the support gate even if
    the restricted kappa_{K,H} is invertible" -- and the note is precise about the consequence:
    "The correct status is a support-compositor defect, not failed existence of the individual
    pointwise Kan objects.\""""
    raw = relation_compose(omega, psi)
    closed_raw = distributor_closure(raw, left_carrier, left_order, right_carrier, right_order)
    closure_omega = distributor_closure(omega, left_carrier, left_order,
                                        middle_carrier, middle_order)
    closure_psi = distributor_closure(psi, middle_carrier, middle_order,
                                      right_carrier, right_order)
    composed = relation_compose(closure_omega, closure_psi)
    inclusion = closed_raw <= composed
    equivalence = closed_raw == composed
    return MiddleComparison(
        raw_composite=raw, closed_raw_composite=closed_raw, composed_closures=composed,
        oplax_inclusion_holds=inclusion, is_equivalence=equivalence,
        status=PS_EXACT if equivalence else PS_DEFECT_COMPOSITOR)


def ordered_middle_plant() -> Tuple[Any, ...]:
    """(3.11)/(3.12): I = {i}, J = {0 < 1}, K = {k}, Omega = {(i,0)}, Psi = {(1,k)}. Returned as
    the full argument tuple `ordered_middle_comparison` consumes, so the gate feeds the note's own
    displayed data and nothing else."""
    i_carrier, k_carrier, j_carrier = ("i",), ("k",), (0, 1)
    i_order = frozenset({("i", "i")})
    k_order = frozenset({("k", "k")})
    j_order = frozenset({(0, 0), (1, 1), (0, 1)})
    return (frozenset({("i", 0)}), frozenset({(1, "k")}),
            i_carrier, i_order, j_carrier, j_order, k_carrier, k_order)


def ordered_middle_green_plant() -> Tuple[Any, ...]:
    """The same shape with Omega = {(i,1)}: the raw composite is nonempty, the closures compose to
    the same cell, and beta IS an equivalence. The GREEN twin, without which the RED would only
    show that the function can return False."""
    plant = list(ordered_middle_plant())
    plant[0] = frozenset({("i", 1)})
    return tuple(plant)


# ---- §3.8: the coherence-only RED ----------------------------------------------------------------

COMPOSITOR_PAIRS: Tuple[str, ...] = ("v_u", "w_v", "w_vu", "wv_u")
# The four compositors (3.10) compares on the chain 0 -u-> 1 -v-> 2 -w-> 3: mu_{v,u}, mu_{w,v},
# mu_{w,vu} and mu_{wv,u}. Named as a roster because a missing pair must refuse rather than default.


def pentagon_holds(group: FiniteGroup, compositors: Mapping[str, Any]) -> bool:
    """(3.10): does the chosen compositor family satisfy the associativity equation?

    §3.8's plant takes the four-stage chain (3.36), every support functor and every pointwise Kan
    functor to be the identity, and every packet hom-groupoid to be BC_2 (3.37). Both pastings then
    collapse to products in the coefficient group, and the equation is

        mu_{w,vu} * mu_{v,u}  =  mu_{wv,u} * mu_{w,v}.

    A NONABELIAN coefficient group is refused: the collapse above drops the order of the pastings,
    which is legitimate only because C_2 is abelian, and pretending otherwise would return a
    confident wrong answer on data this reduct does not model."""
    if not group.is_abelian():
        raise CompositorRefusal(
            "the (3.10) reduct collapses both pastings to products in the coefficient group, "
            "which is only legitimate when that group is abelian; the note's plant is BC_2",
            order=group.order)
    for name in COMPOSITOR_PAIRS:
        if name not in compositors:
            raise CompositorRefusal("a compositor family is missing a declared pair",
                                    missing=name, roster=COMPOSITOR_PAIRS)
        if compositors[name] not in group.elements:
            raise CompositorRefusal("a compositor value is outside the coefficient group",
                                    pair=name, value=compositors[name])
    left = group.multiply[(compositors["w_vu"], compositors["v_u"])]
    right = group.multiply[(compositors["wv_u"], compositors["w_v"])]
    return left == right


def coherence_red_compositors(group: FiniteGroup) -> Dict[str, Any]:
    """§3.8's displayed choice: "Choose the compositor for (v,u) to be z and all other pairwise
    compositors to be identities", where z is the nontrivial automorphism. Every pointwise Kan
    object exists and every pairwise compositor is invertible -- there are no non-invertible
    elements in a group -- and (3.10) fails anyway, which is (3.38)."""
    if group.order < 2:
        raise CompositorRefusal("the coherence RED needs a nonidentity automorphism z != 1",
                                order=group.order)
    z = next(a for a in group.elements if a != group.unit)
    return {"v_u": z, "w_v": group.unit, "w_vu": group.unit, "wv_u": group.unit}


def coherence_green_compositors(group: FiniteGroup) -> Dict[str, Any]:
    """The all-identity family: the choice Theorem 3.5 produces, where every compositor is
    TRANSPOSED from one reflective unit rather than chosen ad hoc. The note says the RED "is
    excluded by Theorem 3.5" for exactly that reason, so the GREEN partner belongs beside it."""
    return {name: group.unit for name in COMPOSITOR_PAIRS}


def pentagon_census(group: FiniteGroup) -> Tuple[int, int]:
    """(number of compositor families over the group, number satisfying (3.10)), by exhaustive
    enumeration. Neither number is asserted here: the census is what makes "pairwise invertibility
    does not imply the pentagon" a measured share rather than a single counterexample -- every one
    of these families is pairwise invertible, and only some are coherent."""
    if not group.is_abelian():
        raise CompositorRefusal(
            "the (3.10) reduct collapses both pastings to products in the coefficient group, "
            "which is only legitimate when that group is abelian; the note's plant is BC_2",
            order=group.order)
    total = 0
    coherent = 0
    for values in product(group.elements, repeat=len(COMPOSITOR_PAIRS)):
        total += 1
        if pentagon_holds(group, dict(zip(COMPOSITOR_PAIRS, values))):
            coherent += 1
    return total, coherent


# ---- §6: parameter families and selector monodromy -----------------------------------------------

def swap_sheet_action() -> GroupoidAction:
    """§6.3's two-sheet swapping RED (6.7)-(6.9): Z = BC_2, the discrete two-point fiber
    S = {+, -}, and the generator of C_2 swapping them. The action groupoid C_2 |x S -> BC_2 is the
    cartesian fibration; here it is the strict action itself, from which the engine's
    `weak_quotient` builds that total groupoid and `homotopy_fixed_points` computes its sections."""
    group = cyclic_group(2)
    sheets = discrete_groupoid(("+", "-"))
    swap = {"+": "-", "-": "+"}
    unit, gen = group.elements
    return _sheet_action(group, sheets, {unit: {x: x for x in sheets.objects}, gen: swap})


def trivial_sheet_action() -> GroupoidAction:
    """The same fiber with TRIVIAL transport. Identical pointwise census, different monodromy: the
    pair (this, `swap_sheet_action()`) is §6.4's monodromy wall, the one "invisible to any pointwise
    extension census"."""
    group = cyclic_group(2)
    sheets = discrete_groupoid(("+", "-"))
    return _sheet_action(group, sheets,
                         {g: {x: x for x in sheets.objects} for g in group.elements})


def coherent_sections(act: GroupoidAction, *, budget: int = EXTENSION_BUDGET) -> FiniteGroupoid:
    """Theorem 6.1: "A coherent global extension selector for the family is exactly a section, or
    equivalently a homotopy-coherent fixed point of its transport pseudofunctor."

    Realized as the engine's `homotopy_fixed_points` of the strict action -- the single-step
    surface X1 pays. On §6.3's plant this comes back EMPTY: "A section would choose a C_2-fixed
    point of S, but none exists", which is (6.10). The empty groupoid here is a formed result, and
    `is_empty` is the supported read of it."""
    return homotopy_fixed_points(act, budget=budget)


def monodromy_action_on_components(act: GroupoidAction) -> Dict[Any, Tuple[FrozenSet[Any], ...]]:
    """(6.5): the induced action pi_0(M_gamma) on pi_0 of the fiber, one permutation of the
    component set per group element."""
    blocks = components(act.groupoid)
    out: Dict[Any, Tuple[FrozenSet[Any], ...]] = {}
    for g in act.group.elements:
        out[g] = tuple(frozenset(act.on_objects[(g, x)] for x in block) for block in blocks)
    return out


def monodromy_fixed_components(act: GroupoidAction) -> Tuple[FrozenSet[Any], ...]:
    """The components fixed by EVERY pi_0(M_gamma). Theorem 6.1: "For connected Z, a fixed element
    of pi_0(E_z) under every pi_0(M_gamma) is necessary. It need not be sufficient when the
    selected component has nontrivial gauge."

    Necessity is what this computes. On the swap plant it is empty, so the necessary condition
    already fails and (6.10) needs no further argument; on the trivial plant both components are
    fixed and sections do exist. The INSUFFICIENCY half is NOT witnessed here and is not claimed:
    it is a cocycle problem in the automorphism groups, which in this strict single-step reduct
    would need a degree-two obstruction the X1 engine's own NONCLAIMS decline to compute."""
    blocks = components(act.groupoid)
    return tuple(block for block in blocks
                 if all(frozenset(act.on_objects[(g, x)] for x in block) == block
                        for g in act.group.elements))


def pointwise_census(act: GroupoidAction) -> Tuple[int, Tuple[int, ...]]:
    """The census a pointwise extension survey can see: (|pi_0| of the fiber, the sorted isotropy
    orders). §6.4's third wall is defined by this being EQUAL on both sides while transport
    differs, which is what makes it invisible to any such survey."""
    gpd = act.groupoid
    return len(components(gpd)), tuple(sorted(len(gpd.loops(x)) for x in gpd.objects))


def parameter_wall(left: GroupoidAction, right: GroupoidAction) -> str:
    """§6.4's three kinds of parameter wall, decided between two declared fibers-with-transport.

      pi_0 differs                                   -> COMPONENT_WALL   (6.11)
      pi_0 agrees, isotropy differs                  -> GAUGE_WALL       (6.12)
      the whole pointwise census agrees, transport
        (equivalently the section set) differs       -> MONODROMY_WALL
      everything agrees                              -> NO_WALL

    The third branch is the note's own point: "The third wall is invisible to any pointwise
    extension census. It is the first exact reason the later selector-monodromy branch cannot be
    reduced to semialgebraic cardinality strata alone.\""""
    left_census, right_census = pointwise_census(left), pointwise_census(right)
    if left_census[0] != right_census[0]:
        return WALL_COMPONENT
    if left_census[1] != right_census[1]:
        return WALL_GAUGE
    left_fixed = monodromy_fixed_components(left)
    right_fixed = monodromy_fixed_components(right)
    if len(left_fixed) != len(right_fixed):
        return WALL_MONODROMY
    if is_equivalent(coherent_sections(left), coherent_sections(right)):
        return WALL_NONE
    return WALL_MONODROMY


# ---- §8/§9: the status packet and the nonclaims ---------------------------------------------------

@dataclass(frozen=True)
class KanCoordinate:
    """One row of (8.3)'s status packet: what the note claims for the coordinate, HOW this drawer
    knows it, and the note statement it cites. The two fields never merge -- see the module
    docstring's status/discharge split, and `computed_verdict`'s refusal."""
    name: str
    status: str
    discharge: str
    citation: str


def packet_ledger() -> Tuple[KanCoordinate, ...]:
    """(8.3)'s fourteen coordinates as a typed ledger, in the note's displayed order.

    The shape of the ledger IS the finding this drawer reports upstream: the extension half of the
    note is entirely computable at the 1-groupoid grain, and the packet half is entirely gated on
    the weak layer, with the boundary falling exactly at the pseudo-Kan universal property (2.6).
    Read `discharge_census()` for the split rather than counting these rows by hand (napkin 0h)."""
    return (
        KanCoordinate("SuppBiRef", PS_EXACT, DISCHARGE_COMPUTED,
                      "Prop 5.1 on the rigid two-route doctrine; NOT Hypothesis 1.1 in general"),
        KanCoordinate("PktPointwiseCand", PS_UNDEFINED_PACKET, DISCHARGE_WEAK_LAYER,
                      "Hypothesis 2.1 clause 1 (2.9): a bicolimit in a horizontal bicategory"),
        KanCoordinate("PktCreate", PS_UNDEFINED_PACKET, DISCHARGE_WEAK_LAYER,
                      "Hypothesis 2.1 clauses 2-6: packet-field descent and cross-law creation"),
        KanCoordinate("PktPsLan", PS_EXACT, DISCHARGE_IMPORTED,
                      "Prop 5.2 (5.16)/(5.17) on the reviewed equipment plant of another note"),
        KanCoordinate("Ext_h", PS_EXACT, DISCHARGE_VIA_X1, "(4.4)-(4.7) the iso-comma model"),
        KanCoordinate("pi0_Ext_h", PS_EXACT, DISCHARGE_VIA_X1, "(4.9) Theorem 4.1 item 2"),
        KanCoordinate("Aut_Ext", PS_EXACT, DISCHARGE_VIA_X1, "(4.10) Theorem 4.1 item 3"),
        KanCoordinate("SelComponent", PS_EXACT, DISCHARGE_COMPUTED,
                      "(4.12a) SELECTED_COMPONENT; Theorem 4.1 item 5"),
        KanCoordinate("SelExtension", PS_EXACT, DISCHARGE_COMPUTED,
                      "(4.12a) SELECTED_EXTENSION; Theorem 4.1 item 6"),
        KanCoordinate("kappa_h", PS_DEFECT_COMPOSITOR, DISCHARGE_COMPUTED,
                      "§3.4 (3.14)/(3.15): beta is not an equivalence, hence (3.17)"),
        KanCoordinate("Pent", PS_DEFECT_COHERENCE, DISCHARGE_COMPUTED,
                      "§3.8 (3.10) fails on the four-stage chain (3.36), hence (3.38)"),
        KanCoordinate("MixedDist", PS_DEFECT_MIXED, DISCHARGE_WEAK_LAYER,
                      "(3.29a) the mixed distributive/interchange modification"),
        KanCoordinate("Mates", PS_UNDEFINED_PACKET, DISCHARGE_WEAK_LAYER,
                      "§7.1-§7.3 (7.3)/(7.8): biadjoint mates and their paste"),
        KanCoordinate("Real", PS_UNFORMED, DISCHARGE_IMPORTED,
                      "(7.9): actual realization is separate supplied data, created by nothing"),
    )


def coordinate_by_name(name: str) -> KanCoordinate:
    """§7.86's by-name lookup over PACKET_COORDINATES. A name outside the roster refuses at entry
    and returns the roster, so a consumer can be hardened against it."""
    if name not in PACKET_COORDINATES:
        raise CoordinateNameRefusal("a packet coordinate outside (8.3)'s roster",
                                    requested=name, roster=PACKET_COORDINATES)
    for row in packet_ledger():
        if row.name == name:
            return row
    raise CoordinateNameRefusal("a declared packet coordinate has no ledger row",
                                requested=name, roster=PACKET_COORDINATES)


def validate_coordinate(row: KanCoordinate) -> None:
    """Every field of a ledger row against its declared roster (§7.82: a parameterized guard the
    gate can feed a poisoned row)."""
    if row.name not in PACKET_COORDINATES:
        raise CoordinateNameRefusal("a packet coordinate outside (8.3)'s roster",
                                    requested=row.name, roster=PACKET_COORDINATES)
    if row.status not in PACKET_STATUSES:
        raise CoordinateNameRefusal("a packet status outside (3.35)'s roster",
                                    requested=row.status, roster=PACKET_STATUSES)
    if row.discharge not in DISCHARGES:
        raise CoordinateNameRefusal("a discharge outside this drawer's roster",
                                    requested=row.discharge, roster=DISCHARGES)


def computed_verdict(row: KanCoordinate) -> str:
    """The status of a row THIS DRAWER COMPUTED, and a typed refusal otherwise.

    The phantom-green guard. A row carrying `WEAK_LAYER_GATED`, `IMPORTED` or
    `UNDEFINED_DOWNSTREAM` has a status the note asserts and this drawer did not verify; returning
    it from a function named `computed_verdict` would be the drawer claiming a bicategorical
    computation it never performed. §7.80's inhabitation discipline at the engine boundary."""
    validate_coordinate(row)
    if row.discharge in NON_COMPUTED_DISCHARGES:
        raise WeakLayerRefusal(
            "this coordinate's status is recorded, not computed here; the note asserts it above "
            "the strict 1-groupoid line this drawer works below",
            coordinate=row.name, declared_status=row.status, discharge=row.discharge)
    return row.status


def discharge_census() -> Dict[str, int]:
    """How many ledger rows carry each discharge. The census surface -- read it, never restate the
    counts (napkin 0h)."""
    out = {d: 0 for d in DISCHARGES}
    for row in packet_ledger():
        validate_coordinate(row)
        out[row.discharge] += 1
    return out


def status_of_missing_datum(name: str) -> str:
    """(3.35)'s left column as a by-name lookup (§7.86)."""
    if name not in MISSING_DATUM_STATUS:
        raise CoordinateNameRefusal("a missing datum outside (3.35)'s roster", requested=name,
                                    roster=tuple(sorted(MISSING_DATUM_STATUS)))
    return MISSING_DATUM_STATUS[name]


@dataclass(frozen=True)
class NonclaimRow:
    """One of §9's twenty-three exact nonclaims: its index, its text in brief, and whether this
    drawer's gate REFUTES its negation rather than restating it as prose."""
    index: int
    text: str
    executable: bool


NONCLAIMS: Tuple[NonclaimRow, ...] = (
    NonclaimRow(1, "objectwise DistCl constructs a provenance-bearing support category", False),
    NonclaimRow(2, "every selected provenance-support doctrine has (1.5) or (3.18)", False),
    NonclaimRow(3, "a Boolean support object determines its arrows, equations, or provenance",
                True),
    NonclaimRow(4, "a completion may identify old parallel arrows without a declared quotient "
                   "congruence", True),
    NonclaimRow(5, "a fully faithful support unit alone creates packet bicolimits", False),
    NonclaimRow(6, "fieldwise pointwise bicolimits assemble into a packet pseudofunctor", False),
    NonclaimRow(7, "connected underlying factorization graphs prove packet-field descent", False),
    NonclaimRow(8, "pairwise invertible compositors imply the pentagon", True),
    NonclaimRow(9, "KZ coherence makes the oplax horizontal compositor invertible", False),
    NonclaimRow(10, "empty ordered-middle bridge defect proves packet Beck-Chevalley exactness",
                True),
    NonclaimRow(11, "packet pseudo-Kan completion makes a horizontal representable", False),
    NonclaimRow(12, "a pseudo-Kan completion produces a fibration or bifibration", False),
    NonclaimRow(13, "extension existence implies coherent forcedness", True),
    NonclaimRow(14, "one extension isomorphism class implies trivial gauge", True),
    NonclaimRow(15, "selecting an extension kills its automorphism group", True),
    NonclaimRow(16, "nonempty pointwise extension fibers admit a coherent global selector", True),
    NonclaimRow(17, "a fixed component under monodromy suffices when gauge is nontrivial", False),
    NonclaimRow(18, "an invertible semantic mate creates physical coverage or actual realization",
                False),
    NonclaimRow(19, "the finite two-route plant proves arbitrary infinite or higher mechanics",
                False),
    NonclaimRow(20, "the finite BC_2 controls are native Forward Mechanics realizations", False),
    NonclaimRow(21, "this working draft changes an ATLAS-TOOLS mechanism or an EXPERIMENTS grade",
                False),
    NonclaimRow(22, "this working draft has been adopted or assigned a stable MCH- identifier",
                False),
    NonclaimRow(23, "the next parameter-family and selector-trivialization theorems are closed",
                False),
)


def nonclaim_row(index: int) -> NonclaimRow:
    """§9's roster by index (§7.86). The note has exactly twenty-three; an index outside that range
    refuses and carries the bound."""
    if isinstance(index, bool) or not isinstance(index, int) \
            or not 1 <= index <= len(NONCLAIMS):
        raise CoordinateNameRefusal("a nonclaim index outside the note's section 9 range",
                                    requested=index,
                                    roster=tuple(row.index for row in NONCLAIMS))
    return NONCLAIMS[index - 1]


def executable_nonclaims() -> Tuple[int, ...]:
    """The indices whose negations this drawer's gate refutes rather than restating."""
    return tuple(row.index for row in NONCLAIMS if row.executable)


# ---- guards: every one an EXPLICIT raise and a PARAMETERIZED function of its inputs (§7.82) -------

def _unit_composites(arrows, source, target, identity) -> Dict[Tuple[Any, Any], Any]:
    """The unit entries every category table needs, so a plant declares only its real equations.
    Not a public surface: a caller who wants a category builds it through `provenance_support`,
    which validates the result whatever produced the table."""
    comp: Dict[Tuple[Any, Any], Any] = {}
    for f in arrows:
        comp[(identity[target[f]], f)] = f
        comp[(f, identity[source[f]])] = f
    return comp


def _require_distinct_carrier(items: Tuple[Any, ...], role: str) -> None:
    try:
        distinct = len(set(items))
    except TypeError as exc:
        raise SupportShapeRefusal(f"the declared {role} contain an unhashable entry",
                                  role=role, n_declared=len(items)) from exc
    if distinct != len(items):
        raise SupportShapeRefusal(f"the declared {role} contain a repeat", role=role,
                                  n_declared=len(items), n_distinct=distinct)


def _require_support_object(support: ProvenanceSupport, obj: Any) -> None:
    if obj not in support.objects:
        raise BoundaryObjectRefusal("a read named an object outside the declared support",
                                    role="support object", declared=obj,
                                    n_objects=len(support.objects))


def _require_target_object(gpd: FiniteGroupoid, obj: Any, role: str) -> None:
    if obj not in gpd.objects:
        raise BoundaryObjectRefusal(f"a read named a {role} outside its declared groupoid",
                                    role=role, declared=obj, n_objects=len(gpd.objects))


def _require_functor_tables(objects, arrows, target_objects, target_arrows,
                            on_objects, on_arrows, role: str) -> None:
    for x in objects:
        if x not in on_objects:
            raise FunctorShapeRefusal(f"the {role} object map is partial", object_name=x,
                                      role=role)
        if on_objects[x] not in target_objects:
            raise FunctorShapeRefusal(f"the {role} object map lands outside the target",
                                      object_name=x, value=on_objects[x], role=role)
    for a in arrows:
        if a not in on_arrows:
            raise FunctorShapeRefusal(f"the {role} arrow map is partial", arrow=a, role=role)
        if on_arrows[a] not in target_arrows:
            raise FunctorShapeRefusal(f"the {role} arrow map lands outside the target",
                                      arrow=a, value=on_arrows[a], role=role)


def _require_budget(needed: int, budget: int, what: str) -> None:
    if isinstance(budget, bool) or not isinstance(budget, int) or budget < 1:
        raise KanBudgetRefusal("a declared enumeration budget must be a positive integer",
                               what=what, requested=budget)
    if needed > budget:
        raise KanBudgetRefusal("an exhaustive enumeration would exceed its declared budget",
                               what=what, needed=needed, budget=budget)


def _require_iso_comma_typed(rho: RestrictionFunctor, alpha: Any, ext: FiniteGroupoid) -> None:
    """INTEGRITY (1/5). Every object of the constructed iso-comma groupoid is a pair whose second
    component is genuinely an arrow rho_s(lambda) -> alpha, and every arrow genuinely satisfies
    (4.7). The engine re-validates the groupoid AXIOMS; this re-validates the note's DEFINITION,
    which no axiom check can see."""
    typed = all(theta in rho.target.hom(rho.on_objects[lam], alpha) for (lam, theta) in ext.objects)
    lawful = all(rho.target.compose[(a[2][1], rho.on_arrows[a[1]])] == a[0][1] for a in ext.arrows)
    require(typed and lawful, ProvenanceKanIntegrityError,
            "every object of Ext^h_s(alpha) is a pair (lambda, theta) with theta an arrow "
            "rho_s(lambda) -> alpha, and every arrow satisfies psi . rho_s(Xi) = theta -- the "
            "iso-comma definition (4.5)/(4.7), re-verified on the constructed object",
            "a constructed iso-comma groupoid does not satisfy its own defining conditions",
            n_objects=len(ext.objects), n_arrows=len(ext.arrows), typed=typed, lawful=lawful)


def _require_gauge_routes_agree(route_a: FiniteGroup, route_b: Tuple[Any, ...], e: Any) -> None:
    """INTEGRITY (2/5). (4.10) computed two ways -- the isotropy of the constructed extension
    groupoid, and the note's displayed set-builder over Aut(lambda) -- agree as SETS, not merely in
    order. The two-route tie is the fan identity at this drawer's grain."""
    left = frozenset(a[1] for a in route_a.elements)
    require(left == frozenset(route_b), ProvenanceKanIntegrityError,
            "Aut_Ext(e) (4.10) computed as the isotropy of the constructed extension groupoid "
            "equals the same group computed directly as {g in Aut(lambda) : theta . rho_s(g) = "
            "theta}",
            "the two routes to the residual gauge disagree",
            selected=repr(e)[:120], route_a_order=route_a.order, route_b_order=len(route_b))


def _require_sequence_exact(aut_ext: FrozenSet[Any], kernel: FrozenSet[Any]) -> None:
    """INTEGRITY (3/5). (4.13) is exact at Aut_glob(lambda): the residual gauge is EXACTLY the
    kernel of restriction conjugated by theta. The note states this as the first of its three
    readings of exactness -- "residual gauge is precisely the kernel invisible at the boundary" --
    and it is an identity of two finite sets computed by different routes."""
    require(aut_ext == kernel, ProvenanceKanIntegrityError,
            "the pointed exact sequence (4.13) is exact at Aut_glob(lambda): Aut_Ext(e) equals the "
            "kernel of restriction conjugated by theta",
            "the residual gauge is not the kernel invisible at the boundary",
            n_aut_ext=len(aut_ext), n_kernel=len(kernel))


def _require_mediator_verified(candidate: SupportFunctor, protected_objects, protected_arrows
                               ) -> None:
    """INTEGRITY (4/5). A mediating functor is re-verified from scratch -- functoriality through
    the public builder, and preservation of the protected provenance -- rather than trusted
    because the enumeration produced it. Proposition 5.1's content is that the forced generator map
    DESCENDS, so a mediator that does not is the instrument reading wrong."""
    try:
        support_functor(candidate.source, candidate.target, candidate.on_objects,
                        candidate.on_arrows)
        functorial = True
    except FunctorShapeRefusal:
        functorial = False
    labels_ok = preserves_labels(candidate, objects=protected_objects, arrows=protected_arrows)
    require(functorial and labels_ok, ProvenanceKanIntegrityError,
            "every mediating functor this drawer reports is re-verified from scratch as a functor "
            "preserving the protected provenance of Prop 5.1's doctrine",
            "a reported mediator fails re-verification",
            functorial=functorial, labels_ok=labels_ok)


def _require_status_agrees(status: str, contractible: bool) -> None:
    """INTEGRITY (5/5). The (4.12) status and the engine's `is_contractible` cannot disagree:
    COHERENTLY_FORCED is (4.11) and (4.11) is contractibility. This is the one place the note's
    boxed (0.5) becomes an invariant of this drawer's own output rather than a claim about it."""
    require((status == EXT_COHERENTLY_FORCED) == contractible, ProvenanceKanIntegrityError,
            "the (4.12) status COHERENTLY_FORCED holds exactly when the extension groupoid is "
            "contractible -- the note's boxed (0.5), as an invariant of this drawer's output",
            "the reported status and the engine's contractibility read disagree",
            status=status, contractible=contractible)


def _sheet_action(group: FiniteGroup, sheets: FiniteGroupoid,
                  permutation: Mapping[Any, Mapping[Any, Any]]) -> GroupoidAction:
    """A strict action on a DISCRETE groupoid from a permutation per group element. Routed through
    the engine's own `action`, so strictness and functoriality are validated there rather than
    assumed here."""
    on_objects = {(g, x): permutation[g][x] for g in group.elements for x in sheets.objects}
    on_arrows = {(g, sheets.identity[x]): sheets.identity[permutation[g][x]]
                 for g in group.elements for x in sheets.objects}
    return action(group, sheets, on_objects, on_arrows)

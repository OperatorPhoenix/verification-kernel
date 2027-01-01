"""atlas/execution_saturation.py — the execution-saturation / operation-closure bridge

(the s66 tier-2 translation of the MECHANICS development
`developments/EXECUTION_SATURATION_AND_OPERATION_CLOSURE_BRIDGE.md`, sha256 `31ccaef6…`,
authority WORKING_DRAFT, disposition PASS_AT_MATHEMATICAL_WORKING_DRAFT_SCOPE; charter row
[A-27] at atlas_tools/docs/DRAFT_DEVELOPMENTS_INTAKE_SCOPING_S65.md §3 tier 2. Every statement
below is cited AT ITS NUMBER in the note; the note is the authority for the mathematics and this
module is the authority for nothing but its own execution.

REVIEW OF RECORD, read per the M-C rule (a MECHANICS review's verdict is its LAST SUPERSEDING
SECTION, never its front matter): `reviews/EXECUTION_SATURATION_AND_OPERATION_CLOSURE_BRIDGE_
REVIEW_2026-07-26.md` §12 "Repair-verification follow-up", whose §12.1 and §12.2 record R1 and R2
VERIFIED and whose §12.3 is the final disposition. Both repairs are present in the bytes this
module was built against, and both are load-bearing here: R1 is the partial-status row this
drawer refuses on (see THE SIGNATURE REFUSAL below) and R2 is the congruence gate `prefix_stages`
enforces. The review cites its line numbers against pre-repair bytes and runs three lines short of
current; every citation in this module is to CURRENT BYTES — the R1 row is at current line 510 and
the R2 gate at current lines 672–677.)

WHAT THIS DRAWER IS. The bridge between ONE OCCURRENCE and A LAW, kept apart by type. The note's
result (0.1) is that

    one execution  ≠  operation closure

and its correction is a fixed point: not the state reached by running a path, but the LEAST
complete subpacket containing P and invariant under every execution (0.2)/(3.7). Given a finite
mixed packet order L, a typed grammar 𝒢 of primitive operations with their packet-law consequence
operators T_a (2.2), and a typed execution action ρ (3.2), it computes:

  ExSat_ρ(P)     execution saturation (3.7) — BY TWO INDEPENDENT ROUTES, the literal meet of the
                 execution-invariant upper bounds and the ascending least fixed point, required to
                 agree. Thm 4.1: monotone, extensive, idempotent, with Fix(ExSat_ρ) exactly the
                 execution-invariant locus (4.2).
  Cl^min_𝒢(P)    the least selected grammar closure (2.4), by the same two routes.
  the BRIDGE     Thm 5.1's subclosure (5.1) under soundness, and Thm 5.2's exact representation
                 (5.3) under soundness AND primitive coverage.
  the LEDGER     §11's F0–F8 formation levels with §6.1's status vocabulary and §11's seven-rule
                 diagnostic policy — the decision surface.
  the PREFIX     §8's law-shadow crystallization (8.1)–(8.3), behind R2's congruence gate.
  BASE CHANGE    Thm 9.1's invariant-saturation transport (9.3).

THE SIGNATURE REFUSAL — §6's second row, the one the review repaired. Soundness and coverage are
INDEPENDENT hypotheses, and with coverage but NOT soundness **no order comparison follows**: "the
represented actions may underreach, overreach, or be incomparable with grammar closure" (current
line 510). Asking this drawer for an order conclusion there raises `HypothesisRefusal` — a
registered meta-level code naming the missing hypothesis — rather than returning the raw set fact
it can perfectly well compute. The raw facts remain readable as `raw_below` / `raw_above` on the
report, and they CONFIRM NOTHING: `theorem_applies` is False beside them, exactly as the admission
drawer publishes `theorem_applies` beside a nonliteral restriction. This is the R1 defect made
unreachable: the pre-repair note asserted a one-sided comparison here, and a drawer that emitted
one would be shipping the reviewed-out claim.

THE THREE PERMANENT REDS, each planted with the refuted checker written out in the gate:

  §12.5 / Thm 5.2   COVERAGE is a real gate. With a perfectly unital and compositional action
        whose 𝒮 contains only the identity, ExSat_ρ(∅) = ∅ ⊊ {a} = Cl_𝒢(∅) (12.6). "The action is
        perfectly unital and compositional; generator coverage is the missing gate."
  §12.6 / Thm 5.1   SOUNDNESS is a real gate, and its failure is NOT coverage's. A purported
        execution that adjoins b where the declared grammar adjoins only a makes execution
        saturation not a subclosure at all.
  §12.9 / (3.4)     THE STATE SHADOW IS NOT THE PACKET. Soundness is required "as a
        complete-packet law action for every σ, not merely as an endpoint state map". The
        `scope` parameter lets a gate RUN the refuted state-only checker and watch it pass a plant
        whose provenance packet is defective while the complete-packet scope reddens. Any report
        produced at SCOPE_STATE_ONLY carries `certifies = False`.

AND THE TWO NO-GO THEOREMS OF §7, which are why the bridge is needed at all:

  Thm 7.1  an idempotence obstruction: if a navigation operator N is a closure operator then
      N² ≅ N, and if N is additionally an autoequivalence then N ≅ id. So a nontrivial reversible
      or cyclic navigation step CANNOT be an operation-closure operator. `navigation_no_go`
      decides this on a finite operator table and returns the exact witness.
  Thm 7.2  orthogonal independence, both directions, with §12.3 and §12.4 as the note's own
      controls: on the cyclic (7.5) navigation varies while closure is fixed; on the (7.6)–(7.8)
      square the unused swap enlarges the future law and REFINES the state kernel while the
      occurred navigation stays the identity. "The two controls show that determinism repairs
      neither direction of the type mismatch."

THE (2.5) GATE IS A GATE, NOT A CONSEQUENCE — and it is the reason this drawer does not compute
`OpCl`. The note is explicit: (2.5)'s canonical equivalence Cl^min_𝒢(P) ≃ OpCl_𝒢(P) holds "when
the roster-defined packet OpCl_𝒢(P) has this exact universal property", and "Equation (2.5) is a
gate, not an automatic consequence of objectwise idempotence or endpoint agreement." Everything
proved here is proved about Cl^min_𝒢 — which is what Thm 5.1's (5.1) and Thm 5.2's (5.3)/(5.5)
literally state — and the lift to OpCl_𝒢 through (5.2)'s mixed-variance comparison j_ℓ rides a
DECLARED gate value (`UNIVERSAL_PROPERTY_GATES`) the caller supplies. The roster-defined OpCl and
its closure–descent Beck–Chevalley theorem are the adjacent note's object (§1 item 2,
COMPLETE_PACKET_OPERATION_CLOSURE_AND_DESCENT_INTERCHANGE) and are NOT modelled here.

THE DECLARED REDUCT — TRANSCRIBED CANDIDATE, NOTHING ADOPTED (§7.69):

    "Theorems 4.1, 5.1, 5.2, 7.1, 7.2 and 9.1, Propositions 10.1, and the §6 partial-status
    calculus survive restriction of the selected order L = Sub_pkt(Ω) of §2 to a FINITE MIXED
    PACKET ORDER presented as a product of powersets of explicitly enumerated per-field
    consequence universes, ordered componentwise, with the future kernel of a subpacket DERIVED
    from its retained observation roster over an explicitly enumerated finite state set; and of
    the packet-law consequence operators T_a (2.2) and execution actions ρ_σ (3.2) to operators
    presented by finite rosters of Horn consequence rules. On that reduct every selected meet of
    §2 exists and is computed by componentwise intersection, the ambient Ω supplies the required
    nonempty execution-invariant upper bound, and each displayed operator is monotone; the
    normalized comparisons (3.3) hold by construction because composite actions are defined as
    composites. Every proof is unchanged, because each is a monotonicity-and-meet argument over
    the same objects."

    RECORDED STRENGTHENING (the reduct is not neutral, and saying so is the point): a
    Horn-rule-presented operator is monotone AND INFLATIONARY, while Thm 4.1 requires only
    monotonicity. The reduct therefore satisfies a hypothesis strictly stronger than the theorem's.
    Nothing here relies on the extra strength — `ExSat` is built from the meet of invariant upper
    bounds, not from iterating an inflationary operator — but a future consumer that needs a
    non-inflationary T_a is outside this presentation, not outside the theorem.

NAME PROVENANCE (§7.71's instrument, run before a symbol was introduced). Every one of this
note's headline words is already occupied in ATLAS-TOOLS, several of them by drawers that landed
in the SAME wave as this one:

  saturation   — a THIRD intra-repo sense. `axis_congruence.py` has note 6's FAIR SATURATION
                 bound (4.4/4.19); `normal_forms.py` ([A-40], landed 06e0de8) has the
                 `FAIR_SATURATION_ONLY` ladder verdict; HERE it is ExSat_ρ, the least
                 execution-invariant hull (3.7). Three objects, one word, and the first two are
                 nearer each other than either is to this one.
  closure      — a known cross-repo pair AND now an intra-repo one. `normal_forms.py` ships
                 `POLARITY_CLOSURE` closure/interior operators on a `FiniteLattice`; HERE
                 Cl^min_𝒢 (2.4) is a specific such operator and ExSat_ρ is proved to be another
                 (Thm 4.1). These genuinely coincide in kind — see THE JOIN below — which is
                 exactly why the vocabulary is kept apart.
  packet fields — `normal_forms.PACKET_FIELDS` is Def 11.3's FOUR typed fields
                 (state/algebra/future_module/transport) with a declared variance each. This
                 module's roster is §2's, which is longer and differently cut, so it is named
                 `PACKET_LAW_FIELDS` and never `PACKET_FIELDS`. A consumer must not read one
                 roster through the other's name.
  grammar      — a FOURTH sense: `grammar_recovery.py`/`grammar_t1_recovery.py`'s conservative
                 grammar extension, `realized_image.py`'s REALIZED_IMAGE_GRAMMAR, `pair_ideals`'
                 nested conservative grammar chain, and HERE §2.1's typed grammar of primitive
                 operations a : c ⇀ d with their consequence operators.
  execution    — the toolbox's everyday "execution" (running a gate, executing a plant) versus
                 this note's σ ∈ 𝒮, one occurrence inside a declared law. Kept apart by never
                 using the bare word for a module operation.
  coverage     — a known pair, now three-way: `FORWARD_MECHANICS_COVERAGE.md`'s routing ledger,
                 `--fm-coverage-check`'s gate-flag coverage, and §3.2's PRIMITIVE coverage (3.5).
  operation closure — the adjacent note's roster-defined OpCl, held by a sibling lane this
                 session. NOT modelled here and deliberately not named: this module's object is
                 Cl^min_𝒢, and their relation is (2.5)'s declared gate.
  path         — §3's ℓ : 𝒮 → Path(𝒢) is the free category on the grammar, which is
                 `path_doctrine.py`'s object ([A-31], landed 136bfa9). See THE JOIN.

THE JOIN — two genuine cross-drawer surfaces, RECORDED AND NOT TAKEN (the brief's flag-don't-fix
rule, and a cross-drawer import is a wiring decision this lane does not own):

  (i) `normal_forms.operator_from_fixed(lat, name, fixed, …)` builds a closure operator FROM ITS
      FIXED LOCUS, and Thm 4.1's (4.2) states that Fix(ExSat_ρ) is EXACTLY the execution-invariant
      locus — which `invariant_locus` here returns. So ExSat_ρ is constructible as a citizen of
      that drawer's operator family in one call, after which [A-40]'s composition law, Fix algebra
      and seven-step decision ladder apply to it. This is the adapter, named precisely and not
      built: the two lattice presentations differ (a product of powersets with a derived kernel
      here, a general `leq` table there) and reconciling them is a wiring pass, not a lane's call.
  (ii) §11's F2 gate — "ℓ : 𝒮 → Path(𝒢) preserves colors, domains, outcomes, identities,
      composition, and provenance" — is, item for item, `path_doctrine.py`'s Thm 4.1 comparison
      criterion with its retained coordinates. A `path_doctrine.comparison(...)` plus `compare(...)`
      would DISCHARGE F2 with a certificate instead of a declaration. Recorded; not imported.

THE DISPOSITION LADDER (§7.72, enforced BY TYPE):

  SEMANTIC (values in this drawer's own codomain, NEVER exceptions)
    the §6.1 status vocabulary; the §6 order-comparison verdict including NO_COMPARISON_FOLLOWS;
    the F0–F8 level dispositions; the coverage grain of §3.2; the (2.5) gate value; the §8 stage
    verdict. A mathematical no-go (§7's theorems) is a VALUE, never a refusal — an executable
    typed refusal and a mathematical impossibility are two columns and no row witnesses one by
    the other.
  META-LEVEL refusal (`AtlasRefusal` leaves, registered codes)
    a malformed packet order, grammar, rule, action, base change or prefix system; an undeclared
    route, scope, gate or status; an enumeration outside the declared budget; an empty evidence
    roster; a VACUOUS hypothesis reached without the explicit terminal declaration; and — the
    signature — a conclusion whose hypothesis is not established.
  INTEGRITY halt (`ExecutionSaturationIntegrityError` via `refusal.require`; §7.75)
    a theorem this drawer asserts ABOUT ITS OWN OUTPUT failed on well-formed input: the two
    saturation routes disagreeing, extensivity/monotonicity/idempotence failing on the returned
    operator, the (4.2) fixed-locus identity failing, kernel refinement failing where the order
    says it must, (5.1) failing where soundness holds, or (5.3) failing where soundness and
    coverage both hold.

INHABITATION — the §7.80/§7.83 census. This note makes the empty case DELICATE, because §12.1's
TERMINAL GREEN is one of its own permanent controls: L = {⊤} with 𝒢 and 𝒮 containing only their
identities, where ExSat_ρ(⊤) = OpCl_𝒢(⊤) = ⊤ (12.1). A blanket empty-input refusal would make the
note's own control uncomputable; a blanket acceptance would print the §7.80 vacuous positive.
The resolution is a DECLARED guard rather than a rule:

  empty field roster   DATA. L is then the one-element order {⊤} — §12.1's own lattice — and
                       `PacketOrder.terminal` is True so the degeneracy is visible, never silent.
  empty grammar        DATA, but every universally-quantified verdict over it is stamped
                       `vacuous`. COVERAGE over no primitives and SOUNDNESS over no generators are
                       vacuously true, and `bridge_status` REFUSES to reach
                       EXACT_AGGREGATE_REPRESENTATION on a vacuous hypothesis unless the caller
                       passes `allow_terminal=True` — which is how §12.1 is computed, with
                       `terminal=True` and `vacuous_hypotheses` naming exactly which quantifiers
                       were uninhabited. Without the flag: `VacuousHypothesisRefusal`.
  empty state set      DATA when no observation field is declared (there is then no kernel);
                       REFUSED when observations are declared, since a kernel of no states is a
                       partition of nothing and every refinement claim over it is vacuous.
  empty test family    REFUSED (`EmptyRosterRefusal`) wherever a finite family is the only
                       evidence for an operator equality — "agrees on no inputs" is the vacuous
                       positive in its purest form.
  empty base packet P  DATA. ExSat_ρ(⊥) is the note's own (12.4)/(12.6) starting point.

NONCLAIMS. The note's §15 list of twenty-nine is verbatim in force and is not paraphrased here;
in particular this drawer does not claim that the Scratchpad navigation index forms a category,
action or filtration, that an occurred path is a packet-law consequence operator, that endpoint or
state equality gives complete-packet equality, that one execution equals closure, that repeated
execution is extensive or idempotent, that an already closed packet has no internal dynamics, that
every formal legal word is actually executed or every actual execution legal, that generator
coverage can be inferred after raw IDs are forgotten, that state density supplies algebra/module/
frame/path/recovery/provenance density, that the general packet OpCl is already a monad, reflector
or closure operator, that exact aggregate saturation supplies realization, admission, selector
lifts, or parameter/horizon interchange, that pairwise swaps supply a cube filler, that the raw
episode axis presents closure stages, or that any empirical, neural, implementation, conformance
or evidence claim follows.

THIS PASS additionally does not realize and does not claim: Corollary 9.2's conditional F5
three-operator hexagon, the adjacent swaps β, the selected Yang–Baxter modification, or the
permutohedral instance (§9); Theorem 8.1's items 6–8 — pseudonaturality of the pointwise packet
equivalences, parameter-descent and horizon-completion transport, and the cube modification —
which `prefix_stages` reports as DECLARED gates it does not compute; the roster-defined OpCl_𝒢 and
its closure–descent theorem; and the mixed-variance equipment structure of j_ℓ (5.2), of which
only the fieldwise formation question of §11's F4 is represented.

THE SOURCE INSTANCE IS NOT TOUCHED. §14's verdict UNFORMED(MISSING_FORMED_EXECUTION_ACTION) is a
verdict about the read-only post-BC5 Scratchpad object, and it is the note's to make, not this
drawer's to re-derive. Nothing here models, cites, or depends on that source, on any episode
navigation index, or on any ATLAS-EXPERIMENTS content. The drawer realizes the note's §17 scope
fence: it is the DOMAIN-NEUTRAL CONDITIONAL BRIDGE and nothing else.

Exact arithmetic only: ints, tuples, and frozensets over declared finite universes. No floats
anywhere, and nothing rides `assert` — every check is an explicit raise, so the drawer is
identical under `python -O`.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

# ---- §2's mixed packet order: the fields whose rosters grow ------------------------------------

# The note's own §2/§2.1 roster. DELIBERATELY NOT NAMED `PACKET_FIELDS`: that name belongs to
# `normal_forms.py`'s Def 11.3 four-field roster (state/algebra/future_module/transport), which is
# a different cut of a different note. A caller declares its own field roster; this tuple is the
# reference roster §2 lists, published so a consumer can read it rather than restate it.
PACKET_LAW_FIELDS: Tuple[str, ...] = (
    "algebra",        # selected function algebra (§2, 2.1(2))
    "future_module",  # future-module elements (§2, 2.1(2))
    "frame",          # frame / exact domains and inverse-image guards (§2, 2.1(3))
    "word",           # selected word roster (§2)
    "outcome",        # typed outcomes (2.1(3))
    "path",           # primitive path and identity cells (2.1(4))
    "recovery",       # recovery cells (2.1(4))
    "provenance",     # provenance rows (2.1(4))
)

# §7.83: the routes a computation may take are declared data, because an unrecognized route
# silently taking the default is how a check certifies something nobody asked for.
ROUTE_MEET_OF_INVARIANTS = "MEET_OF_INVARIANTS"   # (3.7)/(2.4) literally: the meet of upper bounds
ROUTE_LEAST_FIXPOINT = "LEAST_FIXPOINT"           # the ascending iteration to the least fixed point
SATURATION_ROUTES: Tuple[str, ...] = (ROUTE_MEET_OF_INVARIANTS, ROUTE_LEAST_FIXPOINT)

# (3.4): soundness is required as a COMPLETE-PACKET law action, "not merely as an endpoint state
# map". SCOPE_STATE_ONLY is therefore the refuted checker, present so a gate can run it (§7.82).
SCOPE_COMPLETE_PACKET = "COMPLETE_PACKET"
SCOPE_STATE_ONLY = "STATE_ONLY"
SOUNDNESS_SCOPES: Tuple[str, ...] = (SCOPE_COMPLETE_PACKET, SCOPE_STATE_ONLY)

# §3.2's rider, as a typed field (§7.74): "If IDs are deliberately forgotten, only semantic
# density can be concluded; literal grammar coverage cannot."
GRAIN_RAW_IDS = "RAW_IDS_RETAINED"
GRAIN_IDS_FORGOTTEN = "IDS_FORGOTTEN"
COVERAGE_GRAINS: Tuple[str, ...] = (GRAIN_RAW_IDS, GRAIN_IDS_FORGOTTEN)

# §6's exact partial-status calculus, as repaired by the review's R1 and verified in its §12.1.
# THE MIDDLE VALUE IS THE POINT: coverage without soundness yields NO ORDER COMPARISON AT ALL.
COMPARISON_SUBCLOSURE = "SUBCLOSURE"                    # sound, not covering: (5.1) only
COMPARISON_EXACT = "EXACT"                              # sound and covering: (5.3)
COMPARISON_NONE_FOLLOWS = "NO_COMPARISON_FOLLOWS"       # unsound: underreach/overreach/incomparable
ORDER_COMPARISONS: Tuple[str, ...] = (
    COMPARISON_SUBCLOSURE, COMPARISON_EXACT, COMPARISON_NONE_FOLLOWS)

# (6.1)'s status vocabulary plus §11's two policy statuses (FORMED_DEFECT, INTERCHANGE_READY).
UNFORMED = "UNFORMED"
FORMED_DEFECT = "FORMED_DEFECT"
FORMED_SOUND_SUBCLOSURE = "FORMED_SOUND_SUBCLOSURE"
FORMED_OVERREACH = "FORMED_OVERREACH"
EXACT_AGGREGATE_REPRESENTATION = "EXACT_AGGREGATE_REPRESENTATION"
INTERCHANGE_READY = "INTERCHANGE_READY"
OPERATOR_PRESENTATION_IDENTIFIED = "OPERATOR_PRESENTATION_IDENTIFIED"
BRIDGE_STATUSES: Tuple[str, ...] = (
    UNFORMED, FORMED_DEFECT, FORMED_SOUND_SUBCLOSURE, FORMED_OVERREACH,
    EXACT_AGGREGATE_REPRESENTATION, INTERCHANGE_READY, OPERATOR_PRESENTATION_IDENTIFIED)

# (2.5) is "a gate, not an automatic consequence of objectwise idempotence or endpoint agreement".
# It is therefore a DECLARATION the caller supplies, never something this drawer infers.
GATE_HELD = "HELD"
GATE_UNFORMED = "UNFORMED"
GATE_REFUTED = "REFUTED"
UNIVERSAL_PROPERTY_GATES: Tuple[str, ...] = (GATE_HELD, GATE_UNFORMED, GATE_REFUTED)

# §11's formation levels. Each row publishes whether this drawer COMPUTED it or the caller
# DECLARED it — a ledger that hid the difference would be the same defect §6 repairs. Named
# F_* and not LEVEL_*: `refusal.py` owns LEVEL_META/LEVEL_INTEGRITY for §7.72's disposition
# rungs, and an F-level is a formation gate, not a disposition rung.
F_HELD = "HELD"
F_UNFORMED = "UNFORMED"
F_DEFECT = "DEFECT"
F_DISPOSITIONS: Tuple[str, ...] = (F_HELD, F_UNFORMED, F_DEFECT)
F_LEVELS: Tuple[str, ...] = ("F0", "F1", "F2", "F3", "F4", "F5", "F6", "F7", "F8")
F_LEVEL_GATES: Tuple[Tuple[str, str], ...] = (
    ("F0", "role and type: episode state action distinguished from packet-law saturation"),
    ("F1", "common doctrine and base: carrier, atlas, value base, selected meets, equipment"),
    ("F2", "typed receipt functor: ell preserves colors, domains, outcomes, identities, "
           "composition, provenance"),
    ("F3", "packet law action and saturation: rho acts on every retained packet cell and the "
           "least invariant saturation forms"),
    ("F4", "canonical fieldwise comparison: the components of j_ell form"),
    ("F5", "action and restriction coherence: unit, composition, direct/composite, recovery, "
           "restriction cells commute"),
    ("F6", "closure density: every primitive and every retained consequence is generated"),
    ("F7", "occurrence or realization richness: required only for an actual-trajectory "
           "exhaustion claim"),
    ("F8", "descent/horizon exchange: adjacent swaps and the selected Yang-Baxter modification"),
)

# §8's stage-presentation outcome. Theorem 8.1's items 6-8 are NOT computed by this drawer, so the
# strongest value it can reach on its own is GATES_UNFORMED (see the pass nonclaims).
STAGE_PRESENTED = "PRESENTED"
STAGE_NOT_PRESENTED = "NOT_PRESENTED"
STAGE_GATES_UNFORMED = "GATES_UNFORMED"
STAGE_VERDICTS: Tuple[str, ...] = (STAGE_PRESENTED, STAGE_NOT_PRESENTED, STAGE_GATES_UNFORMED)

# declared enumeration budgets (§7.83). |[P, Omega]| is 2^(free items) and the coherence sweep is
# |gens|^depth; a cardinality-consuming route selection is GUARDED, never silently attempted.
MAX_ITEMS = 14                 # total consequence items; the interval sweep is 2^MAX_ITEMS
MAX_INTERVAL = 8192            # subpackets enumerated in one meet-of-invariants route
MAX_GENERATORS = 8
MAX_PRIMITIVES = 8
MAX_STATES = 32
MAX_WORD_LENGTH = 6
MAX_WORDS = 4096


# ---- the META-LEVEL rung: malformed input, declined (§7.72; atlas/refusal.py owns the base) ----

class PacketOrderRefusal(AtlasRefusal):
    """The selected order L of §2 is not well formed: a field declared twice, a consequence
    universe with a repeated or unhashable item, a subpacket roster naming an item outside its
    field's universe or a field outside the declared roster, a state listed twice, an observation
    whose evaluation is not total on the declared states, or an observation field that is not one
    of the declared fields. §2's order "is not an untyped inclusion of state sets", so the shape
    of the typed rosters is checked once at construction and never re-asked."""
    code = "EXEC_SAT_PACKET"


class GrammarRefusal(AtlasRefusal):
    """The typed grammar 𝒢 of §2.1 is malformed: a primitive named twice, a consequence rule
    adjoining to an undeclared field or an item outside that field's universe, a premise naming an
    undeclared field or item, or a primitive whose declared source/target colors are not strings.
    A rule roster is how this reduct presents the monotone operator T_a (2.2); a malformed roster
    presents no operator at all."""
    code = "EXEC_SAT_GRAMMAR"


class ActionRefusal(AtlasRefusal):
    """The execution action of §3 is malformed: a generator named twice, a label naming a
    primitive the grammar does not declare (ℓ must land in Path(𝒢), (3.1)), a rule roster with the
    same defects `GrammarRefusal` names, or a coverage grain outside COVERAGE_GRAINS. Note that a
    generator with NO label is legitimate data — it is an execution the receipt functor sends to
    the empty path — and is not refused here."""
    code = "EXEC_SAT_ACTION"


class RouteRefusal(AtlasRefusal):
    """A route, scope, gate value, status or level outside its declared tuple was selected: a
    saturation route not in SATURATION_ROUTES, a soundness scope not in SOUNDNESS_SCOPES, a (2.5)
    gate value not in UNIVERSAL_PROPERTY_GATES, or a declared F-level disposition not in
    F_DISPOSITIONS. §7.83: the route is itself guarded data."""
    code = "EXEC_SAT_ROUTE"


class HypothesisRefusal(AtlasRefusal):
    """THE SIGNATURE REFUSAL. An order conclusion was requested where §6's calculus says none
    follows. The review's R1 repair (verified at its §12.1) replaced an unsupported one-sided
    comparison with the exact available conclusion: with primitive-label coverage but WITHOUT
    soundness, "no order comparison follows; the represented actions may underreach, overreach, or
    be incomparable with grammar closure" (current line 510).

    The refusal fires only when a CONCLUSION is asked for. The raw computed facts stay available
    on the report as `raw_below`/`raw_above` beside `theorem_applies = False`, because a finite
    lattice can of course be compared — what cannot be done is call that comparison a consequence
    of the hypotheses in force. Also raised when (5.3) is requested without coverage, and when the
    §8 stage presentation is requested on gates this drawer does not compute."""
    code = "EXEC_SAT_HYPOTHESIS"


class BaseChangeRefusal(AtlasRefusal):
    """The base change F of §9 is malformed or does not satisfy Thm 9.1's hypotheses: a field
    renaming that is not a bijection of the declared rosters, an item map that is not a bijection
    of a consequence universe, a map that does not preserve the order, or one that does not
    preserve the selected meets. The note is explicit that "For noninvertible descent or completion
    maps, (9.3) is not automatic", so a noninvertible map is declined here rather than transported
    and reported."""
    code = "EXEC_SAT_BASE_CHANGE"


class PrefixRefusal(AtlasRefusal):
    """The prefix system of §8 is malformed, or the law-shadow quotient was requested where R2's
    gate does not hold. Malformed covers: a prefix named twice, a prefix whose available-generator
    set is not a subset of the declared generators, and a prefix order that is not reflexive and
    transitive. The gate half is the review's R2 repair (verified at its §12.2, current lines
    672-677): ~_law must extend to a typed congruence on prefix objects and arrows, stable under
    every legal prefix composition — "Without this gate, (8.3) is only an objectwise equivalence
    relation and the quotient below is not formed"."""
    code = "EXEC_SAT_PREFIX"


class EnumerationBudgetRefusal(AtlasRefusal):
    """An enumeration outside the declared budget was requested: more than MAX_ITEMS consequence
    items (the interval sweep is 2^n), an interval above MAX_INTERVAL, more generators or
    primitives than declared, more states than MAX_STATES, or a coherence word roster above
    MAX_WORDS. The theorems are finite, not cheap."""
    code = "EXEC_SAT_ENUMERATION"


class VacuousHypothesisRefusal(EmptyPresentationRefusal):
    """A universally-quantified hypothesis of the bridge was satisfied VACUOUSLY and a conclusion
    was drawn from it without the explicit terminal declaration. Coverage over an empty primitive
    roster and soundness over an empty generator roster are both vacuously true, and
    EXACT_AGGREGATE_REPRESENTATION read off them is the §7.80 vacuous positive.

    §12.1's TERMINAL GREEN is nevertheless one of the note's own permanent controls — L = {⊤} with
    𝒢 and 𝒮 containing only their identities, where ExSat_ρ(⊤) = OpCl_𝒢(⊤) = ⊤ (12.1) — so the
    case is reachable, by `allow_terminal=True` and only so. The resulting verdict carries
    `terminal=True` and names every uninhabited quantifier in `vacuous_hypotheses`. A vacuous
    green that has to be asked for by name is a different object from one that arrives by
    default."""
    code = "EXEC_SAT_VACUOUS_HYPOTHESIS"


class EmptyRosterRefusal(EmptyPresentationRefusal):
    """A finite family that is the ONLY evidence for an operator equality was supplied empty: an
    empty soundness test family, an empty coherence word roster, an empty prefix roster. "Agrees
    on no inputs" is the §7.80 vacuous positive in its purest form. Distinct from the vacuous
    HYPOTHESIS refusal above, which is about an uninhabited quantifier in the theorem rather than
    an uninhabited sample of the evidence."""
    code = "EXEC_SAT_EMPTY_ROSTER"


# ---- the INTEGRITY rung: this drawer's own certified identity, failing at runtime (§7.75) ------

class ExecutionSaturationIntegrityError(AtlasIntegrityError):
    """A theorem this drawer asserts about ITS OWN OUTPUT failed on well-formed input: the two
    saturation routes of (3.7) disagreeing, Thm 4.1's extensivity/monotonicity/idempotence failing
    on the returned operator, the (4.2) fixed-locus identity failing, §2's kernel-refinement law
    failing where the packet order says it must, Thm 5.1's (5.1) failing where soundness holds, or
    Thm 5.2's (5.3) failing where soundness and coverage both hold. A RuntimeError outside the
    ValueError tree: a caller's malformed-input handler must not swallow the instrument reading
    wrong."""
    code = "EXEC_SAT_INTEGRITY"


# ---- small shared plumbing ---------------------------------------------------------------------

def _as_tuple(value: Any, what: str, exc: type = PacketOrderRefusal) -> Tuple[Any, ...]:
    if isinstance(value, (str, bytes)):
        raise exc(f"{what} must be an enumerated sequence, not a string", supplied=repr(value))
    try:
        return tuple(value)
    except TypeError:
        raise exc(f"{what} is not an enumerated sequence", supplied=repr(value))


def _distinct(items: Tuple[Any, ...], what: str, exc: type = PacketOrderRefusal) -> None:
    try:
        seen = set(items)
    except TypeError:
        raise exc(f"{what} contains an unhashable element")
    if len(seen) != len(items):
        raise exc(f"{what} lists an element twice", listed=len(items), distinct=len(seen))


def _pairs(value: Any, what: str, exc: type) -> Tuple[Tuple[Any, Any], ...]:
    if isinstance(value, Mapping):
        return tuple(value.items())
    out: List[Tuple[Any, Any]] = []
    for item in _as_tuple(value, what, exc):
        pair = _as_tuple(item, f"{what} entry", exc)
        if len(pair) != 2:
            raise exc(f"{what} entry is not a (key, value) pair", supplied=repr(item))
        out.append((pair[0], pair[1]))
    return tuple(out)


# ---- §2: the selected complete-subpacket doctrine ----------------------------------------------

@dataclass(frozen=True)
class PacketField:
    """One field of §2's mixed packet order, with its finite consequence universe. §2 lists which
    fields GROW along the order — "selected function algebra, future module, frame, word, and
    provenance rosters grow" — and `PACKET_LAW_FIELDS` publishes that roster; a caller declares
    whichever subset its instance needs."""
    name: str
    universe: Tuple[Any, ...]


def packet_field(name: str, universe=()) -> PacketField:
    """One declared field with its explicitly enumerated consequence universe."""
    if not isinstance(name, str) or not name:
        raise PacketOrderRefusal("a packet field name must be a nonempty string",
                                 supplied=repr(name))
    items = _as_tuple(universe, f"the universe of field {name!r}")
    _distinct(items, f"the universe of field {name!r}")
    return PacketField(name=name, universe=items)


@dataclass(frozen=True)
class PacketOrder:
    """The selected order L := Sub_pkt(Ω) of (2.1), on the declared reduct: the product of the
    per-field powersets, ordered componentwise, with the ambient complete packet Ω supplying the
    top. §2's order Q ≤ Q' means "Q' retains at least every law consequence carried by Q", and it
    "is not an untyped inclusion of state sets" — which is why the fields are typed and separately
    rostered rather than pooled into one set.

    `states` and `observations` carry §2's OTHER half: "future kernels refine". The kernel of a
    subpacket is DERIVED from the observations its declared observation field retains, so kernel
    refinement is a consequence of roster growth rather than independent data — and `verify_order`
    checks that consequence rather than assuming it.

    `terminal` is True exactly when L has one element. §12.1's permanent control lives there, and
    the flag is public so the degeneracy is visible rather than silent."""
    fields: Tuple[PacketField, ...]
    states: Tuple[Any, ...]
    observations: Tuple[Tuple[Any, Tuple[Tuple[Any, Any], ...]], ...]
    observation_field: Optional[str]
    item_count: int
    terminal: bool

    @property
    def field_names(self) -> Tuple[str, ...]:
        """The declared field roster, in declared order. §7.86: a consumer can only be hardened
        against a requirement it is able to read."""
        return tuple(f.name for f in self.fields)


def require_fields(order: PacketOrder, required, *, what: str = "the requested fields"
                   ) -> Tuple[str, ...]:
    """§7.86, THE BY-NAME-ROSTER LOOKUP RULE: a by-name lookup declares the subset it requires and
    names BOTH rosters when the requirement is unmet."""
    wanted = _as_tuple(required, what)
    declared = order.field_names
    missing = tuple(str(n) for n in wanted if n not in declared)
    if missing:
        raise PacketOrderRefusal(f"{what} names packet field(s) this order does not declare",
                                 required=tuple(str(n) for n in wanted), undeclared=missing,
                                 declared=declared)
    return tuple(str(n) for n in wanted)


def packet_order(fields=(), states=(), observations=(), observation_field: Optional[str] = None,
                 *, max_items: int = MAX_ITEMS, max_states: int = MAX_STATES) -> PacketOrder:
    """Build and VALIDATE the selected order L of (2.1).

    An EMPTY field roster is DATA: L is then the one-element order {⊤}, which is exactly §12.1's
    terminal control, and `terminal` is set so no consumer reads a nondegenerate verdict off it.

    `observations` is a Mapping {observation item: {state: value}}; every observation item must
    live in the declared `observation_field`'s universe and its evaluation must be TOTAL on the
    declared states. Declaring observations with no states is REFUSED — a partition of nothing
    makes every refinement claim vacuous (§7.80) — while declaring no observations at all is data,
    and the order then simply carries no kernel."""
    declared = tuple(fields)
    names: List[str] = []
    for f in declared:
        if not isinstance(f, PacketField):
            raise PacketOrderRefusal("packet fields must be built with packet_field(...)",
                                     supplied=repr(type(f).__name__))
        if f.name in names:
            raise PacketOrderRefusal(f"packet field {f.name!r} is declared twice", field=f.name)
        names.append(f.name)
    total = sum(len(f.universe) for f in declared)
    if total > max_items:
        raise EnumerationBudgetRefusal(
            "the total consequence-item count is above the declared budget - the "
            "meet-of-invariants route sweeps 2^n subpackets",
            item_count=total, max_items=max_items)

    state_list = _as_tuple(states, "the declared state set")
    _distinct(state_list, "the declared state set")
    if len(state_list) > max_states:
        raise EnumerationBudgetRefusal("the declared state set is above the budget",
                                       state_count=len(state_list), max_states=max_states)

    obs_pairs = _pairs(observations, "the observation roster", PacketOrderRefusal)
    if obs_pairs and observation_field is None:
        raise PacketOrderRefusal(
            "observations were declared without an observation field - S2's kernel refines as a "
            "ROSTER grows, so the observations must live in one of the declared fields",
            declared=tuple(names))
    if observation_field is not None:
        if observation_field not in names:
            raise PacketOrderRefusal(
                "the observation field is not one of the declared packet fields",
                required=(observation_field,), undeclared=(observation_field,),
                declared=tuple(names))
        if obs_pairs and not state_list:
            raise PacketOrderRefusal(
                "observations were declared over an EMPTY state set: the future kernel would be a "
                "partition of nothing and every refinement claim over it is vacuous (SS7.80)",
                observation_count=len(obs_pairs), state_count=0)
    universe_of = {f.name: set(f.universe) for f in declared}
    normalized: List[Tuple[Any, Tuple[Tuple[Any, Any], ...]]] = []
    seen_obs: List[Any] = []
    for item, table in obs_pairs:
        if item in seen_obs:
            raise PacketOrderRefusal("an observation is declared twice", observation=repr(item))
        seen_obs.append(item)
        if item not in universe_of.get(observation_field, set()):
            raise PacketOrderRefusal(
                "an observation is not an item of the declared observation field's universe",
                observation=repr(item), field=observation_field)
        rows = dict(_pairs(table, f"the evaluation of observation {item!r}", PacketOrderRefusal))
        missing = tuple(repr(s) for s in state_list if s not in rows)
        if missing:
            raise PacketOrderRefusal(
                "an observation evaluation is not TOTAL on the declared states",
                observation=repr(item), missing=missing)
        normalized.append((item, tuple((s, rows[s]) for s in state_list)))

    return PacketOrder(fields=declared, states=state_list, observations=tuple(normalized),
                       observation_field=observation_field, item_count=total,
                       terminal=total == 0)


@dataclass(frozen=True)
class Subpacket:
    """One complete subpacket: a point of L, carrying one roster per declared field, in the
    order's declared field order."""
    rosters: Tuple[Tuple[str, FrozenSet[Any]], ...]

    def roster_of(self, field: str) -> FrozenSet[Any]:
        """One roster by name. §7.86: the lookup names the roster it required."""
        for name, items in self.rosters:
            if name == field:
                return items
        raise PacketOrderRefusal("this subpacket carries no roster for the requested field",
                                 required=(field,), undeclared=(field,),
                                 declared=tuple(n for n, _r in self.rosters))

    @property
    def size(self) -> int:
        return sum(len(r) for _n, r in self.rosters)


def subpacket(order: PacketOrder, rosters=()) -> Subpacket:
    """Build and VALIDATE a point of L. Every named field must be declared and every listed item
    must lie in that field's universe — the reduct enumerates every universe, so nothing here is
    represented by a predicate."""
    supplied = dict(_pairs(rosters, "the subpacket rosters", PacketOrderRefusal))
    unknown = tuple(str(n) for n in supplied if n not in order.field_names)
    if unknown:
        raise PacketOrderRefusal("a subpacket roster names an undeclared packet field",
                                 required=tuple(str(n) for n in supplied), undeclared=unknown,
                                 declared=order.field_names)
    out: List[Tuple[str, FrozenSet[Any]]] = []
    for f in order.fields:
        items = _as_tuple(supplied.get(f.name, ()), f"the {f.name!r} roster")
        _distinct(items, f"the {f.name!r} roster")
        outside = tuple(repr(x) for x in items if x not in set(f.universe))
        if outside:
            raise PacketOrderRefusal(
                f"the {f.name!r} roster names item(s) outside that field's declared universe",
                field=f.name, outside=outside)
        out.append((f.name, frozenset(items)))
    return Subpacket(rosters=tuple(out))


def bottom(order: PacketOrder) -> Subpacket:
    """The empty subpacket. §12.4/§12.6 both start their saturation here."""
    return Subpacket(rosters=tuple((f.name, frozenset()) for f in order.fields))


def ambient(order: PacketOrder) -> Subpacket:
    """The ambient complete packet Ω. §2: "The ambient packet Ω may supply the nonempty upper
    bound" that Thm 4.1's hypothesis 3 requires, and on this reduct it always does — Ω is
    execution-invariant because no rule can adjoin an item outside its own field's universe."""
    return Subpacket(rosters=tuple((f.name, frozenset(f.universe)) for f in order.fields))


def leq(order: PacketOrder, left: Subpacket, right: Subpacket) -> bool:
    """§2's order: Q ≤ Q' iff Q' retains at least every law consequence carried by Q, componentwise
    over the typed field rosters."""
    return all(left.roster_of(f.name) <= right.roster_of(f.name) for f in order.fields)


def meet(order: PacketOrder, *subs: Subpacket) -> Subpacket:
    """The selected meet of §2, which this reduct computes by componentwise intersection. §2's
    meet-formation hypothesis ("Assume the selected family of invariant upper bounds used below is
    nonempty and has a meet in L") is therefore satisfied by construction, and the note's own
    caveat — "This meet-formation hypothesis is additional mathematical data; the general
    operation-closure source does not claim a complete lattice of all packets" — is what the
    reduct clause pays for. A meet of NO subpackets is Ω, the ambient upper bound."""
    if not subs:
        return ambient(order)
    return Subpacket(rosters=tuple(
        (f.name, frozenset.intersection(*[s.roster_of(f.name) for s in subs]))
        for f in order.fields))


def join(order: PacketOrder, *subs: Subpacket) -> Subpacket:
    """The componentwise union. Used only to drive the ascending fixed-point route; §2 asserts
    meets, and nothing in the note's proofs needs a join."""
    if not subs:
        return bottom(order)
    return Subpacket(rosters=tuple(
        (f.name, frozenset.union(*[s.roster_of(f.name) for s in subs]))
        for f in order.fields))


def interval(order: PacketOrder, base: Subpacket, *, max_interval: int = MAX_INTERVAL
             ) -> Tuple[Subpacket, ...]:
    """Every Q ≥ P in L, the literal candidate family of (2.4)/(3.7). §7.83: the cardinality is
    2^(free items) and is GUARDED — the meet-of-invariants route is the note's definition and this
    is what it costs."""
    free: List[Tuple[str, Any]] = []
    for f in order.fields:
        held = base.roster_of(f.name)
        free.extend((f.name, x) for x in f.universe if x not in held)
    total = 1 << len(free)
    if total > max_interval:
        raise EnumerationBudgetRefusal(
            "the interval above the base packet is larger than the declared budget - the "
            "meet-of-invariants route of (3.7) enumerates it literally",
            free_items=len(free), interval_size=total, max_interval=max_interval)
    out: List[Subpacket] = []
    for bits in range(total):
        extra: Dict[str, set] = {f.name: set() for f in order.fields}
        for j, (name, item) in enumerate(free):
            if bits >> j & 1:
                extra[name].add(item)
        out.append(Subpacket(rosters=tuple(
            (f.name, base.roster_of(f.name) | frozenset(extra[f.name])) for f in order.fields)))
    return tuple(out)


def kernel(order: PacketOrder, sub: Subpacket) -> Optional[Tuple[FrozenSet[Any], ...]]:
    """The future kernel a subpacket carries: the partition of the declared states by the tuple of
    values of the observations its observation-field roster RETAINS. §2: "future kernels refine" as
    the rosters grow, and this is the map that makes that a computation rather than a promise.

    None when the order declares no observation field — a legitimate instance with no state half,
    reported as absence rather than as a one-block partition."""
    if order.observation_field is None:
        return None
    held = sub.roster_of(order.observation_field)
    active = tuple((item, dict(table)) for item, table in order.observations if item in held)
    blocks: Dict[Tuple[Any, ...], List[Any]] = {}
    for s in order.states:
        key = tuple(table[s] for _item, table in active)
        blocks.setdefault(key, []).append(s)
    pos = {s: i for i, s in enumerate(order.states)}
    ordered = sorted(blocks.values(), key=lambda b: min(pos[s] for s in b))
    return tuple(frozenset(b) for b in ordered)


def refines(finer: Tuple[FrozenSet[Any], ...], coarser: Tuple[FrozenSet[Any], ...]) -> bool:
    """Every block of the finer partition sits inside a block of the coarser one."""
    return all(any(b <= c for c in coarser) for b in finer)


def verify_order(order: PacketOrder, family=None) -> int:
    """§2's own laws about the order, checked rather than assumed: the meet of any two members is
    their greatest lower bound, and — the load-bearing one — ROSTER GROWTH FORCES KERNEL
    REFINEMENT. "selected function algebra, future module, frame, word, and provenance rosters
    grow; future kernels refine". Returns the number of ordered pairs checked."""
    members = tuple(family) if family is not None else interval(order, bottom(order))
    if not members:
        raise EmptyRosterRefusal("the order-verification family is empty", family_size=0)
    checked = 0
    for p in members:
        for q in members:
            if not leq(order, p, q):
                continue
            checked += 1
            m = meet(order, p, q)
            require(leq(order, m, p) and leq(order, m, q), ExecutionSaturationIntegrityError,
                    "S2: the selected meet is a lower bound of both operands",
                    "the componentwise intersection escaped one of its operands")
            kp, kq = kernel(order, p), kernel(order, q)
            if kp is None or kq is None:
                continue
            require(refines(kq, kp), ExecutionSaturationIntegrityError,
                    "S2: future kernels REFINE as the retained rosters grow",
                    "a larger subpacket carries a coarser future kernel",
                    smaller_blocks=len(kp), larger_blocks=len(kq))
    return checked


# ---- §2.1: the grammar consequence operators T_a -----------------------------------------------

@dataclass(frozen=True)
class ConsequenceRule:
    """One Horn clause of a packet-law consequence operator: adjoin `item` to `field` whenever
    every premise is already retained. §2.1 lists what T_a carries — primitive pullbacks of
    selected values and outputs, generated algebra and future-module elements, exact domains,
    inverse-image guards and typed outcomes, the primitive path/identity/disposition/recovery/
    provenance cells, and the forced future-kernel refinement — and on this reduct each of those
    is a rule adjoining an item to its own typed field. §2.1's closing line is the one the rule
    form must not lose: "It is not merely the state transition G_a"."""
    field: str
    item: Any
    premises: Tuple[Tuple[str, Any], ...]


def rule(field: str, item: Any, premises=()) -> ConsequenceRule:
    """One consequence rule. An UNCONDITIONAL rule (no premises) is the shape every control in
    §12 uses: T_a(A) = A ∪ {a} of (12.3)."""
    if not isinstance(field, str) or not field:
        raise GrammarRefusal("a consequence rule must name a nonempty field",
                             supplied=repr(field))
    prem = tuple(tuple(p) for p in _as_tuple(premises, "a rule's premises", GrammarRefusal))
    for p in prem:
        if len(p) != 2:
            raise GrammarRefusal("a rule premise is not a (field, item) pair", supplied=repr(p))
    return ConsequenceRule(field=field, item=item,
                           premises=tuple((str(f), i) for f, i in prem))


def _validate_rules(order: PacketOrder, rules: Tuple[ConsequenceRule, ...], what: str,
                    exc: type) -> None:
    universe_of = {f.name: set(f.universe) for f in order.fields}
    for r in rules:
        if not isinstance(r, ConsequenceRule):
            raise exc(f"{what} must be built with rule(...)", supplied=repr(type(r).__name__))
        if r.field not in universe_of:
            raise exc(f"{what} adjoins to an undeclared packet field",
                      required=(r.field,), undeclared=(r.field,), declared=order.field_names)
        if r.item not in universe_of[r.field]:
            raise exc(f"{what} adjoins an item outside its field's declared universe",
                      field=r.field, adjoined=repr(r.item))
        for pf, pi in r.premises:
            if pf not in universe_of:
                raise exc(f"{what} premises an undeclared packet field",
                          required=(pf,), undeclared=(pf,), declared=order.field_names)
            if pi not in universe_of[pf]:
                raise exc(f"{what} premises an item outside its field's declared universe",
                          field=pf, premised=repr(pi))


def apply_rules(order: PacketOrder, rules, sub: Subpacket) -> Subpacket:
    """ONE application of a rule-presented operator: adjoin the conclusion of every rule whose
    premises the subpacket already retains. Monotone (more premises met adjoins more) and
    inflationary (nothing is removed) — see the reduct clause's RECORDED STRENGTHENING, since
    Thm 4.1 asks only for monotonicity."""
    grown: Dict[str, set] = {f.name: set(sub.roster_of(f.name)) for f in order.fields}
    for r in tuple(rules):
        if all(p_item in sub.roster_of(p_field) for p_field, p_item in r.premises):
            grown[r.field].add(r.item)
    return Subpacket(rosters=tuple((f.name, frozenset(grown[f.name])) for f in order.fields))


@dataclass(frozen=True)
class Primitive:
    """One primitive operation a : c ⇀ d of §2.1 with its packet-law consequence operator T_a
    (2.2), presented by a finite rule roster."""
    name: str
    source_color: str
    target_color: str
    rules: Tuple[ConsequenceRule, ...]


def primitive(name: str, rules=(), *, source_color: str = "*",
              target_color: str = "*") -> Primitive:
    if not isinstance(name, str) or not name:
        raise GrammarRefusal("a primitive name must be a nonempty string", supplied=repr(name))
    for color in (source_color, target_color):
        if not isinstance(color, str) or not color:
            raise GrammarRefusal(f"primitive {name!r} declares a non-string color",
                                 primitive=name, supplied=repr(color))
    return Primitive(name=name, source_color=source_color, target_color=target_color,
                     rules=tuple(rules))


@dataclass(frozen=True)
class Grammar:
    """The typed grammar 𝒢 of §2.1. An EMPTY primitive roster is DATA — it is §12.1's terminal
    control, where "𝒢 and 𝒮 contain only their identities" — and every universally-quantified
    verdict over it is stamped vacuous downstream rather than silently passing."""
    primitives: Tuple[Primitive, ...]

    @property
    def names(self) -> Tuple[str, ...]:
        return tuple(p.name for p in self.primitives)


def grammar(order: PacketOrder, primitives=(), *, max_primitives: int = MAX_PRIMITIVES) -> Grammar:
    """Build and VALIDATE the typed grammar and every primitive's consequence rules against the
    declared order."""
    prims = tuple(primitives)
    if len(prims) > max_primitives:
        raise EnumerationBudgetRefusal("the primitive roster is above the declared budget",
                                       primitive_count=len(prims), max_primitives=max_primitives)
    seen: List[str] = []
    for p in prims:
        if not isinstance(p, Primitive):
            raise GrammarRefusal("primitives must be built with primitive(...)",
                                 supplied=repr(type(p).__name__))
        if p.name in seen:
            raise GrammarRefusal(f"primitive {p.name!r} is declared twice", primitive=p.name)
        seen.append(p.name)
        _validate_rules(order, p.rules, f"primitive {p.name!r}'s consequence rules", GrammarRefusal)
    return Grammar(primitives=prims)


def require_primitives(gram: Grammar, required, *, what: str = "the requested primitives"
                       ) -> Tuple[str, ...]:
    """§7.86: a by-name primitive lookup declares the subset it requires."""
    wanted = tuple(str(n) for n in _as_tuple(required, what, GrammarRefusal))
    missing = tuple(n for n in wanted if n not in gram.names)
    if missing:
        raise GrammarRefusal(f"{what} names primitive(s) this grammar does not declare",
                             required=wanted, undeclared=missing, declared=gram.names)
    return wanted


def consequence(order: PacketOrder, gram: Grammar, name: str, sub: Subpacket) -> Subpacket:
    """T_a(Q) for one primitive (2.2)."""
    require_primitives(gram, (name,), what="the requested consequence operator")
    prim = next(p for p in gram.primitives if p.name == name)
    return apply_rules(order, prim.rules, sub)


def grammar_closed(order: PacketOrder, gram: Grammar, sub: Subpacket) -> bool:
    """GClosed_𝒢(Q) of (2.3): T_a(Q) ≤ Q for every primitive a ∈ 𝒢."""
    return all(leq(order, apply_rules(order, p.rules, sub), sub) for p in gram.primitives)


# ---- §3: the formed navigation and execution data ----------------------------------------------

@dataclass(frozen=True)
class ExecutionGenerator:
    """One generating execution σ ∈ 𝒮 with its label ℓ(σ) (3.1) and its monotone packet-law action
    ρ_σ (3.2), presented by a finite rule roster. `label=None` is the execution the receipt functor
    sends to the empty path — legitimate data, and distinct by type from an execution labelled by a
    primitive."""
    name: str
    label: Optional[str]
    rules: Tuple[ConsequenceRule, ...]


def execution_generator(name: str, label: Optional[str] = None, rules=()) -> ExecutionGenerator:
    if not isinstance(name, str) or not name:
        raise ActionRefusal("an execution generator name must be a nonempty string",
                            supplied=repr(name))
    if label is not None and (not isinstance(label, str) or not label):
        raise ActionRefusal(f"generator {name!r} declares a non-string label",
                            generator=name, supplied=repr(label))
    return ExecutionGenerator(name=name, label=label, rules=tuple(rules))


@dataclass(frozen=True)
class ExecutionAction:
    """The typed execution action (𝒮, ℓ, ρ) of §3 on the declared reduct: a finite roster of
    GENERATING executions, each with its label and its rule-presented packet-law action. The
    composites of 𝒮 are generated, and the normalized comparisons (3.3) — ρ_id ≅ id and
    ρ_τσ ≅ ρ_τ ρ_σ — hold by construction because a composite action is DEFINED as the composite
    of its factors' actions (see the reduct clause).

    `grain` is §3.2's rider as a typed field (§7.74): at GRAIN_RAW_IDS the primitive IDs and word
    presentations are retained and literal grammar coverage is concludable; at
    GRAIN_IDS_FORGOTTEN "only semantic density can be concluded; literal grammar coverage
    cannot", and `coverage` reports that rather than a coverage verdict."""
    generators: Tuple[ExecutionGenerator, ...]
    grain: str

    @property
    def names(self) -> Tuple[str, ...]:
        return tuple(g.name for g in self.generators)


def execution_action(order: PacketOrder, gram: Grammar, generators=(), *,
                     grain: str = GRAIN_RAW_IDS,
                     max_generators: int = MAX_GENERATORS) -> ExecutionAction:
    """Build and VALIDATE the execution action. Every label must name a declared primitive — ℓ
    lands in Path(𝒢) by (3.1) — and every rule is validated against the order exactly as a
    grammar's is. An EMPTY generator roster is DATA: it is §12.5's coverage RED (𝒮 containing only
    the identity execution) and §12.1's terminal control, and the vacuity is stamped downstream."""
    if grain not in COVERAGE_GRAINS:
        raise ActionRefusal("the declared coverage grain is not one of the declared values",
                            requested_grain=repr(grain), declared_grains=COVERAGE_GRAINS)
    gens = tuple(generators)
    if len(gens) > max_generators:
        raise EnumerationBudgetRefusal("the generator roster is above the declared budget",
                                       generator_count=len(gens), max_generators=max_generators)
    seen: List[str] = []
    for g in gens:
        if not isinstance(g, ExecutionGenerator):
            raise ActionRefusal("execution generators must be built with execution_generator(...)",
                                supplied=repr(type(g).__name__))
        if g.name in seen:
            raise ActionRefusal(f"execution generator {g.name!r} is declared twice",
                                generator=g.name)
        seen.append(g.name)
        if g.label is not None and g.label not in gram.names:
            raise ActionRefusal(
                f"generator {g.name!r} is labelled by a primitive the grammar does not declare - "
                "ell must land in Path(G) (3.1)",
                generator=g.name, required=(g.label,), undeclared=(g.label,),
                declared=gram.names)
        _validate_rules(order, g.rules, f"generator {g.name!r}'s action rules", ActionRefusal)
    return ExecutionAction(generators=gens, grain=grain)


def act(order: PacketOrder, action: ExecutionAction, name: str, sub: Subpacket) -> Subpacket:
    """ρ_σ(Q) for one generating execution (3.2)."""
    match = [g for g in action.generators if g.name == name]
    if not match:
        raise ActionRefusal("the requested execution generator is not declared",
                            required=(name,), undeclared=(name,), declared=action.names)
    return apply_rules(order, match[0].rules, sub)


def act_word(order: PacketOrder, action: ExecutionAction, word, sub: Subpacket) -> Subpacket:
    """ρ_{σ_m …σ_1}(Q): the composite action, applied in the word's written order. (3.3)'s
    normalized composition holds by construction here — the composite IS the composite — which is
    precisely why generator-level invariance suffices for all of 𝒮 (see
    `verify_composite_invariance`)."""
    current = sub
    for name in _as_tuple(word, "an execution word", ActionRefusal):
        current = act(order, action, str(name), current)
    return current


def execution_invariant(order: PacketOrder, action: ExecutionAction, sub: Subpacket) -> bool:
    """ExecInv_ρ(Q) of (3.6), tested at the GENERATORS of 𝒮. Sound for all of 𝒮 by (3.3) and
    monotonicity: if ρ_σ(Q) ≤ Q for each generator then ρ_τσ(Q) = ρ_τ(ρ_σ(Q)) ≤ ρ_τ(Q) ≤ Q.
    `verify_composite_invariance` executes that argument on a declared word roster as an
    independent second route."""
    return all(leq(order, apply_rules(order, g.rules, sub), sub) for g in action.generators)


def verify_composite_invariance(order: PacketOrder, action: ExecutionAction, sub: Subpacket, *,
                                max_length: int = 3, max_words: int = MAX_WORDS) -> int:
    """The second route to (3.6): enumerate the composite executions up to a declared length and
    require each to preserve a generator-invariant subpacket. This does NOT make the bounded roster
    the evidence — (3.3) and monotonicity are the proof, and the roster is the check that the
    supplied rule rosters actually compose the way the reduct clause says. Returns the word count."""
    if not isinstance(max_length, int) or isinstance(max_length, bool) or max_length < 0:
        raise RouteRefusal("the composite word length must be a nonnegative integer",
                           supplied=repr(max_length))
    k = len(action.generators)
    total = sum(k ** j for j in range(max_length + 1))
    if total > max_words:
        raise EnumerationBudgetRefusal("the composite word roster is above the declared budget",
                                       word_count=total, max_words=max_words)
    invariant = execution_invariant(order, action, sub)
    words: List[Tuple[str, ...]] = [()]
    frontier: List[Tuple[str, ...]] = [()]
    for _ in range(max_length):
        frontier = [w + (g.name,) for w in frontier for g in action.generators]
        words.extend(frontier)
    for w in words:
        composite_holds = leq(order, act_word(order, action, w, sub), sub)
        require(composite_holds or not invariant, ExecutionSaturationIntegrityError,
                "(3.3)/(3.6): generator-level execution invariance extends to every composite of "
                "S, by normalized composition and monotonicity",
                f"the composite {w!r} escaped a generator-invariant subpacket",
                execution_word=w, generator_invariant=invariant)
    return len(words)


# ---- §3.3 and §4: execution saturation, and Theorem 4.1 ----------------------------------------

@dataclass(frozen=True)
class Saturation:
    """The result of a saturation, with the route that produced it. `tie_checked` records whether
    BOTH routes ran and were required to agree — the meet-of-invariants route is the note's literal
    definition (2.4)/(3.7) and the least-fixed-point route is the computation, and their agreement
    is the strongest form of evidence the house has for a construction of this shape."""
    base: Subpacket
    result: Subpacket
    route: str
    steps: int                                        # ascending iterations to stabilization
    candidates: int                                   # invariant/closed upper bounds enumerated
    tie_checked: bool
    is_invariant: bool


def _saturate(order: PacketOrder, base: Subpacket, operators, route: str, max_interval: int,
              closed_test) -> Saturation:
    """The shared engine for (2.4) and (3.7). `operators` is a sequence of rule rosters and
    `closed_test` decides the candidate family; the two routes are computed as described on
    `Saturation` and required to agree whenever both are affordable."""
    if route not in SATURATION_ROUTES:
        raise RouteRefusal("the requested saturation route is not declared",
                           requested_route=repr(route), declared_routes=SATURATION_ROUTES)

    current = base                                    # route B: the ascending least fixed point
    steps = 0
    while True:
        nxt = join(order, current, *[apply_rules(order, rs, current) for rs in operators]) \
            if operators else current
        require(leq(order, current, nxt), ExecutionSaturationIntegrityError,
                "the ascending route is inflationary at every step",
                "an iteration lost a retained consequence", step=steps)
        if nxt.rosters == current.rosters:
            break
        current = nxt
        steps += 1
        require(steps <= order.item_count + 1, ExecutionSaturationIntegrityError,
                "the ascending route stabilizes within the total item count",
                f"{steps} strict steps on {order.item_count} declared items",
                steps=steps, item_count=order.item_count)
    fixpoint = current

    candidates = 0
    tie = False
    try:
        members = interval(order, base, max_interval=max_interval)
    except EnumerationBudgetRefusal:
        if route == ROUTE_MEET_OF_INVARIANTS:
            raise
        members = None
    if members is not None:                           # route A: the literal meet of upper bounds
        closed = tuple(q for q in members if closed_test(q))
        candidates = len(closed)
        require(closed, ExecutionSaturationIntegrityError,
                "S2/Thm 4.1(3): the ambient packet supplies a nonempty invariant upper bound",
                "no closed upper bound was found above the base packet")
        meet_route = meet(order, *closed)
        require(meet_route.rosters == fixpoint.rosters, ExecutionSaturationIntegrityError,
                "(2.4)/(3.7): the meet of the closed upper bounds IS the least fixed point above "
                "the base - the two routes to one object",
                "the meet-of-invariants route and the ascending route disagree",
                meet_size=meet_route.size, fixpoint_size=fixpoint.size)
        tie = True

    result = fixpoint
    return Saturation(base=base, result=result, route=route, steps=steps, candidates=candidates,
                      tie_checked=tie, is_invariant=closed_test(result))


def least_grammar_closure(order: PacketOrder, gram: Grammar, base: Subpacket, *,
                          route: str = ROUTE_LEAST_FIXPOINT,
                          max_interval: int = MAX_INTERVAL) -> Saturation:
    """Cl^min_𝒢(P) of (2.4): the least grammar-closed subpacket above P.

    This is the object Thm 5.1's (5.1) and Thm 5.2's (5.3)/(5.5) are literally about. It is NOT
    the roster-defined OpCl_𝒢 — (2.5) is "a gate, not an automatic consequence", and the lift
    rides the declared gate value on `bridge_status`."""
    return _saturate(order, base, tuple(p.rules for p in gram.primitives), route, max_interval,
                     lambda q: grammar_closed(order, gram, q))


def execution_saturation(order: PacketOrder, action: ExecutionAction, base: Subpacket, *,
                         route: str = ROUTE_LEAST_FIXPOINT,
                         max_interval: int = MAX_INTERVAL) -> Saturation:
    """ExSat_ρ(P) of (0.2)/(3.7): the least complete subpacket containing P and invariant under
    every execution.

    "The object in (3.7) is a generated law shadow. It is not the state reached after running one
    path." Nothing in this function follows a trajectory; it computes a hull."""
    return _saturate(order, base, tuple(g.rules for g in action.generators), route, max_interval,
                     lambda q: execution_invariant(order, action, q))


def invariant_locus(order: PacketOrder, action: ExecutionAction, *,
                    max_interval: int = MAX_INTERVAL) -> Tuple[Subpacket, ...]:
    """Fix(ExSat_ρ) of (4.2): exactly the execution-invariant subpackets of L.

    THE JOIN SURFACE, recorded and not taken: `normal_forms.operator_from_fixed(lat, name, fixed)`
    builds a closure operator FROM its fixed locus, and Thm 4.1 proves this locus IS that of
    ExSat_ρ. One call would make ExSat_ρ a citizen of that drawer's operator family, after which
    its composition law and decision ladder apply. The two lattice presentations differ, so the
    adapter is a wiring decision rather than a lane's."""
    return tuple(q for q in interval(order, bottom(order), max_interval=max_interval)
                 if execution_invariant(order, action, q))


@dataclass(frozen=True)
class ClosureOperatorReport:
    """Theorem 4.1's conclusion, checked on a declared family: ExSat_ρ is monotone, extensive and
    idempotent, and its fixed locus is exactly the execution-invariant locus (4.2). "Theorem 4.1
    constructs a genuine thin closure operator without claiming a packet-level monad, unit,
    multiplication, or distributive law" — and this report claims none of those either."""
    family_size: int
    monotone_pairs: int
    extensive: bool
    idempotent: bool
    fixed_locus_size: int
    invariant_locus_size: int
    fixed_locus_matches: bool                         # (4.2)


def verify_closure_operator(order: PacketOrder, action: ExecutionAction, family=None, *,
                            max_interval: int = MAX_INTERVAL) -> ClosureOperatorReport:
    """Theorem 4.1, executed. Every clause is a `require` rather than a returned flag: the theorem
    is proved, so a breach is the instrument reading wrong (§7.75)."""
    members = tuple(family) if family is not None else interval(order, bottom(order),
                                                                max_interval=max_interval)
    if not members:
        raise EmptyRosterRefusal(
            "the Thm 4.1 verification family is empty: monotone, extensive and idempotent would "
            "all hold vacuously (SS7.80)", family_size=0)
    saturated = {}
    for p in members:
        saturated[p.rosters] = execution_saturation(order, action, p,
                                                    max_interval=max_interval).result
    for p in members:                                                        # extensivity
        require(leq(order, p, saturated[p.rosters]), ExecutionSaturationIntegrityError,
                "Thm 4.1: ExSat is EXTENSIVE - every candidate in (3.7) lies above P",
                "the saturation of a subpacket does not contain it", base_size=p.size)
    pairs = 0
    for p in members:                                                        # monotonicity (4.3)
        for q in members:
            if not leq(order, p, q):
                continue
            pairs += 1
            require(leq(order, saturated[p.rosters], saturated[q.rosters]),
                    ExecutionSaturationIntegrityError,
                    "Thm 4.1 (4.3): ExSat is MONOTONE",
                    "a larger base produced a smaller saturation")
    for p in members:                                                        # idempotence
        once = saturated[p.rosters]
        twice = execution_saturation(order, action, once, max_interval=max_interval).result
        require(twice.rosters == once.rosters, ExecutionSaturationIntegrityError,
                "Thm 4.1: ExSat is IDEMPOTENT - the meet in (3.7) is itself execution-invariant",
                "a second application of the saturation moved it", base_size=p.size)
    fixed = tuple(p for p in members if saturated[p.rosters].rosters == p.rosters)
    inv = tuple(p for p in members if execution_invariant(order, action, p))
    matches = {p.rosters for p in fixed} == {p.rosters for p in inv}
    require(matches, ExecutionSaturationIntegrityError,
            "Thm 4.1 (4.2): Fix(ExSat) is EXACTLY the execution-invariant locus",
            "the fixed locus and the invariant locus differ",
            fixed_count=len(fixed), invariant_count=len(inv))
    return ClosureOperatorReport(
        family_size=len(members), monotone_pairs=pairs, extensive=True, idempotent=True,
        fixed_locus_size=len(fixed), invariant_locus_size=len(inv), fixed_locus_matches=matches)


def internal_action(order: PacketOrder, action: ExecutionAction, sub: Subpacket
                    ) -> Tuple[Tuple[str, bool], ...]:
    """Proposition 10.1: if Q is fixed by execution saturation then ρ_σ(Q) ≤ Q for every σ (10.1),
    so "every formed execution acts internally on the closed packet Q, including its authorized
    domains, outcomes, state transitions, and provenance". Returns each generator's internality.

    §10's closing line is the point of the proposition and is not a corollary anyone should have
    to re-derive: "Operation closure is therefore not consumed when navigation occurs. It is the
    persistent invariant law packet within which individual executions continue to move"."""
    return tuple((g.name, leq(order, apply_rules(order, g.rules, sub), sub))
                 for g in action.generators)


# ---- §3.1 soundness and §3.2 coverage: the two INDEPENDENT hypotheses --------------------------

@dataclass(frozen=True)
class SoundnessReport:
    """(3.4): ρ_σ ≅ T_{ℓ(σ)} "as a complete-packet law action for every σ, not merely as an
    endpoint state map. In particular, (3.4) preserves all algebra, module, domain, outcome,
    state, path, recovery, and provenance cells."

    `scope` is the §7.82 parameterized guard. At SCOPE_STATE_ONLY only the future kernels are
    compared — the refuted checker, present so a gate can RUN it against §12.9's plant — and
    `certifies` is False on any report it produces, however green `holds` looks. `vacuous` is True
    when 𝒮 has no generators at all, which makes the universal quantifier uninhabited (§7.80)."""
    scope: str
    holds: bool
    vacuous: bool
    certifies: bool
    family_size: int
    comparisons: int
    failures: Tuple[Tuple[str, Optional[str], str, str], ...]   # (generator, label, field, detail)


def soundness(order: PacketOrder, gram: Grammar, action: ExecutionAction, *,
              scope: str = SCOPE_COMPLETE_PACKET, family=None,
              max_interval: int = MAX_INTERVAL) -> SoundnessReport:
    """Check (3.4) on a declared family of subpackets — by default all of L.

    An unlabelled generator is compared against the EMPTY path's consequence operator, which is
    the identity: ℓ sends it to the empty path (3.1(2)), and §12.5's identity execution is exactly
    that case. An empty family is refused: "agrees on no inputs" certifies nothing (§7.80)."""
    if scope not in SOUNDNESS_SCOPES:
        raise RouteRefusal("the requested soundness scope is not declared",
                           requested_scope=repr(scope), declared_scopes=SOUNDNESS_SCOPES)
    members = tuple(family) if family is not None else interval(order, bottom(order),
                                                                max_interval=max_interval)
    if not members:
        raise EmptyRosterRefusal(
            "the soundness test family is empty: (3.4) would hold on no inputs at all (SS7.80)",
            family_size=0)
    by_name = {p.name: p for p in gram.primitives}
    failures: List[Tuple[str, Optional[str], str, str]] = []
    comparisons = 0
    for g in action.generators:
        target_rules = by_name[g.label].rules if g.label is not None else ()
        for q in members:
            comparisons += 1
            moved = apply_rules(order, g.rules, q)
            declared_side = apply_rules(order, target_rules, q)
            if scope == SCOPE_COMPLETE_PACKET:
                for f in order.fields:
                    if moved.roster_of(f.name) != declared_side.roster_of(f.name):
                        failures.append((g.name, g.label, f.name,
                                         "rho and T disagree on this field"))
                        break
            else:                                     # the refuted endpoint-only checker
                if kernel(order, moved) != kernel(order, declared_side):
                    failures.append((g.name, g.label, "<kernel>",
                                     "rho and T induce different future kernels"))
    holds = not failures
    vacuous = not action.generators
    return SoundnessReport(
        scope=scope, holds=holds, vacuous=vacuous,
        certifies=holds and scope == SCOPE_COMPLETE_PACKET,
        family_size=len(members), comparisons=comparisons,
        failures=tuple(dict.fromkeys(failures)))


@dataclass(frozen=True)
class CoverageReport:
    """(3.5): every primitive a ∈ 𝒢 has a typed representative σ_a ∈ 𝒮 with ℓ(σ_a) = a.

    §3.2's rider rides as a typed field: at GRAIN_IDS_FORGOTTEN "only semantic density can be
    concluded; literal grammar coverage cannot", so `literal` is False there even when every
    primitive has a representative, and `concludable` says which of the two is on offer."""
    holds: bool
    vacuous: bool
    grain: str
    literal: bool
    concludable: str
    representatives: Tuple[Tuple[str, str], ...]      # (primitive, representing generator)
    missing: Tuple[str, ...]


def coverage(order: PacketOrder, gram: Grammar, action: ExecutionAction) -> CoverageReport:
    """Check (3.5). `vacuous` is True when 𝒢 declares no primitives at all — coverage over an
    uninhabited quantifier (§7.80), which `bridge_status` refuses to conclude from unless the
    terminal case is declared."""
    reps: List[Tuple[str, str]] = []
    missing: List[str] = []
    for p in gram.primitives:
        match = [g.name for g in action.generators if g.label == p.name]
        if match:
            reps.append((p.name, match[0]))
        else:
            missing.append(p.name)
    holds = not missing
    literal = holds and action.grain == GRAIN_RAW_IDS
    return CoverageReport(
        holds=holds, vacuous=not gram.primitives, grain=action.grain, literal=literal,
        concludable=("LITERAL_COVERAGE" if literal else "SEMANTIC_DENSITY_ONLY"),
        representatives=tuple(reps), missing=tuple(missing))


# ---- §5 and §6: the bridge, and the partial-status calculus ------------------------------------

@dataclass(frozen=True)
class BridgeReport:
    """Theorems 5.1 and 5.2 against §6's exact partial-status calculus.

    `comparison` is the TYPED conclusion and `theorem_applies` says whether a conclusion is
    available at all. When it is not — coverage without soundness, or neither — `raw_below` and
    `raw_above` remain readable, because a finite lattice can obviously be compared; what is not
    available is calling that comparison a consequence of the hypotheses in force. §6, as repaired
    by the review's R1 and verified at its §12.1: "no order comparison follows; the represented
    actions may underreach, overreach, or be incomparable with grammar closure"."""
    comparison: str
    theorem_applies: bool
    soundness: SoundnessReport
    coverage: CoverageReport
    exsat: Saturation
    grammar_closure: Saturation
    raw_below: bool                                   # ExSat ≤ Cl^min, as a SET FACT
    raw_above: bool                                   # Cl^min ≤ ExSat, as a SET FACT
    raw_equal: bool
    overreach: bool                                   # ExSat carries a consequence outside Cl^min


def bridge(order: PacketOrder, gram: Grammar, action: ExecutionAction, base: Subpacket, *,
           scope: str = SCOPE_COMPLETE_PACKET, family=None,
           max_interval: int = MAX_INTERVAL) -> BridgeReport:
    """Compute both saturations and classify the pair by §6's table.

    Where a theorem DOES apply, its conclusion is re-verified as an integrity invariant rather
    than reported: Thm 5.1's (5.1) under soundness and Thm 5.2's (5.3) under soundness AND
    coverage. A breach there is the instrument reading wrong, not a fact about the input."""
    snd = soundness(order, gram, action, scope=scope, family=family, max_interval=max_interval)
    cov = coverage(order, gram, action)
    ex = execution_saturation(order, action, base, max_interval=max_interval)
    cl = least_grammar_closure(order, gram, base, max_interval=max_interval)
    below = leq(order, ex.result, cl.result)
    above = leq(order, cl.result, ex.result)

    # THE HYPOTHESIS THAT DISCHARGES A THEOREM IS `certifies`, NEVER `holds`, and the distinction
    # is load-bearing rather than defensive. §12.9's plant makes the refuted endpoint-only checker
    # report `holds=True` on an action whose provenance packet is defective; a branch keyed on
    # `holds` would then take the (5.3) route and raise an INTEGRITY halt when ExSat and Cl^min
    # differ — turning a refuted checker's false positive into the instrument reading wrong, which
    # is precisely the wrong disposition. (3.4) is soundness "as a complete-packet law action",
    # and a scope that does not check that has not established it, so no theorem is discharged and
    # nothing is asserted. This was found by running the note's own §12.9 control.
    if snd.certifies and cov.holds:
        comparison, applies = COMPARISON_EXACT, True
        require(below and above, ExecutionSaturationIntegrityError,
                "Thm 5.2 (5.3)/(5.5): soundness plus primitive coverage makes the "
                "execution-invariant and grammar-closed fixed loci coincide",
                "ExSat and Cl^min differ where both hypotheses hold",
                exsat_size=ex.result.size, closure_size=cl.result.size)
    elif snd.certifies:
        comparison, applies = COMPARISON_SUBCLOSURE, True
        require(below, ExecutionSaturationIntegrityError,
                "Thm 5.1 (5.1): a sound action saturates BELOW the least grammar closure",
                "ExSat escaped Cl^min where soundness holds",
                exsat_size=ex.result.size, closure_size=cl.result.size)
    else:
        # THE R1 ROW, and the non-certifying-scope row with it. Coverage without soundness
        # attaches declared labels to representatives that need not carry their consequence; no
        # order comparison follows in either direction.
        comparison, applies = COMPARISON_NONE_FOLLOWS, False

    return BridgeReport(
        comparison=comparison, theorem_applies=applies, soundness=snd, coverage=cov,
        exsat=ex, grammar_closure=cl, raw_below=below, raw_above=above,
        raw_equal=below and above, overreach=not below)


def order_conclusion(report: BridgeReport) -> str:
    """THE SUPPORTED READ for "what may I conclude about the order?", and the site of the
    signature refusal. Returns COMPARISON_SUBCLOSURE or COMPARISON_EXACT when a theorem applies,
    and raises `HypothesisRefusal` when §6 says none does — naming which hypothesis is missing and
    what the note says is available instead. The raw facts stay on the report for a caller that
    wants the computation; this accessor is for the caller that wants the conclusion."""
    if not isinstance(report, BridgeReport):
        raise HypothesisRefusal("expected a BridgeReport from bridge(...)",
                                supplied=repr(type(report).__name__))
    if report.theorem_applies:
        return report.comparison
    raise HypothesisRefusal(
        "no order comparison follows: the execution action is NOT SOUND, and coverage alone only "
        "attaches declared labels to execution representatives - the represented actions may "
        "underreach, overreach, or be incomparable with grammar closure (S6, as repaired). The "
        "raw set facts are on the report as raw_below/raw_above and confirm nothing",
        missing_hypothesis=(
            "soundness (3.4)" if not report.soundness.holds else
            "soundness (3.4) AT THE COMPLETE-PACKET SCOPE - it was checked only at "
            + report.soundness.scope + ", which S12.9 refutes as sufficient"),
        soundness_holds=report.soundness.holds, coverage_holds=report.coverage.holds,
        soundness_scope=report.soundness.scope,
        raw_below=report.raw_below, raw_above=report.raw_above)


def exact_representation(report: BridgeReport) -> Subpacket:
    """Theorem 5.2's (5.3) object, or a typed refusal. Returns the common value of ExSat_ρ(P) and
    Cl^min_𝒢(P) only when soundness AND coverage both hold; anything else raises, because (5.3) is
    the conclusion of a theorem with two hypotheses and neither is optional."""
    if not isinstance(report, BridgeReport):
        raise HypothesisRefusal("expected a BridgeReport from bridge(...)",
                                supplied=repr(type(report).__name__))
    if report.comparison != COMPARISON_EXACT:
        raise HypothesisRefusal(
            "the exact aggregate representation (5.3) needs BOTH soundness (3.4) and primitive "
            "coverage (3.5); S6's calculus makes them independent and neither is optional",
            missing_hypothesis=("soundness (3.4)" if not report.soundness.holds
                                else "primitive coverage (3.5)"),
            soundness_holds=report.soundness.holds, coverage_holds=report.coverage.holds,
            comparison=report.comparison)
    return report.exsat.result


# ---- §11: the formation and obstruction ledger, and the diagnostic policy ----------------------

@dataclass(frozen=True)
class LedgerRow:
    """One F-level of §11's ledger. `computed` is load-bearing: a ledger that hid which levels the
    drawer checked and which the caller asserted would be the same defect §6's table repairs."""
    level: str
    gate: str
    disposition: str
    computed: bool
    detail: str


@dataclass(frozen=True)
class BridgeVerdict:
    """§11's diagnostic policy applied to the F0–F8 ledger, producing a (6.1) status.

    `terminal` and `vacuous_hypotheses` are §7.80's teeth: a status of
    EXACT_AGGREGATE_REPRESENTATION reached over an uninhabited quantifier is reachable only by an
    explicit `allow_terminal=True`, and it says so about itself when it is."""
    status: str
    rule_fired: str
    ledger: Tuple[LedgerRow, ...]
    bridge: BridgeReport
    universal_property_gate: str
    terminal: bool
    vacuous_hypotheses: Tuple[str, ...]


def bridge_status(order: PacketOrder, gram: Grammar, action: ExecutionAction, base: Subpacket, *,
                  declared=None, gate: str = GATE_UNFORMED, allow_terminal: bool = False,
                  scope: str = SCOPE_COMPLETE_PACKET, family=None,
                  max_interval: int = MAX_INTERVAL) -> BridgeVerdict:
    """§11's ledger and its seven-rule diagnostic policy — the decision surface of this drawer.

    COMPUTED levels: F2 (ℓ is total on 𝒮 and lands in the declared grammar), F3 (ρ acts on every
    packet field the grammar's consequences touch, and the saturation forms), F4 (the fieldwise
    components of j_ℓ form), F6 (closure density: ExSat = Cl^min). DECLARED levels, supplied by
    `declared` and defaulting as noted: F0, F1 (UNFORMED — a common doctrine and base is not
    something a finite reduct can assert on a caller's behalf), F5 (HELD, because (3.3)'s
    normalized comparisons hold by construction on this reduct; declarable so §11's FORMED_DEFECT
    rule stays reachable), F7, F8 (UNFORMED).

    `gate` is (2.5)'s universal-property gate — "a gate, not an automatic consequence" — and it is
    recorded on the verdict without being inferred. The status is about Cl^min_𝒢 throughout; only
    a caller holding GATE_HELD may read it as a statement about the roster-defined OpCl_𝒢."""
    if gate not in UNIVERSAL_PROPERTY_GATES:
        raise RouteRefusal("the (2.5) universal-property gate value is not declared",
                           requested_gate=repr(gate), declared_gates=UNIVERSAL_PROPERTY_GATES)
    supplied = dict(_pairs(declared or {}, "the declared F-levels", RouteRefusal))
    unknown = tuple(str(k) for k in supplied if str(k) not in F_LEVELS)
    if unknown:
        raise RouteRefusal("a declared F-level is not one of F0..F8",
                           required=tuple(str(k) for k in supplied), undeclared=unknown,
                           declared=F_LEVELS)
    for key, value in supplied.items():
        if value not in F_DISPOSITIONS:
            # `f_level`, not `level`: the latter is one of refusal.py's RESERVED_FIELDS, and a
            # witness that took the word would shadow the field classifying the exception itself.
            raise RouteRefusal(f"the declared disposition for {key} is not a declared value",
                               f_level=str(key), supplied=repr(value),
                               declared=F_DISPOSITIONS)
    defaults = {"F0": F_UNFORMED, "F1": F_UNFORMED, "F5": F_HELD, "F7": F_UNFORMED,
                "F8": F_UNFORMED}
    gates = dict(F_LEVEL_GATES)

    rep = bridge(order, gram, action, base, scope=scope, family=family,
                 max_interval=max_interval)

    # F2: the receipt functor is total on the generators and lands in the declared grammar. Both
    # were enforced at `execution_action` construction, so reaching here means F2 holds; the row
    # records WHY rather than restating the constructor.
    f2 = F_HELD
    f2_detail = ("ell is total on the generator roster and every label names a declared "
                 "primitive (enforced at construction, (3.1))")

    # F3: "rho acts on every retained packet cell". S12.7's defect precisely — an action that
    # "forms at state level" while supplying no cells for the other declared fields is a PARTIAL
    # PACKET LIFT, and that is what F3 is unformed about.
    #
    # THE DIAGNOSIS IS CONDITIONED ON THE LIFT BEING PARTIAL, and the condition is load-bearing.
    # An action that populates NO field at all is not a partial lift: it is a total action that
    # happens to be trivial, which is exactly S12.5's identity execution — "The action is perfectly
    # unital and compositional; generator coverage is the missing gate." Diagnosing that as an F3
    # formation failure would misroute the note's own coverage RED away from the
    # FORMED_SOUND_SUBCLOSURE status its S14 (14.3) assigns it, and would let a formation
    # complaint stand in for the density one.
    grammar_fields = {r.field for p in gram.primitives for r in p.rules}
    action_fields = {r.field for g in action.generators for r in g.rules}
    partial_lift = bool(action_fields)
    f3_gap = tuple(sorted(grammar_fields - action_fields)) if partial_lift else ()
    f3 = F_HELD if not f3_gap else F_UNFORMED
    f3_detail = ("rho acts on every field the grammar's consequences touch"
                 if not f3_gap else
                 "the action lifts to some fields but supplies no cell for " + ", ".join(f3_gap))

    # F4: the fieldwise components of j_ell form. A field whose closure grows while a PARTIAL lift
    # supplies no cell for it has no component to form — S12.7 again. Where the action is
    # uniformly trivial the components all form as inclusions; their noninvertibility is F6's
    # business, not F4's.
    grown = tuple(f.name for f in order.fields
                  if rep.grammar_closure.result.roster_of(f.name) != base.roster_of(f.name))
    f4_gap = tuple(n for n in grown if n not in action_fields) if partial_lift else ()
    f4 = F_HELD if not f4_gap else F_UNFORMED
    f4_detail = ("every fieldwise component of j_ell forms"
                 if not f4_gap else
                 "no component forms for grown field(s) " + ", ".join(f4_gap))

    # F6: closure density. "every primitive and every retained complete-packet consequence is
    # generated" - which on this reduct is exactly ExSat = Cl^min.
    f6 = F_HELD if rep.raw_equal else F_UNFORMED
    f6_detail = ("every retained consequence is generated (ExSat = Cl^min)" if rep.raw_equal
                 else "the execution saturation does not reach the least grammar closure")

    computed = {"F2": (f2, f2_detail), "F3": (f3, f3_detail), "F4": (f4, f4_detail),
                "F6": (f6, f6_detail)}
    rows: List[LedgerRow] = []
    for level in F_LEVELS:
        if level in computed:
            disposition, detail = computed[level]
            rows.append(LedgerRow(level=level, gate=gates[level], disposition=disposition,
                                  computed=True, detail=detail))
        else:
            disposition = supplied.get(level, defaults[level])
            detail = ("declared by the caller" if level in supplied else
                      "not declared; defaulted" +
                      (" HELD ((3.3) holds by construction on this reduct)"
                       if level == "F5" else " UNFORMED"))
            rows.append(LedgerRow(level=level, gate=gates[level], disposition=disposition,
                                  computed=False, detail=detail))
    by_level = {r.level: r.disposition for r in rows}

    vacuous: List[str] = []
    if rep.soundness.vacuous:
        vacuous.append("soundness (3.4): the generator roster is empty")
    if rep.coverage.vacuous:
        vacuous.append("primitive coverage (3.5): the primitive roster is empty")

    formation = tuple(lv for lv in ("F0", "F1", "F2", "F3", "F4") if by_level[lv] != F_HELD)
    if formation:                                                        # policy rule 1
        status, fired = UNFORMED, f"rule 1: missing F0-F4 formation data ({', '.join(formation)})"
    elif by_level["F5"] != F_HELD:                                       # policy rule 2
        status, fired = FORMED_DEFECT, "rule 2: formed but noncommuting F5 data"
    elif rep.overreach:                                                  # (6.1) FORMED_OVERREACH
        status, fired = (FORMED_OVERREACH,
                         "(6.1): the execution law carries a consequence outside the grammar")
    elif by_level["F6"] != F_HELD:                                       # policy rule 3
        status, fired = FORMED_SOUND_SUBCLOSURE, "rule 3: soundness with failed F6"
    elif by_level["F8"] == F_HELD:                                       # policy rule 6
        status, fired = INTERCHANGE_READY, "rule 6: F8 exchange declared"
    else:                                                                # policy rule 4
        status, fired = EXACT_AGGREGATE_REPRESENTATION, "rule 4: F0-F6"

    if vacuous and status in (EXACT_AGGREGATE_REPRESENTATION, INTERCHANGE_READY):
        if not allow_terminal:
            raise VacuousHypothesisRefusal(
                "an exact aggregate representation was reached over an UNINHABITED quantifier - "
                "coverage over no primitives and soundness over no generators are vacuously true, "
                "and a green read off them is the SS7.80 vacuous positive. S12.1's terminal "
                "control is reachable, by allow_terminal=True and only so",
                vacuous_hypotheses=tuple(vacuous), reached_status=status,
                terminal_order=order.terminal)
    return BridgeVerdict(status=status, rule_fired=fired, ledger=tuple(rows), bridge=rep,
                         universal_property_gate=gate,
                         terminal=order.terminal and not gram.primitives
                         and not action.generators,
                         vacuous_hypotheses=tuple(vacuous))


# ---- §7: the two no-go theorems for individual execution ---------------------------------------

@dataclass(frozen=True)
class NavigationNoGo:
    """Theorem 7.1's idempotence obstruction, decided on a finite operator table.

    "If N ≅ C then N² ≅ N. If N is additionally an autoequivalence, then N ≅ id." Hence "a
    nontrivial reversible or cyclic navigation step cannot be an operation-closure operator."

    `closure_possible` is a MATHEMATICAL VERDICT and a VALUE — a no-go theorem is not an
    executable refusal, and no row of this drawer witnesses one by the other (§7.72)."""
    name: str
    idempotent: bool
    bijective: bool
    is_identity: bool
    extensive: bool
    closure_possible: bool
    reason: str
    witness: Optional[Tuple[Subpacket, Subpacket, Subpacket]]   # (Q, N(Q), N(N(Q)))


def navigation_no_go(order: PacketOrder, table, *, name: str = "N",
                     max_interval: int = MAX_INTERVAL) -> NavigationNoGo:
    """Theorem 7.1 on a navigation operator N : L → L supplied as an explicit table.

    Returns the exact obstruction: the first Q where N²(Q) ≠ N(Q) when idempotence fails, or —
    when N is a bijection other than the identity — the first Q it moves, which by (7.3) is
    already enough. Nothing here refuses: the impossibility is the note's, and it is reported as a
    value."""
    members = interval(order, bottom(order), max_interval=max_interval)
    supplied = {}
    for key, value in _pairs(table, f"the operator table for {name}", RouteRefusal):
        if not isinstance(key, Subpacket) or not isinstance(value, Subpacket):
            raise RouteRefusal(f"the operator table for {name} must map Subpacket to Subpacket",
                               supplied=repr((type(key).__name__, type(value).__name__)))
        supplied[key.rosters] = value
    missing = tuple(1 for q in members if q.rosters not in supplied)
    if missing:
        raise RouteRefusal(f"the operator table for {name} is not total on L",
                           missing_count=len(missing), lattice_size=len(members))

    idempotent, bijective, identity, extensive = True, True, True, True
    witness = None
    images = set()
    for q in members:
        nq = supplied[q.rosters]
        nnq = supplied[nq.rosters]
        images.add(nq.rosters)
        if nnq.rosters != nq.rosters and witness is None:
            idempotent = False
            witness = (q, nq, nnq)
        elif nnq.rosters != nq.rosters:
            idempotent = False
        if nq.rosters != q.rosters:
            identity = False
        if not leq(order, q, nq):
            extensive = False
    bijective = len(images) == len(members)
    if not idempotent:
        possible = False
        reason = ("Thm 7.1 (7.2): a closure operator is idempotent, and N squared differs from N")
    elif bijective and not identity:
        possible = False
        witness = witness or next(((q, supplied[q.rosters], supplied[supplied[q.rosters].rosters])
                                   for q in members if supplied[q.rosters].rosters != q.rosters),
                                  None)
        reason = ("Thm 7.1 (7.3): N is an autoequivalence, so N congruent to a closure operator "
                  "forces N congruent to the identity - and N is not the identity")
    elif not extensive:
        possible = False
        reason = "a closure operator is extensive, and N moves some Q downward"
    else:
        possible = True
        reason = ("no Thm 7.1 obstruction: N is idempotent and extensive, so it is not excluded "
                  "from being a closure operator by this theorem")
    return NavigationNoGo(name=name, idempotent=idempotent, bijective=bijective,
                          is_identity=identity, extensive=extensive, closure_possible=possible,
                          reason=reason, witness=witness)


# ---- §8: prefix law-shadow crystallization -----------------------------------------------------

@dataclass(frozen=True)
class Prefix:
    """One selected prefix 𝒮_{≤s} of §8, presented on this reduct by the set of executions
    available by s. Prefix composition is then union, and s ≤ s' is inclusion — which is what
    makes (8.2) "every execution available by s is available by s'" a computation."""
    name: str
    available: FrozenSet[str]


def prefix(name: str, available=()) -> Prefix:
    if not isinstance(name, str) or not name:
        raise PrefixRefusal("a prefix name must be a nonempty string", supplied=repr(name))
    return Prefix(name=name, available=frozenset(
        str(g) for g in _as_tuple(available, f"prefix {name!r}'s available executions",
                                  PrefixRefusal)))


@dataclass(frozen=True)
class PrefixSystem:
    """A finite selected prefix doctrine, REQUIRED to be closed under composition. §8's repaired
    gate (the review's R2, verified at its §12.2) asks ~_law to be "stable under every legal
    prefix composition"; a roster whose compositions are not themselves declared cannot be tested
    for that stability, so the closure is a checked precondition rather than an assumption."""
    prefixes: Tuple[Prefix, ...]


def prefix_system(action: ExecutionAction, prefixes=()) -> PrefixSystem:
    """Build and VALIDATE the prefix doctrine: every available execution must be a declared
    generator, no prefix twice, and the roster CLOSED under composition (union)."""
    items = tuple(prefixes)
    if not items:
        raise EmptyRosterRefusal(
            "the prefix roster is empty: every law-shadow statement over it would be vacuous "
            "(SS7.80)", prefix_count=0)
    seen: List[str] = []
    declared = set(action.names)
    for p in items:
        if not isinstance(p, Prefix):
            raise PrefixRefusal("prefixes must be built with prefix(...)",
                                supplied=repr(type(p).__name__))
        if p.name in seen:
            raise PrefixRefusal(f"prefix {p.name!r} is declared twice", prefix=p.name)
        seen.append(p.name)
        outside = tuple(sorted(p.available - declared))
        if outside:
            raise PrefixRefusal("a prefix makes available an execution the action does not declare",
                                prefix=p.name, required=tuple(sorted(p.available)),
                                undeclared=outside, declared=action.names)
    available_sets = {p.available for p in items}
    for a in items:
        for b in items:
            if (a.available | b.available) not in available_sets:
                raise PrefixRefusal(
                    "the prefix roster is not closed under composition - S8's repaired gate asks "
                    "for stability under EVERY legal prefix composition, which cannot be tested "
                    "against a composite the roster does not declare",
                    left=a.name, right=b.name,
                    missing=tuple(sorted(a.available | b.available)))
    return PrefixSystem(prefixes=items)


@dataclass(frozen=True)
class PrefixShadows:
    """§8's law shadows (8.1) with their order (8.2) and the law-shadow equivalence (8.3).

    `collapse` is the note's own warning made a number: "Many distinct episode prefixes can
    generate one unchanged law shadow." When `distinct_prefixes` exceeds `distinct_shadows`, the
    episode axis has strictly more points than the closure-stage axis can distinguish, which is
    precisely why Theorem 8.1 needs its items 4 and 5 and why endpoint exactness supplies
    neither."""
    shadows: Tuple[Tuple[str, Subpacket], ...]
    monotone: bool
    classes: Tuple[Tuple[str, ...], ...]              # the ~_law classes, in declared order
    distinct_prefixes: int
    distinct_shadows: int
    collapse: bool
    congruence_formed: bool                           # the review's R2 gate
    congruence_failures: Tuple[Tuple[str, str, str], ...]   # (s, s', composing prefix t)


def prefix_shadows(order: PacketOrder, action: ExecutionAction, base: Subpacket,
                   system: PrefixSystem, *, max_interval: int = MAX_INTERVAL) -> PrefixShadows:
    """C_s(P) of (8.1) for every declared prefix, its monotonicity (8.2), the equivalence (8.3),
    and R2's congruence gate.

    (8.2) is verified as an integrity invariant, not reported: "If s ≤ s', then every execution
    available by s is available by s'", so a larger prefix producing a smaller shadow is the
    instrument reading wrong."""
    by_name = {g.name: g for g in action.generators}
    shadows: List[Tuple[str, Subpacket]] = []
    for p in system.prefixes:
        restricted = ExecutionAction(
            generators=tuple(by_name[n] for n in action.names if n in p.available),
            grain=action.grain)
        shadows.append((p.name, execution_saturation(order, restricted, base,
                                                     max_interval=max_interval).result))
    shadow_of = dict(shadows)
    avail = {p.name: p.available for p in system.prefixes}

    monotone = True
    for a in system.prefixes:                                             # (8.2)
        for b in system.prefixes:
            if not a.available <= b.available:
                continue
            require(leq(order, shadow_of[a.name], shadow_of[b.name]),
                    ExecutionSaturationIntegrityError,
                    "(8.2): a longer prefix has at least the law shadow of a shorter one",
                    f"prefix {b.name!r} extends {a.name!r} but carries a smaller shadow",
                    shorter=a.name, longer=b.name)

    related = {}                                                          # (8.3)
    for a in system.prefixes:
        for b in system.prefixes:
            related[(a.name, b.name)] = shadow_of[a.name].rosters == shadow_of[b.name].rosters
    by_available = {p.available: p.name for p in system.prefixes}
    failures: List[Tuple[str, str, str]] = []
    for a in system.prefixes:                                             # the R2 congruence gate
        for b in system.prefixes:
            if not related[(a.name, b.name)]:
                continue
            for t in system.prefixes:
                left = by_available[a.available | t.available]
                right = by_available[b.available | t.available]
                if not related[(left, right)]:
                    failures.append((a.name, b.name, t.name))

    classes: List[Tuple[str, ...]] = []
    assigned: set = set()
    for a in system.prefixes:
        if a.name in assigned:
            continue
        block = tuple(b.name for b in system.prefixes if related[(a.name, b.name)])
        assigned.update(block)
        classes.append(block)
    distinct_shadows = len({s.rosters for _n, s in shadows})
    return PrefixShadows(
        shadows=tuple(shadows), monotone=monotone, classes=tuple(classes),
        distinct_prefixes=len(system.prefixes), distinct_shadows=distinct_shadows,
        collapse=len(system.prefixes) > distinct_shadows,
        congruence_formed=not failures, congruence_failures=tuple(dict.fromkeys(failures)))


@dataclass(frozen=True)
class StageReport:
    """Theorem 8.1's closure-stage presentation threshold. Items 1–5 are computed on this reduct;
    items 6–8 — pseudonaturality of the pointwise packet equivalences, parameter-descent and
    horizon-completion transport, and the selected cube modification — are NOT, and are reported
    as declared gates rather than silently assumed. The strongest verdict this drawer reaches on
    its own is therefore GATES_UNFORMED."""
    verdict: str
    congruence_formed: bool
    computed_items: Tuple[str, ...]
    declared_items: Tuple[str, ...]
    uncomputed_items: Tuple[str, ...]
    shadows: PrefixShadows
    exactness_available: bool                         # was (5.3) in hand for this instance?


UNCOMPUTED_STAGE_ITEMS: Tuple[str, ...] = (
    "item 6: pointwise packet equivalences are pseudonatural",
    "item 7: parameter-descent and horizon-completion comparisons transport",
    "item 8: the selected cube modification transports to the F5 Yang-Baxter cell")


def prefix_stages(order: PacketOrder, action: ExecutionAction, base: Subpacket,
                  system: PrefixSystem, *, declared_items=(), bridge_report=None,
                  max_interval: int = MAX_INTERVAL) -> StageReport:
    """Theorem 8.1, as far as a finite reduct can take it.

    The quotient is formed ONLY behind R2's congruence gate — "Without this gate, (8.3) is only an
    objectwise equivalence relation and the quotient below is not formed" — and a system that
    fails it raises `PrefixRefusal` rather than returning a quotient that does not exist.

    `bridge_report` is optional and is used for one thing: to record whether (5.3) was in hand,
    so the report can carry the note's warning where it bites. "Endpoint exactness (5.3) proves
    neither item 4 nor item 5.\""""
    shadows = prefix_shadows(order, action, base, system, max_interval=max_interval)
    if not shadows.congruence_formed:
        raise PrefixRefusal(
            "the law-shadow equivalence is not a congruence for prefix composition, so the "
            "quotient S/~_law is NOT FORMED and Thm 8.1 has no source to work from (the review's "
            "R2 repair). Without the gate (8.3) is only an objectwise equivalence relation",
            failure_count=len(shadows.congruence_failures),
            first_failure=shadows.congruence_failures[0])
    wanted = tuple(str(i) for i in _as_tuple(declared_items, "the declared stage items",
                                             PrefixRefusal))
    unknown = tuple(i for i in wanted if i not in UNCOMPUTED_STAGE_ITEMS)
    if unknown:
        raise RouteRefusal("a declared stage item is not one this drawer leaves uncomputed",
                           required=wanted, undeclared=unknown,
                           declared=UNCOMPUTED_STAGE_ITEMS)
    computed = ("item 1: the prefix action and every C_s form",
                "item 2: ~_law is a congruence and the quotient forms",
                "item 3: (8.2) holds on the declared prefix order",
                "item 4: the induced stage map is essentially surjective on distinct shadows",
                "item 5: it is order-reflecting on the law-shadow classes")
    remaining = tuple(i for i in UNCOMPUTED_STAGE_ITEMS if i not in wanted)
    verdict = STAGE_PRESENTED if not remaining else STAGE_GATES_UNFORMED
    exact = bool(bridge_report is not None
                 and getattr(bridge_report, "comparison", None) == COMPARISON_EXACT)
    return StageReport(verdict=verdict, congruence_formed=True, computed_items=computed,
                       declared_items=wanted, uncomputed_items=remaining, shadows=shadows,
                       exactness_available=exact)


def stage_presentation(report: StageReport) -> Tuple[Tuple[str, ...], ...]:
    """The supported read for "may I identify the prefix quotient with the closure stages?" —
    returning the law-shadow classes only when Theorem 8.1's gates are all in hand, and refusing
    otherwise with the note's own warning. §8's closing line is the trap this accessor exists to
    close: "Endpoint exactness (5.3) proves neither item 4 nor item 5. Many distinct episode
    prefixes can generate one unchanged law shadow.\""""
    if not isinstance(report, StageReport):
        raise HypothesisRefusal("expected a StageReport from prefix_stages(...)",
                                supplied=repr(type(report).__name__))
    if report.verdict != STAGE_PRESENTED:
        raise HypothesisRefusal(
            "the closure-stage presentation (8.5) needs Thm 8.1's items 6-8, which this drawer "
            "does not compute and which nothing about the aggregate bridge supplies - endpoint "
            "exactness (5.3) proves neither item 4 nor item 5, and many distinct episode prefixes "
            "can generate one unchanged law shadow",
            missing_hypothesis=report.uncomputed_items, stage_verdict=report.verdict,
            exactness_available=report.exactness_available,
            distinct_prefixes=report.shadows.distinct_prefixes,
            distinct_shadows=report.shadows.distinct_shadows)
    return report.shadows.classes


# ---- §9: invariant-saturation base change ------------------------------------------------------

@dataclass(frozen=True)
class BaseChange:
    """Theorem 9.1's order equivalence F : L → L' (9.1), presented on this reduct by a bijection
    of the declared field rosters together with a bijection of each field's consequence universe.
    Only INVERTIBLE data is accepted: "For noninvertible descent or completion maps, (9.3) is not
    automatic", and a drawer that transported one anyway would be reporting a conclusion the note
    withholds."""
    field_map: Tuple[Tuple[str, str], ...]
    item_maps: Tuple[Tuple[str, Tuple[Tuple[Any, Any], ...]], ...]


def base_change(source: PacketOrder, target: PacketOrder, field_map, item_maps) -> BaseChange:
    """Build and VALIDATE F. Refused unless every component is a bijection: a noninvertible map is
    declined here rather than transported and reported (§9's own caveat)."""
    fmap = dict(_pairs(field_map, "the base-change field map", BaseChangeRefusal))
    if set(fmap) != set(source.field_names):
        raise BaseChangeRefusal("the base-change field map is not total on the source fields",
                                required=source.field_names, declared=tuple(sorted(map(str, fmap))))
    if sorted(map(str, fmap.values())) != sorted(target.field_names):
        raise BaseChangeRefusal(
            "the base-change field map is not a BIJECTION onto the target fields - Thm 9.1 is "
            "stated for an order EQUIVALENCE (9.1)",
            source_fields=source.field_names, target_fields=target.field_names)
    imaps = dict(_pairs(item_maps, "the base-change item maps", BaseChangeRefusal))
    source_by_name = {f.name: f for f in source.fields}
    target_by_name = {f.name: f for f in target.fields}
    normalized: List[Tuple[str, Tuple[Tuple[Any, Any], ...]]] = []
    for name in source.field_names:
        rows = dict(_pairs(imaps.get(name, ()), f"the item map for field {name!r}",
                           BaseChangeRefusal))
        src_items = source_by_name[name].universe
        tgt_items = set(target_by_name[fmap[name]].universe)
        missing = tuple(repr(x) for x in src_items if x not in rows)
        if missing:
            raise BaseChangeRefusal("an item map is not total on its source universe",
                                    field=name, missing=missing)
        images = [rows[x] for x in src_items]
        if len(set(images)) != len(images):
            raise BaseChangeRefusal(
                "an item map is NOT INJECTIVE - S9 withholds (9.3) for noninvertible maps, so a "
                "noninvertible component is declined rather than transported",
                field=name, items=len(images), distinct=len(set(images)))
        if set(images) != tgt_items:
            raise BaseChangeRefusal(
                "an item map is not surjective onto the target universe - Thm 9.1 needs an order "
                "EQUIVALENCE, not an embedding",
                field=name, image_size=len(set(images)), target_size=len(tgt_items))
        normalized.append((name, tuple((x, rows[x]) for x in src_items)))
    return BaseChange(field_map=tuple((n, fmap[n]) for n in source.field_names),
                      item_maps=tuple(normalized))


def transport(target: PacketOrder, change: BaseChange, sub: Subpacket) -> Subpacket:
    """F(Q): the image subpacket in L'."""
    fmap = dict(change.field_map)
    imaps = {name: dict(rows) for name, rows in change.item_maps}
    moved: Dict[str, FrozenSet[Any]] = {}
    for name, rows in change.item_maps:
        moved[fmap[name]] = frozenset(imaps[name][x] for x in sub.roster_of(name))
    return Subpacket(rosters=tuple((f.name, moved.get(f.name, frozenset()))
                                   for f in target.fields))


@dataclass(frozen=True)
class BaseChangeReport:
    """Theorem 9.1's conclusion (9.3), with the hypotheses it rests on recorded beside it."""
    order_preserving: bool
    meet_preserving: bool
    conjugates: bool                                  # (9.2) F ρ_σ ≅ ρ'_σ F
    transported_equal: bool                           # (9.3)
    pairs_checked: int
    conjugation_checks: int


def verify_base_change(source: PacketOrder, target: PacketOrder, change: BaseChange,
                       action: ExecutionAction, target_action: ExecutionAction,
                       base: Subpacket, *, max_interval: int = MAX_INTERVAL) -> BaseChangeReport:
    """Theorem 9.1, executed: order preservation, meet preservation, the conjugation (9.2) at
    every generator, and then (9.3) as an integrity invariant — F ExSat_ρ(P) ≅ ExSat_ρ'(FP).

    The generator rosters of the two actions are matched BY NAME (§7.86); a generator present on
    one side and absent on the other is a conjugation failure, not a silent skip."""
    members = interval(source, bottom(source), max_interval=max_interval)
    pairs = 0
    order_ok = True
    for p in members:
        for q in members:
            if not leq(source, p, q):
                continue
            pairs += 1
            if not leq(target, transport(target, change, p), transport(target, change, q)):
                order_ok = False
    require(order_ok, ExecutionSaturationIntegrityError,
            "Thm 9.1 (9.1): a bijective base change preserves the selected order",
            "the transported order was not preserved by a bijection")
    meet_ok = all(
        transport(target, change, meet(source, p, q)).rosters
        == meet(target, transport(target, change, p), transport(target, change, q)).rosters
        for p in members for q in members)
    require(meet_ok, ExecutionSaturationIntegrityError,
            "Thm 9.1 (9.1): F preserves the selected meets",
            "the transported meet differs from the meet of the transports")

    conjugates = True
    checks = 0
    target_names = set(target_action.names)
    for g in action.generators:
        if g.name not in target_names:
            conjugates = False
            continue
        for p in members:
            checks += 1
            left = transport(target, change, apply_rules(source, g.rules, p))
            right = act(target, target_action, g.name, transport(target, change, p))
            if left.rosters != right.rosters:
                conjugates = False
    if not conjugates:
        return BaseChangeReport(order_preserving=order_ok, meet_preserving=meet_ok,
                                conjugates=False, transported_equal=False, pairs_checked=pairs,
                                conjugation_checks=checks)

    moved = transport(target, change,
                      execution_saturation(source, action, base,
                                           max_interval=max_interval).result)
    there = execution_saturation(target, target_action, transport(target, change, base),
                                 max_interval=max_interval).result
    require(moved.rosters == there.rosters, ExecutionSaturationIntegrityError,
            "Thm 9.1 (9.3): F ExSat_rho(P) is ExSat_rho'(F P) under a conjugating order "
            "equivalence",
            "the transported saturation differs from the saturation of the transport",
            transported_size=moved.size, target_size=there.size)
    return BaseChangeReport(order_preserving=order_ok, meet_preserving=meet_ok, conjugates=True,
                            transported_equal=True, pairs_checked=pairs,
                            conjugation_checks=checks)

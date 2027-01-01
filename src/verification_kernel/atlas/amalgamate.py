"""atlas/amalgamate.py — the experiment-amalgamation drawer on declared finite systems
(the s51 review-by-instantiation of the Codex freeform-mathematics note
`EXPERIMENT_AMALGAMATION_CLOSURE.md`, ATLAS-SCRATCHPAD; frozen build contract
`docs/AMALGAMATE_INSTANTIATION_S51.md`; review of record `docs/CODEX_CORPUS_REVIEW_S51.md`
— the note reviewed SOUND at full proof grade, §14 closure laws CONDITIONAL per review §4.1).

THE DEFINING BEHAVIOR (note §0/§13/§14): experiment amalgamation is a PARTIAL closure, not a
total join. Given a witnessed finite diagram and a doctrine, the core returns either the exact
amalgam or a TYPED `AmalgamationObstruction` naming the failed stage and carrying the witness
(history, pair, or missing datum) — NEVER a partial join. The refusal is the product, exactly as
`PromotionRefusal` is for the trace certificate and `PartialTransitionRefusal` is for
crystallization.

The three-stage finite-path construction (note §0/§2, implemented on the strict / canonical
domain §10):

    formal typed colimit        -> the object pushout + freely adjoined seam generators
    causal admissibility        -> retain histories, quotient by endpoint + level-σ future
    exact-mechanism quotient     -> descend the seam laws iff R_×^M ⊆ ker K^M (exact iff equality)

with σ ∈ {adm, B, M} the label level (admissibility / behavior / exact mechanism).

The laws this drawer instantiates (contract §1):

  * THE MIXED-STATE THEOREM (Thm 6.1): E_amalg = Γ_{A_amalg}(F^σ), the greatest generated-challenge
    congruence inside the static joint meet F^σ = ∩_i E_i^σ (∩ the new one-step seam profile
    kernel J_×). Strict inclusion E_amalg ⊊ F^σ is the MIXED-PATH SPLIT — a distinction that no
    single component's trace sees, witnessed by an explicit mixed word.
  * THE FINITE WITNESS BOUNDS (Thm 7.2): depth D_amalg ≤ k_amalg − k_0 and a relative witness
    basis of ≤ k_amalg − k_0 mixed words (k_0 = |R/F^σ|, k_amalg = |R/E_amalg^σ|), valid on
    infinite raw carriers of finite residual index.
  * ASSOCIATIVITY IS GLOBAL COHERENCE (§9): pairwise amalgamability is NOT enough; the drawer
    exposes `global_coherence`, which never silently re-brackets — it reports a typed defect when a
    staged binary forgets history a later component needs, or when the triple-overlap gauge cocycle
    α13 = α23·α12 fails.
  * THE §14 CONDITIONALITY (review §4.1, BINDING): the closure laws (extensive / monotone /
    idempotent + pentagon) are asserted ONLY behind a completed per-doctrine `DoctrineChecklist`
    (§14 conditions 1–5, each a named boolean with evidence). Condition 4 (per-stage idempotency)
    is the substantive lemma each concrete doctrine must discharge; an unchecked doctrine gets the
    laws REFUSED, not assumed (`ClosureLawsRefused`).

Naming discipline (review §4.2, BINDING): no bare `A` algebra symbol; `behavior` / `mechanism`
spelled out; no tower objects are referenced here, so no packet dictionary is needed.

The core math (the level-σ future refinement / greatest congruence and its trace verification) is
REUSED from `atlas/crystallize.py` (the toolbox is the locus of capability — do not re-derive a
reader in a script). Pure python; exact arithmetic only (labels are exact values — no floats); no
model, no forward.

Nonclaims (contract §4): the drawer composes DECLARED finite presentations only; no
natural-substrate, population, or semantic claim; no claim that any house experiment family
satisfies any doctrine (each application presents its own doctrine + checklist); the ω-completion
stage here is the FINITE presentation of the note's completion law — the totalized-trace calculus
(HYBRID/TOWER layer) is wave 2+, refused not approximated. No register / FM / CANON move.

s52 flag RESOLVED in place (napkin 20c; the review-read flag lived one commit): a shared
(state, challenge) key declared by BOTH components with DIFFERENT behavior or mechanism LABELS
is now a COLIMIT obstruction (the noncommuting overlap LABEL witness) — an overlap must agree
on the full labeled edge; identical shared declarations still merge. Gate cell 11 plants the
conflict RED and the identical-declaration green twin. No banked result was affected ([267]'s
declaration partition never shared a key).

REFUSALS AND THE INTEGRITY RUNG (the s65 T3 hardening; atlas/refusal.py owns the taxonomy). THREE
dispositions live here and never merge. A mathematical no-go is a VALUE — `AmalgamationObstruction`,
returned, carrying its stage and witness. Malformed input is a META-LEVEL refusal —
EmptyDiagramRefusal, EmptyComponentRefusal, ClosureLawsRefused, MalformedDiagramRefusal,
UnknownLevelRefusal, MechanismTableRefusal — raised, each with a registered code and public
fields. The empty-input family is TWO grains (s65 T3.1): the zero-component DIAGRAM and, one
grain in, a declared component whose CARRIER is empty. A breach of THIS
drawer's own certified identity is an INTEGRITY halt: `QuotientAgreementError` when Thm 6.1's two
independent routes to E_amalg^σ disagree. The integrity classes derive from RuntimeError, outside
the ValueError tree, so a caller's malformed-input handler cannot swallow the instrument telling it
the read is wrong. The stage and level vocabularies are the constants OBSTRUCTION_STAGES and LEVELS.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Callable, Dict, FrozenSet, List, Optional, Tuple

from .crystallize import brute_force_blocks, crystallize
from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal


# ---------------------------------------------------------------------------------------------
# The declared vocabularies (§7.74: a convention promoted from prose to a typed constant)
# ---------------------------------------------------------------------------------------------
# The obstruction stages, in pipeline order (note §13). `AmalgamationObstruction.stage` takes a
# value from THIS tuple and nowhere else — the finite vocabulary the docstring named in prose.
OBSTRUCTION_STAGES: Tuple[str, ...] = (
    "colimit", "admissibility", "observation-extension", "seam-law", "mechanism-gauge",
    "ω-completion",
)

# The refinement levels σ, nested E_M ⊆ E_B ⊆ E_adm (note §3.2). `adm` ignores labels, `B` carries
# behavior, `M` carries (behavior, exact mechanism).
LEVELS: Tuple[str, ...] = ("adm", "B", "M")


# ---------------------------------------------------------------------------------------------
# Typed refusals (napkin 20c: a typed status with public fields, never a bare numeric)
# ---------------------------------------------------------------------------------------------
class EmptyDiagramRefusal(EmptyPresentationRefusal):
    """Amalgamation of the zero-component diagram is undefined — there is no cocone to take a
    colimit of (contract §3 cell 10; note §2). A typed refusal, never an invented unit.

    s65 T3: the guard existed on `amalgamate` and `mixed_state_quotient` only. `witness_basis`
    answered the empty diagram with `reconstructs=True` (Thm 7.2's positive claim, on nothing) and
    `global_coherence` with `ok=True`; both now refuse here, and the class is re-based onto the
    shared `EmptyPresentationRefusal` so the empty-input family is catchable across drawers."""
    code = "AMALGAMATE_EMPTY_DIAGRAM"


class EmptyComponentRefusal(EmptyPresentationRefusal):
    """A DECLARED component of the diagram has an empty carrier (`states=()`). The §7.80 vacuity
    one grain inside `EmptyDiagramRefusal`, and the s65 T3.1 residue: T3 closed the zero-component
    diagram, leaving the zero-object COMPONENT open. Measured before the guard, on every public
    entry:

      solo `[empty]`      — `amalgamate` returned `carrier=(), e_amalg=()`; `mixed_state_quotient`
        `agree=True`; `witness_basis` `reconstructs=True` (Thm 7.2's positive claim on nothing);
        `global_coherence` `ok=True`. The full vacuous-green set, at the component grain.
      inside a NON-EMPTY diagram — worse than vacuous: the phantom is ABSORBED SILENTLY while
        still counting toward the cardinality tests that pick the route. `[empty, real]` has
        pairwise-disjoint carriers, so `_is_coproduct` sends a ONE-component problem down the
        COPRODUCT branch; `[real, real2, empty]` trips the `len(components) >= 3` global-coherence
        branch on a two-component diagram. A component contributing no object silently rebrackets
        the computation.

    A component with no objects is not a small presentation — there is nothing for the cocone to
    be under (note §1/§2). NAME SCOPE (§7.71's register principle, the discipline T3 applied to
    the `KernelMismatchRefusal` pair): this is the AMALGAMATE component grain; `basis`'s
    separately registered `EmptyCarrierRefusal` is the whole declared carrier of a different
    drawer. Two names, two objects, one shared `EmptyPresentationRefusal` family to catch both."""
    code = "AMALGAMATE_EMPTY_CARRIER"


class ClosureLawsRefused(AtlasRefusal):
    """The §14 closure laws (extensive / monotone / idempotent) were requested behind an
    INCOMPLETE `DoctrineChecklist` — the laws are CONDITIONAL on conditions 1–5 (review §4.1), and
    condition 4 (per-stage idempotency) is the substantive lemma each doctrine must discharge. An
    unchecked doctrine gets the laws refused, not assumed."""
    code = "AMALGAMATE_CLOSURE_LAWS"


class MalformedDiagramRefusal(AtlasRefusal):
    """The declared diagram is internally inconsistent on the connected (non-coproduct) carrier —
    e.g. an amalgam challenge is undeclared at a reachable state without a doctrine disposition.
    Distinct from an `AmalgamationObstruction`: this is a broken presentation, not a mathematical
    obstruction to gluing well-formed inputs."""
    code = "AMALGAMATE_MALFORMED_DIAGRAM"


class UnknownLevelRefusal(AtlasRefusal):
    """A refinement level outside the declared LEVELS vocabulary was requested. Pre-T3 this was a
    BARE `ValueError` carrying the level only in its message text; the level is now a public field
    beside the vocabulary it failed to match."""
    code = "AMALGAMATE_UNKNOWN_LEVEL"


class MechanismTableRefusal(AtlasRefusal):
    """Level 'M' was requested without a declared exact-mechanism table. M-level labels are
    (behavior, mechanism) pairs and the M-level seam check compares mechanism composites (§5.2
    (K1)); neither can be computed from behavior alone, and neither may silently fall back to it.
    Pre-T3 this was a BARE `ValueError` at two separate sites, indistinguishable by type from the
    unknown-level case."""
    code = "AMALGAMATE_MECHANISM_TABLE_MISSING"


# ---------------------------------------------------------------------------------------------
# The INTEGRITY rung (§7.75): this module's own certified identities, failing at runtime
# ---------------------------------------------------------------------------------------------
class AmalgamateIntegrityError(AtlasIntegrityError):
    """A certified identity of THIS drawer failed on well-formed input — not a disposition of the
    caller's diagram (that is an `AmalgamationObstruction`, a VALUE) and not malformed input (that
    is an `AtlasRefusal`). The drawer computed, and its own cross-check disagreed with itself."""
    code = "AMALGAMATE_INTEGRITY"


class QuotientAgreementError(AmalgamateIntegrityError):
    """Thm 6.1's two routes to E_amalg^σ — the greatest-congruence FIXED POINT and the INDEPENDENT
    direct future-trace kernels — did not coincide (§7.75, the T3 headline). This is the
    fan-identity pattern at the drawer grain: the two computations are an identity, the residual IS
    the verification, and a nonzero residual is the instrument reading wrong.

    Pre-T3 `QuotientResult.agree` was computed, stored as a bool, and enforced NOWHERE: a consumer
    that did not think to read the field got a silently wrong quotient. The field survives (the
    receipt still carries it, always True on a returned result); the breach is now a halt.

    Public witness fields: `e_amalg_fixedpoint`, `e_amalg_traces`, and `only_fixedpoint` /
    `only_traces` — the exact blocks each route computed and the other did not."""
    code = "AMALGAMATE_QUOTIENT_DISAGREE"


# ---------------------------------------------------------------------------------------------
# The inputs: a witnessed finite diagram (components) under a doctrine
# ---------------------------------------------------------------------------------------------
@dataclass
class Component:
    """A finite explicit typed presentation on a declared carrier (note §1): objects (`states`),
    generators (`challenges`) given as labeled transition/observation TABLES, `current` observation
    per state, `behavior` label per edge, and an optional exact `mechanism` label per edge. The
    `boundary_type` per state feeds the colimit stage's type-validity (§2.1). All labels are exact
    values (strings / ints / tuples), never floats."""
    name: str
    states: Tuple[Any, ...]
    challenges: Tuple[Any, ...]
    delta: Dict[Tuple[Any, Any], Any]                    # (state, challenge) -> successor state
    current: Dict[Any, Any]                              # state -> current observation c_i
    behavior: Dict[Tuple[Any, Any], Any]                 # (state, challenge) -> behavior label b_i
    mechanism: Optional[Dict[Tuple[Any, Any], Any]] = None   # (state, challenge) -> exact mechanism μ_i
    boundary_type: Optional[Dict[Any, Any]] = None       # state -> boundary type τ (colimit stage)


@dataclass(frozen=True)
class SeamEquation:
    """A declared equation between two parallel typed seam paths from a common `source` state
    (note §4.1 / §5.2). Each path is a word of challenges. Sound (descends) at level σ iff the two
    paths have the same σ-label composite — i.e. (path1, path2) ∈ ker K^σ (§5.2 (K1))."""
    source: Any
    path1: Tuple[Any, ...]
    path2: Tuple[Any, ...]


@dataclass
class Doctrine:
    """An amalgamation doctrine 𝔡 (note §1/§14): the data that determine WHICH object is being
    constructed — overlaps, admissibility, observation extension, seam laws, mechanism gauge, and
    ω-completion — plus the §14 conditionality flags. Defaults give the strict canonical subcase
    (§10) on shared-name carriers with an empty seam and no ω requirement."""
    seam_equations: Tuple[SeamEquation, ...] = ()        # R_× (checked at the selected level)
    # (state, challenge) pairs the seam FORCES but for which no disposed outcome is declared
    # (§3.3 / review NW-2): each triggers the admissibility obstruction.
    forced_without_outcome: Tuple[Tuple[Any, Any], ...] = ()
    # triple-overlap mechanism gauge comparisons α_{ij} (component index i -> j); the cocycle
    # α_{02} = compose(α_{12}, α_{01}) must hold (§9 cond. 3 / §12.7).
    gauge: Optional[Dict[Tuple[int, int], Any]] = None
    gauge_compose: Optional[Callable[[Any, Any], Any]] = None   # default: integer addition
    # ω-completion (§11 / §12.6): a doctrine that REQUIRES a totalized maximal-trace completion but
    # provides no productive inverse-limit-closed lift obstructs at the ω stage.
    omega_required: bool = False
    omega_complete: bool = False
    omega_witness: Any = None
    # §14 absorptive-functorial conditions 1–5 (declared evidence; condition 4 is rechecked).
    condition_1: bool = False
    condition_2: bool = False
    condition_3: bool = False
    condition_4: bool = False
    condition_5: bool = False

    def compose_gauge(self, outer: Any, inner: Any) -> Any:
        fn = self.gauge_compose
        return fn(outer, inner) if fn is not None else outer + inner


# ---------------------------------------------------------------------------------------------
# The outputs
# ---------------------------------------------------------------------------------------------
@dataclass(frozen=True)
class AmalgamationObstruction:
    """The PRODUCT of a non-gluing diagram (note §13): the failed stage, a reason, and the witness.
    Carries NO partial join. `stage` is one of the finite obstruction vocabulary:
    OBSTRUCTION_STAGES (the module's declared vocabulary constant)."""
    stage: str
    reason: str
    witness: Any


@dataclass(frozen=True)
class AmalgamResult:
    """A represented amalgam (note §13 items 1–6): the level, the reachable carrier, E_amalg^σ and
    the static joint meet F^σ with the strictness flag, and — when strict — the explicit mixed word
    witnessing the mixed-path split. `component_congruences` records each E_i^σ."""
    level: str
    carrier: Tuple[Any, ...]
    e_amalg: Tuple[FrozenSet, ...]
    static_meet: Tuple[FrozenSet, ...]
    strict: bool
    split_witness: Optional[Tuple[Any, ...]]
    rounds: int
    component_congruences: Dict[str, Tuple[FrozenSet, ...]]


@dataclass(frozen=True)
class QuotientResult:
    """Thm 6.1, both sides computed. E_amalg^σ via the greatest-congruence fixed point AND, by an
    INDEPENDENT method, via direct future-trace kernels; `agree` asserts they coincide. The
    canonical surjection Q_amalg ↠ R/F^σ (E-block index -> F-block index) and the strictness flag."""
    e_amalg: Tuple[FrozenSet, ...]
    static_meet: Tuple[FrozenSet, ...]
    surjection: Dict[int, int]
    strict: bool
    e_amalg_fixedpoint: Tuple[FrozenSet, ...]
    e_amalg_traces: Tuple[FrozenSet, ...]
    agree: bool


@dataclass(frozen=True)
class WitnessBasisResult:
    """Thm 7.2: a relative witness basis of mixed words w_1..w_m with m ≤ bound = k_amalg − k_0,
    the emergence depth, and `reconstructs` = (F^σ ∩ ∩_r W_{w_r} == E_amalg^σ). `tight` flags the
    equality case (depth == bound; review NW-4)."""
    words: Tuple[Tuple[Any, ...], ...]
    bound: int
    depth: int
    k0: int
    k_amalg: int
    reconstructs: bool
    tight: bool


@dataclass(frozen=True)
class CoherenceResult:
    """§9 global coherence: `ok` iff every binary bracketing computes the one global diagram. A
    typed `defect` ('gauge-cocycle' | 'staged-history-loss') and its witness otherwise. The check
    never silently re-brackets."""
    ok: bool
    defect: Optional[str]
    witness: Any


@dataclass(frozen=True)
class ClosureLaws:
    """The §14 closure laws, released only behind a completed checklist."""
    extensive: bool
    monotone: bool
    idempotent: bool


@dataclass(frozen=True)
class DoctrineChecklist:
    """The per-doctrine §14.1–14.5 checklist (review §4.1, BINDING). The closure laws are available
    ONLY when all five conditions verify; condition 4 (per-stage idempotency) is rechecked by
    computation on the worked diagram, never merely declared."""
    condition_1: bool
    condition_2: bool
    condition_3: bool
    condition_4: bool
    condition_5: bool
    evidence: Dict[str, Any]

    @property
    def closure_laws_available(self) -> bool:
        return all((self.condition_1, self.condition_2, self.condition_3,
                    self.condition_4, self.condition_5))

    def assert_closure_laws(self) -> ClosureLaws:
        """Release (extensive / monotone / idempotent) iff the checklist is complete; else refuse."""
        if not self.closure_laws_available:
            missing = [n for n in ("condition_1", "condition_2", "condition_3",
                                   "condition_4", "condition_5")
                       if not getattr(self, n)]
            raise ClosureLawsRefused(
                "the §14 closure laws are CONDITIONAL (review §4.1) and cannot be asserted: "
                f"unverified conditions {missing}. Condition 4 (per-stage idempotency) is the "
                "substantive lemma each doctrine must discharge.")
        return ClosureLaws(extensive=True, monotone=True, idempotent=True)


# ---------------------------------------------------------------------------------------------
# Small partition / carrier helpers
# ---------------------------------------------------------------------------------------------
def _union_states(components: List[Component]) -> Tuple[Any, ...]:
    out: List[Any] = []
    seen = set()
    for comp in components:
        for s in comp.states:
            if s not in seen:
                seen.add(s)
                out.append(s)
    return tuple(out)


def _union_challenges(components: List[Component]) -> Tuple[Any, ...]:
    out: List[Any] = []
    seen = set()
    for comp in components:
        for ch in comp.challenges:
            if ch not in seen:
                seen.add(ch)
                out.append(ch)
    return tuple(out)


def _canonical_blocks(carrier: Tuple[Any, ...],
                      color: Dict[Any, Any]) -> Tuple[Dict[Any, int], Tuple[FrozenSet, ...]]:
    """Group the carrier by `color`, numbering blocks by first appearance (canonical labeling)."""
    order: Dict[Any, int] = {}
    members: List[List[Any]] = []
    for s in carrier:
        col = color[s]
        if col not in order:
            order[col] = len(order)
            members.append([])
        members[order[col]].append(s)
    block_id = {s: order[color[s]] for s in carrier}
    return block_id, tuple(frozenset(m) for m in members)


def _block_id_of(blocks: Tuple[FrozenSet, ...]) -> Dict[Any, int]:
    return {s: i for i, blk in enumerate(blocks) for s in blk}


def _canon_block(block: FrozenSet) -> Tuple[str, ...]:
    """A deterministic order key for a block of arbitrary hashable states (witness reporting only)."""
    return tuple(sorted(repr(s) for s in block))


def _require_diagram(components: List[Component], entry: str) -> None:
    """The INHABITATION guard, on EVERY public entry (contract §3 cell 10; note §2), at both
    grains the empty-input census found. There is no cocone over the zero-component diagram, and
    none over a component with no objects either, so every claim these entries make about them is
    vacuous — `witness_basis` answered `reconstructs=True` and `global_coherence` answered
    `ok=True` on both before their guards existed (the diagram grain closed at s65 T3, the
    component grain at T3.1)."""
    if len(components) == 0:
        raise EmptyDiagramRefusal(
            f"{entry} of the empty diagram is undefined — there is no cocone to glue "
            "(contract §3 cell 10; note §2)",
            entry=entry, components=0)
    for index, comp in enumerate(components):
        if len(comp.states) == 0:
            raise EmptyComponentRefusal(
                f"{entry}: declared component {index} ({comp.name!r}) has an EMPTY carrier — a "
                "component with no objects is the absence of a presentation, not a small one "
                "(note §1). Solo it makes every entry answer positively on nothing "
                "(reconstructs=True, agree=True, ok=True); inside a non-empty diagram it is "
                "absorbed silently yet still counts toward the coproduct (>=2) and "
                "global-coherence (>=3) cardinality tests that pick the route",
                entry=entry, component_index=index, component_name=comp.name,
                components=len(components))


def _edge_label(level: str,
                behavior: Dict[Tuple[Any, Any], Any],
                mechanism: Optional[Dict[Tuple[Any, Any], Any]]) -> Callable[[Any, Any], Any]:
    """The level-σ edge label: adm ignores behavior/mechanism (constant), B carries behavior, M
    carries (behavior, mechanism). This nests E_M ⊆ E_B ⊆ E_adm (note §3.2)."""
    if level == "adm":
        return lambda s, ch: 0
    if level == "B":
        return lambda s, ch: behavior[(s, ch)]
    if level == "M":
        if mechanism is None:
            raise MechanismTableRefusal(
                "level 'M' requires a declared mechanism table: the M-level edge label is the pair "
                "(behavior, exact mechanism) and cannot fall back to behavior alone (note §3.2)",
                sigma_level=level, site="edge-label")
        return lambda s, ch: (behavior[(s, ch)], mechanism[(s, ch)])
    raise UnknownLevelRefusal(
        f"unknown level {level!r} (expected one of {LEVELS})", sigma_level=level, levels=LEVELS)


# ---------------------------------------------------------------------------------------------
# Component congruences E_i^σ and the static joint meet F^σ
# ---------------------------------------------------------------------------------------------
def _component_congruence(comp: Component, level: str) -> Tuple[Dict[Any, int], Tuple[FrozenSet, ...]]:
    """E_i^σ = the level-σ future refinement of one component (reused from crystallize.py)."""
    label = _edge_label(level, comp.behavior, comp.mechanism)
    record = crystallize(comp.states, comp.challenges,
                         lambda s, ch: comp.delta[(s, ch)],
                         label,
                         lambda s: comp.current[s])
    return _block_id_of(record.blocks_B), record.blocks_B


def _static_meet(components: List[Component], level: str
                 ) -> Tuple[Dict[Any, int], Tuple[FrozenSet, ...], Dict[str, Tuple[FrozenSet, ...]]]:
    """F^σ = J_×^σ ∩ ∩_i p_i^* E_i^σ (Thm 6.1). On the shared-carrier strict subcase with no new
    primitive seam observation, J_× is universal and F^σ is the common refinement of the component
    congruences. Two states are F-related iff they are E_i-related in EVERY component."""
    carrier = _union_states(components)
    per: List[Dict[Any, int]] = []
    congruences: Dict[str, Tuple[FrozenSet, ...]] = {}
    for comp in components:
        block_id, blocks = _component_congruence(comp, level)
        per.append(block_id)
        congruences[comp.name] = blocks
    color = {s: tuple(bid.get(s) for bid in per) for s in carrier}
    f_block_id, f_blocks = _canonical_blocks(carrier, color)
    return f_block_id, f_blocks, congruences


# ---------------------------------------------------------------------------------------------
# The amalgam tables (the formal colimit's transition/label data on the merged carrier)
# ---------------------------------------------------------------------------------------------
def _amalgam_tables(components: List[Component]
                    ) -> Tuple[Tuple[Any, ...], Tuple[Any, ...],
                               Dict[Tuple[Any, Any], Any], Dict[Tuple[Any, Any], Any],
                               Optional[Dict[Tuple[Any, Any], Any]], Optional[AmalgamationObstruction]]:
    """Merge the component tables over the shared-name pushout. A disagreement on a shared
    (state, challenge) is a noncommuting overlap witness — a colimit-stage obstruction (§2.1)."""
    carrier = _union_states(components)
    grammar = _union_challenges(components)
    delta: Dict[Tuple[Any, Any], Any] = {}
    behavior: Dict[Tuple[Any, Any], Any] = {}
    mechanism: Dict[Tuple[Any, Any], Any] = {}
    have_mech = any(comp.mechanism is not None for comp in components)
    # boundary-type validity on shared states (§2.1): rigid states cannot be collided if their
    # declared boundary types disagree.
    boundary: Dict[Any, Any] = {}
    for comp in components:
        if comp.boundary_type:
            for s, t in comp.boundary_type.items():
                if s in boundary and boundary[s] != t:
                    return (carrier, grammar, delta, behavior, None,
                            AmalgamationObstruction(
                                stage="colimit",
                                reason="overlap identifies two rigid states of different boundary "
                                       "type (§2.1: tensor-shape agreement does not license "
                                       "collision)",
                                witness={"state": s, "types": (boundary[s], t)}))
                boundary[s] = t
    for comp in components:
        for key, val in comp.delta.items():
            if key in delta and delta[key] != val:
                return (carrier, grammar, delta, behavior, None,
                        AmalgamationObstruction(
                            stage="colimit",
                            reason="noncommuting overlap path witness — a shared edge has two "
                                   "declared successors (§2.1)",
                            witness={"edge": key, "successors": (delta[key], val)}))
            delta[key] = val
        for key, val in comp.behavior.items():
            if key in behavior and behavior[key] != val:
                return (carrier, grammar, delta, behavior, None,
                        AmalgamationObstruction(
                            stage="colimit",
                            reason="noncommuting overlap LABEL witness — a shared edge carries "
                                   "two declared behavior labels; an overlap must agree on the "
                                   "full labeled edge (§2.1; the s52 flag resolution — the merge "
                                   "never last-wins)",
                            witness={"edge": key, "behavior_labels": (behavior[key], val)}))
            behavior[key] = val
        if comp.mechanism is not None:
            for key, val in comp.mechanism.items():
                if key in mechanism and mechanism[key] != val:
                    return (carrier, grammar, delta, behavior, None,
                            AmalgamationObstruction(
                                stage="colimit",
                                reason="noncommuting overlap LABEL witness — a shared edge "
                                       "carries two declared mechanism labels (§2.1; the s52 "
                                       "flag resolution — the merge never last-wins)",
                                witness={"edge": key,
                                         "mechanism_labels": (mechanism[key], val)}))
                mechanism[key] = val
    return (carrier, grammar, delta, behavior, (mechanism if have_mech else None), None)


def _is_coproduct(components: List[Component]) -> bool:
    """The empty-overlap disjoint-carrier case (note §2 coproduct; contract §3 cell 10)."""
    if len(components) < 2:
        return False
    seen = set()
    for comp in components:
        states = set(comp.states)
        if seen & states:
            return False
        seen |= states
    return True


# ---------------------------------------------------------------------------------------------
# E_amalg^σ two independent ways + the mixed-word witness
# ---------------------------------------------------------------------------------------------
def _e_amalg_fixedpoint(carrier: Tuple[Any, ...], grammar: Tuple[Any, ...],
                        delta: Dict[Tuple[Any, Any], Any], label: Callable[[Any, Any], Any],
                        f_block_id: Dict[Any, int]) -> Tuple[Tuple[FrozenSet, ...], int]:
    """E_amalg^σ = Γ_{A_amalg}(F^σ) by the greatest-congruence fixed point (Thm 7.2 form). Realized
    by coloring the crystallization's current observation with the F^σ block id: the future
    refinement then descends from F^σ, giving exactly the greatest congruence inside it."""
    record = crystallize(carrier, grammar,
                         lambda s, ch: delta[(s, ch)],
                         label,
                         lambda s: f_block_id[s])
    return record.blocks_B, record.rounds_B


def _e_amalg_traces(carrier: Tuple[Any, ...], grammar: Tuple[Any, ...],
                    delta: Dict[Tuple[Any, Any], Any], label: Callable[[Any, Any], Any],
                    f_block_id: Dict[Any, int]) -> Tuple[FrozenSet, ...]:
    """E_amalg^σ by direct future-trace kernels (Thm 7.2 second form): group carrier states by
    their COMPLETE F-refined labeled trace over every mixed word up to the safe horizon |R|. An
    INDEPENDENT computation from the fixed point — exhaustive enumeration, not iterated refinement."""
    horizon = max(1, len(carrier))
    blocks = brute_force_blocks(tuple(carrier), tuple(grammar),
                                lambda s, ch: delta[(s, ch)],
                                label,
                                lambda s: f_block_id[s],
                                horizon=horizon)
    return blocks


def _refined_trace(state: Any, word: Tuple[Any, ...],
                   delta: Dict[Tuple[Any, Any], Any], label: Callable[[Any, Any], Any],
                   color: Dict[Any, int]) -> Tuple[Any, ...]:
    """The color-refined labeled trace of `state` along `word`: (color, label, color, label, ...)."""
    out: List[Any] = [color[state]]
    cur = state
    for ch in word:
        out.append(label(cur, ch))
        cur = delta[(cur, ch)]
        out.append(color[cur])
    return tuple(out)


def _witness_word(x: Any, y: Any, carrier: Tuple[Any, ...], grammar: Tuple[Any, ...],
                  delta: Dict[Tuple[Any, Any], Any], label: Callable[[Any, Any], Any],
                  color: Dict[Any, int]) -> Optional[Tuple[Any, ...]]:
    """The shortest mixed word (challenge order canonical) whose color-refined trace distinguishes
    x from y, or None if none up to the safe horizon |R|."""
    horizon = max(1, len(carrier))
    frontier: List[Tuple[Any, ...]] = [()]
    for _ in range(horizon + 1):
        nxt: List[Tuple[Any, ...]] = []
        for word in frontier:
            if _refined_trace(x, word, delta, label, color) != _refined_trace(y, word, delta, label, color):
                return word
            for ch in grammar:
                nxt.append(word + (ch,))
        frontier = nxt
    return None


# ---------------------------------------------------------------------------------------------
# The stages
# ---------------------------------------------------------------------------------------------
def endpoint_admissible(carrier: Tuple[Any, ...], grammar: Tuple[Any, ...],
                        delta: Dict[Tuple[Any, Any], Any]) -> bool:
    """The ENDPOINT-ONLY admissibility check (the weakened test cell 8 is a RED against): every
    reachable state has some declared outgoing continuation. Condition (A) (§3.3) can hold at this
    granularity while a specific forced mixed word still lacks a disposed outcome."""
    for s in carrier:
        if not any((s, ch) in delta for ch in grammar):
            return False
    return True


def _reaching_word(target: Any, seeds: Tuple[Any, ...], grammar: Tuple[Any, ...],
                   delta: Dict[Tuple[Any, Any], Any]) -> Tuple[Any, ...]:
    """A shortest mixed word from some seed to `target` (BFS in declared order), or () if target is
    a seed / unreachable."""
    if target in seeds:
        return ()
    frontier: List[Tuple[Any, Tuple[Any, ...]]] = [(s, ()) for s in seeds]
    visited = set(seeds)
    while frontier:
        state, word = frontier.pop(0)
        for ch in grammar:
            if (state, ch) not in delta:
                continue
            nxt = delta[(state, ch)]
            if nxt == target:
                return word + (ch,)
            if nxt not in visited:
                visited.add(nxt)
                frontier.append((nxt, word + (ch,)))
    return ()


def _admissibility_stage(components: List[Component], doctrine: Doctrine,
                         carrier: Tuple[Any, ...], grammar: Tuple[Any, ...],
                         delta: Dict[Tuple[Any, Any], Any]) -> Optional[AmalgamationObstruction]:
    """Causal admissibility (§3.1/§3.3): a quotient cannot delete a forced illegal composite. A
    forced typed mixed word with no declared disposed outcome obstructs — even when the raw endpoint
    is future-sufficient (condition (A) holds). RED against endpoint-only admissibility (cell 8)."""
    seeds = _union_states(components)
    for (state, challenge) in doctrine.forced_without_outcome:
        word = _reaching_word(state, seeds, grammar, delta) + (challenge,)
        return AmalgamationObstruction(
            stage="admissibility",
            reason="a forced typed mixed word has no declared disposed outcome (§3.3): condition "
                   "(A) may hold at the endpoint, but the seam forces a composite the doctrine "
                   "neither continues nor disposes. A quotient cannot delete a forced composite "
                   "(§3.1).",
            witness={"state": state, "challenge": challenge, "forced_word": word})
    return None


def _observation_extension_stage(components: List[Component], carrier: Tuple[Any, ...],
                                 grammar: Tuple[Any, ...], delta: Dict[Tuple[Any, Any], Any]
                                 ) -> Optional[AmalgamationObstruction]:
    """Observation extension (§4.2/§4.3): c_amalg must be defined on every mixed-reachable live
    state and b_amalg on every admitted edge. On the shared-carrier strict subcase the least joint
    observation is the component-observation tuple (§4.3), which always exists; a mixed-reachable
    state with no declared current observation in ANY component obstructs (§12.1 ambiguity)."""
    have_current = set()
    for comp in components:
        have_current |= set(comp.current.keys())
    for s in carrier:
        if s not in have_current:
            return AmalgamationObstruction(
                stage="observation-extension",
                reason="a mixed-reachable state has no declared current observation in any "
                       "component; the core cannot invent it (§4.2 items 2–4).",
                witness={"state": s})
    return None


def _seam_law_stage(doctrine: Doctrine, delta: Dict[Tuple[Any, Any], Any],
                    behavior: Dict[Tuple[Any, Any], Any],
                    mechanism: Optional[Dict[Tuple[Any, Any], Any]],
                    level: str) -> Optional[AmalgamationObstruction]:
    """Exact-mechanism descent (§5.2 (K1)): a declared seam equation descends iff its two parallel
    paths have the same level-σ label composite — R_×^σ ⊆ ker K^σ. At level M a behaviorally
    plausible but mechanism-false seam (μ1 ≠ μ2) obstructs; endpoint/behavior equality does NOT
    license it (§12.5, RED against weakening K1)."""
    for eq in doctrine.seam_equations:
        end1 = _walk(delta, eq.source, eq.path1)
        end2 = _walk(delta, eq.source, eq.path2)
        if end1 is None or end2 is None:
            return AmalgamationObstruction(
                stage="seam-law",
                reason="a declared seam equation names a non-composable path (its generators are "
                       "not admissible from the source)",
                witness={"source": eq.source, "paths": (eq.path1, eq.path2)})
        if end1 != end2:
            return AmalgamationObstruction(
                stage="seam-law",
                reason="a declared seam equation identifies two NON-parallel paths (different "
                       "endpoints); an equation must be between parallel typed paths (§4.1)",
                witness={"source": eq.source, "endpoints": (end1, end2)})
        if level == "M":
            if mechanism is None:
                raise MechanismTableRefusal(
                    "level 'M' seam check requires a declared mechanism table: (K1) compares "
                    "MECHANISM composites, and behavior/endpoint equality does not license the "
                    "seam (§5.2 (K1); §12.5)",
                    sigma_level=level, site="seam-law", source=eq.source)
            k1 = _label_composite(mechanism, delta, eq.source, eq.path1)
            k2 = _label_composite(mechanism, delta, eq.source, eq.path2)
            table_name = "mechanism"
        else:
            k1 = _label_composite(behavior, delta, eq.source, eq.path1)
            k2 = _label_composite(behavior, delta, eq.source, eq.path2)
            table_name = "behavior"
        if k1 != k2:
            return AmalgamationObstruction(
                stage="mechanism-gauge",
                reason=f"a declared seam equation lies OUTSIDE ker K^{level} — the two parallel "
                       f"paths carry different {table_name} composites, so no exact functor "
                       f"descends through the seam quotient (§5.2 (K1); §12.5). Behavior/endpoint "
                       f"equality does not license the seam.",
                witness={"source": eq.source, "paths": (eq.path1, eq.path2),
                         f"{table_name}_composites": (k1, k2)})
    return None


def _walk(delta: Dict[Tuple[Any, Any], Any], source: Any,
          word: Tuple[Any, ...]) -> Optional[Any]:
    cur = source
    for ch in word:
        if (cur, ch) not in delta:
            return None
        cur = delta[(cur, ch)]
    return cur


def _label_composite(table: Dict[Tuple[Any, Any], Any], delta: Dict[Tuple[Any, Any], Any],
                     source: Any, word: Tuple[Any, ...]) -> Tuple[Any, ...]:
    labels: List[Any] = []
    cur = source
    for ch in word:
        labels.append(table[(cur, ch)])
        cur = delta[(cur, ch)]
    return tuple(labels)


# ---------------------------------------------------------------------------------------------
# The public API
# ---------------------------------------------------------------------------------------------
def amalgamate(components: List[Component], doctrine: Optional[Doctrine] = None,
               level: str = "B"):
    """The core operator (note §14): return the exact amalgam (`AmalgamResult`) or a typed
    `AmalgamationObstruction` naming the first failed stage. Never a partial join.

    Pipeline (stages, in order): colimit -> admissibility -> observation-extension -> seam-law /
    mechanism-gauge -> (global coherence for ≥3 components) -> ω-completion -> the mixed-state
    theorem. The zero-component diagram is a typed refusal; a single component is the identity; a
    disjoint empty-overlap pair is the (legal) coproduct."""
    doctrine = doctrine or Doctrine()
    _require_diagram(components, "amalgamate")

    if _is_coproduct(components):
        return _coproduct_result(components, level)

    carrier, grammar, delta, behavior, mechanism, colimit_obstruction = _amalgam_tables(components)
    if colimit_obstruction is not None:
        return colimit_obstruction

    admissibility = _admissibility_stage(components, doctrine, carrier, grammar, delta)
    if admissibility is not None:
        return admissibility

    obs_extension = _observation_extension_stage(components, carrier, grammar, delta)
    if obs_extension is not None:
        return obs_extension

    seam = _seam_law_stage(doctrine, delta, behavior, mechanism, level)
    if seam is not None:
        return seam

    if len(components) >= 3:
        coherence = global_coherence(components, doctrine, level)
        if not coherence.ok and coherence.defect == "gauge-cocycle":
            return AmalgamationObstruction(
                stage="mechanism-gauge",
                reason="pairwise gauge comparisons without a coherent global cocone — the "
                       "triple-overlap cocycle α13 = α23·α12 fails, so there is no global "
                       "exact-label cocone (§9 cond. 3; §12.7)",
                witness=coherence.witness)

    if doctrine.omega_required and not doctrine.omega_complete:
        return AmalgamationObstruction(
            stage="ω-completion",
            reason="finite stages are admitted, but no event-aligned, inverse-limit-closed "
                   "maximal-trace completion exists — prefix occurrence is not ω-closure (§11.2; "
                   "§12.6). The finite amalgam closes under finite mixed composition; it does not "
                   "prove ω-amalgamation.",
            witness={"escaping_trace": doctrine.omega_witness})

    # The mixed-state theorem (Thm 6.1) on the admissible envelope.
    require_total = _require_total_delta(carrier, grammar, delta)
    if require_total is not None:
        raise MalformedDiagramRefusal(require_total, stage="totality")
    f_block_id, f_blocks, congruences = _static_meet(components, level)
    label = _edge_label(level, behavior, mechanism)
    e_blocks, rounds = _e_amalg_fixedpoint(carrier, grammar, delta, label, f_block_id)

    strict, witness = _split_witness(carrier, grammar, delta, label, f_block_id, e_blocks, f_blocks)
    return AmalgamResult(level=level, carrier=carrier, e_amalg=e_blocks, static_meet=f_blocks,
                         strict=strict, split_witness=witness, rounds=rounds,
                         component_congruences=congruences)


def _require_total_delta(carrier: Tuple[Any, ...], grammar: Tuple[Any, ...],
                         delta: Dict[Tuple[Any, Any], Any]) -> Optional[str]:
    """On the connected (non-coproduct) carrier, every amalgam challenge is enabled everywhere
    (strict canonical subcase §10 item 2). A gap that survived the admissibility stage is a broken
    presentation, not an obstruction."""
    for s in carrier:
        for ch in grammar:
            if (s, ch) not in delta:
                return (f"amalgam challenge {ch!r} is undeclared at reachable state {s!r} on the "
                        "connected carrier and no doctrine disposition was declared; totalize with "
                        "a typed outcome or declare it forced_without_outcome")
    return None


def _split_witness(carrier, grammar, delta, label, f_block_id, e_blocks, f_blocks):
    """Find a pair F-merged but E-split and its mixed-word witness (the mixed-path split, Thm 6.1)."""
    if len(e_blocks) <= len(f_blocks):
        return False, None
    e_block_id = _block_id_of(e_blocks)
    for i, x in enumerate(carrier):
        for y in carrier[i + 1:]:
            if f_block_id[x] == f_block_id[y] and e_block_id[x] != e_block_id[y]:
                word = _witness_word(x, y, carrier, grammar, delta, label, f_block_id)
                return True, word
    return True, None


def _coproduct_result(components: List[Component], level: str) -> AmalgamResult:
    """The empty-overlap coproduct (§2): disjoint carriers glue with no mixing. E_amalg is the
    disjoint union of the component congruences; F^σ coincides with it (no mixed word crosses)."""
    blocks: List[FrozenSet] = []
    congruences: Dict[str, Tuple[FrozenSet, ...]] = {}
    for comp in components:
        _, comp_blocks = _component_congruence(comp, level)
        congruences[comp.name] = comp_blocks
        blocks.extend(comp_blocks)
    carrier = _union_states(components)
    e_blocks = tuple(blocks)
    return AmalgamResult(level=level, carrier=carrier, e_amalg=e_blocks, static_meet=e_blocks,
                         strict=False, split_witness=None, rounds=0,
                         component_congruences=congruences)


def mixed_state_quotient(components: List[Component], doctrine: Optional[Doctrine] = None,
                         level: str = "B"):
    """Thm 6.1 with BOTH sides computed: E_amalg^σ = Γ_{A_amalg}(F^σ) via the greatest-congruence
    fixed point AND, independently, via direct future-trace kernels; `agree` asserts they coincide.
    Returns an `AmalgamationObstruction` if the formal colimit itself does not exist."""
    doctrine = doctrine or Doctrine()
    _require_diagram(components, "mixed_state_quotient")
    carrier, grammar, delta, behavior, mechanism, colimit_obstruction = _amalgam_tables(components)
    if colimit_obstruction is not None:
        return colimit_obstruction
    total = _require_total_delta(carrier, grammar, delta)
    if total is not None:
        raise MalformedDiagramRefusal(total, stage="totality")

    f_block_id, f_blocks, _ = _static_meet(components, level)
    label = _edge_label(level, behavior, mechanism)
    e_fixedpoint, _rounds = _e_amalg_fixedpoint(carrier, grammar, delta, label, f_block_id)
    e_traces = _e_amalg_traces(carrier, grammar, delta, label, f_block_id)
    agree = set(e_fixedpoint) == set(e_traces)
    if not agree:
        # §7.75 THE INTEGRITY RUNG: the two routes are an identity, so their disagreement is this
        # module reading wrong — never a verdict about the caller's diagram. Enforced module-side
        # since s65 T3; `agree` was previously computed and left for a consumer to notice.
        only_fixedpoint = tuple(sorted(set(e_fixedpoint) - set(e_traces), key=_canon_block))
        only_traces = tuple(sorted(set(e_traces) - set(e_fixedpoint), key=_canon_block))
        raise QuotientAgreementError(
            "E_amalg^σ computed two independent ways agrees (Thm 6.1: the greatest-congruence "
            "fixed point == the direct future-trace kernels)",
            f"{len(only_fixedpoint)} block(s) only the fixed point found, "
            f"{len(only_traces)} only the traces",
            sigma_level=level, e_amalg_fixedpoint=e_fixedpoint, e_amalg_traces=tuple(e_traces),
            only_fixedpoint=only_fixedpoint, only_traces=only_traces)

    e_block_id = _block_id_of(e_fixedpoint)
    surjection: Dict[int, int] = {}
    for s in carrier:
        surjection[e_block_id[s]] = f_block_id[s]
    strict = len(e_fixedpoint) > len(f_blocks)
    return QuotientResult(e_amalg=e_fixedpoint, static_meet=f_blocks, surjection=surjection,
                          strict=strict, e_amalg_fixedpoint=e_fixedpoint,
                          e_amalg_traces=tuple(e_traces), agree=agree)


def witness_basis(components: List[Component], doctrine: Optional[Doctrine] = None,
                  level: str = "B"):
    """Thm 7.2: a relative witness basis of mixed words w_1..w_m (m ≤ k_amalg − k_0) with
    E_amalg^σ = F^σ ∩ ∩_r W_{w_r}, plus the emergence depth and the tightness flag. Greedy per the
    proof: while the current meet strictly contains E_amalg, separate one surviving pair by a mixed
    word and intersect its trace kernel — each step adds ≥ 1 block."""
    doctrine = doctrine or Doctrine()
    _require_diagram(components, "witness_basis")
    carrier, grammar, delta, behavior, mechanism, colimit_obstruction = _amalgam_tables(components)
    if colimit_obstruction is not None:
        return colimit_obstruction
    total = _require_total_delta(carrier, grammar, delta)
    if total is not None:
        raise MalformedDiagramRefusal(total, stage="totality")

    f_block_id, f_blocks, _ = _static_meet(components, level)
    label = _edge_label(level, behavior, mechanism)
    e_blocks, depth = _e_amalg_fixedpoint(carrier, grammar, delta, label, f_block_id)
    e_block_id = _block_id_of(e_blocks)
    k0 = len(f_blocks)
    k_amalg = len(e_blocks)
    bound = k_amalg - k0

    current = dict(f_block_id)
    words: List[Tuple[Any, ...]] = []
    while len(set(current.values())) < k_amalg:
        pair = None
        for i, x in enumerate(carrier):
            for y in carrier[i + 1:]:
                if current[x] == current[y] and e_block_id[x] != e_block_id[y]:
                    pair = (x, y)
                    break
            if pair is not None:
                break
        if pair is None:
            break
        word = _witness_word(pair[0], pair[1], carrier, grammar, delta, label, current)
        if word is None:
            break
        words.append(word)
        color = {s: _refined_trace(s, word, delta, label, current) for s in carrier}
        current, _ = _canonical_blocks(carrier, color)

    reconstructs = _block_id_partition(current) == set(map(frozenset, _invert(e_block_id, carrier)))
    tight = depth == bound and bound > 0
    return WitnessBasisResult(words=tuple(words), bound=bound, depth=depth, k0=k0,
                              k_amalg=k_amalg, reconstructs=reconstructs, tight=tight)


def _invert(block_id: Dict[Any, int], carrier: Tuple[Any, ...]) -> List[FrozenSet]:
    groups: Dict[int, List[Any]] = {}
    for s in carrier:
        groups.setdefault(block_id[s], []).append(s)
    return [frozenset(v) for v in groups.values()]


def _block_id_partition(block_id: Dict[Any, int]) -> set:
    groups: Dict[int, List[Any]] = {}
    for s, b in block_id.items():
        groups.setdefault(b, []).append(s)
    return set(frozenset(v) for v in groups.values())


def global_coherence(components: List[Component], doctrine: Optional[Doctrine] = None,
                     level: str = "B") -> CoherenceResult:
    """§9: pairwise amalgamability is NOT global amalgamability. Returns a typed defect when the
    triple-overlap gauge cocycle α13 = α23·α12 fails, OR when a staged binary bracketing discards
    history a later component needs (the mixed action becomes ill-defined on the binary quotient, so
    the staged result cannot recover the global amalgam — §6.2 / §12.4). Never silently re-brackets."""
    doctrine = doctrine or Doctrine()
    _require_diagram(components, "global_coherence")

    # (i) the triple-overlap gauge cocycle (§12.7)
    if doctrine.gauge is not None and len(components) >= 3:
        g = doctrine.gauge
        if all(k in g for k in ((0, 1), (1, 2), (0, 2))):
            composite = doctrine.compose_gauge(g[(1, 2)], g[(0, 1)])
            if g[(0, 2)] != composite:
                return CoherenceResult(
                    ok=False, defect="gauge-cocycle",
                    witness={"alpha_01": g[(0, 1)], "alpha_12": g[(1, 2)],
                             "alpha_02": g[(0, 2)], "expected_alpha_02": composite})

    # (ii) staged-binary-forgets-history (§6.2 / §9 / review NW-3)
    if len(components) >= 3 and not _is_coproduct(components):
        carrier, grammar, delta, behavior, mechanism, obstruction = _amalgam_tables(components)
        if obstruction is None and _require_total_delta(carrier, grammar, delta) is None:
            global_id = _global_congruence_id(components, level)
            n = len(components)
            for third in range(n):
                pair_components = [components[i] for i in range(n) if i != third]
                if _is_coproduct(pair_components):
                    continue
                staged = _staged_binary(pair_components, components[third], level)
                if staged is None:
                    # the third component's action is ill-defined on the binary quotient: the
                    # binary stage discarded the coordinate the third needs (§6.2).
                    witness = _ill_defined_witness(pair_components, components[third], level)
                    return CoherenceResult(ok=False, defect="staged-history-loss", witness=witness)
                if staged != global_id:
                    pair = _first_separated_pair(carrier, staged, global_id)
                    return CoherenceResult(
                        ok=False, defect="staged-history-loss",
                        witness={"forgetful_stage": [c.name for c in pair_components],
                                 "then": components[third].name,
                                 "merged_pair": pair})
    return CoherenceResult(ok=True, defect=None, witness=None)


def _global_congruence_id(components: List[Component], level: str) -> Dict[Any, int]:
    carrier, grammar, delta, behavior, mechanism, _ = _amalgam_tables(components)
    f_block_id, _f_blocks, _ = _static_meet(components, level)
    label = _edge_label(level, behavior, mechanism)
    e_blocks, _rounds = _e_amalg_fixedpoint(carrier, grammar, delta, label, f_block_id)
    return _block_id_of(e_blocks)


def _staged_binary(pair_components: List[Component], third: Component,
                   level: str) -> Optional[Dict[Any, int]]:
    """Compute the binary amalgam quotient of `pair_components`, then act with `third` ON THAT
    QUOTIENT (history discarded). Returns the staged congruence id, or None if the third's action is
    ill-defined on the binary quotient (the history the binary stage forgot is exactly what the
    third needs — §6.2)."""
    carrier, grammar, delta, behavior, mechanism, obstruction = _amalgam_tables(pair_components)
    if obstruction is not None or _require_total_delta(carrier, grammar, delta) is not None:
        return None
    f_block_id, _f_blocks, _ = _static_meet(pair_components, level)
    label = _edge_label(level, behavior, mechanism)
    binary_blocks, _rounds = _e_amalg_fixedpoint(carrier, grammar, delta, label, f_block_id)
    binary_id = _block_id_of(binary_blocks)

    # act with the third component on the binary quotient classes; ill-defined if two members of a
    # class send a shared challenge into different classes, or carry different third-observations.
    for ch in third.challenges:
        image: Dict[int, int] = {}
        for s in third.states:
            if (s, ch) not in third.delta or s not in binary_id:
                continue
            succ = third.delta[(s, ch)]
            if succ not in binary_id:
                return None
            block = binary_id[s]
            if block in image and image[block] != binary_id[succ]:
                return None
            image[block] = binary_id[succ]
    for s in third.states:
        if s not in binary_id:
            continue
        block = binary_id[s]
    # crystallize the quotient under the FULL grammar using the retained third observations.
    quotient_states = tuple(sorted(set(binary_id.values())))
    third_current = third.current
    third_behavior = third.behavior
    # build a quotient system: a class's transition/label taken from a representative when
    # well-defined (checked above for `third`; the pair grammar is already class-respecting).
    reps: Dict[int, Any] = {}
    for s in carrier:
        reps.setdefault(binary_id[s], s)
    full_grammar = _union_challenges(pair_components + [third])
    q_delta: Dict[Tuple[Any, Any], Any] = {}
    q_behavior: Dict[Tuple[Any, Any], Any] = {}
    q_current: Dict[Any, Any] = {}
    for block, rep in reps.items():
        q_current[block] = binary_id[rep]
        for ch in full_grammar:
            src_table_delta = delta if (rep, ch) in delta else third.delta
            src_table_beh = behavior if (rep, ch) in behavior else third.behavior
            if (rep, ch) not in src_table_delta:
                return None
            succ = src_table_delta[(rep, ch)]
            if succ not in binary_id:
                return None
            q_delta[(block, ch)] = binary_id[succ]
            q_behavior[(block, ch)] = src_table_beh[(rep, ch)]
    record = crystallize(quotient_states, full_grammar,
                         lambda s, ch: q_delta[(s, ch)],
                         lambda s, ch: q_behavior[(s, ch)],
                         lambda s: q_current[s])
    staged_block_of_class = _block_id_of(record.blocks_B)
    # pull back to the original carrier
    return {s: staged_block_of_class[binary_id[s]] for s in carrier}


def _ill_defined_witness(pair_components: List[Component], third: Component,
                         level: str) -> Dict[str, Any]:
    carrier, grammar, delta, behavior, mechanism, _ = _amalgam_tables(pair_components)
    f_block_id, _f_blocks, _ = _static_meet(pair_components, level)
    label = _edge_label(level, behavior, mechanism)
    binary_blocks, _rounds = _e_amalg_fixedpoint(carrier, grammar, delta, label, f_block_id)
    binary_id = _block_id_of(binary_blocks)
    for ch in third.challenges:
        image: Dict[int, Tuple[Any, int]] = {}
        for s in third.states:
            if (s, ch) not in third.delta or s not in binary_id:
                continue
            succ = third.delta[(s, ch)]
            block = binary_id[s]
            if block in image and image[block][1] != binary_id[succ]:
                return {"forgetful_stage": [c.name for c in pair_components],
                        "then": third.name, "challenge": ch,
                        "class": tuple(sorted(str(x) for x in binary_blocks[block])),
                        "diverging_pair": (image[block][0], s)}
            image[block] = (s, binary_id[succ])
    return {"forgetful_stage": [c.name for c in pair_components], "then": third.name}


def _first_separated_pair(carrier: Tuple[Any, ...], staged: Dict[Any, int],
                          global_id: Dict[Any, int]) -> Optional[Tuple[Any, Any]]:
    for i, x in enumerate(carrier):
        for y in carrier[i + 1:]:
            if staged[x] == staged[y] and global_id[x] != global_id[y]:
                return (x, y)
    return None


def doctrine_checklist(doctrine: Doctrine, components: List[Component],
                       level: str = "B") -> DoctrineChecklist:
    """The per-doctrine §14.1–14.5 checklist (review §4.1). Conditions 1, 2, 3, 5 are the doctrine's
    declared evidence; condition 4 (per-stage idempotency) is RECHECKED by computation — the amalgam
    is re-amalgamated as its own singleton diagram, and idempotency holds iff the re-crystallized
    quotient is all singletons (a fixed point). A doctrine that declares condition 4 but fails the
    recheck does NOT get it; a doctrine that never declared it never gets the laws."""
    idempotency_ok = False
    if doctrine.condition_4:
        idempotency_ok = _idempotency_recheck(components, doctrine, level)
    evidence = {
        "condition_1": "restriction coherence (declared)",
        "condition_2": "functorial/equivariant stages (declared)",
        "condition_3": "coherent unit cocone (declared)",
        "condition_4": ("per-stage idempotency RECHECKED: "
                        + ("re-amalgam is a fixed point" if idempotency_ok
                           else "declared but recheck FAILED" if doctrine.condition_4
                           else "not declared")),
        "condition_5": "comparison functoriality (declared)",
    }
    return DoctrineChecklist(
        condition_1=doctrine.condition_1,
        condition_2=doctrine.condition_2,
        condition_3=doctrine.condition_3,
        condition_4=doctrine.condition_4 and idempotency_ok,
        condition_5=doctrine.condition_5,
        evidence=evidence)


def _idempotency_recheck(components: List[Component], doctrine: Doctrine, level: str) -> bool:
    """Am(Δ Am(D)) ≃ Am(D) on the worked diagram (§14): build the amalgam quotient as a single
    component and re-amalgamate; idempotency holds iff it re-crystallizes to all singletons.
    The re-entry carries the doctrine THROUGH the quotient's state renaming (the s52 fix — a
    seam whose source still names a pre-quotient state would spuriously obstruct at seam-law
    on a carrier that no longer contains it)."""
    result = amalgamate(components, doctrine, level)
    if not isinstance(result, AmalgamResult):
        return False
    quotient = _quotient_component(result, components, level)
    if quotient is None:
        return False
    again = amalgamate([quotient], _quotient_doctrine(doctrine, result), level)
    if not isinstance(again, AmalgamResult):
        return False
    return all(len(block) == 1 for block in again.e_amalg)


def _quotient_doctrine(doctrine: Doctrine, result: AmalgamResult) -> Doctrine:
    """Carry the doctrine through the amalgam quotient's state renaming (states -> E_amalg
    block ids): seam SOURCES map to their block ids (challenges survive the quotient, so the
    paths are unchanged and the seam law is RE-CHECKED in the quotient, never dropped); a
    doctrine that reaches this point has an empty forced set (a nonempty one obstructs the
    outer amalgam at admissibility), mapped anyway for totality; the §14 flags carry."""
    block_id = _block_id_of(result.e_amalg)
    seams = tuple(SeamEquation(source=block_id[eq.source], path1=eq.path1, path2=eq.path2)
                  for eq in doctrine.seam_equations)
    forced = tuple((block_id[s], ch) for (s, ch) in doctrine.forced_without_outcome
                   if s in block_id)
    return Doctrine(seam_equations=seams, forced_without_outcome=forced,
                    gauge=doctrine.gauge, gauge_compose=doctrine.gauge_compose,
                    omega_required=doctrine.omega_required,
                    omega_complete=doctrine.omega_complete,
                    omega_witness=doctrine.omega_witness,
                    condition_1=doctrine.condition_1, condition_2=doctrine.condition_2,
                    condition_3=doctrine.condition_3, condition_4=doctrine.condition_4,
                    condition_5=doctrine.condition_5)


def _quotient_component(result: AmalgamResult, components: List[Component],
                        level: str) -> Optional[Component]:
    """Realize the amalgam quotient R/E_amalg as its own finite component (the represented amalgam
    as a singleton witnessed diagram, note §14 Δ)."""
    carrier, grammar, delta, behavior, mechanism, obstruction = _amalgam_tables(components)
    if obstruction is not None or _require_total_delta(carrier, grammar, delta) is not None:
        return None
    block_id = _block_id_of(result.e_amalg)
    reps: Dict[int, Any] = {}
    for s in carrier:
        reps.setdefault(block_id[s], s)
    q_states = tuple(sorted(reps.keys()))
    q_delta: Dict[Tuple[Any, Any], Any] = {}
    q_behavior: Dict[Tuple[Any, Any], Any] = {}
    q_current: Dict[Any, Any] = {}
    for block, rep in reps.items():
        q_current[block] = block  # the class is its own current label (a stable quotient coloring)
        for ch in grammar:
            q_delta[(block, ch)] = block_id[delta[(rep, ch)]]
            q_behavior[(block, ch)] = behavior[(rep, ch)]
    return Component(name=result.__class__.__name__ + "/quotient", states=q_states,
                     challenges=grammar, delta=q_delta, current=q_current, behavior=q_behavior)

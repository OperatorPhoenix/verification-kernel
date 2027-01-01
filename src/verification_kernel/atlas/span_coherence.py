"""atlas/span_coherence.py — the carrier-changing comparator on declared finite towers

(the s51 review-by-instantiation of the Codex freeform note CARRIER_CHANGING_SPAN_COHERENCE.md
in ATLAS-SCRATCHPAD/mechanism-crystallization/; review of record CODEX_CORPUS_REVIEW_S51.md,
verdict SOUND/zero-errors at full proof grade; frozen build contract
atlas_tools/docs/SPAN_COHERENCE_INSTANTIATION_S51.md. Companion to atlas/basis.py and
atlas/crystallize.py: crystallize.py computes a state quotient FROM a declared system, basis.py
answers which kernels are ENOUGH to recover it, and span_coherence.py answers, for a chain of
witnessed carrier-changing refinements, whether the DIRECT restriction apex sees exactly the
same compatible threads as the COMPOSITE pullback apex — and rosters the typed defect when it
does not.)

The laws implemented (each cites its reviewed source, CARRIER_CHANGING_SPAN_COHERENCE.md):

  the canonical span and apex (note SS0-1): for a witnessed refinement A <= B with a state
    embedding i_BA: R_A -> R_B, the common-carrier apex C_BA = R_A / i_BA^*E_B, with the
    injective leg j_BA onto the E_B-classes meeting i_BA(R_A) and the surjective leg pi_BA onto
    Q_A = R_A/E_A. Trace factorization (1.4) forces i_BA^*E_B subset E_A.
  the comparator kappa and its two theorems (SS2-3): the direct-to-composite map
    kappa_KJI: C_KI -> P_KJI = C_KJ x_{Q_J} C_JI is ALWAYS INJECTIVE (2.10); under the
    identifications C_KI ~ {F-classes meeting A} (3.3) and P_KJI ~ {F-classes whose E_J-class
    meets A} (3.4) it is literal subset inclusion (3.5). Invertibility <=> the carrier-changing
    Beck-Chevalley law Sat_{E_J}(A) = Sat_F(A) (3.8). The exact defect roster is
    Omega_KJI = {F-class C : C cap A = empty, [C]_{E_J} cap A != empty} (3.6), with
    P = im kappa DISJOINT-UNION Omega (3.7) and delta = |P| - |C| = |Omega| (0.13).
  the oplax tower law (S5): for four selected stages both compositor routes send a direct class
    to the same restricted triple (5.3), so the assignment is automatically coherently oplax;
    it is pseudofunctorial exactly when every Omega is empty (5.5). ADJACENT GREEN DOES NOT
    IMPLY GLOBAL GREEN (S5.4 / S9.4): consecutive generator triples can each be exact while a
    skipped triple carries a defect. Consecutive-triple audits are structurally insufficient.
  the behavior/mechanism independence (S6.2): Omega^B and Omega^M vanish independently (both
    directions witnessed, S9.5); pseudofunctoriality is checked separately at the B and M grains.
  the algebra shadow (S7): on the complete function algebra k^P ~ k^D x k^Omega (7.2) with the
    missing-thread one-hot idempotents as EXACT detectors of noninvertibility (7.6-7.7); kappa
    bijective <=> the defect ideal I_Omega is zero. A PROPER selected subalgebra that fails to
    separate a defect point can be BLIND to the defect (7.3) — only the complete tagged one-hot
    module is the safe detector.

COVERAGE — the s66 residue payment (the row-4 certification packet's S4 residue list, ledger cycle
18(d) mint). Three note controls that had no executable counterpart here are now paid:

  the FOUR-STAGE COMPOSITOR (5.2)/(5.3) — the NEW surface `compositor_routes`: T_LKJI and BOTH
    bracketings out of the direct object C_LI, with the (5.3) closed direct-class formula recomputed
    independently as a third witness; gate cell 13 reads (9.9) off the S9.4 four-stage table
    verbatim. This was the ONE item of the note's own S10.1 probe list with no counterpart here.
  the QUOTIENT-SATURATED POSITIVE (9.3) with its (4.1) sufficient condition — gate cell 11: on the
    same properly-extending chain as the S9.1 defect, with BOTH E_J and E_K equality, |C| = |P| = 1
    and Omega is empty. Two PROPER coverage extensions do not by themselves cause oplaxity; A is
    already E_J-saturated, and (4.1) is sufficient but (S9.3, cell 3) not necessary.
  the UNIT SPAN (5.4) of S5.2 — gate cell 12: S(1_I) = (Q_I <- Q_I -> Q_I) asserted AS A SPAN
    SHAPE, both `span_apex` legs the identity on Q_I, rather than only the identity tower's
    comparator verdict (cell 9(a), which cannot see the shape).

Still outside this drawer and NOT claimed by the payment: S8 dynamics, S13's terminal spine (a
DIFFERENT anchor, LOCAL_TO_GLOBAL_SATURATION_BASIS_THEOREM.md), and SS14-16.

NAMING DISCIPLINE (review S4.2, binding): this drawer's grain letter is sigma in {B, M} and
refines by EXACT MECHANISM (path labels) at M; it is NOT the tower lane's fine-state fork
`eps in {B, R}` (formula/regularity). F, G, H are the three pulled-back equivalences (2.1-2.3),
A = i_JI(R_I) is the old image, Sat is the saturation operator (3.1). No letter is reused across
that boundary.

NONCLAIMS (note S12): finite declared towers only. An empty defect roster closes ONLY the
state-support cell; it does not discharge path, label, terminal, maximal-trace, value, residual,
or identity obligations (S6.3, S8.2). Omega is not a probability, curvature, hybrid event term,
or numerical VOID. A set-theoretic or merely E_J-compatible retraction does NOT imply upper-fiber
compatibility (S4.2/S9.1) — the real repair bar is y F r(y), not y E_J r(y). No natural-substrate
or population claim; no register/FM/CANON move. Exact arithmetic only — ints and frozensets, no
floats anywhere.

REFUSALS (the s65 T3 hardening; atlas/refusal.py owns the taxonomy). Malformed input is declined at
the META-LEVEL rung — EmbeddingRefusal, RefinementTowerRefusal (the s65 rename of the
`KernelMismatchRefusal` homonym; see its docstring), FieldRefusal, EmptyTowerRefusal — each with a
registered machine-readable code. The theorem invariants this drawer asserts about its OWN output
(kappa injective (2.10), im kappa inside P (3.5), the P = im kappa DISJOINT-UNION Omega split (3.7),
the apex legs (S1.2), the detector laws (7.6)) are the INTEGRITY rung and raise
SpanCoherenceIntegrityError — explicit raises, never `assert`, so they hold under `python -O`.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

BIJECTIVE = "BIJECTIVE"
INJECTIVE_ONLY = "INJECTIVE_ONLY"
# the comparator's SEMANTIC disposition vocabulary (§7.72's semantic rung — values in the drawer's
# own codomain, never the exception channel). Constant, so a consumer matches the register rather
# than a spelled string.
VERDICTS: Tuple[str, ...] = (BIJECTIVE, INJECTIVE_ONLY)


class EmbeddingRefusal(AtlasRefusal):
    """A declared state embedding is not an injection into its target carrier (two source
    states collide, a value lands outside the target carrier, or the domain is not the source
    carrier). The comparator needs a literal injective i_BA: R_A -> R_B (note S1.1); a
    non-embedding input is refused, never silently repaired (napkin 20c)."""
    code = "SPAN_EMBEDDING"


class RefinementTowerRefusal(AtlasRefusal):
    """The declared witnessed-refinement tower is malformed: a kernel is not an equivalence on its
    carrier (blocks overlap, miss, or add elements), the stage/kernel/embedding counts disagree,
    the chain is shorter than a tower, or trace factorization is violated — F = i_KJ^*E_K must
    refine E_J and G = i_JI^*E_J must refine E_I (note (0.3)/(1.4)). The reads recompute nothing
    from a malformed tower.

    NAME PROVENANCE (the s65 T3 homonym resolution): this class was `KernelMismatchRefusal`, a name
    it SHARED with an unrelated class in atlas/basis.py. Renamed on the register principle (§7.71 /
    §7.74) and because the old name was the under-descriptive side of the pair: basis.py refuses a
    malformed kernel family on ONE carrier, while this refuses the well-formedness of a whole
    CARRIER-CHANGING TOWER — nested carriers, embeddings, and trace factorization included. No
    deprecated alias is kept: the old name has no consumer in either repo (swept at s65), so an
    import of it should fail loudly rather than resolve to the wrong drawer's meaning."""
    code = "SPAN_REFINEMENT_TOWER"


class FieldRefusal(AtlasRefusal):
    """The algebra shadow was asked for over a k that is not a field: field_char must be 0 or a
    prime (note S7.1 fixes a NONZERO field so every one-hot idempotent is nonzero, 1 != 0)."""
    code = "SPAN_FIELD"


class EmptyTowerRefusal(EmptyPresentationRefusal):
    """A declared stage carrier is empty. The pre-T3 drawer accepted the all-empty tower and the
    comparator returned `verdict='BIJECTIVE', injective=True, delta=0` — its POSITIVE verdict,
    earned on a diagram with no states, with `bc_criterion` reporting `holds=True` and
    `tower_coherence` reporting `adjacent_green=True, global_green=True` beside it. Every one of
    those is vacuous: Omega is empty because there is nothing that could be missing. An empty
    stage is refused at construction so no vacuous green can be read off it."""
    code = "SPAN_EMPTY_TOWER"


class SpanCoherenceIntegrityError(AtlasIntegrityError):
    """A theorem invariant of THIS drawer's own output failed on well-formed input (§7.75): kappa
    not injective (2.10), im kappa not inside P (3.5), the P = im kappa DISJOINT-UNION Omega split
    broken (3.7), an apex leg that is not a mono or not surjective (S1.2), or a defect detector
    that is not an idempotent / is zero / is not killed by kappa^* (7.6). The comparator is an
    identity, so a breach is the instrument reading wrong — not a property of the caller's tower."""
    code = "SPAN_COHERENCE_INTEGRITY"


# ---- typed carriers of the comparator result ----------------------------------------------

@dataclass(frozen=True)
class MissingThread:
    """One point of Omega_KJI (note (3.6)): a genuinely fine F-class with no direct old-carrier
    witness, together with the intermediate coarse class that DOES meet the old carrier and the
    witness A-point occupying that same E_J-class (note (3.9)'s pointwise lifting datum)."""
    fine_class: FrozenSet[Any]            # the F-class C with C cap A = empty
    intermediate_class: FrozenSet[Any]    # [C]_{E_J}, which meets A
    missing_point: Any                    # a representative of C (a fine point, not in A)
    coarse_witness: Any                   # an a in A cap [C]_{E_J}: y E_J a but NOT y F a


@dataclass(frozen=True)
class Tower:
    """A validated three-stage witnessed refinement I <= J <= K (note (0.1)-(0.2)): reachable
    carriers, crystallized equivalences at one grain, and strictly composable state embeddings.
    Build with tower(...); do not hand-construct."""
    carrier_I: Tuple[Any, ...]
    carrier_J: Tuple[Any, ...]
    carrier_K: Tuple[Any, ...]
    kernel_I: Tuple[FrozenSet[Any], ...]
    kernel_J: Tuple[FrozenSet[Any], ...]
    kernel_K: Tuple[FrozenSet[Any], ...]
    embed_JI: Tuple[Tuple[Any, Any], ...]     # i_JI: R_I -> R_J, sorted (src, dst) pairs
    embed_KJ: Tuple[Tuple[Any, Any], ...]     # i_KJ: R_J -> R_K, sorted (src, dst) pairs
    grain: str


@dataclass(frozen=True)
class NestedTower:
    """A validated nested chain of stages 0 <= 1 <= ... <= n (note S5.1): every consecutive step
    is a witnessed refinement. Build with nested_tower(...). tower_coherence derives every triple
    comparator from it."""
    carriers: Tuple[Tuple[Any, ...], ...]
    kernels: Tuple[Tuple[FrozenSet[Any], ...], ...]
    embeddings: Tuple[Tuple[Tuple[Any, Any], ...], ...]   # consecutive i_{s+1,s}, len n stages-1
    grain: str


@dataclass(frozen=True)
class SpanApex:
    """The common-carrier apex C_BA = R_A / i_BA^*E_B and its span Q_B <- C_BA -> Q_A (note
    S1.2). The injective leg identifies C_BA with precisely the E_B-classes meeting i_BA(R_A)."""
    apex: Tuple[FrozenSet[Any], ...]                  # F_BA-classes = C_BA, canonical order
    size_apex: int                                    # |C_BA|
    fine_classes_met: FrozenSet[FrozenSet[Any]]       # the E_B-classes meeting i_BA(R_A)
    inj_leg: Tuple[Tuple[FrozenSet[Any], FrozenSet[Any]], ...]   # C_BA-class -> its E_B-class
    surj_leg: Tuple[Tuple[FrozenSet[Any], FrozenSet[Any]], ...]  # C_BA-class -> its E_A-class
    q_fine_size: int                                  # |Q_B| = |R_B/E_B|
    q_coarse_size: int                                # |Q_A| = |R_A/E_A|
    inj_leg_injective: bool                           # an INVARIANT (the leg is a mono)
    surj_leg_surjective: bool                         # an INVARIANT (covers every E_A-class)


@dataclass(frozen=True)
class ComparatorResult:
    """kappa_KJI: C_KI -> P_KJI and its exact image split (note SS2-3). apex_direct and
    pullback_apex are given as sets of F-classes so the (3.3)/(3.4) identifications can be checked
    element-by-element; kappa is literal inclusion (3.5)."""
    apex_direct: FrozenSet[FrozenSet[Any]]       # C_KI ~ {F-classes meeting A}  (3.3)
    pullback_apex: FrozenSet[FrozenSet[Any]]     # P_KJI ~ {F-classes whose E_J-class meets A} (3.4)
    pullback_order: Tuple[FrozenSet[Any], ...]   # deterministic P order (for the algebra shadow)
    image: FrozenSet[FrozenSet[Any]]             # im kappa (= apex_direct as a subset of P)
    kappa: Tuple[Tuple[FrozenSet[Any], FrozenSet[Any]], ...]   # inclusion pairs C_KI -> P
    omega: Tuple[MissingThread, ...]             # the exact defect roster (3.6), canonical order
    size_C: int                                  # |C_KI|
    size_P: int                                  # |P_KJI|
    delta: int                                   # |P| - |C| = |Omega|  (0.13)
    verdict: str                                 # BIJECTIVE | INJECTIVE_ONLY
    injective: bool                              # always True (2.10) — asserted, never assumed
    grain: str


@dataclass(frozen=True)
class SaturationResult:
    """The carrier-changing Beck-Chevalley datum (note S3.4/3.5): Sat_{E_J}(A) vs Sat_F(A). They
    agree iff kappa is bijective (3.8). On failure a witness pair (y, a) is returned with y E_J a,
    a in A, but no a' in A with y F a' — the (3.9) pointwise lifting failure."""
    sat_ej: FrozenSet[Any]                       # Sat_{E_J}(A): E_J-classes meeting A
    sat_f: FrozenSet[Any]                        # Sat_F(A): F-classes meeting A (subset of sat_ej)
    holds: bool                                  # sat_ej == sat_f
    witness: Optional[Tuple[Any, Any]]           # (y, a): y E_J a but no a' in A with y F a'
    extra: FrozenSet[Any]                        # sat_ej \ sat_f (the unrealized threads' support)
    grain: str


@dataclass(frozen=True)
class TowerCoherenceResult:
    """Every triple comparator of a nested tower plus the two INDEPENDENT verdicts (note S5.4).
    adjacent_green and global_green are separate public fields: conflating them is the planted
    failure mode — consecutive-triple exactness never proves skipped-triple exactness (9.4)."""
    results: Tuple[Tuple[Tuple[int, int, int], ComparatorResult], ...]   # ((i,j,k) -> result)
    adjacent_indices: Tuple[Tuple[int, int, int], ...]                   # the consecutive triples
    adjacent_green: bool                         # every consecutive-triple Omega empty
    global_green: bool                           # every triple Omega empty (NOT inferred)
    defective_triples: Tuple[Tuple[int, int, int], ...]                  # triples with Omega != 0
    grain: str


@dataclass(frozen=True)
class AlgebraShadow:
    """The complete-function-algebra shadow k^P ~ k^D x k^Omega (note S7). Each detector is the
    one-hot of a defect point over pullback_order: idempotent, nonzero, and killed by kappa^*
    (restriction to D). kappa bijective <=> defect_ideal_dim == 0 (7.7)."""
    field_char: int                              # 0 or a prime
    P_size: int                                  # |P|
    D_size: int                                  # |D| = |im kappa|
    omega_size: int                              # |Omega|
    split: Tuple[int, int]                       # (D_size, omega_size): dims of k^D and k^Omega
    pullback_order: Tuple[FrozenSet[Any], ...]   # the coordinate basis of k^P
    detectors: Tuple[Tuple[int, ...], ...]       # one-hot idempotents, one per defect point
    restriction_is_iso: bool                     # kappa^* : k^P -> k^D iso <=> Omega empty
    defect_ideal_dim: int                        # dim I_Omega = omega_size


# ---- kernel / embedding plumbing (exact; a kernel is an equivalence as a block partition) ---

def _blkid(carrier: Tuple[Any, ...], partition) -> Dict[Any, int]:
    """Validate that `partition` is an equivalence on `carrier` and return elem -> block id
    (ids by first appearance in carrier order). A malformed kernel is a typed refusal, never a
    silently-repaired computation (napkin 20c)."""
    carrier_set = set(carrier)
    if len(carrier_set) != len(carrier):
        raise RefinementTowerRefusal("carrier has duplicate elements")
    elem_block: Dict[Any, frozenset] = {}
    for raw in partition:
        block = frozenset(raw)
        if not block:
            raise RefinementTowerRefusal("empty block in a declared kernel")
        for x in block:
            if x in elem_block:
                raise RefinementTowerRefusal(
                    f"element {x!r} lies in two blocks -- not an equivalence")
            elem_block[x] = block
    if set(elem_block) != carrier_set:
        raise RefinementTowerRefusal(
            "declared kernel blocks do not partition the carrier exactly")
    order: Dict[frozenset, int] = {}
    blkid: Dict[Any, int] = {}
    for x in carrier:
        block = elem_block[x]
        if block not in order:
            order[block] = len(order)
        blkid[x] = order[block]
    return blkid


def _pos(carrier: Tuple[Any, ...]) -> Dict[Any, int]:
    return {x: i for i, x in enumerate(carrier)}


def _classes(carrier: Tuple[Any, ...], blkid: Dict[Any, int]) -> Tuple[FrozenSet[Any], ...]:
    """Blocks of `blkid`, ordered by first appearance of a member in carrier order."""
    groups: Dict[int, set] = {}
    order: List[int] = []
    for x in carrier:
        bid = blkid[x]
        if bid not in groups:
            groups[bid] = set()
            order.append(bid)
        groups[bid].add(x)
    return tuple(frozenset(groups[bid]) for bid in order)


def _refines_map(fine: Dict[Any, int], coarse: Dict[Any, int], carrier: Tuple[Any, ...]) -> bool:
    """Does `fine` refine `coarse` on `carrier` (every fine block inside one coarse block)?"""
    witness: Dict[int, int] = {}
    for x in carrier:
        f = fine[x]
        if witness.setdefault(f, coarse[x]) != coarse[x]:
            return False
    return True


def _normalize_embedding(carrier_src: Tuple[Any, ...], carrier_dst: Tuple[Any, ...],
                         provided) -> Dict[Any, Any]:
    """Return a validated injection R_src -> R_dst. `provided` may be None (the literal inclusion
    x |-> x, requiring set(src) subset set(dst)), a Mapping, or an iterable of (src, dst) pairs.
    A non-injection, an out-of-range value, or a wrong domain is an EmbeddingRefusal."""
    dst_set = set(carrier_dst)
    if provided is None:
        if not set(carrier_src) <= dst_set:
            raise EmbeddingRefusal(
                "default inclusion needs R_src subset R_dst; pass an explicit embedding otherwise")
        emap = {x: x for x in carrier_src}
    elif isinstance(provided, Mapping):
        emap = dict(provided)
    else:
        emap = {}
        for pair in provided:
            src, dst = pair
            if src in emap:
                raise EmbeddingRefusal(f"embedding lists source {src!r} twice")
            emap[src] = dst
    if set(emap) != set(carrier_src):
        raise EmbeddingRefusal("embedding domain is not exactly the source carrier")
    for src, dst in emap.items():
        if dst not in dst_set:
            raise EmbeddingRefusal(f"embedding sends {src!r} to {dst!r} outside the target carrier")
    if len({emap[x] for x in carrier_src}) != len(carrier_src):
        raise EmbeddingRefusal("embedding is not injective (two source states collide)")
    return emap


def _emap(pairs: Tuple[Tuple[Any, Any], ...]) -> Dict[Any, Any]:
    return {src: dst for src, dst in pairs}


def _pairs_of(emap: Dict[Any, Any]) -> Tuple[Tuple[Any, Any], ...]:
    return tuple(sorted(emap.items(), key=lambda kv: repr(kv[0])))


def _normalize_partition(carrier: Tuple[Any, ...], partition) -> Tuple[FrozenSet[Any], ...]:
    """Validate the partition on the carrier and return its blocks in canonical order."""
    return _classes(carrier, _blkid(carrier, partition))


def _require_stages(named_carriers: Dict[str, Tuple[Any, ...]]) -> None:
    """Every declared stage carrier must be inhabited (napkin 20c). An empty stage makes Omega
    empty for want of anything to be missing, and BIJECTIVE / holds / global_green are then read
    off nothing — refuse at construction, before any read can inherit the vacuity."""
    empty = tuple(name for name, carrier in named_carriers.items() if not carrier)
    if empty:
        raise EmptyTowerRefusal(
            f"stage carrier(s) {list(empty)!r} are empty: an empty stage has no threads, so every "
            "verdict this drawer computes (BIJECTIVE, Sat agreement, adjacent/global green) would "
            "be vacuously positive -- the tower is refused, never certified",
            empty_stages=empty, stages=tuple(named_carriers))


# ---- input builders ------------------------------------------------------------------------

def tower(carrier_I, carrier_J, carrier_K, kernel_I, kernel_J, kernel_K,
          embed_JI=None, embed_KJ=None, *, grain: str = "sigma") -> Tower:
    """Build and VALIDATE a three-stage witnessed refinement tower I <= J <= K. Kernels are block
    partitions; embeddings are explicit injections (default: the literal set inclusion). Validates
    each equivalence, the injectivity of both embeddings, and trace factorization F subset E_J and
    G subset E_I (note (0.3)/(1.4)) — a malformed tower refuses here, before any read."""
    cI, cJ, cK = tuple(carrier_I), tuple(carrier_J), tuple(carrier_K)
    _require_stages({"R_I": cI, "R_J": cJ, "R_K": cK})
    eI = _blkid(cI, kernel_I)
    eJ = _blkid(cJ, kernel_J)
    eK = _blkid(cK, kernel_K)
    iJI = _normalize_embedding(cI, cJ, embed_JI)
    iKJ = _normalize_embedding(cJ, cK, embed_KJ)
    # trace factorization (0.3): F = i_KJ^*E_K refines E_J on R_J; G = i_JI^*E_J refines E_I on R_I
    F = {y: eK[iKJ[y]] for y in cJ}
    if not _refines_map(F, eJ, cJ):
        raise RefinementTowerRefusal(
            "trace factorization fails: F = i_KJ^*E_K does not refine E_J (note (0.3))")
    G = {x: eJ[iJI[x]] for x in cI}
    if not _refines_map(G, eI, cI):
        raise RefinementTowerRefusal(
            "trace factorization fails: G = i_JI^*E_J does not refine E_I (note (0.3))")
    return Tower(
        carrier_I=cI, carrier_J=cJ, carrier_K=cK,
        kernel_I=_classes(cI, eI), kernel_J=_classes(cJ, eJ), kernel_K=_classes(cK, eK),
        embed_JI=_pairs_of(iJI), embed_KJ=_pairs_of(iKJ), grain=grain)


def nested_tower(carriers, kernels, embeddings=None, *, grain: str = "sigma") -> NestedTower:
    """Build and VALIDATE a nested chain of stages 0 <= ... <= n. `carriers`/`kernels` are the
    per-stage carriers and block partitions; `embeddings` is the list of n-1 consecutive
    injections i_{s+1,s} (default: literal inclusions). Every consecutive triple is validated as a
    Tower, so the whole chain is a genuine witnessed refinement tower."""
    carr = tuple(tuple(c) for c in carriers)
    kerns = tuple(kernels)
    if len(carr) != len(kerns):
        raise RefinementTowerRefusal("carriers and kernels must have equal length")
    if len(carr) < 2:
        raise RefinementTowerRefusal("a tower needs at least two stages", stages=len(carr))
    _require_stages({f"stage_{s}": carr[s] for s in range(len(carr))})
    if embeddings is None:
        embeddings = [None] * (len(carr) - 1)
    if len(embeddings) != len(carr) - 1:
        raise RefinementTowerRefusal("need exactly one embedding per consecutive step")
    emaps = [_normalize_embedding(carr[s], carr[s + 1], embeddings[s])
             for s in range(len(carr) - 1)]
    norm_kern = tuple(_normalize_partition(carr[s], kerns[s]) for s in range(len(carr)))
    # validate every consecutive triple is a well-formed witnessed refinement
    for s in range(len(carr) - 2):
        tower(carr[s], carr[s + 1], carr[s + 2], norm_kern[s], norm_kern[s + 1], norm_kern[s + 2],
              emaps[s], emaps[s + 1], grain=grain)
    return NestedTower(
        carriers=carr, kernels=norm_kern,
        embeddings=tuple(_pairs_of(m) for m in emaps), grain=grain)


# ---- the public surface --------------------------------------------------------------------

def span_apex(fine_kernel, coarse_carrier_embedding, coarse_kernel, *,
              grain: str = "sigma") -> SpanApex:
    """The common-carrier apex C_BA = R_A / i_BA^*E_B and its span Q_B <- C_BA -> Q_A (note S1.2).
    `fine_kernel` is E_B on R_B; `coarse_carrier_embedding` is the injection i_BA: R_A -> R_B (a
    Mapping or (src,dst) pairs) whose domain is R_A; `coarse_kernel` is E_A on R_A. The injective
    leg identifies C_BA with the E_B-classes meeting i_BA(R_A); the surjective leg lands on Q_A.
    Requires trace factorization i_BA^*E_B subset E_A (1.4)."""
    fine_blocks = [frozenset(b) for b in fine_kernel]
    coarse_blocks = [frozenset(b) for b in coarse_kernel]
    r_b = tuple(sorted({x for b in fine_blocks for x in b}, key=repr))
    r_a = tuple(sorted({x for b in coarse_blocks for x in b}, key=repr))
    _require_stages({"R_B (fine)": r_b, "R_A (coarse)": r_a})
    eB = _blkid(r_b, fine_blocks)
    eA = _blkid(r_a, coarse_blocks)
    iBA = _normalize_embedding(r_a, r_b, coarse_carrier_embedding)

    F = {x: eB[iBA[x]] for x in r_a}                       # F_BA = i_BA^*E_B on R_A
    if not _refines_map(F, eA, r_a):
        raise RefinementTowerRefusal(
            "trace factorization fails: i_BA^*E_B does not refine E_A (note (1.4))")

    apex = _classes(r_a, F)                                # C_BA = R_A / F_BA
    eB_classes = _classes(r_b, eB)
    eA_classes = _classes(r_a, eA)
    eB_of = {_class_bid(c, eB): c for c in eB_classes}
    eA_of = {_class_bid(c, eA): c for c in eA_classes}

    inj_leg: List[Tuple[FrozenSet[Any], FrozenSet[Any]]] = []
    surj_leg: List[Tuple[FrozenSet[Any], FrozenSet[Any]]] = []
    met: set = set()
    for cls in apex:
        rep = _rep(cls, _pos(r_a))
        eb_cls = eB_of[eB[iBA[rep]]]
        ea_cls = eA_of[eA[rep]]
        inj_leg.append((cls, eb_cls))
        surj_leg.append((cls, ea_cls))
        met.add(eb_cls)
    inj_injective = len({eb for _c, eb in inj_leg}) == len(apex)
    surj_surjective = {ea for _c, ea in surj_leg} == set(eA_classes)
    require(inj_injective, SpanCoherenceIntegrityError,
            "the injective leg of a common-carrier apex is a mono (note S1.2)",
            f"{len(apex)} apex classes collapse onto {len({eb for _c, eb in inj_leg})} E_B-classes",
            apex_size=len(apex), distinct_fine_classes=len({eb for _c, eb in inj_leg}))
    require(surj_surjective, SpanCoherenceIntegrityError,
            "the surjective leg covers every E_A-class (note S1.2)",
            "the apex misses at least one E_A-class",
            missed=frozenset(eA_classes) - {ea for _c, ea in surj_leg})
    return SpanApex(
        apex=apex, size_apex=len(apex), fine_classes_met=frozenset(met),
        inj_leg=tuple(inj_leg), surj_leg=tuple(surj_leg),
        q_fine_size=len(eB_classes), q_coarse_size=len(eA_classes),
        inj_leg_injective=inj_injective, surj_leg_surjective=surj_surjective)


def _class_bid(block: FrozenSet[Any], blkid: Dict[Any, int]) -> int:
    return blkid[next(iter(block))]


def _rep(block: FrozenSet[Any], pos: Dict[Any, int]) -> Any:
    return min(block, key=lambda x: pos[x])


def _comparator_core(tw: Tower):
    """Compute the (3.3)/(3.4)/(3.6) identifications on R_J. Returns everything the public
    surfaces need: the F-classes, the old image A, the direct/pullback apices as F-class sets,
    the ordered pullback, and the defect roster."""
    cJ, cK = tw.carrier_J, tw.carrier_K
    eJ = _blkid(cJ, tw.kernel_J)
    eK = _blkid(cK, tw.kernel_K)
    iJI, iKJ = _emap(tw.embed_JI), _emap(tw.embed_KJ)
    posJ = _pos(cJ)

    F = {y: eK[iKJ[y]] for y in cJ}                        # F = i_KJ^*E_K on R_J (2.1)
    A = frozenset(iJI[x] for x in tw.carrier_I)            # A = i_JI(R_I) subset R_J (0.8)
    f_classes = _classes(cJ, F)
    ej_ids_meeting_A = {eJ[a] for a in A}                  # E_J-class ids that meet A

    direct: List[FrozenSet[Any]] = []                     # {F-classes meeting A}         (3.3)
    pullback: List[FrozenSet[Any]] = []                   # {F-classes whose E_J meets A} (3.4)
    omega: List[MissingThread] = []
    for cls in f_classes:
        rep = _rep(cls, posJ)
        meets_A = bool(cls & A)
        ej_meets_A = eJ[rep] in ej_ids_meeting_A
        if not ej_meets_A:
            continue
        pullback.append(cls)
        if meets_A:
            direct.append(cls)
        else:
            ej_id = eJ[rep]
            inter = frozenset(y for y in cJ if eJ[y] == ej_id)
            witness = _rep(inter & A, posJ)
            omega.append(MissingThread(
                fine_class=cls, intermediate_class=inter,
                missing_point=rep, coarse_witness=witness))
    return F, A, eJ, f_classes, tuple(direct), tuple(pullback), tuple(omega), posJ


def comparator(tw: Tower) -> ComparatorResult:
    """kappa_KJI: C_KI -> P_KJI (note (0.7)). Always injective (2.10). Under the (3.3)/(3.4)
    identifications kappa is literal subset inclusion of {F-classes meeting A} into {F-classes
    whose E_J-class meets A}; the complement is the exact defect roster Omega (3.6). The verdict
    is BIJECTIVE iff Omega is empty, else INJECTIVE_ONLY."""
    _F, _A, _eJ, _fc, direct, pullback, omega, _posJ = _comparator_core(tw)
    apex_direct = frozenset(direct)
    pullback_apex = frozenset(pullback)
    image = apex_direct                                   # kappa is inclusion, so im kappa = C_KI
    require(len(image) == len(direct), SpanCoherenceIntegrityError,
            "kappa is injective (note (2.10))",
            f"{len(direct)} direct classes collapsed to an image of {len(image)}",
            direct=len(direct), image=len(image))
    require(image <= pullback_apex, SpanCoherenceIntegrityError,
            "im kappa sits inside P (note (3.5))",
            "a direct apex class is not an element of the composite pullback apex",
            outside=image - pullback_apex)
    require(len(pullback_apex) == len(image) + len(omega), SpanCoherenceIntegrityError,
            "P = im kappa DISJOINT-UNION Omega (note (3.7))",
            f"|P|={len(pullback_apex)} but |im kappa|+|Omega|={len(image) + len(omega)}",
            size_P=len(pullback_apex), size_image=len(image), size_omega=len(omega))
    verdict = BIJECTIVE if not omega else INJECTIVE_ONLY
    return ComparatorResult(
        apex_direct=apex_direct, pullback_apex=pullback_apex, pullback_order=tuple(pullback),
        image=image, kappa=tuple((c, c) for c in direct), omega=omega,
        size_C=len(direct), size_P=len(pullback), delta=len(pullback) - len(direct),
        verdict=verdict, injective=True, grain=tw.grain)


def bc_criterion(tw: Tower) -> SaturationResult:
    """The carrier-changing Beck-Chevalley test (note S3.4): Sat_{E_J}(A) vs Sat_F(A). Since
    F subset E_J, Sat_F(A) subset Sat_{E_J}(A); they agree iff kappa is bijective (3.8). On
    failure a witness pair (y, a) is returned with y E_J a, a in A, but no a' in A with y F a'
    (the (3.9) pointwise lifting failure)."""
    F, A, eJ, _fc, _direct, _pullback, _omega, posJ = _comparator_core(tw)
    cJ = tw.carrier_J
    ej_ids = {eJ[a] for a in A}
    f_ids = {F[a] for a in A}
    sat_ej = frozenset(y for y in cJ if eJ[y] in ej_ids)
    sat_f = frozenset(y for y in cJ if F[y] in f_ids)
    extra = sat_ej - sat_f
    holds = not extra                                     # sat_f subset sat_ej always
    witness: Optional[Tuple[Any, Any]] = None
    if not holds:
        y = _rep(extra, posJ)
        a = _rep(frozenset(z for z in A if eJ[z] == eJ[y]), posJ)
        witness = (y, a)
    return SaturationResult(
        sat_ej=sat_ej, sat_f=sat_f, holds=holds, witness=witness, extra=extra, grain=tw.grain)


def _compose_embeddings(embeddings: Tuple[Tuple[Tuple[Any, Any], ...], ...],
                        lo: int, hi: int) -> Dict[Any, Any]:
    """Compose the consecutive embeddings from stage `lo` to stage `hi` (lo < hi): the map
    R_lo -> R_hi obtained by applying i_{lo+1,lo}, then i_{lo+2,lo+1}, ... in order."""
    maps = [_emap(embeddings[s]) for s in range(lo, hi)]
    result = dict(maps[0])
    for nxt in maps[1:]:
        result = {src: nxt[dst] for src, dst in result.items()}
    return result


def tower_coherence(nested: NestedTower) -> TowerCoherenceResult:
    """Every triple comparator of a nested tower plus the two INDEPENDENT verdicts (note S5.4).
    adjacent_green tests only consecutive generator triples (i, i+1, i+2); global_green tests
    ALL triples (i, j, k). The 9.4 law: adjacent_green does NOT imply global_green — the two are
    computed and reported as separate fields, never one inferred from the other."""
    n = len(nested.carriers)
    results: List[Tuple[Tuple[int, int, int], ComparatorResult]] = []
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                tw = tower(
                    nested.carriers[i], nested.carriers[j], nested.carriers[k],
                    nested.kernels[i], nested.kernels[j], nested.kernels[k],
                    _compose_embeddings(nested.embeddings, i, j),
                    _compose_embeddings(nested.embeddings, j, k),
                    grain=nested.grain)
                results.append(((i, j, k), comparator(tw)))
    adjacent = tuple((i, i + 1, i + 2) for i in range(n - 2))
    by_triple = dict(results)
    adjacent_green = all(not by_triple[t].omega for t in adjacent)
    global_green = all(not res.omega for _t, res in results)
    defective = tuple(t for t, res in results if res.omega)
    return TowerCoherenceResult(
        results=tuple(results), adjacent_indices=adjacent,
        adjacent_green=adjacent_green, global_green=global_green,
        defective_triples=defective, grain=nested.grain)


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def defect_idempotents(comparator_result: ComparatorResult, field_char: int = 0) -> AlgebraShadow:
    """The complete-function-algebra shadow k^P ~ k^D x k^Omega (note S7). Returns the one-hot
    idempotent detector of every defect point over pullback_order: each is idempotent (0/1
    pointwise), nonzero, and killed by kappa^* (restriction to the D coordinates). kappa is
    bijective iff the defect ideal is zero (7.7). field_char must be 0 or a prime (7.1: a nonzero
    field, so 1 != 0 and every detector is genuinely nonzero)."""
    if field_char != 0 and not _is_prime(field_char):
        raise FieldRefusal(
            f"field_char={field_char} is not a field characteristic (need 0 or a prime, note S7.1)",
            field_char=field_char)
    order = comparator_result.pullback_order
    D = comparator_result.image
    defect_classes = [mt.fine_class for mt in comparator_result.omega]
    d_index = {cls: i for i, cls in enumerate(order)}
    detectors: List[Tuple[int, ...]] = []
    for cls in defect_classes:
        vec = tuple(1 if p == cls else 0 for p in order)
        # idempotent (0/1 squared == self), nonzero, killed by kappa^* (0 on every D coordinate)
        require(tuple(v * v for v in vec) == vec, SpanCoherenceIntegrityError,
                "a defect detector is idempotent (note (7.6))",
                "the one-hot vector is not fixed by squaring", detector=vec, defect_class=cls)
        require(any(vec), SpanCoherenceIntegrityError,
                "a defect detector is nonzero in k^P (note (7.6))",
                "the defect class is absent from pullback_order, so its one-hot is the zero vector",
                detector=vec, defect_class=cls)
        require(all(vec[d_index[d]] == 0 for d in D), SpanCoherenceIntegrityError,
                "kappa^* kills every defect detector (note (7.6))",
                "the detector is nonzero on a D coordinate, so restriction does not kill it",
                detector=vec, defect_class=cls)
        detectors.append(vec)
    d_size = len(D)
    omega_size = len(defect_classes)
    return AlgebraShadow(
        field_char=field_char, P_size=len(order), D_size=d_size, omega_size=omega_size,
        split=(d_size, omega_size), pullback_order=order, detectors=tuple(detectors),
        restriction_is_iso=(omega_size == 0), defect_ideal_dim=omega_size)


# ---- the four-stage compositor: T_LKJI and both bracketings (note S5.1-5.3) -----------------

# one element of the three-span pullback apex T_LKJI (5.2): a compatible triple (u, v, w) in
# C_LK x C_KJ x C_JI, fibered over Q_K on the left and over Q_J on the right.
CompositorTriple = Tuple[FrozenSet[Any], FrozenSet[Any], FrozenSet[Any]]


@dataclass(frozen=True)
class CompositorRoutesResult:
    """The compositor of a selected four-stage chain I <= J <= K <= L (note (5.1)): the three-span
    pullback apex T_LKJI = C_LK x_{Q_K} C_KJ x_{Q_J} C_JI (5.2), BOTH bracketings of the kappa
    comparators as maps out of the direct object C_LI, and the (5.3) closed direct-class formula
    recomputed independently as a third witness. The three agree by (5.3) — the assignment is
    coherently oplax WITHOUT any comparator being invertible — so a disagreement is the instrument
    reading wrong (S7.75), never a property of the caller's tower. What CAN be nonempty is
    support_defect = T minus the realized image: the S9.4 oplax SUPPORT defect, which is a missing
    direct witness and NEVER a disagreement between bracketings."""
    stages: Tuple[int, int, int, int]            # the selected (I, J, K, L) stage indices
    direct_classes: Tuple[FrozenSet[Any], ...]   # C_LI = R_I / i_LI^*E_L, canonical order
    size_direct: int                             # |C_LI|
    apex: Tuple[CompositorTriple, ...]           # T_LKJI (5.2), canonical order
    size_apex: int                               # |T_LKJI|
    route_left: Tuple[Tuple[FrozenSet[Any], CompositorTriple], ...]     # kappa_LJI then kappa_LKJ
    route_right: Tuple[Tuple[FrozenSet[Any], CompositorTriple], ...]    # kappa_LKI then kappa_KJI
    direct_formula: Tuple[Tuple[FrozenSet[Any], CompositorTriple], ...]  # (5.3), the closed form
    routes_agree: bool                           # an INVARIANT (5.3) — asserted, never assumed
    matches_direct_formula: bool                 # an INVARIANT (5.3), against the closed form
    image_in_apex: bool                          # an INVARIANT (5.2)
    route_injective: bool                        # an INVARIANT ((2.10) at both steps)
    well_defined: bool                           # an INVARIANT (S2.3: (5.3) is a map of CLASSES)
    points_checked: int                          # |R_I|: the points well_defined was earned at
    support_defect: Tuple[CompositorTriple, ...]  # T \ im: the S9.4 oplax support defect
    delta_apex: int                              # |T| - |C_LI| = |support_defect|
    grain: str


def _pullback_classes(carrier: Tuple[Any, ...], blkid_target: Dict[Any, int],
                      embedding: Dict[Any, Any]):
    """The pulled-back quotient R_src / i^*E_tgt of (2.4), presented ON THE SOURCE carrier: its
    blocks in canonical order, and the element -> block lookup every route reads."""
    pulled = {x: blkid_target[embedding[x]] for x in carrier}
    blocks = _classes(carrier, pulled)
    return blocks, {x: block for block in blocks for x in block}


def _four_stage_core(nested: NestedTower, stages: Tuple[int, int, int, int]) -> Dict[str, Any]:
    """The declared data every route of a four-stage selection reads (note (5.1)): the six
    pulled-back quotients C_LI, C_LJ, C_LK, C_KJ, C_KI, C_JI as element -> class lookups, the two
    coarse quotients Q_K and Q_J as element -> block ids, and the six composed embeddings. Both
    bracketings read THIS one bag, so they can differ only in the ORDER they compose — which is
    exactly what (5.3) says they may not do. Every selected triple is re-validated as a full Tower,
    trace factorization included, so a SKIPPED pair is never read on its neighbours' strength."""
    a, b, c, d = stages
    cI, cJ, cK, cL = (nested.carriers[s] for s in stages)
    eJ = _blkid(cJ, nested.kernels[b])
    eK = _blkid(cK, nested.kernels[c])
    eL = _blkid(cL, nested.kernels[d])
    emb = nested.embeddings
    for p, q, r in ((a, b, c), (a, b, d), (a, c, d), (b, c, d)):
        tower(nested.carriers[p], nested.carriers[q], nested.carriers[r],
              nested.kernels[p], nested.kernels[q], nested.kernels[r],
              _compose_embeddings(emb, p, q), _compose_embeddings(emb, q, r), grain=nested.grain)
    i_JI = _compose_embeddings(emb, a, b)
    i_KJ = _compose_embeddings(emb, b, c)
    i_KI = _compose_embeddings(emb, a, c)
    i_LJ = _compose_embeddings(emb, b, d)
    i_LK = _compose_embeddings(emb, c, d)
    i_LI = _compose_embeddings(emb, a, d)
    blocks_LI, cls_LI = _pullback_classes(cI, eL, i_LI)      # C_LI, the DIRECT object
    blocks_JI, cls_JI = _pullback_classes(cI, eJ, i_JI)      # C_JI
    _blocks_KI, cls_KI = _pullback_classes(cI, eK, i_KI)     # C_KI, route right's intermediate
    blocks_KJ, cls_KJ = _pullback_classes(cJ, eK, i_KJ)      # C_KJ
    _blocks_LJ, cls_LJ = _pullback_classes(cJ, eL, i_LJ)     # C_LJ, route left's intermediate
    blocks_LK, cls_LK = _pullback_classes(cK, eL, i_LK)      # C_LK
    return {
        "eJ": eJ, "eK": eK, "eL": eL,
        "pos_I": _pos(cI), "pos_J": _pos(cJ), "pos_K": _pos(cK),
        "i_JI": i_JI, "i_KJ": i_KJ, "i_KI": i_KI, "i_LJ": i_LJ, "i_LK": i_LK, "i_LI": i_LI,
        "cls_LI": cls_LI, "cls_JI": cls_JI, "cls_KI": cls_KI,
        "cls_KJ": cls_KJ, "cls_LJ": cls_LJ, "cls_LK": cls_LK,
        "blocks_LI": blocks_LI, "blocks_JI": blocks_JI,
        "blocks_KJ": blocks_KJ, "blocks_LK": blocks_LK,
    }


def _compositor_apex(data: Dict[str, Any]) -> Tuple[CompositorTriple, ...]:
    """T_LKJI (5.2): the triples (u, v, w) in C_LK x C_KJ x C_JI with pi_LK(u) = j_KJ(v) in Q_K and
    pi_KJ(v) = j_JI(w) in Q_J — the (2.5) compatible-pair condition imposed at both fiber products.
    Each leg is read at an arbitrary member of its class, which is well defined because the pulled
    back equivalences refine the coarse ones (trace factorization, (0.3))."""
    eJ, eK = data["eJ"], data["eK"]
    posI, posJ, posK = data["pos_I"], data["pos_J"], data["pos_K"]
    i_KJ, i_JI = data["i_KJ"], data["i_JI"]
    triples: List[CompositorTriple] = []
    for u in data["blocks_LK"]:
        qk_u = eK[_rep(u, posK)]                             # pi_LK(u): the E_K class of u
        for v in data["blocks_KJ"]:
            v_rep = _rep(v, posJ)
            if eK[i_KJ[v_rep]] != qk_u:                      # j_KJ(v): the E_K class of i_KJ v
                continue
            qj_v = eJ[v_rep]                                 # pi_KJ(v): the E_J class of v
            for w in data["blocks_JI"]:
                if eJ[i_JI[_rep(w, posI)]] == qj_v:          # j_JI(w): the E_J class of i_JI w
                    triples.append((u, v, w))
    return tuple(triples)


def _route_left(data: Dict[str, Any], x: Any) -> CompositorTriple:
    """The ((L<-K)(K<-J))(J<-I) bracketing at a point x of R_I: kappa_LJI first, then kappa_LKJ on
    the C_LJ factor. The second step is handed a CLASS of C_LJ and reads it at that class's own
    canonical representative, so the C_LK and C_KJ components never see x — this route and
    `_route_right` are genuinely different computations of the same (5.3) assignment."""
    mid = data["cls_LJ"][data["i_JI"][x]]                    # kappa_LJI: [i_JI x] in C_LJ ...
    w = data["cls_JI"][x]                                    #            ... and [x] in C_JI
    y = _rep(mid, data["pos_J"])
    return (data["cls_LK"][data["i_KJ"][y]], data["cls_KJ"][y], w)   # kappa_LKJ at [y] in C_LJ


def _route_right(data: Dict[str, Any], x: Any) -> CompositorTriple:
    """The (L<-K)((K<-J)(J<-I)) bracketing at a point x of R_I: kappa_LKI first, then kappa_KJI on
    the C_KI factor, again read at that class's OWN representative. C_LI refines C_KI, so the C_KI
    class of x is generally strictly larger and its representative is generally not x."""
    u = data["cls_LK"][data["i_KI"][x]]                      # kappa_LKI: [i_KI x] in C_LK ...
    mid = data["cls_KI"][x]                                  #            ... and [x] in C_KI
    z = _rep(mid, data["pos_I"])
    return (u, data["cls_KJ"][data["i_JI"][z]], data["cls_JI"][z])   # kappa_KJI at [z] in C_KI


def _direct_formula(data: Dict[str, Any], x: Any) -> CompositorTriple:
    """The (5.3) closed direct-class formula at x, read straight off the declared data with no
    intermediate object and no re-choice of representative: ([i_KI x], [i_JI x], [x])."""
    return (data["cls_LK"][data["i_KI"][x]], data["cls_KJ"][data["i_JI"][x]], data["cls_JI"][x])


def _require_compositor_agreement(left, right, formula, stages) -> None:
    """(5.3): both bracketings AND the closed formula send each direct class to one triple. A
    PARAMETERIZED guard (S7.82) — a gate feeds it a broken route directly; nothing is monkeypatched
    and nothing here reads module state."""
    disagree = tuple((cls, lt, rt) for (cls, lt), (_c, rt) in zip(left, right) if lt != rt)
    require(len(left) == len(right) and not disagree, SpanCoherenceIntegrityError,
            "both compositor bracketings agree on every direct class (note (5.3))",
            "a direct class is sent to two different triples of T_LKJI by the two routes",
            stages=stages, disagreeing=disagree, left_size=len(left), right_size=len(right))
    off_formula = tuple((cls, lt, fm) for (cls, lt), (_c, fm) in zip(left, formula) if lt != fm)
    require(len(left) == len(formula) and not off_formula, SpanCoherenceIntegrityError,
            "the compositor routes equal the (5.3) direct-class formula",
            "a route image differs from the closed form ([i_KI x], [i_JI x], [x])",
            stages=stages, off_formula=off_formula, left_size=len(left),
            formula_size=len(formula))


def _require_apex_membership(image, apex, stages) -> None:
    """(5.2): every realized triple is an element of T_LKJI. A route landing outside the three-span
    pullback apex would be reporting a thread the fiber products do not admit. PARAMETERIZED
    (S7.82)."""
    admitted = frozenset(apex)
    outside = tuple(triple for triple in image if triple not in admitted)
    require(not outside, SpanCoherenceIntegrityError,
            "every compositor image lies in T_LKJI (note (5.2))",
            "a route sent a direct class outside the three-span pullback apex",
            stages=stages, outside=outside, apex_size=len(admitted))


def _require_compositor_injective(pairs, stages) -> None:
    """(2.10) at BOTH steps: each kappa is injective and a composite of injections is an injection,
    so distinct direct classes never share a triple. PARAMETERIZED (S7.82)."""
    images = frozenset(triple for _cls, triple in pairs)
    require(len(images) == len(pairs), SpanCoherenceIntegrityError,
            "the four-stage compositor is injective (note (2.10) at both steps)",
            f"{len(pairs)} direct classes collapsed onto {len(images)} triples",
            stages=stages, classes=len(pairs), distinct_images=len(images))


def _require_well_defined(per_class, stages) -> None:
    """(5.3) is a statement about CLASSES (note S2.3's well-definedness argument): every point of a
    direct class must produce one triple, by every route. `per_class` maps each direct class to the
    set of triples its points produced. PARAMETERIZED (S7.82)."""
    ambiguous = tuple((cls, tuple(sorted(seen, key=repr)))
                      for cls, seen in per_class.items() if len(seen) > 1)
    require(not ambiguous, SpanCoherenceIntegrityError,
            "the (5.3) assignment is well defined on direct classes (note S2.3)",
            "two points of one direct class produced different triples",
            stages=stages, ambiguous=ambiguous)


def compositor_routes(nested: NestedTower, *,
                      stages: Tuple[int, int, int, int] = (0, 1, 2, 3)) -> CompositorRoutesResult:
    """The four-stage compositor of a selected chain I <= J <= K <= L (note S5.1-5.3). Builds the
    three-span pullback apex T_LKJI (5.2) and BOTH bracketings of the kappa comparators as maps out
    of the direct object C_LI, together with the (5.3) closed direct-class formula computed
    independently. `stages` selects four strictly increasing stage indices of `nested`; the four
    triples they span are each re-validated as a Tower, so a SKIPPED pair is checked, not inherited.

    The two routes and the formula agree by (5.3), so the assignment is coherently oplax without any
    comparator being invertible — agreement is asserted at the INTEGRITY rung, since a breach is the
    instrument reading wrong. The value that carries information is `support_defect`: the elements
    of T with no direct witness — S9.4's "oplax support defect, not a disagreement between
    bracketings"."""
    sel = tuple(stages)
    if len(sel) != 4 or not all(isinstance(s, int) for s in sel):
        raise RefinementTowerRefusal(
            "the four-stage compositor needs exactly four integer stage indices (note (5.1))",
            selected=sel)
    n = len(nested.carriers)
    if not all(0 <= s < n for s in sel) or not all(sel[t] < sel[t + 1] for t in range(3)):
        raise RefinementTowerRefusal(
            f"selected stages {list(sel)!r} must be strictly increasing indices of the {n}-stage "
            "nested tower (note (5.1): I <= J <= K <= L)",
            selected=sel, n_stages=n)
    data = _four_stage_core(nested, sel)
    apex = _compositor_apex(data)
    pos_I = data["pos_I"]
    left: List[Tuple[FrozenSet[Any], CompositorTriple]] = []
    right: List[Tuple[FrozenSet[Any], CompositorTriple]] = []
    formula: List[Tuple[FrozenSet[Any], CompositorTriple]] = []
    per_class: Dict[FrozenSet[Any], set] = {}
    checked = 0
    for cls in data["blocks_LI"]:
        rep = _rep(cls, pos_I)
        left.append((cls, _route_left(data, rep)))
        right.append((cls, _route_right(data, rep)))
        formula.append((cls, _direct_formula(data, rep)))
        # (5.3) is a map of CLASSES, so it is checked at EVERY point, by all three computations —
        # `points_checked` publishes the count, so a consumer can tell this from a representative
        # sample rather than take the `well_defined` flag on trust.
        seen: set = set()
        for x in cls:
            seen.update((_route_left(data, x), _route_right(data, x), _direct_formula(data, x)))
            checked += 1
        per_class[cls] = seen
    left, right, formula = tuple(left), tuple(right), tuple(formula)
    _require_compositor_agreement(left, right, formula, sel)
    _require_apex_membership(tuple(triple for _cls, triple in left), apex, sel)
    _require_compositor_injective(left, sel)
    _require_well_defined(per_class, sel)
    image = frozenset(triple for _cls, triple in left)
    support = tuple(triple for triple in apex if triple not in image)
    return CompositorRoutesResult(
        stages=sel, direct_classes=data["blocks_LI"], size_direct=len(data["blocks_LI"]),
        apex=apex, size_apex=len(apex),
        route_left=left, route_right=right, direct_formula=formula,
        routes_agree=True, matches_direct_formula=True, image_in_apex=True,
        route_injective=True, well_defined=True, points_checked=checked,
        support_defect=support, delta_apex=len(apex) - len(data["blocks_LI"]), grain=nested.grain)

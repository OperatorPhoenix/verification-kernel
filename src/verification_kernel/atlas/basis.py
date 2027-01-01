"""atlas/basis.py — the state-basis calculus on declared finite systems

(the s51 review-by-instantiation of the Codex freeform notes SIGNATURE_BASIS_DENSITY.md
and CELLULAR_CONTEXT_BASIS_THEOREM.md in ATLAS-SCRATCHPAD/mechanism-crystallization/;
review of record CODEX_CORPUS_REVIEW_S51.md, verdict SOUND/zero-errors; frozen build
contract atlas_tools/docs/BASIS_INSTANTIATION_S51.md. Companion to atlas/crystallize.py:
crystallize.py computes a state quotient FROM a declared system; basis.py answers which
subfamily of declared kernels is ENOUGH to recover that quotient — the set-cover face of
the signature-density theorem.)

The laws implemented (each cites its reviewed source):

  the separating-basis criterion as SET-COVER (SIGNATURE_BASIS_DENSITY §3):
      B is sigma-separating  <=>  U_sigma = union over I in B of S_I,
    where U_sigma is the pairs the full family separates (pairs split by the family meet
    E_D) and S_I the pairs signature I separates; an inclusion-minimal basis has a PRIVATE
    WITNESS per member (a pair only it separates).
  the sharp state-basis bound (ibid. Thms 3.1/3.2): s_sigma <= k_sigma - 1 <= n - 1 and the
    joint s_BM <= k_M - 1, by partition refinement; sharp on the singleton-vs-rest family.
  the endpoint-relative bound (CELLULAR Thm 2.2, eq. (2.11)): |P_P| <= k_{P,M} - k_{P,0} —
    distinctions already supplied by the rigid endpoint datum d_P cost no future probe; the
    refinement starts at ker d_P, not at the universal relation.
  the cofinal/separating separation (SIGNATURE_BASIS_DENSITY §4, Thms 4.1-4.3): cofinal =>
    separating; the converse FAILS (the mod-2^k family separates but is not cofinal); finite
    cofinality <=> a dominating signature (Thm 4.3), which then realizes the whole meet.

TAGGING (their §3): the joint behavior/mechanism universe is TAGGED,
U_BM = (U_B x {B}) | (U_M x {M}), because a state pair can be separated mechanistically but
not behaviorally. The joint basis is built B-THEN-M (behavior first, then mechanism — their
Thm 3.2 proof): the phase order is load-bearing, and a refine-M-only shortcut recovers E^M
but NOT E^B (the CELLULAR Thm 2.2 / review NW-5 hazard, previously unguarded).

NONCLAIMS (their §0 boxed four-closure chain): state separation says NOTHING about
path/law/time closure. This drawer computes STATE bases ONLY; a question typed at a
generator/path, exact-law, or maximal-time closure raises ClosureClassRefusal — the
four-closure hierarchy is the drawer's BOUNDARY, not its subject. The drawer consumes
DECLARED kernels (equivalence relations as block partitions); it does not compute kernels
from models (that is crystallize.py's job upstream). Exact arithmetic only — ints and
frozensets, no floats anywhere.

REFUSALS (the s65 T3 hardening; atlas/refusal.py owns the taxonomy). Malformed input is declined at
the META-LEVEL rung — ClosureClassRefusal, KernelMismatchRefusal, TagRefusal, EmptyCarrierRefusal,
each with a registered machine-readable code. The theorem invariants this drawer asserts about its
OWN output (meet recovery, the Thm 3.1/3.2/2.2 breadth bounds, the Thm 4.2 collapse) are the
INTEGRITY rung and raise BasisIntegrityError — explicit raises, never `assert`, so they hold
identically under `python -O`.

s65 T3.1 RETYPE (§7.72's level separation, applied to a merge T3 left standing): `_min_cover`'s two
non-cover raises were KernelMismatchRefusal — the META-LEVEL type — for a condition that is not a
disposition of the caller's kernels at all. U_sigma is DEFINED as the pairs the family separates,
so the full family covers it BY CONSTRUCTION; a non-cover is this drawer's own set-cover read
coming out wrong on well-formed input. Both are BasisIntegrityError now, which is also what the
module already did with the IDENTICAL condition one function away (joint_bm_basis's phase-2
"the residual U_M is coverable by the declared family" require). The retype affects no caller: no
gate cell or consumer in either repo asserted KernelMismatchRefusal on a _min_cover path (the two
cells that assert it reach _blkid, which runs first and refuses before any cover is attempted).
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations
from typing import Any, Dict, FrozenSet, Iterable, List, Mapping, Optional, Tuple

from .refusal import AtlasIntegrityError, AtlasRefusal, EmptyPresentationRefusal, require

_STATE_CLOSURE = "state"
_CLOSURE_CLASSES = ("state", "path", "law", "time")
_EXACT_THRESHOLD = 12                     # <= this many signatures: exact minimum cover


class ClosureClassRefusal(AtlasRefusal):
    """A question typed at path/generator, exact-law, or maximal-time closure was posed to
    the state-basis calculus (their §0 four-closure chain: state separation does not
    discharge generator/relation/trace closure). The drawer refuses it by construction."""
    code = "BASIS_CLOSURE_CLASS"


class KernelMismatchRefusal(AtlasRefusal):
    """A declared kernel is not an equivalence on the carrier (blocks overlap, miss, or add
    elements), or a declared refinement/ordering/mechanism-retains-behavior invariant is
    violated. The set-cover reads recompute nothing from a malformed kernel.

    NAME SCOPE (the s65 T3 homonym resolution): this name is THIS drawer's — a signature
    family of kernels on ONE carrier. The carrier-changing tower's well-formedness refusal
    (nested carriers, embeddings, trace factorization) is `span_coherence`'s separately
    registered `RefinementTowerRefusal`; the two were once one name and are not one thing.

    LEVEL SCOPE (the s65 T3.1 retype): this class covers DECLARED data only — what the caller
    handed in. `_min_cover`'s two non-cover raises used to live here and are `BasisIntegrityError`
    now: a family failing to cover the universe built FROM it is this drawer's own read failing,
    not the caller's kernels being malformed (§7.72's rungs never merge)."""
    code = "BASIS_KERNEL_MISMATCH"


class TagRefusal(AtlasRefusal):
    """A joint behavior/mechanism query was posed without the B/M tag (their §3: a state
    pair can be separated mechanistically but not behaviorally, so an untagged joint
    universe is ill-posed — it silently reports a smaller basis)."""
    code = "BASIS_TAG_MISSING"


class EmptyCarrierRefusal(EmptyPresentationRefusal):
    """The declared carrier is empty. There are no states, hence no pairs to separate, and every
    invariant this drawer reports is vacuously satisfied: the pre-T3 drawer answered an empty
    carrier with `basis=(), bound=0, achieved=0, bound_met=True, recovers={σ: True}` — the
    Thm 3.1 bound and the meet-recovery claim BOTH reported as met on a system with nothing in
    it. A basis of nothing is not a basis; the empty carrier is refused, never scored."""
    code = "BASIS_EMPTY_CARRIER"


class BasisIntegrityError(AtlasIntegrityError):
    """A theorem invariant of THIS drawer's own output failed on well-formed input (§7.75): a
    computed separating basis that does not recover the family meet, a breadth exceeding the
    Thm 3.1/3.2/2.2 bound, an uncoverable U_sigma or U_M residual, or a dominating signature that
    does not realize the meet (Thm 4.2). Not a disposition of the caller's kernels — the set-cover
    read itself came out wrong."""
    code = "BASIS_INTEGRITY"


@dataclass(frozen=True)
class SeparatedPairUniverse:
    carrier: Tuple[Any, ...]
    sigma: str
    meet: Tuple[FrozenSet, ...]                       # blocks of the family meet E_D^sigma
    k: int                                            # |R / E_D^sigma|
    bound: int                                        # k - 1 (the Thm 3.1 breadth bound)
    universe: FrozenSet[FrozenSet]                    # U_sigma: pairs the full family splits
    separated: Dict[Any, FrozenSet[FrozenSet]]        # signature id -> S_I (its pairs in U)


@dataclass(frozen=True)
class BasisResult:
    kind: str                                         # separating | joint_bm | endpoint_relative
    sigma: str
    basis: Tuple[Any, ...]                            # selected signature ids, canonical order
    bound: int                                        # k-1, or k_M-1, or k_M-k_0
    achieved: int                                     # |basis|
    bound_met: bool                                   # achieved <= bound (an INVARIANT)
    private_witnesses: Dict[Any, Tuple]               # signature id -> pairs only it separates
    recovers: Dict[str, bool]                         # coordinate -> basis realizes E_D^coord
    indices: Dict[str, int]                           # named block counts (k / k_B / k_M / k0)
    method: str                                       # exact | greedy


@dataclass(frozen=True)
class CofinalityResult:
    carrier: Tuple[Any, ...]
    meet: Tuple[FrozenSet, ...]                       # blocks of the family meet
    separates_all_pairs: bool                         # meet is the discrete partition
    directed: bool                                    # every pair has a common upper bound
    dominating: Optional[Any]                         # a top signature id, or None
    has_finite_cofinal: bool                          # == (dominating is not None) [Thm 4.3]
    dominating_realizes_meet: Optional[bool]          # E_dominating == meet (Thm 4.2 collapse)


# ---- kernel plumbing (exact; a kernel is an equivalence given as a block partition) --------

def _as_mapping(kernels) -> "Dict[Any, Any]":
    """Accept a mapping {signature id -> partition} or a sequence of partitions (auto-indexed
    0..n-1). Insertion order is the canonical signature order."""
    if isinstance(kernels, Mapping):
        return dict(kernels)
    return {i: part for i, part in enumerate(kernels)}


def _blkid(partition: Iterable, carrier: Tuple[Any, ...]) -> Dict[Any, int]:
    """Validate that `partition` is an equivalence on `carrier` and return elem -> block id
    (ids numbered by first appearance in carrier order). A malformed kernel is a typed
    refusal, never a silently-repaired computation (napkin 20c degenerate-input discipline)."""
    carrier_set = set(carrier)
    if len(carrier_set) != len(carrier):
        raise KernelMismatchRefusal("carrier has duplicate elements")
    elem_block: Dict[Any, frozenset] = {}
    blocks: List[frozenset] = []
    for raw in partition:
        block = frozenset(raw)
        if not block:
            raise KernelMismatchRefusal("empty block in a declared kernel")
        for x in block:
            if x in elem_block:
                raise KernelMismatchRefusal(
                    f"element {x!r} lies in two blocks — not an equivalence")
            elem_block[x] = block
        blocks.append(block)
    if set(elem_block) != carrier_set:
        raise KernelMismatchRefusal(
            "declared kernel blocks do not partition the carrier exactly")
    order: Dict[frozenset, int] = {}
    blkid: Dict[Any, int] = {}
    for x in carrier:
        block = elem_block[x]
        if block not in order:
            order[block] = len(order)
        blkid[x] = order[block]
    return blkid


def _meet(blkid_maps: List[Dict[Any, int]], carrier: Tuple[Any, ...]) -> Dict[Any, int]:
    """The partition meet: x ~ y iff every kernel keeps them together. The EMPTY family gives
    the universal relation (one block) — their §2 convention."""
    order: Dict[Tuple[int, ...], int] = {}
    meet: Dict[Any, int] = {}
    for x in carrier:
        key = tuple(m[x] for m in blkid_maps)
        if key not in order:
            order[key] = len(order)
        meet[x] = order[key]
    return meet


def _blocks(blkid: Dict[Any, int], carrier: Tuple[Any, ...]) -> Tuple[FrozenSet, ...]:
    groups: Dict[int, set] = {}
    for x in carrier:
        groups.setdefault(blkid[x], set()).add(x)
    return tuple(frozenset(groups[i]) for i in sorted(groups))


def _num_blocks(blkid: Dict[Any, int]) -> int:
    return len(set(blkid.values()))


def _refines(fine: Dict[Any, int], coarse: Dict[Any, int], carrier) -> bool:
    """Does `fine` refine `coarse` (every fine block inside one coarse block)?"""
    witness: Dict[int, int] = {}
    for x in carrier:
        f = fine[x]
        if witness.setdefault(f, coarse[x]) != coarse[x]:
            return False
    return True


def _same_partition(a: Dict[Any, int], b: Dict[Any, int], carrier) -> bool:
    return _refines(a, b, carrier) and _refines(b, a, carrier)


def _pairs(carrier: Tuple[Any, ...]) -> List[FrozenSet]:
    return [frozenset((carrier[i], carrier[j]))
            for i in range(len(carrier)) for j in range(i + 1, len(carrier))]


def _pos(carrier: Tuple[Any, ...]) -> Dict[Any, int]:
    return {x: i for i, x in enumerate(carrier)}


def _pair_sort(pos: Dict[Any, int]):
    def key(pair: FrozenSet):
        return tuple(sorted(pos[x] for x in pair))
    return key


def _tagged_sort(pos: Dict[Any, int]):
    def key(item):
        pair, tag = item
        return (0 if tag == "B" else 1, tuple(sorted(pos[x] for x in pair)))
    return key


def _separates(blkid: Dict[Any, int], pair: FrozenSet) -> bool:
    x, y = tuple(pair)
    return blkid[x] != blkid[y]


# ---- set cover (exact minimum for small n, else deterministic greedy) ----------------------

def _uncoverable(universe, sets_by_sig: Dict[Any, set], sig_order: List[Any],
                 method: str) -> BasisIntegrityError:
    """The INTEGRITY halt for a family that does not cover the universe it defined (s65 T3.1).

    CLASSIFICATION (§7.72's ladder; recorded at the guard per §7.82). Not a meta-level refusal:
    the caller's kernels were already validated as equivalences by `_blkid`, and U_sigma is
    CONSTRUCTED from those same kernels as the pairs their meet splits — so every pair in it is
    split by at least one member, and the full family is always a cover. Reaching either raise
    means this drawer's own set-cover read disagrees with the universe it just built, which is the
    instrument reading wrong. Typed as `KernelMismatchRefusal` until T3.1; the identical condition
    in `joint_bm_basis`'s phase-2 residual was already at the integrity rung."""
    covered: set = set()
    for s in sig_order:
        covered |= sets_by_sig[s]
    uncovered = set(universe) - covered
    return BasisIntegrityError(
        "the family covers the universe it DEFINES (their §3: U_sigma is the set of pairs the "
        "full family separates, so the full family is a cover by construction)",
        f"{len(uncovered)} pair(s) of U_sigma are separated by NO signature of the declared "
        f"family of {len(sig_order)} ({method} branch)",
        method=method, uncovered=len(uncovered), signatures=tuple(sig_order))


def _min_cover(universe, sets_by_sig: Dict[Any, set], sig_order: List[Any]):
    """Minimum set cover of `universe` by the S_I sets. Exact (increasing size, lexicographic
    by signature order) when the family is small; deterministic greedy otherwise. A non-cover is
    unreachable by construction and halts at the INTEGRITY rung (see `_uncoverable`)."""
    universe = set(universe)
    if not universe:
        return (), "exact"
    if len(sig_order) <= _EXACT_THRESHOLD:
        for size in range(1, len(sig_order) + 1):
            for combo in combinations(sig_order, size):
                covered: set = set()
                for s in combo:
                    covered |= sets_by_sig[s]
                if universe <= covered:
                    return tuple(combo), "exact"
        raise _uncoverable(universe, sets_by_sig, sig_order, "exact")
    remaining = set(universe)
    chosen: List[Any] = []
    while remaining:
        best, best_gain = None, -1
        for s in sig_order:                      # ties -> earliest in canonical order
            gain = len(sets_by_sig[s] & remaining)
            if gain > best_gain:
                best, best_gain = s, gain
        if best is None or best_gain <= 0:
            raise _uncoverable(universe, sets_by_sig, sig_order, "greedy")
        chosen.append(best)
        remaining -= sets_by_sig[best]
    return tuple(chosen), "greedy"


def _prune(basis: Tuple[Any, ...], sets_by_sig: Dict[Any, set], universe) -> Tuple[Any, ...]:
    """Drop redundant members to an inclusion-minimal basis (their §3: every member of an
    inclusion-minimal basis has a private witness)."""
    universe = set(universe)
    kept = list(basis)
    changed = True
    while changed:
        changed = False
        for s in list(kept):
            covered: set = set()
            for t in kept:
                if t != s:
                    covered |= sets_by_sig[t]
            if universe <= covered:
                kept.remove(s)
                changed = True
    return tuple(kept)


def _private(basis, sets_by_sig: Dict[Any, set], universe, sort_key) -> Dict[Any, Tuple]:
    universe = set(universe)
    priv: Dict[Any, Tuple] = {}
    for s in basis:
        others: set = set()
        for t in basis:
            if t != s:
                others |= sets_by_sig[t]
        own = (sets_by_sig[s] & universe) - others
        priv[s] = tuple(sorted(own, key=sort_key))
    return priv


def _require_state(closure: str) -> None:
    if closure != _STATE_CLOSURE:
        raise ClosureClassRefusal(
            f"basis.py computes STATE closure only; the {closure!r} closure is the drawer's "
            "boundary, not its subject — generator/path, exact-law, and maximal-time closure "
            "are separate finite-basis theorems (SIGNATURE_BASIS_DENSITY §0 four-closure chain)",
            closure=closure, closure_classes=_CLOSURE_CLASSES)


def _require_carrier(carrier: Tuple[Any, ...]) -> None:
    """The empty carrier is refused on every public entry (napkin 20c). The EMPTY SIGNATURE FAMILY
    stays legal — their §2 convention makes it the universal relation — but a carrier with no states
    has no pairs, so bound_met and recovers would both report True off nothing."""
    if not carrier:
        raise EmptyCarrierRefusal(
            "the declared carrier is empty: no states, no pairs to separate, and every reported "
            "invariant (the Thm 3.1 bound, meet recovery) would be vacuously satisfied — a basis "
            "of nothing is refused, never scored (their §2 empty-FAMILY convention is separate "
            "and still legal)")


# ---- the public surface --------------------------------------------------------------------

def basis_universe(kernels, carrier, *, sigma: str = "sigma",
                   closure: str = _STATE_CLOSURE) -> SeparatedPairUniverse:
    """U_sigma and the per-signature separated-pair sets S_I (their §3). U_sigma is the set of
    pairs the FULL family separates (pairs split by the family meet E_D); a subfamily is
    sigma-separating iff its S_I sets cover U_sigma."""
    _require_state(closure)
    carrier = tuple(carrier)
    _require_carrier(carrier)
    mapping = _as_mapping(kernels)
    blkids = {s: _blkid(part, carrier) for s, part in mapping.items()}
    meet = _meet(list(blkids.values()), carrier)
    k = _num_blocks(meet)
    all_pairs = _pairs(carrier)
    universe = frozenset(p for p in all_pairs if _separates(meet, p))
    separated = {
        s: frozenset(p for p in universe if _separates(blkids[s], p))
        for s in mapping
    }
    return SeparatedPairUniverse(
        carrier=carrier, sigma=sigma, meet=_blocks(meet, carrier), k=k,
        bound=max(k - 1, 0), universe=universe, separated=separated)


def minimal_separating(kernels, carrier, sigma: str = "sigma", *,
                       closure: str = _STATE_CLOSURE) -> BasisResult:
    """A minimum sigma-separating subfamily as set cover (their §3 + Thm 3.1). Returns the
    selected signatures, the bound k-1, the achieved size, per-member private witnesses, and
    bound_met (an invariant: s_sigma <= k_sigma - 1 always). An already-universal family has
    the EMPTY basis (their §2 convention), returned typed — never manufactured work."""
    _require_state(closure)
    carrier = tuple(carrier)
    _require_carrier(carrier)
    mapping = _as_mapping(kernels)
    pos = _pos(carrier)
    uni = basis_universe(mapping, carrier, sigma=sigma)
    blkids = {s: _blkid(part, carrier) for s, part in mapping.items()}
    sets_by_sig = {s: set(uni.separated[s]) for s in mapping}
    sig_order = list(mapping.keys())

    basis, method = _min_cover(uni.universe, sets_by_sig, sig_order)
    basis = _prune(basis, sets_by_sig, uni.universe)
    priv = _private(basis, sets_by_sig, uni.universe, _pair_sort(pos))

    achieved = len(basis)
    bound = max(uni.k - 1, 0)
    basis_meet = _meet([blkids[s] for s in basis], carrier)
    family_meet = _meet(list(blkids.values()), carrier)
    recovers = {sigma: _same_partition(basis_meet, family_meet, carrier)}
    require(recovers[sigma], BasisIntegrityError,
            "a separating basis must recover the family meet (their §3)",
            f"the selected basis {basis!r} computes a different meet than the full family",
            basis=basis, basis_meet=_blocks(basis_meet, carrier),
            family_meet=_blocks(family_meet, carrier))
    require(achieved <= bound, BasisIntegrityError,
            "s_sigma <= k_sigma - 1 (Thm 3.1)",
            f"achieved {achieved} exceeds the bound {bound}",
            achieved=achieved, bound=bound, k=uni.k, basis=basis)
    return BasisResult(
        kind="separating", sigma=sigma, basis=basis, bound=bound, achieved=achieved,
        bound_met=achieved <= bound, private_witnesses=priv, recovers=recovers,
        indices={"k": uni.k}, method=method)


def joint_bm_basis(bkernels, mkernels, carrier, *, tagged: bool = True,
                   closure: str = _STATE_CLOSURE) -> BasisResult:
    """A joint behavior/mechanism basis over the TAGGED universe U_BM, built B-THEN-M (their
    Thm 3.2 proof): first a behavioral basis covering U_B, then mechanism signatures covering
    the residual U_M. The phase order is load-bearing — a refine-M-only shortcut recovers E^M
    but not E^B (review NW-5). bound = k_M - 1. An untagged joint query is refused (their §3:
    a pair can be separated mechanistically but not behaviorally)."""
    _require_state(closure)
    if not tagged:
        raise TagRefusal(
            "the joint behavior/mechanism universe must be tagged (U_BM = U_B x {B} | U_M x "
            "{M}); an untagged cover silently reports a smaller basis (their §3)",
            tagged=tagged)
    carrier = tuple(carrier)
    _require_carrier(carrier)
    bmap, mmap = _as_mapping(bkernels), _as_mapping(mkernels)
    if set(bmap) != set(mmap):
        raise KernelMismatchRefusal("behavior and mechanism kernels must share signature ids")
    pos = _pos(carrier)
    bblk = {s: _blkid(bmap[s], carrier) for s in bmap}
    mblk = {s: _blkid(mmap[s], carrier) for s in mmap}
    for s in bmap:                                   # their (2.4): exact mechanism retains behavior
        if not _refines(mblk[s], bblk[s], carrier):
            raise KernelMismatchRefusal(
                f"signature {s!r}: mechanism kernel must refine behavior (E_I^M subset E_I^B)")

    sig_order = list(bmap.keys())
    b_meet = _meet(list(bblk.values()), carrier)
    m_meet = _meet(list(mblk.values()), carrier)
    k_B, k_M = _num_blocks(b_meet), _num_blocks(m_meet)
    u_b = [p for p in _pairs(carrier) if _separates(b_meet, p)]
    u_m = [p for p in _pairs(carrier) if _separates(m_meet, p)]

    # phase 1 — behavior first
    b_sets = {s: set(p for p in u_b if _separates(bblk[s], p)) for s in bmap}
    basis_b, _ = _min_cover(u_b, b_sets, sig_order)
    basis_b = _prune(basis_b, b_sets, u_b)
    selected = list(basis_b)

    # phase 2 — mechanism residual, each addition strictly refines (<= k_M - k_B additions)
    m_sets = {s: set(p for p in u_m if _separates(mblk[s], p)) for s in bmap}
    covered_m: set = set()
    for s in selected:
        covered_m |= m_sets[s]
    remaining_m = set(u_m) - covered_m
    while remaining_m:
        best, best_gain = None, -1
        for s in sig_order:
            gain = len(m_sets[s] & remaining_m)
            if gain > best_gain:
                best, best_gain = s, gain
        require(best is not None and best_gain > 0, BasisIntegrityError,
                "the residual U_M is coverable by the declared family (Thm 3.2)",
                f"{len(remaining_m)} mechanism pair(s) survive with no signature separating any",
                remaining=len(remaining_m), selected=tuple(selected))
        if best not in selected:
            selected.append(best)
        remaining_m -= m_sets[best]

    basis = tuple(s for s in sig_order if s in selected)
    achieved = len(basis)
    bound = max(k_M - 1, 0)

    # tagged private witnesses + recovery
    tagged_sets = {
        s: {(p, "B") for p in b_sets[s]} | {(p, "M") for p in m_sets[s]}
        for s in bmap
    }
    tagged_universe = {(p, "B") for p in u_b} | {(p, "M") for p in u_m}
    priv = _private(basis, tagged_sets, tagged_universe, _tagged_sort(pos))

    basis_b_meet = _meet([bblk[s] for s in basis], carrier)
    basis_m_meet = _meet([mblk[s] for s in basis], carrier)
    recovers = {
        "B": _same_partition(basis_b_meet, b_meet, carrier),
        "M": _same_partition(basis_m_meet, m_meet, carrier),
    }
    require(recovers["B"] and recovers["M"], BasisIntegrityError,
            "the B-then-M joint basis recovers both E^B and E^M (Thm 3.2)",
            f"recovers={recovers!r} — the phase order did not force the behavior-critical signature",
            basis=basis, recovers=dict(recovers))
    require(achieved <= bound, BasisIntegrityError,
            "s_BM <= k_M - 1 (Thm 3.2)",
            f"achieved {achieved} exceeds the bound {bound}",
            achieved=achieved, bound=bound, k_B=k_B, k_M=k_M, basis=basis)
    return BasisResult(
        kind="joint_bm", sigma="BM", basis=basis, bound=bound, achieved=achieved,
        bound_met=achieved <= bound, private_witnesses=priv, recovers=recovers,
        indices={"k_B": k_B, "k_M": k_M}, method="exact")


def endpoint_relative_basis(probe_kernels, endpoint_kernel, mechanism_kernel, carrier, *,
                            closure: str = _STATE_CLOSURE) -> BasisResult:
    """The endpoint-relative probe basis (CELLULAR Thm 2.2, eq. (2.11)). Refinement starts at
    ker d_P (the mandatory endpoint datum, k_0 blocks), not the universal relation, so only
    pairs merged by d_P but split by the mechanism target E_P^M must be covered by probes.
    bound = k_M - k_0. The declared probes must realize the declared mechanism target."""
    _require_state(closure)
    carrier = tuple(carrier)
    _require_carrier(carrier)
    pos = _pos(carrier)
    mapping = _as_mapping(probe_kernels)
    d0 = _blkid(endpoint_kernel, carrier)
    tgt = _blkid(mechanism_kernel, carrier)
    if not _refines(tgt, d0, carrier):
        raise KernelMismatchRefusal("mechanism target must refine the endpoint datum (E_P^M subset ker d_P)")
    probes = {s: _blkid(part, carrier) for s, part in mapping.items()}

    achieved_target = _meet([d0] + list(probes.values()), carrier)
    if not _same_partition(achieved_target, tgt, carrier):
        raise KernelMismatchRefusal(
            "the declared probes do not realize the mechanism target "
            "(ker d_P meet all probes != E_P^M) — the endpoint bound is ill-posed")

    k0, kM = _num_blocks(d0), _num_blocks(tgt)
    # U: pairs merged by d_P but split by E_P^M (the only pairs a probe must resolve)
    universe = [p for p in _pairs(carrier) if not _separates(d0, p) and _separates(tgt, p)]
    sets_by_sig = {s: set(p for p in universe if _separates(probes[s], p)) for s in mapping}
    sig_order = list(mapping.keys())

    basis, method = _min_cover(universe, sets_by_sig, sig_order)
    basis = _prune(basis, sets_by_sig, universe)
    priv = _private(basis, sets_by_sig, universe, _pair_sort(pos))

    achieved = len(basis)
    bound = max(kM - k0, 0)
    basis_partition = _meet([d0] + [probes[s] for s in basis], carrier)
    recovers = {"M": _same_partition(basis_partition, tgt, carrier)}
    require(recovers["M"], BasisIntegrityError,
            "the endpoint-relative basis realizes E_P^M (CELLULAR Thm 2.2)",
            "ker d_P meet the selected probes is not the declared mechanism target",
            basis=basis, recovers=dict(recovers))
    require(achieved <= bound, BasisIntegrityError,
            "|P_P| <= k_{P,M} - k_{P,0} (Thm 2.2 (2.11))",
            f"achieved {achieved} exceeds the bound {bound}",
            achieved=achieved, bound=bound, k0=k0, kM=kM, basis=basis)
    return BasisResult(
        kind="endpoint_relative", sigma="M", basis=basis, bound=bound, achieved=achieved,
        bound_met=achieved <= bound, private_witnesses=priv, recovers=recovers,
        indices={"k0": k0, "kM": kM}, method=method)


def cofinality_check(kernels, order, carrier, *, closure: str = _STATE_CLOSURE) -> CofinalityResult:
    """The cofinal-vs-separating discriminator (their §4, Thms 4.1-4.3). `order` is the
    declared refinement preorder as (lower, upper) pairs meaning lower <= upper (upper refines
    lower). Reports whether the family separates every pair, whether the preorder is directed,
    and whether it has a DOMINATING signature — finite cofinality <=> a dominating signature
    (Thm 4.3), which then realizes the whole meet (Thm 4.2). Separating does NOT imply
    cofinal (the mod-2^k family)."""
    _require_state(closure)
    carrier = tuple(carrier)
    _require_carrier(carrier)
    mapping = _as_mapping(kernels)
    blkids = {s: _blkid(part, carrier) for s, part in mapping.items()}
    sigs = list(mapping.keys())

    # validate the declared order is a genuine kernel-refinement order (their §4 hypothesis)
    leq = {(s, s) for s in sigs}
    for lo, hi in order:
        if lo not in blkids or hi not in blkids:
            raise KernelMismatchRefusal(f"order pair ({lo!r},{hi!r}) names an unknown signature")
        if not _refines(blkids[hi], blkids[lo], carrier):
            raise KernelMismatchRefusal(
                f"declared order {lo!r} <= {hi!r} is not a kernel refinement (E_hi must subset E_lo)")
        leq.add((lo, hi))
    # reflexive-transitive closure
    changed = True
    while changed:
        changed = False
        for a, b in list(leq):
            for c, d in list(leq):
                if b == c and (a, d) not in leq:
                    leq.add((a, d))
                    changed = True

    meet = _meet(list(blkids.values()), carrier)
    separates_all = _num_blocks(meet) == len(carrier)

    def upper_bounds(x, y):
        return [z for z in sigs if (x, z) in leq and (y, z) in leq]

    directed = all(upper_bounds(x, y) for x in sigs for y in sigs)
    dominating = next((z for z in sigs if all((x, z) in leq for x in sigs)), None)
    realizes = None
    if dominating is not None:
        realizes = _same_partition(blkids[dominating], meet, carrier)
        require(realizes, BasisIntegrityError,
                "a dominating signature realizes the whole meet (Thm 4.2)",
                f"signature {dominating!r} dominates the declared order but E_dom != the meet",
                dominating=dominating, meet=_blocks(meet, carrier))
    return CofinalityResult(
        carrier=carrier, meet=_blocks(meet, carrier), separates_all_pairs=separates_all,
        directed=directed, dominating=dominating, has_finite_cofinal=dominating is not None,
        dominating_realizes_meet=realizes)

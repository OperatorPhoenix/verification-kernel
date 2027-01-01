"""atlas/crystallize.py — the crystallization operator on declared finite systems
(the s50 review-by-instantiation of the Codex WIP `MECHANISM_CRYSTALLIZATION_OPERATOR.md`,
ATLAS-SCRATCHPAD; recorded as the WALL_AUDIT_S50 §5b candidate A4 vocabulary. The math is
the classical future-refinement fixed point — Myhill–Nerode/bisimulation partition
refinement — generalized with current-state labels, behavioral transition labels, and an
optional MECHANISM label refining behavior).

The operator (their §2, implemented verbatim):

    signature_h(x) = ( c(x), ( b(x,a), block_h(delta(x,a)) )_{a in A} )
    E_{h+1} = equality of signatures;  iterate to the fixed point E_*.

  Q_B = X_R / E_*            the minimal predictive state (coarsest future-sufficient)
  Q_M = X_R / E_*^M          the mechanism-bearing refinement (b replaced by (b, mech));
                             E_*^M ⊆ E_*^B and the surjection pi: Q_M -> Q_B are ASSERTED
                             as runtime invariants (their §4 theorem, enforced not assumed)
  d(x,y)                     the separation depth (their §3 backward recursion) with a
                             canonical shortest distinguishing witness word
  the quotient tables        block -> a -> (b label, block) — the library skeleton
  separation=False           the QUOTIENT ONLY (sep_depth/witness typed None, never {}). The
                             fixed point is linear in the carrier; the pair product is the
                             Θ(n²) one, and it alone sets this operator's carrier ceiling.
                             Measured law and the ruling that added it: crystallize()'s own
                             docstring below (s70 J3, freeze 57ddb4c).

DOMAIN DISCIPLINE (their §1, enforced): the transition law must be TOTAL on the reachable
set — a partial delta raises a typed refusal; totalize with DISTINCT terminal outcomes
(STOP/REFUSAL/...), never a silent self-loop (the self-loop impostor is a gate RED).
CHALLENGE CLOSURE is the critical premise: two states merge iff no challenge word in A*
separates them — an under-declared envelope merges states "merely because the continuation
that separates them was never supplied" (their §1.1); the gate plants exactly that hazard.

The finite theorem invariants asserted in-code: monotone refinement (blocks only grow in
number), strict rounds ≤ |X_R| − |X_R/E_0|, and the fixed point's stability. Pure python;
no model, no forward.

THE REGISTER PAYMENT (§7.71: a load-bearing object carries a registered name and consumers
cite the name; s65, at the axis-congruence build). This operator has a THEOREM upstream, and
it is not the Codex WIP alone. In ATLAS-MECHANICS
`developments/AXIS_RELATIVE_LEDGER_QUOTIENTS_AND_CANONICAL_CRYSTALLIZATION.md` (working-tree
sha256 `d96f2799…`, authority WORKING_DRAFT — an advisory citation at a working-tree digest,
not an adopted identifier):

  * the `signature_h` fixed point above is that note's (5.3) — the greatest fixed point of Ψ —
    i.e. the UNARY SPECIALIZATION of its Theorem 3.2 contextual core Core_S(E), on the
    deterministic total carrier with the protected depth-zero observation roster o₀ (5.1);
  * the strict-rounds bound asserted in `_refine` is the ONE-SORT case of that note's
    Theorem 4.4 bound (4.19), Σ_s max{|P_s|−1, 0};
  * and the totalize-with-DISTINCT-outcomes discipline below is that note's Definition 2.1
    clause (2.2), exact-domain saturation — at the general grain a partial δ needs no
    totalization at all, because (2.2) admits it with its enumerated domain and splits by
    definedness directly. The self-loop impostor is a DIFFERENT declared signature (its §1.2).

`atlas/axis_congruence.py` WAS the general operator: the two implementations were INDEPENDENT
by design (neither imported the other) and were tied by a gate cell — `_check_axis_congruence.py`
cell 1 ran both on total unary systems and required the partitions to agree exactly. At the s130
cut (2026-09-16, ATLAS-HOME 17c18c41) `axis_congruence.py` left with the CONSTRUCTED-SUBSTRATE line
under the standalone verification-kernel boundary for deterministic partition refinement;
axis-congruence checks remain separable from the crystallization core
function and its checker module under the lead's RULING 2 (audit A11) — read cell by cell, every
cell of that gate ran on the module that left, and a flag with no cell left LEAVES. THE TIE NO
LONGER RUNS: nothing in this tree re-checks this operator against the general one. Both live in
ATLAS-TOOLS at d6144732 and in the c273157 bundle
(consolidation/cards/phase4/NOTE_WHERE_THEY_LIVE.md §2). This module's own gate
`--crystallize-check` is unchanged.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Callable, Dict, FrozenSet, Optional, Tuple

from ..refusal import AtlasRefusal


class PartialTransitionRefusal(AtlasRefusal):
    """delta was partial on the reachable set — totalize with typed terminal outcomes
    (STOP/REFUSAL/...), never silently (their §1: an inadmissible challenge is not an
    ordinary self-loop; note 6's (2.2) is the law behind the convention).

    The META-LEVEL rung (§7.72): the caller's declared system is not a total transition law on
    its reachable set, so nothing was computed and nothing is claimed. Retyped onto the shared
    base at s65 (the T3 residue at the sixth atlas module) — the NAME is unchanged because
    consumers catch it, and it remains a ValueError, so existing `except` clauses are
    unaffected; what is new is the registered `code` and the public `state`/`challenge`
    fields."""
    code = "CRYSTALLIZE_PARTIAL_TRANSITION"


@dataclass(frozen=True)
class CrystalRecord:
    x_r: Tuple[Any, ...]                          # the reachable challenge-closed set
    challenges: Tuple[Any, ...]
    blocks_B: Tuple[FrozenSet, ...]               # Q_B
    rounds_B: int                                 # strict refinement rounds to the fixed point
    blocks_M: Optional[Tuple[FrozenSet, ...]]     # Q_M (None if no mech label declared)
    pi: Optional[Dict[int, int]]                  # M-block index -> B-block index
    quotient_delta: Dict[Tuple[int, Any], int]    # (B-block, a) -> B-block
    quotient_b: Dict[Tuple[int, Any], Any]        # (B-block, a) -> behavioral label
    # the §3 separation product. `None` means NOT COMPUTED (separation=False); it is NOT the
    # same value as an EMPTY MAPPING, which means computed-and-nothing-separated and is a real
    # outcome (the cell-10 join fixture crystallizes to one block and returns exactly that).
    # Returning {} for a skipped computation would be the FM.718 fail-open — a never-run check
    # read as a green one — so the absent case is typed absent and a consumer indexing it
    # raises instead of silently reading "no pair is separated".
    sep_depth: Optional[Dict[Tuple[Any, Any], int]]         # unordered split pair -> d(x,y)
    witness: Optional[Dict[Tuple[Any, Any], Tuple[Any, ...]]]   # pair -> a canonical shortest word


def reachable_closure(x0, challenges, delta):
    """The least reachable challenge-closed set (their §1.1), BFS in declared order."""
    seen = list(x0)
    seen_set = set(seen)
    i = 0
    while i < len(seen):
        x = seen[i]
        for a in challenges:
            try:
                y = delta(x, a)
            except Exception as e:
                raise PartialTransitionRefusal(
                    f"delta({x!r}, {a!r}) failed ({e!r}) — totalize with typed terminal "
                    "outcomes; an inadmissible challenge is not a self-loop",
                    state=x, challenge=a, cause=repr(e)) from e
            if y not in seen_set:
                seen.append(y)
                seen_set.add(y)
        i += 1
    return tuple(seen)


def _refine(x_r, challenges, delta, label_fn, c):
    """The future-refinement fixed point; returns (block index map, blocks, strict rounds)."""
    blk = {}
    sig0 = {x: c(x) for x in x_r}
    classes = {}
    for x in x_r:
        classes.setdefault(sig0[x], []).append(x)
    for i, members in enumerate(classes.values()):
        for x in members:
            blk[x] = i
    n_blocks = len(classes)
    n0 = n_blocks
    rounds = 0
    while True:
        sigs = {}
        for x in x_r:
            sig = (c(x), tuple((label_fn(x, a), blk[delta(x, a)]) for a in challenges))
            sigs.setdefault(sig, []).append(x)
        if len(sigs) == n_blocks:
            break
        if not (len(sigs) > n_blocks):
            raise AssertionError("refinement must only split (theorem 2.2 item 1)")
        n_blocks = len(sigs)
        rounds += 1
        if not (rounds <= len(x_r) - n0):
            raise AssertionError("strict-round bound exceeded (theorem 2.2 item 3)")
        for i, members in enumerate(sigs.values()):
            for x in members:
                blk[x] = i
    order = {}
    for x in x_r:                       # canonical block numbering by first appearance
        if blk[x] not in order:
            order[blk[x]] = len(order)
    blk = {x: order[blk[x]] for x in x_r}
    blocks = [set() for _ in range(len(order))]
    for x in x_r:
        blocks[blk[x]].add(x)
    return blk, tuple(frozenset(s) for s in blocks), rounds


def _separation(x_r, challenges, delta, b, c):
    """d(x, y) + a canonical shortest witness by the §3 backward recursion (iterated
    relaxation on the finite pair set; challenge order fixes the canonical witness)."""
    pairs = [(x, y) for i, x in enumerate(x_r) for y in x_r[i + 1:]]
    d = {}
    wit = {}
    for x, y in pairs:
        if c(x) != c(y):
            d[(x, y)] = 0
            wit[(x, y)] = ()
    changed = True
    while changed:
        changed = False
        for x, y in pairs:
            if d.get((x, y)) == 0:
                continue
            best = None
            best_w = None
            for a in challenges:
                if b(x, a) != b(y, a):
                    cand, cw = 1, (a,)
                else:
                    nx, ny = delta(x, a), delta(y, a)
                    key = (nx, ny) if (nx, ny) in d or (ny, nx) not in d else (ny, nx)
                    sub = d.get(key, d.get((ny, nx)))
                    if sub is None:
                        continue
                    subw = wit.get(key, wit.get((ny, nx), ()))
                    cand, cw = 1 + sub, (a,) + subw
                if best is None or cand < best:
                    best, best_w = cand, cw
            if best is not None and best < d.get((x, y), float("inf")):
                d[(x, y)] = best
                wit[(x, y)] = best_w
                changed = True
    return d, wit


def crystallize(x0, challenges, delta, b, c, mech=None, *, separation=True) -> CrystalRecord:
    """The full operator on a declared finite system: reachable closure -> Q_B (and Q_M if
    a mechanism label is declared, with the §4 containment ASSERTED) -> the separation
    depths/witnesses -> the quotient tables (the library skeleton).

    `separation=False` computes the QUOTIENT ONLY and returns `sep_depth = witness = None`.
    The partition, the rounds, Q_M, pi, and both quotient tables are BIT-IDENTICAL either
    way — the flag gates a separate PRODUCT, never the mathematics (`_check_crystallize`
    cell 11 asserts that identity on every fixture in this gate, including the mech case).

    WHY IT EXISTS (s70, the J3 `Red(P_pref)` derivation lane, page
    `docs/DRAFT_REDP_NERODE_DERIVATION_S70.md` §7, freeze `57ddb4c`). The two products have
    different complexity classes and the caller frequently needs only the first:

      * `_refine` is O(rounds · |x_r| · |A|) — measured 3.69 s / 55.7 MiB at |x_r| = 91,044;
      * `_separation` materializes the FULL unordered pair list before relaxing, so it is
        Θ(|x_r|²) in BOTH time and memory — measured at exactly 341 bytes/pair, i.e.
        1.29 TiB and ~5.4 h at that same |x_r|.

    So the separation product, not the fixed point, is what puts a carrier ceiling of a few
    thousand states on this operator. A consumer that wants the minimal state and not the
    shortest distinguishing words should pass `separation=False` and keep the whole carrier;
    separation depths are usually wanted on the QUOTIENT anyway, which is what the returned
    `quotient_delta`/`quotient_b` tables are for."""
    challenges = tuple(challenges)
    x_r = reachable_closure(tuple(x0), challenges, delta)
    blk_b, blocks_b, rounds_b = _refine(x_r, challenges, delta, b, c)

    blocks_m = None
    pi = None
    if mech is not None:
        def bm(x, a):
            return (b(x, a), mech(x, a))
        blk_m, blocks_m, _ = _refine(x_r, challenges, delta, bm, c)
        pi = {}
        for mi, mblock in enumerate(blocks_m):
            targets = {blk_b[x] for x in mblock}
            if not (len(targets) == 1):
                raise AssertionError("E_*^M must refine E_*^B (their §4) — containment violated")
            pi[mi] = targets.pop()
        if not (set(pi.values()) == set(range(len(blocks_b)))):
            raise AssertionError("pi must be surjective")

    qd, qb = {}, {}
    for bi, block in enumerate(blocks_b):
        rep = next(iter(block))
        for a in challenges:
            qd[(bi, a)] = blk_b[delta(rep, a)]
            qb[(bi, a)] = b(rep, a)
            for x in block:                     # well-definedness of the quotient law
                if not (blk_b[delta(x, a)] == qd[(bi, a)] and b(x, a) == qb[(bi, a)]):
                    raise AssertionError("quotient transition ill-defined — the fixed point is not stable")

    d, wit = _separation(x_r, challenges, delta, b, c) if separation else (None, None)
    return CrystalRecord(x_r=x_r, challenges=challenges, blocks_B=blocks_b,
                         rounds_B=rounds_b, blocks_M=blocks_m, pi=pi,
                         quotient_delta=qd, quotient_b=qb, sep_depth=d, witness=wit)


def brute_force_blocks(x_r, challenges, delta, b, c, horizon):
    """Validation machinery (never the operator): group states by their COMPLETE labeled
    trace tables over all challenge words up to `horizon` (their §2.1 semantics)."""
    def trace(x, w):
        if not w:
            return (c(x),)
        a, rest = w[0], w[1:]
        return (c(x), b(x, a)) + trace(delta(x, a), rest)

    def all_words(h):
        if h == 0:
            yield ()
            return
        for w in all_words(h - 1):
            yield w
        def ext(prefix, k):
            if k == 0:
                yield prefix
                return
            for a in challenges:
                yield from ext(prefix + (a,), k - 1)
        yield from ext((), h)

    words = list(all_words(horizon))
    table = {}
    for x in x_r:
        key = tuple(trace(x, w) for w in words)
        table.setdefault(key, set()).add(x)
    return tuple(frozenset(s) for s in table.values())

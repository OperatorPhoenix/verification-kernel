"""recovered/deciding.py -- DECIDING SETS OVER DECLARED PARTITIONS, THEIR GAUGE, AND PROGRAM AGREEMENT (2026-10-31).

The kernel's owner for FM §24.1 (`docs/FORWARD_MECHANICS.md`, FM.308-310) as typed verdicts, for the gauge family
that makes a deciding-set claim invariant between two exact identities of one margin, for deciding sets over a
DECLARED FUNCTIONAL partition (a declared product of finite factors), and for the agreement of served tables. The gate:
`_check_recovered_deciding.py` (`--recovered-deciding-check`). The proofs: the fan and gauge verdicts at
`mechanics/developments/RECOVERED_COMPUTATION_DECIDING_SETS.md` §2-§3; the product verdicts (BC's lattice is their
k = 2 case) at `mechanics/developments/RECOVERED_COMPUTATION_CORE_PROOFS.md` T7; program agreement at T8.

THE RULE (FM §24.1). A FAN is exact signed contributions c over a component set K at one additive grain; its margin
is M = sum_K c (`Fan.of(..., margin=...)` refuses a declared margin the terms do not sum to). With a tolerance tol >= 0
and N = M - tol > 0, a set S DECIDES iff c(S) >= N; deciding is not upward-closed when negatives exist. The verdicts:
`decides` (or `claim="fails"`), `minimal`, `minimum` (FM.308: the descending positive prefix), `necessary` (every
deciding set contains j: the positive mass outside j falls short -- not "K minus j fails"), `redundant` (j in no
inclusion-minimal deciding set: no swing coalition, an exact branch-and-bound whose witness is emitted),
`degeneracy` (FM.310's nu_*) and `same_family` (two fans over one K, every subset compared).

THE GAUGE. Two exact identities of one margin are two vectors with one sum, and a set's sum is not invariant between
them. At declared frozen controls a residual net is an exact affine chain whose margin expands over chains T as
M = sum_T A(T) (the PATH IDENTITY, `path_dividends`); the direct-write fan and the transported field are the "latest"
and "earliest" SELECTORS of one set of dividends (`PathGame.selector`, its ground set in the declared forward order).
The declared gauge family is the SELECTOPE, every allocation of each A(T) among T's members, over which x(S) ranges
exactly over [L(S), U(S)] (`PathGame.bounds`, L attained by `refuting_selector`): `robust` (L(S) >= N, kind
`selectope-enclosure`), `owned_refutes` (L(S) <= owned(S) < N, with no chain enumerated), `robust_minimum` (an exact
scan of every subset). `CoalitionGame` is the same algebra over unordered member sets.

THE DECLARED PRODUCT OF FINITE FACTORS (track M, lanes BC and FB). `Product` holds f exactly on a declared product
X = V_1 x ... x V_n (k_i >= 2 levels each). At a REFERENCE nu (a base tuple, a product measure, the uniform measure or
any joint distribution on X) the margin at c expands as f(c) = sum_T a_T(nu; c), a_T the Moebius inversion of the owned
values E_nu[f(c_U, Y_{E - U})] (`expansion`: the anchored coefficients at a base tuple, the ANOVA components at the
uniform measure). The factor-grain game (`game`) holds the reference as a member, and robustness over EVERY reference
is decided at the |X| base tuples. The verdicts: `product_sufficient` (kind `subcube-sufficiency`, gauge-free: every
tuple agreeing with c on S serves c's answer; rule SIGN x > 0 or CLOSE x >= M - tol), `product_robust` and
`product_never` (kind `selectope-enclosure`, at one reference or `nu="all"`), the two minima, `product_junta`,
`necessary_factor`, and the identity and scan-consistency checks. `Answers` is a categorical table (sufficiency only);
`product_engine` and `answers_engine` are the exact integer locates (machine integers only under a proved bound), tied
to the Fraction route by `engine_tie`. `Lattice` is BC's Boolean lattice {0,1}^E: the product of two-level factors with
its tuples written as corner bitmasks, read by every product method unchanged; `walsh` and `mobius` read the
datasheet's tables on any two-level product, and BC's names (`sufficient`, `lattice_robust`, `junta`, ...) are the
product verdicts.

CODEX'S DECIDING LEAN AND ITS EXECUTABLE TWINS (track N, lane KL; `RECOVERED_COMPUTATION_N_KERNEL_LEAN.md`). On a
complete finite product, against a strict threshold r (SIGN; CLOSE refused): the uniform cut, its gap and the
four-prompt rectangle witness (`cut_terms`, `cut_identities`, `uniform_cut`, `cut_gap`), the interaction field
(`CutField`), cut separability (`cut_separability`, `separability_engine`, `straddling_anchored`), the coarse grain
(`regroup`, `coarse_identity`), hybrid admission, inclusion-minimal sufficiency with its restored boundary edges, the
recovered summary program (`summary_program`, `program_reproduces`, `program_rule_tie`), and finite transducers,
paths, pullbacks and first hits; `cut_engine` is the exact integer locate, tied to `cut_terms` by `cut_engine_tie`.
Each twin is gated against Codex's exact controls. The Lean is Codex's, on Codex's branches (not in this tree), cited by
commit and declaration: `db8d918640` (`complete_reconstruction`, `lower_iff_all_allocations`,
`robust_iff_point_references`, `sufficient_iff_all_references`), `5492cfe629` (`coarse_interaction`,
`deciding_cover_program`), `a77d488b1d` (`cut_lower_eq`, `grain_ceiling_fixed`, `minimal_iff_witnesses`),
`ad38ebc536` (`minimal_has_restored_boundary`, `boundary_on_admitted_domain`, `uniformCut_eq`,
`exists_compatible_certificate_iff`) and `b3f51434eb` (`uniformCut_sharp`, `all_reference_iff_drop`,
`certificateGap_eq`, `certificateGap_nonneg`, `certificateGap_le_of_modulation`, `sharp_drop_implies_sufficient`; the
localized gap `gap_eq_max_modulation_excess`, `positive_gap_has_rectangle`; the rectangular decomposition
`rectangular_iff_zero_modulation`, `zero_modulation_iff_assembly`; the composition counterexample
`CompositionContractControls.zero_gap_does_not_compose`; `iterate_image`, `path_pullback`, `firstHit_iff`,
`rank_firstHit`, `selected_fullTrace`). `lockstep`, `factors_through` and `Transducer.full_trace` are the executables of
OUR `mechanics/formal/AtlasMechanics/Recovered/Simulation.lean` (`lockstep_trace`, `factors_iff_fiber_constant`,
`no_factor_of_witness`, `fullTrace`).

PROGRAM AGREEMENT (track M, lanes PC and A3). A `Side` is one model's served table on X (`Answers`), its decode map
and a per-member binding ("certified" or "typed"). The correspondence psi is DECLARED BY STRING
(`string_correspondence`; a fitted or merging map is refused). `program_agreement` compares psi o A with B at every
member; `nuisance_count` is PJ's D2 (nu_S, the least Hamming distance from a table to any program of S);
`program_agreement_n` holds the n-way claim, by psi on every ordered pair and by the tables read as strings. Agreement
is equality of served tables on the declared members, not mechanism identity
(`mechanics/corpus/MECHANISM_IDENTITY_CONGRUENCE.md` §0, §11).

Inputs are exact (`certificates.q`: a Python float is refused). BLIND CLASS. A verdict proves its predicates about the
numbers it was handed: that a fan is the net's, that the dividends are the chain's and that the frozen controls are
the realized ones are the caller's bindings. A deciding set at the fan grain is a statement about a sum, never a causal
one (FM.16); the from-weights removal is the paired confirm, a different object (FM §24.3).
"""
from __future__ import annotations

import itertools
from dataclasses import dataclass
from fractions import Fraction
from math import comb, gcd, prod
from typing import Callable, Iterable, Mapping, Sequence

import numpy as np

from .core import Refusal, Verdict, decide, q, qvec

KIND_SET = "deciding-set"
KIND_GAUGE = "selectope-enclosure"
_RULE = "FM.308 closing rule: S decides iff c(S) >= M - tol"


# ---- the fan ----------------------------------------------------------------------------------------------------

@dataclass(frozen=True)
class Fan:
    """Exact signed contributions over named components; `total` is their exact sum (the margin)."""

    names: tuple
    values: tuple

    @staticmethod
    def of(contribs: Mapping, margin=None) -> "Fan":
        names = tuple(str(k) for k in contribs)
        if len(set(names)) != len(names):
            raise Refusal("duplicate-component", "component names must be distinct")
        vals = tuple(q(v) for v in contribs.values())
        f = Fan(names, vals)
        if margin is not None and f.total != q(margin):
            raise Refusal("fan-does-not-close", f"sum {f.total} != declared margin {q(margin)}")
        return f

    @property
    def total(self) -> Fraction:
        return sum(self.values, Fraction(0))

    def as_dict(self) -> dict:
        return dict(zip(self.names, self.values))

    def idx(self, S: Iterable) -> tuple:
        pos = {n: i for i, n in enumerate(self.names)}
        out = []
        for s in S:
            if str(s) not in pos:
                raise Refusal("unknown-component", str(s))
            out.append(pos[str(s)])
        return tuple(sorted(set(out)))

    def value(self, S: Iterable) -> Fraction:
        return sum((self.values[i] for i in self.idx(S)), Fraction(0))

    def positives(self) -> list:
        """(index, value) of the positive entries, descending, stable (lower index first in a tie, as FM.308)."""
        return sorted(((i, v) for i, v in enumerate(self.values) if v > 0), key=lambda iv: (-iv[1], iv[0]))


def _threshold(total: Fraction, tol) -> tuple:
    M = total
    if not M > 0:
        raise Refusal("margin-not-decided", f"M = {M}: orient the pair so the decided margin is positive")
    t = q(tol)
    if t < 0:
        raise Refusal("negative-tolerance", str(t))
    N = M - t
    if not N > 0:
        raise Refusal("threshold-nonpositive", f"tol {t} >= M {M}")
    return M, N


def _names(fan_or_game, idx) -> str:
    return "{" + ", ".join(fan_or_game.names[i] for i in idx) + "}"


# ---- the verdicts on one fan ------------------------------------------------------------------------------------

def decides(fan: Fan, S: Iterable, tol=0, claim: str = "decides", claims: Sequence[tuple] = ()) -> Verdict:
    """c(S) >= N (`claim="decides"`) or c(S) < N (`claim="fails"`). Emits set_sum, margin, threshold, slack, size."""
    M, N = _threshold(fan.total, tol)
    ix = fan.idx(S)
    v = sum((fan.values[i] for i in ix), Fraction(0))
    em = {"set_sum": v, "margin": M, "threshold": N, "slack": v - N, "size": Fraction(len(ix))}
    if claim == "decides":
        base = ("S closes the margin", "slack", ">=", 0)
    elif claim == "fails":
        base = ("S falls short of the margin", "slack", "<", 0)
    else:
        raise Refusal("unknown-claim", claim)
    return decide(KIND_SET, _RULE, em, [base, *claims], notes=f"S = {_names(fan, ix)}")


def minimal(fan: Fan, S: Iterable, tol=0) -> Verdict:
    """S decides and no proper subset does: min_S c > 0 and c(S) - min_S c < N."""
    M, N = _threshold(fan.total, tol)
    ix = fan.idx(S)
    if not ix:
        raise Refusal("empty-set", "the empty set never decides a positive threshold")
    v = sum((fan.values[i] for i in ix), Fraction(0))
    mn = min(fan.values[i] for i in ix)
    em = {"set_sum": v, "threshold": N, "slack": v - N, "min_member": mn, "drop_smallest_slack": v - mn - N}
    return decide(KIND_SET, "inclusion-minimal deciding set", em,
                  [("S closes the margin", "slack", ">=", 0), ("every member positive", "min_member", ">", 0),
                   ("dropping the smallest member falls short", "drop_smallest_slack", "<", 0)],
                  notes=f"S = {_names(fan, ix)}")


def k_star(fan: Fan, tol=0):
    """FM.308's k_* (None when the positive mass falls short) and the descending positive prefix sums."""
    _, N = _threshold(fan.total, tol)
    pre, s = [], Fraction(0)
    for _, v in fan.positives():
        s += v
        pre.append(s)
    k = next((i + 1 for i, p in enumerate(pre) if p >= N), None)
    return k, pre


def minimum(fan: Fan, S: Iterable, tol=0) -> Verdict:
    """FM.308: S decides and the best set of size |S| - 1 (the descending positive prefix) falls short."""
    M, N = _threshold(fan.total, tol)
    ix = fan.idx(S)
    v = sum((fan.values[i] for i in ix), Fraction(0))
    k = len(ix)
    pos = [w for _, w in fan.positives()]
    best = sum(pos[:max(k - 1, 0)], Fraction(0))
    ks, _ = k_star(fan, tol)
    em = {"set_sum": v, "threshold": N, "slack": v - N, "size": Fraction(k),
          "best_smaller_sum": best, "best_smaller_slack": best - N, "k_star": Fraction(ks or 0)}
    return decide(KIND_SET, "FM.308 minimum-cardinality deciding set", em,
                  [("S closes the margin", "slack", ">=", 0),
                   ("every smaller set falls short", "best_smaller_slack", "<", 0)],
                  notes=f"S = {_names(fan, ix)}; no set of size {k - 1} sums above the top-{k - 1} positive prefix")


def necessary(fan: Fan, j, tol=0) -> Verdict:
    """Every deciding set contains j: the largest sum over sets avoiding j (the positives other than j) is < N."""
    M, N = _threshold(fan.total, tol)
    (jx,) = fan.idx([j])
    best = sum((v for i, v in enumerate(fan.values) if i != jx and v > 0), Fraction(0))
    em = {"value": fan.values[jx], "threshold": N, "best_without": best, "best_without_slack": best - N,
          "complement_sum": M - fan.values[jx]}
    return decide(KIND_SET, "necessary component (a veto)", em,
                  [("no set avoiding j closes", "best_without_slack", "<", 0)],
                  notes=f"j = {fan.names[jx]}; 'complement_sum' (K minus j) is emitted for comparison, not decisive")


def swing_witness(fan: Fan, j, tol=0, budget: int = 2_000_000):
    """A coalition T of positives other than j with c(T) < N <= c(T) + c_j, or None after an exhaustive search.
    Returns (T as an index tuple or None, nodes searched). Refuses past `budget` nodes."""
    _, N = _threshold(fan.total, tol)
    (jx,) = fan.idx([j])
    cj = fan.values[jx]
    if cj <= 0:
        return None, 0
    pos = [(i, v) for i, v in fan.positives() if i != jx]
    vals = [v for _, v in pos]
    suffix = [Fraction(0)] * (len(vals) + 1)
    for t in range(len(vals) - 1, -1, -1):
        suffix[t] = suffix[t + 1] + vals[t]
    lo = N - cj
    nodes = 0
    stack = [(0, Fraction(0), ())]
    while stack:
        t, s, chosen = stack.pop()
        nodes += 1
        if nodes > budget:
            raise Refusal("search-budget-exhausted", f"{budget} nodes")
        if s >= N or s + suffix[t] < lo:
            continue
        if s >= lo:
            return tuple(pos[u][0] for u in chosen), nodes
        if t == len(vals):
            continue
        stack.append((t + 1, s, chosen))
        stack.append((t + 1, s + vals[t], chosen + (t,)))
    return None, nodes


def redundant(fan: Fan, j, tol=0, budget: int = 2_000_000) -> Verdict:
    """j belongs to no inclusion-minimal deciding set (never pivotal). Holds iff no swing coalition exists; a found
    coalition is emitted (its sum and its sum with j) and named in the notes."""
    _, N = _threshold(fan.total, tol)
    (jx,) = fan.idx([j])
    T, nodes = swing_witness(fan, j, tol, budget)
    em = {"value": fan.values[jx], "threshold": N, "swing_found": Fraction(0 if T is None else 1),
          "nodes_searched": Fraction(nodes)}
    notes = f"j = {fan.names[jx]}"
    if T is not None:
        s = sum((fan.values[i] for i in T), Fraction(0))
        em.update({"witness_sum": s, "witness_plus_j": s + fan.values[jx]})
        notes += f"; REFUTED by the swing coalition T = {_names(fan, T)}: T falls short, T + j closes"
    return decide(KIND_SET, "redundant component (in no minimal deciding set)", em,
                  [("no swing coalition", "swing_found", "==", 0)], notes=notes)


def degeneracy(fan: Fan, tol=0, cap: int = 10_000_000, claims: Sequence[tuple] = ()) -> Verdict:
    """FM.310: nu_* = #{k_*-subsets of the positives that close}, by an include-first exact branch-and-bound; at
    `cap` the count saturates (`cap_hit` = 1: the statement is nu_* >= cap)."""
    _, N = _threshold(fan.total, tol)
    pos = [v for _, v in fan.positives()]
    pmass = sum(pos, Fraction(0))
    ks, _ = k_star(fan, tol)
    count, hit = 0, False
    if ks is not None:
        m = len(pos)
        pre = [Fraction(0)]
        for v in pos:
            pre.append(pre[-1] + v)
        stack = [(0, ks, Fraction(0))]
        while stack and not hit:
            i, r, s = stack.pop()
            if r == 0:
                if s >= N:
                    count += 1
                    hit = count >= cap
                continue
            if m - i < r or s + (pre[i + r] - pre[i]) < N:
                continue
            if s + (pre[m] - pre[m - r]) >= N:
                count = min(cap, count + comb(m - i, r))
                hit = count >= cap
                continue
            stack.append((i + 1, r, s))
            stack.append((i + 1, r - 1, s + pos[i]))
    em = {"k_star": Fraction(ks or 0), "nu_star": Fraction(count), "cap_hit": Fraction(int(hit)),
          "n_pos": Fraction(len(pos)), "positive_slack": pmass - N}
    return decide(KIND_SET, "FM.310 degeneracy of the deciding corner", em,
                  [("the positives close the margin", "positive_slack", ">=", 0), *claims])


# ---- exhaustive subset arithmetic (common-denominator integers) -------------------------------------------------

def _common(values: Iterable[Fraction]) -> int:
    D = 1
    for v in values:
        d = v.denominator
        if D % d:
            D = D * d // gcd(D, d)
    return D


def _zeta(f: np.ndarray, n: int) -> np.ndarray:
    """Subset-sum (zeta) transform over n bits on an object array of Python ints: g[S] = sum_{T subset S} f[T]."""
    g = f.copy()
    for i in range(n):
        v = g.reshape(-1, 2, 1 << i)
        v[:, 1, :] += v[:, 0, :]
    return g


def _sizes(n: int) -> np.ndarray:
    ar = np.arange(1 << n)
    s = np.zeros(1 << n, dtype=np.int64)
    for i in range(n):
        s += (ar >> i) & 1
    return s


def _check_n(n: int, max_n: int):
    if n > max_n:
        raise Refusal("scan-too-large", f"{n} components: 2^{n} subsets exceeds the declared max_n = {max_n}")


def subset_sums(fan: Fan, D: int) -> np.ndarray:
    n = len(fan.names)
    f = np.zeros(1 << n, dtype=object)
    f[:] = 0
    for i, v in enumerate(fan.values):
        f[1 << i] = int(v * D)
    return _zeta(f, n)


def same_family(fan_a: Fan, fan_b: Fan, tol=0, max_n: int = 20) -> Verdict:
    """Every subset of K decided alike by two fans over the same components (each fan its own threshold). Emits
    the four counts and whether the two top writers agree; holds iff no subset is decided differently."""
    if fan_a.names != fan_b.names:
        raise Refusal("different-ground-sets", "the fans must name the same components in the same order")
    n = len(fan_a.names)
    _check_n(n, max_n)
    _, Na = _threshold(fan_a.total, tol)
    _, Nb = _threshold(fan_b.total, tol)
    D = _common([*fan_a.values, *fan_b.values, Na, Nb])
    da = subset_sums(fan_a, D) >= int(Na * D)
    db = subset_sums(fan_b, D) >= int(Nb * D)
    da, db = da.astype(bool), db.astype(bool)
    both, a_only, b_only = int(np.sum(da & db)), int(np.sum(da & ~db)), int(np.sum(~da & db))
    ta = max(range(n), key=lambda i: fan_a.values[i])
    tb = max(range(n), key=lambda i: fan_b.values[i])
    em = {"subsets": Fraction(1 << n), "both": Fraction(both), "a_only": Fraction(a_only), "b_only": Fraction(b_only),
          "neither": Fraction((1 << n) - both - a_only - b_only), "disagreements": Fraction(a_only + b_only),
          "top_writers_agree": Fraction(int(ta == tb))}
    notes = f"top writers {fan_a.names[ta]} / {fan_b.names[tb]}"
    for name, mask in (("a only", da & ~db), ("b only", ~da & db)):
        w = np.flatnonzero(mask)
        if w.size:
            m = int(w[0])
            notes += f"; first {name}: {_names(fan_a, [i for i in range(n) if m >> i & 1])}"
    return decide(KIND_SET, "same deciding family (every subset compared)", em,
                  [("no subset decided differently", "disagreements", "==", 0)], notes=notes)


# ---- the path game and its selectope ----------------------------------------------------------------------------

@dataclass(frozen=True)
class Component:
    """One component of a declared affine residual chain: `offset` its o_c (None for none) and `pullback` the map
    y -> L_c^T y on covectors (None for an offset-only component, such as an attention bias)."""

    name: str
    offset: object = None
    pullback: Callable | None = None


def path_dividends(sublayers: Sequence[Sequence[Component]], readout, dot: Callable, init=None, kappa=None) -> list:
    """Every chain's dividend A(T) of the chain z <- z + sum_{c in sublayer} (L_c z + o_c), read by `readout` (a
    covector at the final state). `init` = (name, z_0); `kappa` = (name, value), the readout constant. A chain's
    covector is pulled back once per member (latest first); each state emits its dividend against every earlier
    source and against z_0. Returns [(members in forward order, value)]. The arithmetic is the caller's (`dot` and
    the pullbacks): exact on Fractions, float64 on arrays."""
    out = []

    def rec(j, w, tail):
        for i in range(j, -1, -1):
            for c in sublayers[i]:
                if c.offset is not None:
                    out.append(((c.name,) + tail, dot(w, c.offset)))
                if c.pullback is not None:
                    rec(i - 1, c.pullback(w), (c.name,) + tail)
        if init is not None:
            out.append(((init[0],) + tail, dot(w, init[1])))

    rec(len(sublayers) - 1, readout, ())
    if kappa is not None:
        out.append(((kappa[0],), kappa[1]))
    return out


@dataclass(frozen=True)
class PathGame:
    """Dividends A(T) over a ground set in declared forward order, keyed by bitmask (bit i = names[i])."""

    names: tuple
    dividends: Mapping

    @staticmethod
    def of(names: Sequence, chains: Iterable) -> "PathGame":
        names = tuple(str(n) for n in names)
        pos = {n: i for i, n in enumerate(names)}
        if len(pos) != len(names):
            raise Refusal("duplicate-component", "component names must be distinct")
        div = {}
        for members, value in chains:
            ix = []
            for m in members:
                if str(m) not in pos:
                    raise Refusal("unknown-component", str(m))
                ix.append(pos[str(m)])
            if not ix:
                raise Refusal("empty-chain", "a dividend needs at least one member")
            if any(a >= b for a, b in zip(ix, ix[1:])):
                raise Refusal("chain-not-ordered", f"{members}: members must follow the declared forward order")
            mask = sum(1 << i for i in ix)
            div[mask] = div.get(mask, Fraction(0)) + q(value)
        return PathGame(names, div)

    @property
    def total(self) -> Fraction:
        return sum(self.dividends.values(), Fraction(0))

    def mask(self, S: Iterable) -> int:
        pos = {n: i for i, n in enumerate(self.names)}
        m = 0
        for s in S:
            if str(s) not in pos:
                raise Refusal("unknown-component", str(s))
            m |= 1 << pos[str(s)]
        return m

    def selector(self, choose) -> Fan:
        """The allocation giving each dividend wholly to one member: 'earliest', 'latest', or a callable
        (member names in forward order) -> one of them."""
        acc = [Fraction(0)] * len(self.names)
        for mask, v in self.dividends.items():
            ix = [i for i in range(len(self.names)) if mask >> i & 1]
            if choose == "earliest":
                k = ix[0]
            elif choose == "latest":
                k = ix[-1]
            else:
                pick = choose(tuple(self.names[i] for i in ix))
                if pick not in [self.names[i] for i in ix]:
                    raise Refusal("selector-outside-chain", f"{pick} is not a member")
                k = self.names.index(pick)
            acc[k] += v
        return Fan(self.names, tuple(acc))

    def parts(self, S: Iterable) -> dict:
        """owned (T inside S), and the negative and positive mass of the chains S meets but does not own."""
        m = self.mask(S)
        own = neg = pos = Fraction(0)
        for t, v in self.dividends.items():
            if t & m == t:
                own += v
            elif t & m:
                if v < 0:
                    neg += v
                else:
                    pos += v
        return {"owned": own, "mixed_negative": neg, "mixed_positive": pos}

    def bounds(self, S: Iterable) -> tuple:
        p = self.parts(S)
        return p["owned"] + p["mixed_negative"], p["owned"] + p["mixed_positive"]

    def refuting_selector(self, S: Iterable) -> Fan:
        """The vertex attaining L(S): each chain S meets but does not own goes to a member in S when its dividend is
        negative and to a member outside S otherwise; every other chain to its earliest member."""
        m = self.mask(S)
        acc = [Fraction(0)] * len(self.names)
        for t, v in self.dividends.items():
            ix = [i for i in range(len(self.names)) if t >> i & 1]
            if t & m and t & m != t:
                inside = [i for i in ix if m >> i & 1]
                outside = [i for i in ix if not m >> i & 1]
                k = inside[0] if v < 0 else outside[0]
            else:
                k = ix[0]
            acc[k] += v
        return Fan(self.names, tuple(acc))


def robust(game: PathGame, S: Iterable, tol=0) -> Verdict:
    """S decides under every allocation in the selectope: L(S) >= N. Emits owned, the mixed masses, L, U."""
    M, N = _threshold(game.total, tol)
    S = list(S)
    p = game.parts(S)
    lo, hi = p["owned"] + p["mixed_negative"], p["owned"] + p["mixed_positive"]
    em = {**p, "lower": lo, "upper": hi, "margin": M, "threshold": N, "lower_slack": lo - N, "upper_slack": hi - N,
          "owned_slack": p["owned"] - N}
    return decide(KIND_GAUGE, "selectope lower bound: S decides under every allocation of the path dividends", em,
                  [("L(S) closes the margin", "lower_slack", ">=", 0)],
                  notes=f"S = {{{', '.join(map(str, S))}}}; L and U are attained at selectors (refuting_selector)")


def owned_refutes(owned, total, tol=0) -> Verdict:
    """L(S) <= owned(S) (every mixed chain's min(0, A) is <= 0), so owned(S) < N refutes S's gauge-robustness: the
    selector giving every chain S does not wholly own to a member outside S allocates S exactly owned(S). `owned` is
    the caller's frozen-control forward with only S active (equal to sum_{T subset S} A(T); gated on a planted
    chain) -- the route when the chains are too many to enumerate."""
    M, N = _threshold(q(total), tol)
    o = q(owned)
    em = {"owned": o, "margin": M, "threshold": N, "owned_slack": o - N}
    return decide(KIND_GAUGE, "L(S) <= owned(S) < N: S is not gauge-robust", em,
                  [("owned(S) falls short", "owned_slack", "<", 0)])


def scan(game: PathGame, tol=0, max_n: int = 20) -> dict:
    """Exact L, U and owned over every subset (object arrays of integers over the common denominator D), with the
    integer threshold; the locate behind `robust_minimum` and the families. Index = bitmask."""
    n = len(game.names)
    _check_n(n, max_n)
    M, N = _threshold(game.total, tol)
    D = _common([*game.dividends.values(), N])
    a = np.zeros(1 << n, dtype=object)
    a[:] = 0
    for t, v in game.dividends.items():
        a[t] = int(v * D)
    neg = np.where(a < 0, a, 0).astype(object)
    pos = np.where(a > 0, a, 0).astype(object)
    za, zn, zp = _zeta(a, n), _zeta(neg, n), _zeta(pos, n)
    tn, tp = int(neg.sum()), int(pos.sum())
    lower = za + tn - zn - zn[::-1]
    upper = za + tp - zp - zp[::-1]
    return {"n": n, "D": D, "N": int(N * D), "lower": lower, "upper": upper, "owned": za, "sizes": _sizes(n)}


def robust_minimum(game: PathGame, tol=0, max_n: int = 20, sc: dict | None = None) -> tuple:
    """The least k for which some set of size k decides under every allocation. Returns (verdict, the robust sets
    of size k as name tuples). The verdict emits the best L at size k and at size k - 1 (both exact)."""
    sc = sc or scan(game, tol, max_n)
    D, N, lower, sizes = sc["D"], sc["N"], sc["lower"], sc["sizes"]
    ok = (lower >= N).astype(bool)
    k = int(sizes[ok].min())                     # L(K) = M >= N, so some set is robust
    best_k = max(lower[sizes == k])
    best_below = max(lower[sizes == k - 1]) if k >= 1 else None
    em = {"k_robust": Fraction(k), "best_lower_at_k": Fraction(best_k, D),
          "best_lower_at_k_minus_1": Fraction(best_below, D) if best_below is not None else Fraction(0),
          "threshold": Fraction(N, D), "robust_sets_at_k": Fraction(int(np.sum(ok & (sizes == k)))),
          "robust_sets_all": Fraction(int(np.sum(ok)))}
    em["slack_at_k"] = em["best_lower_at_k"] - em["threshold"]
    em["slack_below"] = em["best_lower_at_k_minus_1"] - em["threshold"]
    claims = [("a set of size k is robust", "slack_at_k", ">=", 0)]
    if k >= 1:
        claims.append(("no set of size k - 1 is robust", "slack_below", "<", 0))
    sets = [tuple(game.names[i] for i in range(sc["n"]) if m >> i & 1)
            for m in np.flatnonzero(ok & (sizes == k))]
    v = decide(KIND_GAUGE, "minimum cardinality of a gauge-robust deciding set (exact scan of every subset)", em, claims)
    return v, sets


def selector_family(game: PathGame, fan: Fan, sc: dict) -> dict:
    """Over every subset: the counts deciding under `fan` (an allocation of `game`), robustly, and under no
    allocation, with the consistency counts that must be zero (robust but not deciding under the fan; deciding under
    the fan but U < N)."""
    D, N = sc["D"], sc["N"]
    if fan.names != game.names:
        raise Refusal("different-ground-sets", "the fan must be over the game's components")
    ss = subset_sums(fan, D) >= N
    ss = ss.astype(bool)
    rob = (sc["lower"] >= N).astype(bool)
    pos = (sc["upper"] >= N).astype(bool)
    return {"deciding": int(ss.sum()), "robust": int(rob.sum()), "possible": int(pos.sum()),
            "robust_not_deciding": int(np.sum(rob & ~ss)), "deciding_impossible": int(np.sum(ss & ~pos))}


# ---- the factor-set algebra: subsets, Moebius and zeta over bitmasks, the coalition game -----------------------------

KIND_SUFF = "subcube-sufficiency"
REF = "ref"


def _pop(m: int) -> int:
    return bin(m).count("1")


def _subsets_of(T: int):
    """Every subset of the bitmask T (T itself first, the empty set last)."""
    V = T
    while True:
        yield V
        if V == 0:
            return
        V = (V - 1) & T


def _mobius_inplace(a: list, n: int) -> list:
    """a[T] <- sum_{U subset T} (-1)^{|T - U|} a[U], in place, over n bits."""
    for i in range(n):
        bit = 1 << i
        for m in range(1 << n):
            if m & bit:
                a[m] -= a[m ^ bit]
    return a


def _zeta_inplace(a: list, n: int) -> list:
    """a[S] <- sum_{T subset S} a[T], in place, over n bits."""
    for i in range(n):
        bit = 1 << i
        for m in range(1 << n):
            if m & bit:
                a[m] += a[m ^ bit]
    return a


@dataclass(frozen=True)
class CoalitionGame(PathGame):
    """The selectope algebra of `PathGame` over UNORDERED member sets: each dividend is keyed by the bitmask of its
    members and may be allocated among them in any proportion. `parts`, `bounds`, `refuting_selector` and
    `selector(callable)` are `PathGame`'s; with no member order, 'earliest' and 'latest' mean lowest and highest index
    only. The deciding page's Theorem 2 (x(S) ranges exactly over [L(S), U(S)]) uses no order and holds as it stands."""

    @staticmethod
    def of(names: Sequence, coalitions: Iterable) -> "CoalitionGame":
        names = tuple(str(n) for n in names)
        pos = {n: i for i, n in enumerate(names)}
        if len(pos) != len(names):
            raise Refusal("duplicate-component", "component names must be distinct")
        div = {}
        for members, value in coalitions:
            ix = set()
            for m in members:
                if str(m) not in pos:
                    raise Refusal("unknown-component", str(m))
                ix.add(pos[str(m)])
            if not ix:
                raise Refusal("empty-chain", "a dividend needs at least one member")
            mask = sum(1 << i for i in ix)
            div[mask] = div.get(mask, Fraction(0)) + q(value)
        return CoalitionGame(names, div)

    def equal_split(self) -> Fan:
        """The allocation splitting each dividend equally among its members (one point of the selectope)."""
        acc = [Fraction(0)] * len(self.names)
        for mask, v in self.dividends.items():
            ix = [i for i in range(len(self.names)) if mask >> i & 1]
            for k in ix:
                acc[k] += v / len(ix)
        return Fan(self.names, tuple(acc))


def _decision_rule(M: Fraction, rule: str, tol=0) -> tuple:
    """(threshold, op holding when S decides, op holding when it fails). "close": FM section 24.1 at the declared tol,
    x >= N = M - tol. "sign": x > 0, the served answer carried -- the closing rule at every N in (0, the least positive
    compared value], i.e. tol -> M-."""
    if rule == "close":
        _, N = _threshold(M, tol)
        return N, ">=", "<"
    if rule == "sign":
        if not M > 0:
            raise Refusal("margin-not-decided", f"M = {M}")
        return Fraction(0), ">", "<="
    raise Refusal("unknown-rule", str(rule))


def _rule_name(rule: str, tol) -> str:
    return "SIGN: x > 0" if rule == "sign" else f"CLOSE: x >= M - {q(tol)}"


def banked_tie(ours: Mapping, banked: Mapping, theorem: str = "banked table tied exactly") -> Verdict:
    """Coefficient by coefficient, `ours` (exact) against a banked table (exact rational strings). The key sets must
    agree: a coefficient missing on either side is refused (`banked-coefficient-missing`). Emits the count compared,
    the count differing and the largest absolute difference."""
    a, b = set(ours), set(banked)
    if a != b:
        raise Refusal("banked-coefficient-missing", f"only ours: {sorted(a - b)}; only banked: {sorted(b - a)}")
    diffs = [abs(q(ours[k]) - q(banked[k])) for k in sorted(a)]
    em = {"compared": Fraction(len(diffs)), "mismatches": Fraction(sum(1 for d in diffs if d != 0)),
          "max_abs_difference": max(diffs, default=Fraction(0))}
    return decide("exact-identity", theorem, em, [("every coefficient equal", "mismatches", "==", 0),
                                                  ("something compared", "compared", ">", 0)])


# ---- the declared product of finite factors: deciding factor sets (2026-10-31, track M, lane FB) -----------------

_PRODUCT_MAX_FACTORS = 12
_PRODUCT_MAX_TUPLES = 1 << 16
_ANCHORED_MAX_TERMS = 1 << 20
_MACHINE_BOUND = 1 << 63


def _grid_of(factors: Mapping) -> tuple:
    """(names, levels) of a declared product, refused when it is not one."""
    if not isinstance(factors, Mapping) or not factors:
        raise Refusal("product-shape", "declare the factors as a mapping {name: levels}")
    names = tuple(str(f) for f in factors)
    if len(set(names)) != len(names):
        raise Refusal("duplicate-component", "factor names must be distinct")
    if REF in names:
        raise Refusal("duplicate-component", f"'{REF}' names the reference member")
    if len(names) > _PRODUCT_MAX_FACTORS:
        raise Refusal("scan-too-large", f"{len(names)} factors exceeds the declared max_n = {_PRODUCT_MAX_FACTORS}")
    levels = []
    for f, levs in factors.items():
        if isinstance(levs, str) or not isinstance(levs, Sequence):
            raise Refusal("product-shape", f"factor {f}: its levels must be a sequence of labels")
        labs = tuple(str(v) for v in levs)
        if len(labs) < 2:
            raise Refusal("factor-degenerate", f"factor {f} has {len(labs)} level(s); a declared factor varies")
        if len(set(labs)) != len(labs):
            raise Refusal("duplicate-level", f"factor {f}: level labels must be distinct")
        levels.append(labs)
    size = prod(len(v) for v in levels)
    if size > _PRODUCT_MAX_TUPLES:
        raise Refusal("product-too-large", f"{size} tuples exceeds the declared max = {_PRODUCT_MAX_TUPLES}")
    return names, tuple(levels)


class _Grid:
    """The declared product X = V_1 x ... x V_n: `factors` (names) and `levels` (per factor, its labels in declared
    order). A TUPLE is a flat C-order index over the level indices (factor 0 slowest; `Lattice` writes it as the corner
    bitmask instead) or a sequence of level labels; a factor SET is a bitmask over the factors (bit i = factor i)."""

    @property
    def n(self) -> int:
        return len(self.factors)

    @property
    def shape(self) -> tuple:
        return tuple(len(v) for v in self.levels)

    @property
    def size(self) -> int:
        return prod(self.shape)

    def tuple_of(self, i: int) -> tuple:
        out = []
        for k in reversed(self.shape):
            out.append(i % k)
            i //= k
        return tuple(reversed(out))

    def flat(self, idx: Sequence) -> int:
        i = 0
        for x, k in zip(idx, self.shape):
            i = i * k + int(x)
        return i

    def point(self, x) -> int:
        """A tuple from a flat index or a sequence of level labels (one per factor, in factor order)."""
        if isinstance(x, bool):
            raise Refusal("bool-input", repr(x))
        if isinstance(x, (int, np.integer)):
            if not 0 <= int(x) < self.size:
                raise Refusal("product-shape", f"tuple index {x}")
            return int(x)
        if isinstance(x, str) or not isinstance(x, Sequence):
            raise Refusal("product-shape", f"a tuple is a flat index or a sequence of level labels, not {x!r}")
        labs = tuple(str(v) for v in x)
        if len(labs) != self.n:
            raise Refusal("product-shape", f"{len(labs)} labels for {self.n} factors")
        idx = []
        for i, lab in enumerate(labs):
            if lab not in self.levels[i]:
                raise Refusal("unknown-level", f"{self.factors[i]} = {lab!r}")
            idx.append(self.levels[i].index(lab))
        return self.flat(idx)

    def labels_of(self, i: int) -> tuple:
        return tuple(self.levels[f][x] for f, x in enumerate(self.tuple_of(i)))

    def key(self, i: int) -> str:
        return "|".join(self.labels_of(i))

    def mask(self, S: Iterable) -> int:
        pos = {s: i for i, s in enumerate(self.factors)}
        m = 0
        for s in S:
            if str(s) not in pos:
                raise Refusal("unknown-component", str(s))
            m |= 1 << pos[str(s)]
        return m

    def names(self, m: int) -> tuple:
        return tuple(self.factors[i] for i in range(self.n) if m >> i & 1)

    def coalition(self, T: int) -> str:
        return "{" + ",".join(self.names(T)) + "}"

    def mixed(self, c: int, U: int, b: int) -> int:
        """The tuple (c_U, b_{E - U}): c's levels on the factors of U, b's elsewhere."""
        ct, bt = self.tuple_of(c), self.tuple_of(b)
        return self.flat(tuple(ct[i] if U >> i & 1 else bt[i] for i in range(self.n)))

    def subcube(self, c, S_mask: int) -> list:
        """The tuples agreeing with c on the factors of S_mask."""
        ct = self.tuple_of(self.point(c))
        ranges = [[ct[i]] if S_mask >> i & 1 else range(k) for i, k in enumerate(self.shape)]
        return [self.flat(t) for t in itertools.product(*ranges)]

    def vertices(self) -> range:
        return range(self.size)

    def _shell_fill(self, table: Mapping, coerce) -> tuple:
        vals = [None] * self.size
        for x, v in table.items():
            i = self.point(x)
            if vals[i] is not None:
                raise Refusal("product-shape", f"tuple {self.key(i)} given twice")
            vals[i] = coerce(v)
        missing = [i for i, v in enumerate(vals) if v is None]
        if missing:
            raise Refusal("product-incomplete", f"{len(missing)} of {self.size} tuples missing (first {self.key(missing[0])}): "
                                                f"a deciding-set claim over factors needs the full product")
        return tuple(vals)


@dataclass(frozen=True)
class Product(_Grid):
    """A function f on a declared product of finite factors, exact (`values` in flat C-order). `Lattice` is this class
    at two levels per factor with its tuples written as corner bitmasks; `from_lattice` / `to_lattice` convert."""

    factors: tuple
    levels: tuple
    values: tuple

    @staticmethod
    def of(factors: Mapping, table: Mapping) -> "Product":
        names, levels = _grid_of(factors)
        return Product(names, levels, Product(names, levels, ())._shell_fill(table, q))

    @staticmethod
    def from_lattice(lat: Lattice) -> "Product":
        """BC's lattice (tuples in corner order) as the C-order product of its two-level factors."""
        return Product.of(dict(zip(lat.factors, lat.levels)), {lat.labels_of(m): v for m, v in enumerate(lat.values)})

    def to_lattice(self) -> Lattice:
        if any(lv != ("0", "1") for lv in self.levels):
            raise Refusal("product-shape", "only a product of ('0', '1') factors is a Boolean lattice")
        return Lattice.of(self.factors, {"".join(self.labels_of(i)): v for i, v in enumerate(self.values)})

    def lattice_corner(self, m: int) -> int:
        """The tuple of BC's corner bitmask m (two-level products)."""
        return self.flat(tuple((m >> i) & 1 for i in range(self.n)))

    def lattice_mask(self, i: int) -> int:
        return sum(x << k for k, x in enumerate(self.tuple_of(i)))

    def array(self) -> np.ndarray:
        a = np.empty(self.size, dtype=object)
        a[:] = list(self.values)
        return a.reshape(self.shape)

    def reference(self, nu) -> tuple:
        """A reference distribution on X, normalized to ("vertex", b), ("product", per-factor weights) or ("joint",
        ((tuple, weight), ...) with every weight > 0). `nu`: a base tuple (flat index or level labels); "uniform"; n
        per-factor weight sequences (exact, nonnegative, each summing to 1: a product measure); or {"joint": weights}
        with |X| weights in flat order or a mapping {tuple: weight} (a distribution that need not be a product)."""
        if isinstance(nu, str) and nu == "uniform":
            return ("product", tuple(tuple(Fraction(1, k) for _ in range(k)) for k in self.shape))
        if isinstance(nu, Mapping):
            if set(nu) != {"joint"}:
                raise Refusal("reference-shape", "a joint reference is {'joint': weights}")
            w = nu["joint"]
            pairs = ([(self.point(t), q(v)) for t, v in w.items()] if isinstance(w, Mapping)
                     else list(enumerate(qvec(w))))
            if not isinstance(w, Mapping) and len(pairs) != self.size:
                raise Refusal("reference-shape", f"{len(pairs)} weights for {self.size} tuples")
            if len({t for t, _ in pairs}) != len(pairs):
                raise Refusal("reference-shape", "a tuple weighted twice")
            if any(v < 0 for _, v in pairs) or sum((v for _, v in pairs), Fraction(0)) != 1:
                raise Refusal("reference-outside-simplex", "joint weights must be nonnegative and sum to 1")
            return ("joint", tuple((t, v) for t, v in pairs if v != 0))
        if isinstance(nu, (int, np.integer)) and not isinstance(nu, bool):
            return ("vertex", self.point(nu))
        if isinstance(nu, Sequence) and not isinstance(nu, str):
            if len(nu) == self.n and all(isinstance(x, str) for x in nu):
                return ("vertex", self.point(nu))
            if len(nu) != self.n:
                raise Refusal("reference-shape", f"{len(nu)} weight vectors for {self.n} factors")
            ws = []
            for i, w in enumerate(nu):
                if isinstance(w, str) or not isinstance(w, Sequence):
                    raise Refusal("reference-shape", f"factor {self.factors[i]}: a weight vector")
                w = qvec(w)
                if len(w) != self.shape[i]:
                    raise Refusal("reference-shape", f"factor {self.factors[i]}: {len(w)} weights for {self.shape[i]} levels")
                if any(x < 0 for x in w) or sum(w, Fraction(0)) != 1:
                    raise Refusal("reference-outside-simplex", f"factor {self.factors[i]}: {tuple(str(x) for x in w)}")
                ws.append(w)
            return ("product", tuple(ws))
        raise Refusal("reference-shape", repr(nu))

    def joint(self, nu) -> tuple:
        """The reference as ((tuple, weight), ...) over X (a product measure multiplied out)."""
        kind, w = self.reference(nu)
        if kind == "vertex":
            return ((w, Fraction(1)),)
        if kind == "joint":
            return w
        out = []
        for i in range(self.size):
            p = Fraction(1)
            for f, x in enumerate(self.tuple_of(i)):
                p *= w[f][x]
                if p == 0:
                    break
            if p:
                out.append((i, p))
        return tuple(out)

    def owned_values(self, nu, c) -> list:
        """g[U] = E_nu[f(c_U, Y_{E - U})] for every factor set U (index = bitmask): P1's owned values. A base tuple
        reads the table; a product measure contracts each free factor with its weights; a joint reference sums over
        its support."""
        c = self.point(c)
        kind, w = self.reference(nu)
        n = self.n
        if kind == "vertex":
            return [self.values[self.mixed(c, U, w)] for U in range(1 << n)]
        if kind == "joint":
            return [sum((v * self.values[self.mixed(c, U, t)] for t, v in w), Fraction(0)) for U in range(1 << n)]
        A, ct = self.array(), self.tuple_of(c)
        out = []
        for U in range(1 << n):
            sub = A[tuple(ct[i] if U >> i & 1 else slice(None) for i in range(n))]
            for i in reversed([i for i in range(n) if not U >> i & 1]):
                wv = np.empty(len(w[i]), dtype=object)
                wv[:] = list(w[i])
                sub = np.dot(sub, wv)
            out.append(Fraction(sub) if not isinstance(sub, np.ndarray) else Fraction(sub.item()))
        return out

    def expansion(self, nu, c) -> list:
        """a_T(nu; c) for every factor set T (index = bitmask): the Moebius inversion of the owned values (P1)."""
        return _mobius_inplace(list(self.owned_values(nu, c)), self.n)

    def anchored(self, base) -> dict:
        """The anchored (cut) decomposition at the base tuple b by direct mixed differences -- an independent route to
        the expansion at delta_b: {T: {v_T: beta}}, v_T the level indices on T's factors (each v_i != b_i), beta^b_T(v_T)
        = sum_{U subset T} (-1)^{|T - U|} f(v_U, b_{E - U}). f(x) = sum_T beta^b_T(x_T), a term vanishing when x agrees
        with b on a factor of T."""
        b = self.point(base)
        bt, n = self.tuple_of(b), self.n
        terms = prod(2 * k - 1 for k in self.shape)
        if terms > _ANCHORED_MAX_TERMS:
            raise Refusal("scan-too-large", f"the anchored table's {terms} mixed-difference terms exceed {_ANCHORED_MAX_TERMS}")
        out = {}
        for T in range(1 << n):
            facs = [i for i in range(n) if T >> i & 1]
            rows = {}
            for v in itertools.product(*[[x for x in range(self.shape[i]) if x != bt[i]] for i in facs]):
                s = Fraction(0)
                for U in _subsets_of(T):
                    t = list(bt)
                    for i, x in zip(facs, v):
                        if U >> i & 1:
                            t[i] = x
                    s += (-1) ** _pop(T ^ U) * self.values[self.flat(t)]
                rows[v] = s
            out[T] = rows
        return out

    def anova(self) -> dict:
        """The uniform-measure Hoeffding (ANOVA) components {T: object array over T's factors, in factor order}, by
        successive projection f_T = M_T - sum_{U strictly inside T} f_U, M_T the mean of f over the factors outside T --
        an independent route to `expansion("uniform", c)`."""
        A, n = self.array(), self.n
        comps = {}
        for T in sorted(range(1 << n), key=lambda m: (_pop(m), m)):
            out_axes = tuple(i for i in range(n) if not T >> i & 1)
            cnt = prod(self.shape[i] for i in out_axes)
            M = np.asarray(A.sum(axis=out_axes) if out_axes else A.copy(), dtype=object) / cnt
            tf = [i for i in range(n) if T >> i & 1]
            for U, fu in comps.items():
                if U & T == U and U != T:
                    pos = [k for k, i in enumerate(tf) if not U >> i & 1]
                    M = M - (np.expand_dims(fu, tuple(pos)) if pos else fu)
            comps[T] = np.asarray(M, dtype=object)
        return comps

    def anova_at(self, comps: dict, c) -> list:
        """The ANOVA components read at the tuple c, indexed by bitmask."""
        ct = self.tuple_of(self.point(c))
        out = []
        for T in range(1 << self.n):
            idx = tuple(ct[i] for i in range(self.n) if T >> i & 1)
            v = comps[T][idx] if idx else comps[T][()]
            out.append(Fraction(v))
        return out

    def energy(self, comps: dict | None = None) -> dict:
        """{T: the uniform mean of f_T^2} -- for T != {} these sum to the uniform variance of f (orthogonality)."""
        comps = comps if comps is not None else self.anova()
        return {T: Fraction(sum((x * x for x in np.asarray(a, dtype=object).reshape(-1)), Fraction(0)))
                / max(1, np.asarray(a, dtype=object).size) for T, a in comps.items()}

    def oriented(self, c) -> tuple:
        c = self.point(c)
        v = self.values[c]
        if v == 0:
            raise Refusal("margin-not-decided", f"f({self.key(c)}) = 0: a tie serves both; there is no answer")
        return (1 if v > 0 else -1), abs(v)

    def game(self, c, nu) -> CoalitionGame:
        """The factor-grain game at tuple c and reference nu: K = factors + (ref,), ref owning a_empty = E_nu f, every
        other a_T belonging to T's factors; oriented by sigma_c, so the total is |f(c)|. Zero dividends are dropped."""
        s, _ = self.oriented(c)
        a = self.expansion(nu, c)
        ref_bit = 1 << self.n
        return CoalitionGame(self.factors + (REF,), {(T if T else ref_bit): s * v for T, v in enumerate(a) if v != 0})

    def coalition_fan(self, c, nu) -> Fan:
        s, _ = self.oriented(c)
        a = self.expansion(nu, c)
        return Fan(tuple(self.coalition(T) for T in range(1 << self.n)), tuple(s * v for v in a))

    def _two_level(self, what: str):
        if any(k != 2 for k in self.shape):
            raise Refusal("product-shape", f"{what} reads a product of two-level factors (a Boolean lattice)")

    def _held(self, held: Mapping | None) -> tuple:
        """(the held factors' bitmask, their bits) from {factor: 0 or 1}."""
        hm = hb = 0
        for f, bit in (held or {}).items():
            i = self.mask([f]).bit_length() - 1
            if bit not in (0, 1):
                raise Refusal("product-shape", f"held bit {bit!r}")
            hm |= 1 << i
            hb |= bit << i
        return hm, hb

    def mobius(self, base=0) -> list:
        """beta^b_T = sum_{V subset T} (-1)^{|T - V|} f(b with the factors of V flipped), for every factor set T (index
        = bitmask), on a two-level product: the datasheet's Moebius table at the base tuple b in flip coordinates, by
        the direct sum (an independent route to `expansion` at a vertex)."""
        self._two_level("mobius")
        bt = self.tuple_of(self.point(base))
        flip = lambda V: self.flat(tuple(x ^ ((V >> i) & 1) for i, x in enumerate(bt)))
        return [sum(((-1) ** _pop(T ^ V) * self.values[flip(V)] for V in _subsets_of(T)), Fraction(0))
                for T in range(1 << self.n)]

    def walsh(self, held: Mapping | None = None) -> dict:
        """RELIC's Walsh coefficients on a face of a two-level product: alpha_T = the mean over the face's tuples x of
        f(x) (-1)^{|x & T|} (x as the bitmask of its second levels), for T over the free factors. `held` = {factor:
        0 or 1} fixes the rest (None: the whole cube)."""
        self._two_level("walsh")
        hm, hb = self._held(held)
        face = [(m, self.values[x]) for x in self.vertices() for m in (self.lattice_mask(x),) if m & hm == hb]
        return {T: sum(((-1) ** _pop(m & T) * v for m, v in face), Fraction(0)) / len(face)
                for T in _subsets_of(((1 << self.n) - 1) ^ hm)}

    def restrict(self, keep: Mapping) -> "Product":
        """The sub-product keeping, for each named factor, the listed levels (every other factor keeps all of its)."""
        new = {}
        for i, f in enumerate(self.factors):
            if f in keep:
                labs = tuple(str(x) for x in keep[f])
                for lab in labs:
                    if lab not in self.levels[i]:
                        raise Refusal("unknown-level", f"{f} = {lab!r}")
                new[f] = labs
            else:
                new[f] = self.levels[i]
        for f in keep:
            if f not in self.factors:
                raise Refusal("unknown-component", str(f))
        names, levels = _grid_of(new)
        shell = Product(names, levels, ())
        return Product(names, levels, tuple(self.values[self.point(shell.labels_of(i))] for i in range(shell.size)))


@dataclass(frozen=True)
class Lattice(Product):
    """BC's Boolean lattice {0,1}^E of declared switches: the product of two-level factors (levels '0' off, '1' on)
    whose TUPLE is the corner bitmask (bit i = switch i ON) where a `Product` writes C-order. Every product method and
    verdict reads it unchanged. A corner is a bitmask, the datasheet's corner id (one character per switch, switch 0
    first; `label`) or level labels; a reference may also be "centre" (the uniform measure) or a point rho in
    [0, 1]^E (the product measure with weight rho_i on '1'). The integer engines index members in C-order: they take
    `Product.from_lattice(lat)`."""

    @staticmethod
    def of(switches: Sequence, corners: Mapping) -> "Lattice":
        sw = tuple(str(s) for s in switches)
        if len(set(sw)) != len(sw):
            raise Refusal("duplicate-component", "switch names must be distinct")
        names, levels = _grid_of(dict.fromkeys(sw, ("0", "1")))
        shell = Lattice(names, levels, ())
        if len(corners) != shell.size:
            raise Refusal("lattice-shape", f"{len(corners)} corners for {len(sw)} switches (need {shell.size})")
        return Lattice(names, levels, shell._shell_fill(corners, q))

    @property
    def switches(self) -> tuple:
        return self.factors

    def tuple_of(self, i: int) -> tuple:
        return tuple((int(i) >> k) & 1 for k in range(self.n))

    def flat(self, idx: Sequence) -> int:
        return sum(int(x) << k for k, x in enumerate(idx))

    def array(self) -> np.ndarray:
        a = np.empty(self.size, dtype=object)
        a[:] = list(self.values)
        return np.ascontiguousarray(a.reshape(self.shape, order="F"))

    def point(self, x) -> int:
        if isinstance(x, str):
            if len(x) != self.n or set(x) - {"0", "1"}:
                raise Refusal("lattice-shape", f"corner label {x!r}")
            return self.flat(tuple(int(ch) for ch in x))
        return super().point(x)

    corner = point

    def label(self, c) -> str:
        return "".join(self.labels_of(self.point(c)))

    key = label

    def reference(self, nu) -> tuple:
        if isinstance(nu, str):
            return super().reference("uniform" if nu in ("centre", "uniform") else self.point(nu))
        if (isinstance(nu, Sequence) and len(nu) == self.n
                and not any(isinstance(x, (str, Sequence, Mapping)) for x in nu)):
            r = qvec(nu)
            if any(not 0 <= x <= 1 for x in r):
                raise Refusal("reference-outside-cube", f"{tuple(str(x) for x in r)}")
            return super().reference([(1 - x, x) for x in r])
        return super().reference(nu)


@dataclass(frozen=True)
class Answers(_Grid):
    """A CATEGORICAL answer table on a declared product (a served token, a role label): sufficiency only -- with no
    margin there is no expansion and no gauge."""

    factors: tuple
    levels: tuple
    values: tuple

    @staticmethod
    def of(factors: Mapping, table: Mapping) -> "Answers":
        def label(v):
            if v is None or isinstance(v, float):
                raise Refusal("answer-label", f"{v!r}: an answer is a hashable label, not None or a float")
            hash(v)
            return v
        names, levels = _grid_of(factors)
        return Answers(names, levels, Answers(names, levels, ())._shell_fill(table, label))

    @staticmethod
    def signs(P: Product) -> "Answers":
        """The served table of a margin: '+' or '-' at every tuple (a tie refused)."""
        return Answers.of(dict(zip(P.factors, P.levels)),
                          {P.labels_of(i): "+" if P.oriented(i)[0] > 0 else "-" for i in P.vertices()})


def _pset(G: _Grid, S: Iterable, with_ref: bool) -> list:
    G.mask(S)                                                        # refuses an unknown factor
    return [str(s) for s in S] + ([REF] if with_ref else [])


def product_expansion_identity(P: Product, c, nu) -> Verdict:
    """P1 at one tuple and reference: the dividends sum to f(c), and their zeta sum over every U equals E_nu[f(c_U,
    Y_{E-U})] summed over the reference's joint support (an independent route to `owned_values`)."""
    c = P.point(c)
    a = P.expansion(nu, c)
    z = _zeta_inplace(list(a), P.n)
    jt = P.joint(nu)
    worst = Fraction(0)
    for U in range(1 << P.n):
        g = sum((v * P.values[P.mixed(c, U, t)] for t, v in jt), Fraction(0))
        worst = max(worst, abs(z[U] - g))
    s = sum(a, Fraction(0))
    em = {"sum": s, "value": P.values[c], "residual": s - P.values[c], "owned_max_residual": worst,
          "n_coalitions": Fraction(1 << P.n), "reference_support": Fraction(len(jt))}
    return decide("exact-identity", "the reference expansion on a product: sum_T a_T(nu; c) = f(c); owned = E_nu[f(c_S, "
                  "Y_-S)]", em, [("residual zero", "residual", "==", 0), ("every owned value", "owned_max_residual", "==", 0)],
                  notes=f"tuple {P.key(c)}, reference {P.reference(nu)[0]}")


def product_sufficient(table, c, S: Iterable, rule: str = "sign", tol=0) -> Verdict:
    """GAUGE-FREE SUFFICIENCY on a product (P5): every tuple agreeing with c on S gets c's answer. On a `Product` the
    answer is the sign (SIGN) or the closing threshold (CLOSE) and the subcube's least oriented margin is emitted; on
    `Answers` the count of subcube tuples answering otherwise (and a witness) is."""
    c = table.point(c)
    Sm = table.mask(S)
    cube = table.subcube(c, Sm)
    if isinstance(table, Answers):
        a = table.values[c]
        other = [x for x in cube if table.values[x] != a]
        em = {"disagreeing": Fraction(len(other)), "subcube_size": Fraction(len(cube)),
              "witness_tuple": Fraction(other[0] if other else c)}
        return decide(KIND_SUFF, "every tuple agreeing with c on S gets c's answer (a categorical table)", em,
                      [("no subcube tuple answers otherwise", "disagreeing", "==", 0)],
                      notes=f"tuple {table.key(c)}, S = {table.coalition(Sm)}"
                            + (f", first other {table.key(other[0])}" if other else ""))
    s, M = table.oriented(c)
    thr, ok, _ = _decision_rule(M, rule, tol)
    vals = [(s * table.values[x], x) for x in cube]
    lo, w = min(vals)
    em = {"subcube_min": lo, "threshold": thr, "slack": lo - thr, "witness_tuple": Fraction(w),
          "subcube_size": Fraction(len(cube)), "subcube_mean": sum((v for v, _ in vals), Fraction(0)) / len(cube),
          "margin": M}
    return decide(KIND_SUFF, f"every tuple agreeing with c on S serves c's answer ({_rule_name(rule, tol)})", em,
                  [("the subcube clears", "subcube_min", ok, thr)],
                  notes=f"tuple {table.key(c)}, S = {table.coalition(Sm)}, least at {table.key(w)}")


def product_robust(P: Product, c, S: Iterable, nu="all", rule: str = "sign", tol=0, with_ref: bool = True) -> Verdict:
    """S (with the reference member unless `with_ref` is False) decides under every allocation at reference nu, or over
    the whole declared family (`nu="all"`: every reference distribution on X, product or not; by P4 the least L is
    attained at a base tuple, so the |X| bases are scanned and the worst emitted)."""
    c = P.point(c)
    _, M = P.oriented(c)
    thr, ok, _ = _decision_rule(M, rule, tol)
    K = _pset(P, S, with_ref)
    if isinstance(nu, str) and nu == "all":
        lows = [(P.game(c, b).bounds(K)[0], b) for b in P.vertices()]
        lo, wb = min(lows)
        em = {"lower": lo, "threshold": thr, "lower_slack": lo - thr, "worst_base": Fraction(wb),
              "lower_at_uniform": P.game(c, "uniform").bounds(K)[0], "bases_scanned": Fraction(len(lows)), "margin": M}
        th = f"S decides under every reference and every allocation ({_rule_name(rule, tol)}; P4: the base tuples)"
        notes = f"tuple {P.key(c)}, S = {{{', '.join(K)}}}, worst base {P.key(wb)}"
    else:
        g = P.game(c, nu)
        p = g.parts(K)
        lo, hi = p["owned"] + p["mixed_negative"], p["owned"] + p["mixed_positive"]
        em = {**p, "lower": lo, "upper": hi, "threshold": thr, "lower_slack": lo - thr, "margin": M}
        th = f"S decides under every allocation at one reference ({_rule_name(rule, tol)})"
        notes = f"tuple {P.key(c)}, S = {{{', '.join(K)}}}, reference {P.reference(nu)[0]}"
    return decide(KIND_GAUGE, th, em, [("L(S) clears", "lower", ok, thr)], notes=notes)


def product_never(P: Product, c, S: Iterable, nu="all", rule: str = "sign", tol=0, with_ref: bool = True) -> Verdict:
    """S decides under no allocation at reference nu, or at no reference at all (`nu="all"`: the greatest U is
    attained at a base tuple, P4)."""
    c = P.point(c)
    _, M = P.oriented(c)
    thr, _, fail = _decision_rule(M, rule, tol)
    K = _pset(P, S, with_ref)
    if isinstance(nu, str) and nu == "all":
        his = [(P.game(c, b).bounds(K)[1], b) for b in P.vertices()]
        hi, wb = max(his)
        em = {"upper": hi, "threshold": thr, "upper_slack": hi - thr, "best_base": Fraction(wb), "margin": M}
    else:
        lo, hi = P.game(c, nu).bounds(K)
        em = {"lower": lo, "upper": hi, "threshold": thr, "upper_slack": hi - thr, "margin": M}
    return decide(KIND_GAUGE, f"S decides under no allocation ({_rule_name(rule, tol)}; reference {nu if isinstance(nu, str) else 'declared'})",
                  em, [("U(S) falls short", "upper", fail, thr)], notes=f"tuple {P.key(c)}, S = {{{', '.join(K)}}}")


def _suff_value(table, c: int, m: int):
    """The decisive value for the sufficiency of the factor set m at c: the subcube's least oriented margin (a
    `Product`), or the count of its tuples answering otherwise (`Answers`)."""
    cube = table.subcube(c, m)
    if isinstance(table, Answers):
        a = table.values[c]
        return Fraction(sum(1 for x in cube if table.values[x] != a))
    s, _ = table.oriented(c)
    return min(s * table.values[x] for x in cube)


def product_minimum_sufficient(table, c, rule: str = "sign", tol=0) -> tuple:
    """The least |S| that is sufficient at c (upward-closed). Returns (verdict, the sufficient sets of that size as name
    tuples). On a `Product` the verdict emits the best subcube minimum at that size and one size below; on `Answers`
    the fewest disagreeing tuples at that size and one below."""
    c = table.point(c)
    by = {}
    for m in range(1 << table.n):
        by.setdefault(_pop(m), []).append((_suff_value(table, c, m), m))
    if isinstance(table, Answers):
        k = min(sz for sz, rows in by.items() if any(v == 0 for v, _ in rows))
        em = {"k_sufficient": Fraction(k), "fewest_disagreeing_at_k": min(v for v, _ in by[k]),
              "sufficient_sets_at_k": Fraction(sum(1 for v, _ in by[k] if v == 0))}
        claims = [("a set of size k is sufficient", "fewest_disagreeing_at_k", "==", 0)]
        if k >= 1:
            em["fewest_disagreeing_at_k_minus_1"] = min(v for v, _ in by[k - 1])
            claims.append(("no set of size k - 1 is", "fewest_disagreeing_at_k_minus_1", ">", 0))
        sets = [table.names(m) for v, m in by[k] if v == 0]
        return decide(KIND_SUFF, "least cardinality of a sufficient factor set (a categorical table)", em, claims,
                      notes=f"tuple {table.key(c)}"), sets
    s, M = table.oriented(c)
    thr, ok, fail = _decision_rule(M, rule, tol)
    _ok = (lambda v: v > thr) if ok == ">" else (lambda v: v >= thr)
    k = min(sz for sz, rows in by.items() if any(_ok(v) for v, _ in rows))
    em = {"k_sufficient": Fraction(k), "best_at_k": max(v for v, _ in by[k]), "threshold": thr, "margin": M,
          "sufficient_sets_at_k": Fraction(sum(1 for v, _ in by[k] if _ok(v)))}
    claims = [("a set of size k is sufficient", "best_at_k", ok, thr)]
    if k >= 1:
        em["best_at_k_minus_1"] = max(v for v, _ in by[k - 1])
        claims.append(("no set of size k - 1 is", "best_at_k_minus_1", fail, thr))
    sets = [table.names(m) for v, m in by[k] if _ok(v)]
    return decide(KIND_SUFF, f"least cardinality of a sufficient factor set ({_rule_name(rule, tol)})", em, claims,
                  notes=f"tuple {table.key(c)}"), sets


def product_robust_minimum(P: Product, c, rule: str = "sign", tol=0, nu="all") -> tuple:
    """The least |S| for which S + ref decides robustly at reference nu, or over every reference (`nu="all"`: the
    |X| base tuples, P4). Robustness is not upward-closed: the best L at size k and over EVERY smaller size are
    emitted. Returns (verdict, the robust sets of size k as name tuples)."""
    c = P.point(c)
    _, M = P.oriented(c)
    thr, ok, fail = _decision_rule(M, rule, tol)
    _ok = (lambda v: v > thr) if ok == ">" else (lambda v: v >= thr)
    games = [P.game(c, b) for b in P.vertices()] if (isinstance(nu, str) and nu == "all") else [P.game(c, nu)]
    by = {}
    for m in range(1 << P.n):
        K = [*P.names(m), REF]
        by.setdefault(_pop(m), []).append((min(g.bounds(K)[0] for g in games), m))
    k = min(sz for sz, rows in by.items() if any(_ok(v) for v, _ in rows))
    em = {"k_robust": Fraction(k), "best_lower_at_k": max(v for v, _ in by[k]), "threshold": thr, "margin": M,
          "robust_sets_at_k": Fraction(sum(1 for v, _ in by[k] if _ok(v)))}
    claims = [("a set of size k is robust", "best_lower_at_k", ok, thr)]
    if k >= 1:
        em["best_lower_smaller"] = max(v for sz in range(k) for v, _ in by[sz])
        claims.append(("no smaller set is robust", "best_lower_smaller", fail, thr))
    sets = [P.names(m) for v, m in by[k] if _ok(v)]
    return decide(KIND_GAUGE, f"least cardinality of a robust factor set with the reference ({_rule_name(rule, tol)}; "
                  f"reference {'all' if isinstance(nu, str) and nu == 'all' else P.reference(nu)[0]})", em, claims,
                  notes=f"tuple {P.key(c)}"), sets


def product_junta(table, S: Iterable, rule: str = "sign", tol=0) -> Verdict:
    """S is sufficient at EVERY tuple: the served answer is a function of the factors of S alone."""
    Sm = table.mask(S)
    rows = []
    for c in table.vertices():
        v = product_sufficient(table, c, table.names(Sm), rule, tol)
        rows.append((v.holds, c))
    bad = [c for h, c in rows if not h]
    em = {"tuples": Fraction(len(rows)), "sufficient_at": Fraction(len(rows) - len(bad)),
          "first_failing_tuple": Fraction(bad[0] if bad else -1)}
    return decide(KIND_SUFF, f"S is sufficient at every tuple ({'categorical' if isinstance(table, Answers) else _rule_name(rule, tol)})",
                  em, [("sufficient everywhere", "sufficient_at", "==", em["tuples"])],
                  notes=f"S = {table.coalition(Sm)}" + (f", first failing at {table.key(bad[0])}" if bad else ""))


def necessary_factor(table, c, factor, rule: str = "sign", tol=0) -> Verdict:
    """The factor lies in EVERY sufficient set at c (P8): E minus the factor is not sufficient, i.e. some change of
    that factor alone, the others held at c, changes the answer. Emits the flipping level (its index) and the value
    there."""
    c = table.point(c)
    (i,) = [k for k in range(table.n) if table.factors[k] == str(factor)] or [None]
    if i is None:
        raise Refusal("unknown-component", str(factor))
    ct = table.tuple_of(c)
    alts = [table.flat(ct[:i] + (x,) + ct[i + 1:]) for x in range(table.shape[i]) if x != ct[i]]
    if isinstance(table, Answers):
        flips = [x for x in alts if table.values[x] != table.values[c]]
        em = {"flipping_levels": Fraction(len(flips)), "first_flip_tuple": Fraction(flips[0] if flips else -1)}
        claims = [("a single-factor change flips the answer", "flipping_levels", ">", 0)]
    else:
        s, M = table.oriented(c)
        thr, ok, fail = _decision_rule(M, rule, tol)
        _ok = (lambda v: v > thr) if ok == ">" else (lambda v: v >= thr)
        flips = [x for x in alts if not _ok(s * table.values[x])]
        lo = min(s * table.values[x] for x in alts)
        em = {"flipping_levels": Fraction(len(flips)), "least_oriented_value": lo, "threshold": thr,
              "first_flip_tuple": Fraction(flips[0] if flips else -1)}
        claims = [("a single-factor change fails the threshold", "least_oriented_value", fail, thr)]
    return decide(KIND_SUFF, "the factor is in every sufficient set (P8: a single-factor change flips)", em, claims,
                  notes=f"tuple {table.key(c)}, factor {table.factors[i]}")


def product_scan(P: Product, c, references: Sequence = (), base0=0) -> dict:
    """The Fraction-route locate at one tuple (the engine's tie and the theorem checks): for every factor set S and
    both K-sets, L and U at every base tuple, at the uniform measure and at `base0`, the owned values there, the equal
    split at both, the least L and greatest U over the bases with their bases, and the subcube minimum; `references`
    (product or joint) are scanned for P4's check only."""
    c = P.point(c)
    s, M = P.oriented(c)
    n, ref_bit = P.n, 1 << P.n
    b0 = P.point(base0)
    vg = [P.game(c, b) for b in P.vertices()]
    ug = P.game(c, "uniform")
    eq = {"u": ug.equal_split(), "b0": vg[b0].equal_split()}
    inner = [P.game(c, r) for r in references]
    rows = {}
    for m in range(1 << n):
        for with_ref in (False, True):
            K = [*P.names(m)] + ([REF] if with_ref else [])
            km = m | (ref_bit if with_ref else 0)
            bs = [g.bounds(K) for g in vg]
            lo_v = min((x[0], b) for b, x in enumerate(bs))
            hi_v = max((x[1], b) for b, x in enumerate(bs))
            bu = ug.bounds(K)
            row = {"lower_G": lo_v[0], "worst_base": lo_v[1], "upper_G": hi_v[0], "best_base": hi_v[1],
                   "lower_u": bu[0], "upper_u": bu[1], "owned_u": ug.parts(K)["owned"], "equal_u": eq["u"].value(K),
                   "lower_b0": bs[b0][0], "upper_b0": bs[b0][1], "owned_b0": vg[b0].parts(K)["owned"],
                   "equal_b0": eq["b0"].value(K), "lower_by_base": [x[0] for x in bs]}
            if inner:
                ib = [g.bounds(K) for g in inner]
                row["inner_min_lower"] = min(x for x, _ in ib)
                row["inner_max_upper"] = max(y for _, y in ib)
            rows[km] = row
        rows[m | ref_bit]["subcube_min"] = min(s * P.values[x] for x in P.subcube(c, m))
    return {"tuple": c, "sigma": s, "margin": M, "n": n, "ref_bit": ref_bit, "base0": b0, "rows": rows}


def product_scan_consistency(P: Product, sc: dict, rule: str = "sign", tol=0) -> Verdict:
    """The theorem checks a product scan must pass (each count zero): robust over every reference but not sufficient
    (P5); an owned value at base0 that is not the tuple it names (P1); an equal split outside [L, U] (the selectope);
    a scanned reference below the base minimum of L or above the base maximum of U (P4)."""
    thr, ok, _ = _decision_rule(sc["margin"], rule, tol)
    _ok = (lambda v: v > thr) if ok == ">" else (lambda v: v >= thr)
    c, s, rb, b0 = sc["tuple"], sc["sigma"], sc["ref_bit"], sc["base0"]
    bad = {"robust_not_sufficient": 0, "owned_not_the_tuple": 0, "equal_split_outside": 0, "reference_below": 0,
           "reference_above": 0}
    for km, r in sc["rows"].items():
        if km & rb and _ok(r["lower_G"]) and not _ok(r["subcube_min"]):
            bad["robust_not_sufficient"] += 1
        if km & rb and r["owned_b0"] != s * P.values[P.mixed(c, km ^ rb, b0)]:
            bad["owned_not_the_tuple"] += 1
        for t in ("u", "b0"):
            if not r[f"lower_{t}"] <= r[f"equal_{t}"] <= r[f"upper_{t}"]:
                bad["equal_split_outside"] += 1
        if "inner_min_lower" in r:
            bad["reference_below"] += int(r["inner_min_lower"] < r["lower_G"])
            bad["reference_above"] += int(r["inner_max_upper"] > r["upper_G"])
    em = {k: Fraction(v) for k, v in bad.items()}
    em["sets_checked"] = Fraction(len(sc["rows"]))
    return decide(KIND_GAUGE, "product scan consistency (P1, P4, P5, the selectope)", em, [(k, k, "==", 0) for k in bad],
                  notes=f"tuple {P.key(c)}")


# ---- BC's lattice names: each IS the product verdict, read on a `Lattice` (kept for the callers that construct one) --

expansion_identity = product_expansion_identity
sufficient = product_sufficient
minimum_sufficient = product_minimum_sufficient
junta = product_junta
scan_consistency = product_scan_consistency


def lattice_robust(lat, c, S: Iterable, rho="all", rule: str = "sign", tol=0, with_ref: bool = True) -> Verdict:
    return product_robust(lat, c, S, rho, rule, tol, with_ref)


def lattice_never(lat, c, S: Iterable, rho="all", rule: str = "sign", tol=0, with_ref: bool = True) -> Verdict:
    return product_never(lat, c, S, rho, rule, tol, with_ref)


def lattice_robust_minimum(lat, c, rule: str = "sign", tol=0, rho="all") -> tuple:
    return product_robust_minimum(lat, c, rule, tol, rho)


_LATTICE_ROWS = {"lower_0": "lower_b0", "upper_0": "upper_b0", "owned_0": "owned_b0", "equal_0": "equal_b0",
                 "lower_c": "lower_u", "upper_c": "upper_u", "owned_c": "owned_u", "equal_c": "equal_u",
                 "interior_min_lower": "inner_min_lower", "interior_max_upper": "inner_max_upper"}


def lattice_scan(lat, c, interior: Sequence = ()) -> dict:
    """`product_scan` at base 0...0 with the `interior` points as its references, every row's base-0, centre and
    interior values also under BC's names (`_0`, `_c`, `interior_*`)."""
    sc = product_scan(lat, c, references=interior)
    for row in sc["rows"].values():
        row.update({k: row[v] for k, v in _LATTICE_ROWS.items() if v in row})
    return sc


# ---- the exact integer engine ------------------------------------------------------------------------------------

def _np_mobius(a: np.ndarray, n: int) -> np.ndarray:
    """In place over axis 0 (length 2^n, index = bitmask): a[T] <- sum_{U subset T} (-1)^{|T - U|} a[U]."""
    for i in range(n):
        v = a.reshape((1 << (n - i - 1), 2, 1 << i) + a.shape[1:])
        v[:, 1] -= v[:, 0]
    return a


def _np_zeta(a: np.ndarray, n: int) -> np.ndarray:
    """In place over axis 0: a[S] <- sum_{T subset S} a[T]."""
    for i in range(n):
        v = a.reshape((1 << (n - i - 1), 2, 1 << i) + a.shape[1:])
        v[:, 1] += v[:, 0]
    return a


def _np_bounds(F: np.ndarray, a: np.ndarray, n: int) -> tuple:
    """For every factor set S (axis 0), from the owned values F (the zeta of a) and the oriented dividends a: L and U
    of S + ref, and of S alone, by L(S + ref) = F_S + Z-[E] - Z-[E - S] - Z-[S] + N_empty (Z- the zeta of min(0, a);
    U the same with max): the dividends S meets without owning, in four subset sums."""
    Nn, Pp = np.minimum(a, 0), np.maximum(a, 0)
    ZN, ZP = _np_zeta(Nn.copy(), n), _np_zeta(Pp.copy(), n)
    full = (1 << n) - 1
    mixN = ZN[full] - ZN[::-1] - ZN + Nn[0]
    mixP = ZP[full] - ZP[::-1] - ZP + Pp[0]
    own_noref = F - F[0]
    return F + mixN, F + mixP, own_noref + mixN, own_noref + mixP


def _common_scale(values: Sequence) -> int:
    D = 1
    for v in values:
        d = v.denominator
        if D % d:
            D = D * d // gcd(D, d)
    return D


def _int_array(P: Product, D: int, machine: bool) -> np.ndarray:
    if isinstance(P, Lattice):
        raise Refusal("product-shape", "the integer engines index members in C-order: pass Product.from_lattice(lat)")
    a = np.empty(P.size, dtype=np.int64 if machine else object)
    a[:] = [int(v * D) for v in P.values]
    return a.reshape(P.shape)


def product_engine(P: Product, base0=0, corners: Sequence | None = None, force: str | None = None) -> dict:
    """THE EXACT INTEGER LOCATE behind a family: for every member c (or the listed `corners`) and every factor set S --
    the oriented subcube minimum (SUFF), L and U of S + ref and of S over ALL |X| base tuples (min / max, with the
    worst / best base: P4's family verdict), L, U, owned and the equal split at the uniform measure and at `base0`,
    the uniform expansion (the ANOVA components, unoriented), and the bases at which the additive part (the reference
    plus the single-factor dividends) carries the wrong sign. Integers over common scales: values x D (`D` the least
    common denominator); the uniform measure x D x |X|; equal splits further x lcm(1..n). Machine integers (int64) are
    used only under a proved bound -- with B the largest scaled magnitude, every intermediate of the base scan is at
    most (3^n + 1) B (a dividend is a signed sum of 2^|T| values, and the subset sums of the dividends' negative and
    positive parts total at most sum_T 2^|T| B = 3^n B), and of the uniform pass at most (n + 1)(3^n + 1) |X| B
    lcm(1..n) -- below 2^63; Python integers otherwise. `force` = "object" or "int64" overrides the choice (the gate's
    adversary: an unguarded int64 run on a planted product beyond the bound errs). A tied tuple (f = 0) is oriented 0
    and refused as a member; elsewhere it enters as a value."""
    n, size, shape = P.n, P.size, P.shape
    sig = np.array([(v > 0) - (v < 0) for v in P.values], dtype=np.int64)
    D = _common_scale(P.values)
    B = max(abs(int(v * D)) for v in P.values)
    Lc = 1
    for k in range(1, n + 1):
        Lc = Lc * k // gcd(Lc, k)
    vtx_machine = (3 ** n + 1) * B < _MACHINE_BOUND
    uni_machine = (n + 1) * (3 ** n + 1) * size * B * Lc < _MACHINE_BOUND
    if force == "object":
        vtx_machine = uni_machine = False
    elif force == "int64":
        vtx_machine = uni_machine = True
    elif force is not None:
        raise Refusal("engine-force", str(force))
    A = _int_array(P, D, vtx_machine)
    Au = _int_array(P, D, uni_machine)
    dt_v = np.int64 if vtx_machine else object
    dt_u = np.int64 if uni_machine else object
    full = (1 << n) - 1
    sz = np.array([_pop(m) for m in range(1 << n)])
    # -- sufficiency: the oriented subcube minimum, every set, every member ------------------------------------------
    smin = np.empty((1 << n, size), dtype=dt_v)
    smax = np.empty((1 << n, size), dtype=dt_v)
    for S in range(1 << n):
        ax = tuple(i for i in range(n) if not S >> i & 1)
        mn = A.min(axis=ax, keepdims=True) if ax else A
        mx = A.max(axis=ax, keepdims=True) if ax else A
        smin[S] = np.broadcast_to(mn, shape).reshape(-1)
        smax[S] = np.broadcast_to(mx, shape).reshape(-1)
    sub_min = np.where(sig > 0, smin, -smax)
    # -- the uniform measure, every member at once ----------------------------------------------------------------------
    G = np.empty((1 << n, size), dtype=dt_u)
    for U in range(1 << n):
        ax = tuple(i for i in range(n) if not U >> i & 1)
        tot = Au.sum(axis=ax, keepdims=True) if ax else Au
        mult = prod(shape[i] for i in range(n) if U >> i & 1)
        G[U] = (np.broadcast_to(tot, shape) * mult).reshape(-1)
    au = _np_mobius(G.copy(), n)                                      # x D x |X|, unoriented
    Gs, aus = G * sig, au * sig
    Lu, Uu, Lun, Uun = _np_bounds(Gs, aus, n)
    phi = []
    for i in range(n):
        acc = np.zeros(size, dtype=dt_u)
        for T in range(1 << n):
            if T >> i & 1:
                acc = acc + aus[T] * (Lc // _pop(T))
        phi.append(acc)
    eq_u = np.empty((1 << n, size), dtype=dt_u)
    for S in range(1 << n):
        acc = aus[0] * Lc
        for i in range(n):
            if S >> i & 1:
                acc = acc + phi[i]
        eq_u[S] = acc
    main_u = aus[0] + sum(aus[1 << i] for i in range(n))
    # -- every base tuple, member by member -----------------------------------------------------------------------------
    if corners is None:
        cs = [c for c in P.vertices() if sig[c] != 0]
    else:
        cs = [P.point(c) for c in corners]
        for c in cs:
            P.oriented(c)                                              # refuses a tied member
    b0 = P.point(base0)
    C = len(cs)
    out = {k: np.empty((1 << n, C), dtype=dt_v) for k in ("lower_G", "upper_G", "lower_G_noref", "upper_G_noref",
                                                            "lower_b0", "upper_b0", "lower_b0_noref", "upper_b0_noref",
                                                            "owned_b0")}
    out["equal_b0"] = np.empty((1 << n, C), dtype=object)              # x lcm(1..n): Python integers always
    worst = np.empty((1 << n, C), dtype=np.int64)
    best_nr = np.empty((1 << n, C), dtype=np.int64)
    add_wrong = np.empty(C, dtype=np.int64)
    ident_bad = 0
    for j, c in enumerate(cs):
        ct, s = P.tuple_of(c), int(sig[c])
        F = np.empty((1 << n, size), dtype=dt_v)
        for U in range(1 << n):
            sub = A[tuple(ct[i] if U >> i & 1 else slice(None) for i in range(n))]
            if U == full:
                F[U] = s * sub
            else:
                axes = tuple(i for i in range(n) if U >> i & 1)
                F[U] = (s * np.broadcast_to(np.expand_dims(sub, axes) if axes else sub, shape)).reshape(-1)
        a = _np_mobius(F.copy(), n)
        ident_bad += int(np.count_nonzero(a.sum(axis=0) != F[full]))                 # P1 at every base
        L, U, Ln, Un = _np_bounds(F, a, n)
        out["lower_G"][:, j] = L.min(axis=1)
        worst[:, j] = L.argmin(axis=1)
        out["upper_G"][:, j] = U.max(axis=1)
        out["lower_G_noref"][:, j] = Ln.min(axis=1)
        out["upper_G_noref"][:, j] = Un.max(axis=1)
        best_nr[:, j] = Un.argmax(axis=1)
        out["lower_b0"][:, j], out["upper_b0"][:, j] = L[:, b0], U[:, b0]
        out["lower_b0_noref"][:, j], out["upper_b0_noref"][:, j] = Ln[:, b0], Un[:, b0]
        out["owned_b0"][:, j] = F[:, b0]
        col = a[:, b0]
        ph = [sum(int(col[T]) * (Lc // _pop(T)) for T in range(1 << n) if T >> i & 1) for i in range(n)]
        for S in range(1 << n):
            out["equal_b0"][S, j] = int(col[0]) * Lc + sum(ph[i] for i in range(n) if S >> i & 1)
        add = F[0] + sum(F[1 << i] - F[0] for i in range(n))
        add_wrong[j] = int(np.count_nonzero(add <= 0))
    return {"n": n, "size": size, "corners": cs, "corner_index": {c: j for j, c in enumerate(cs)}, "base0": b0,
            "D": D, "D_uniform": D * size, "Lc": Lc,
            "machine_vertex": bool(vtx_machine), "machine_uniform": bool(uni_machine), "sigma": sig,
            "margin": np.array([abs(int(v * D)) for v in P.values], dtype=object), "sizes": sz,
            "subcube_min": sub_min, "worst_base": worst, "best_base_noref": best_nr,
            **out, "lower_u": Lu, "upper_u": Uu, "lower_u_noref": Lun, "upper_u_noref": Uun, "owned_u": Gs,
            "equal_u": eq_u, "anova": au, "main_u": main_u, "additive_wrong_bases": add_wrong,
            "identity_failures": ident_bad}


def answers_engine(A: Answers) -> dict:
    """The categorical locate: for every factor set S and every tuple, whether the subcube's answers are all c's
    (min and max of the label codes over the free factors coincide)."""
    n, shape = A.n, A.shape
    labels = sorted(set(A.values), key=repr)
    code = {v: k for k, v in enumerate(labels)}
    X = np.array([code[v] for v in A.values], dtype=np.int64).reshape(shape)
    suff = np.empty((1 << n, A.size), dtype=bool)
    for S in range(1 << n):
        ax = tuple(i for i in range(n) if not S >> i & 1)
        mn = X.min(axis=ax, keepdims=True) if ax else X
        mx = X.max(axis=ax, keepdims=True) if ax else X
        suff[S] = np.broadcast_to(mn == mx, shape).reshape(-1)
    return {"n": n, "size": A.size, "suff": suff, "labels": labels,
            "sizes": np.array([_pop(m) for m in range(1 << n)])}


def _engine_rule(eng: dict, c: int, rule: str, scale: int = 1) -> tuple:
    """(the threshold as an integer at the engine's scale, the op holding, the op failing) at member c; the engine's
    rules are SIGN and CLOSE at tol = 0. A tied member is refused."""
    if int(eng["sigma"][c]) == 0:
        raise Refusal("margin-not-decided", f"tuple {c}: f = 0, a tie serves both; there is no answer")
    if rule == "sign":
        return 0, ">", "<="
    if rule == "close":
        return int(eng["margin"][c]) * scale, ">=", "<"
    raise Refusal("unknown-rule", str(rule))


_ENGINE_OPS = {">": lambda v, t: v > t, ">=": lambda v, t: v >= t, "<": lambda v, t: v < t, "<=": lambda v, t: v <= t}


def engine_minimum_sufficient(eng: dict, G: _Grid, c, rule: str = "sign") -> tuple:
    """The least sufficient sets at tuple c from an engine (`product_engine` or `answers_engine`), as a verdict over the
    engine's exact integers (the scale D in the theorem)."""
    c = G.point(c)
    sizes = eng["sizes"]
    if "suff" in eng:
        ok = eng["suff"][:, c]
        k = int(sizes[ok].min())
        sets = [G.names(int(m)) for m in np.flatnonzero(ok & (sizes == k))]
        em = {"k_sufficient": Fraction(k), "sufficient_sets_at_k": Fraction(len(sets)),
              "sufficient_below_k": Fraction(int(np.count_nonzero(ok & (sizes < k))))}
        return decide(KIND_SUFF, "least cardinality of a sufficient factor set (a categorical table; engine)", em,
                      [("a set of size k is sufficient", "sufficient_sets_at_k", ">", 0),
                       ("none smaller is", "sufficient_below_k", "==", 0)], notes=f"tuple {G.key(c)}"), sets
    D = eng["D"]
    thr, ok_op, fail_op = _engine_rule(eng, c, rule)
    col = eng["subcube_min"][:, c]
    ok = np.array([_ENGINE_OPS[ok_op](int(v), thr) for v in col])
    k = int(sizes[ok].min())
    em = {"k_sufficient": Fraction(k), "best_at_k": Fraction(int(max(col[sizes == k])), D),
          "threshold": Fraction(thr, D), "sufficient_sets_at_k": Fraction(int(np.count_nonzero(ok & (sizes == k))))}
    claims = [("a set of size k is sufficient", "best_at_k", ok_op, em["threshold"])]
    if k >= 1:
        em["best_at_k_minus_1"] = Fraction(int(max(col[sizes == k - 1])), D)
        claims.append(("no set of size k - 1 is", "best_at_k_minus_1", fail_op, em["threshold"]))
    sets = [G.names(int(m)) for m in np.flatnonzero(ok & (sizes == k))]
    return decide(KIND_SUFF, f"least cardinality of a sufficient factor set ({_rule_name(rule, 0)}; engine, scale {D})",
                  em, claims, notes=f"tuple {G.key(c)}"), sets


def engine_robust_minimum(eng: dict, P: Product, c, rule: str = "sign", where: str = "G") -> tuple:
    """The least robust sets (S + ref) at tuple c from a `product_engine` run, over every reference (`where="G"`: the
    |X| base tuples, P4), at the uniform measure ("u") or at base0 ("b0"); the best L at size k and over every smaller
    size are emitted."""
    c = P.point(c)
    if where == "u":
        col, scale = eng["lower_u"][:, c], P.size
    elif where in ("G", "b0"):
        if c not in eng["corner_index"]:
            raise Refusal("engine-member", f"tuple {P.key(c)} was not among the engine's members")
        col, scale = eng["lower_G" if where == "G" else "lower_b0"][:, eng["corner_index"][c]], 1
    else:
        raise Refusal("unknown-reference", str(where))
    D = eng["D"] * scale
    thr, ok_op, fail_op = _engine_rule(eng, c, rule, scale)
    sizes = eng["sizes"]
    ok = np.array([_ENGINE_OPS[ok_op](int(v), thr) for v in col])
    k = int(sizes[ok].min())
    em = {"k_robust": Fraction(k), "best_lower_at_k": Fraction(int(max(col[sizes == k])), D),
          "threshold": Fraction(thr, D), "robust_sets_at_k": Fraction(int(np.count_nonzero(ok & (sizes == k))))}
    claims = [("a set of size k is robust", "best_lower_at_k", ok_op, em["threshold"])]
    if k >= 1:
        em["best_lower_smaller"] = Fraction(int(max(col[sizes < k])), D)
        claims.append(("no smaller set is robust", "best_lower_smaller", fail_op, em["threshold"]))
    sets = [P.names(int(m)) for m in np.flatnonzero(ok & (sizes == k))]
    return decide(KIND_GAUGE, f"least cardinality of a robust factor set with the reference ({_rule_name(rule, 0)}; "
                  f"{ {'G': 'every reference', 'u': 'the uniform measure', 'b0': 'base0'}[where]}; engine)", em, claims,
                  notes=f"tuple {P.key(c)}"), sets


def engine_junta(eng: dict, G: _Grid, S: Iterable, rule: str = "sign") -> Verdict:
    """S is sufficient at every tuple, from an engine's exact table."""
    m = G.mask(S)
    if "suff" in eng:
        ok = eng["suff"][m]
    else:
        col = eng["subcube_min"][m]
        ok = np.empty(len(col), dtype=bool)
        for c, v in enumerate(col):
            thr, op, _ = _engine_rule(eng, c, rule)
            ok[c] = _ENGINE_OPS[op](int(v), thr)
    bad = np.flatnonzero(~ok)
    em = {"tuples": Fraction(len(ok)), "sufficient_at": Fraction(int(ok.sum())),
          "first_failing_tuple": Fraction(int(bad[0]) if bad.size else -1)}
    return decide(KIND_SUFF, f"S is sufficient at every tuple ({_rule_name(rule, 0) if 'suff' not in eng else 'categorical'}; "
                  "engine)", em, [("sufficient everywhere", "sufficient_at", "==", em["tuples"])],
                  notes=f"S = {G.coalition(m)}" + (f", first failing at {G.key(int(bad[0]))}" if bad.size else ""))


def engine_tie(P: Product, eng: dict, j: int, sc: dict) -> Verdict:
    """The engine's j-th member against the Fraction-route scan at that tuple: every set's subcube minimum, L and U
    over the bases (and the worst base attaining L), at the uniform measure and at base0, the owned values and the
    equal splits, compared exactly (each mismatch count must be zero)."""
    c = eng["corners"][j]
    if sc["tuple"] != c or sc["base0"] != eng["base0"]:
        raise Refusal("engine-tie-shape", "the scan must be at the engine's member and base0")
    D, Du, Lc, rb = eng["D"], eng["D_uniform"], eng["Lc"], 1 << P.n
    fq = lambda x, d: Fraction(int(x), d)
    bad = {k: 0 for k in ("subcube_min", "lower_G", "worst_base_attains", "upper_G", "noref_G", "uniform", "base0",
                          "equal_split")}
    for m in range(1 << P.n):
        r, rn = sc["rows"][m | rb], sc["rows"][m]
        bad["subcube_min"] += int(fq(eng["subcube_min"][m, c], D) != r["subcube_min"])
        bad["lower_G"] += int(fq(eng["lower_G"][m, j], D) != r["lower_G"])
        bad["worst_base_attains"] += int(r["lower_by_base"][int(eng["worst_base"][m, j])] != r["lower_G"])
        bad["upper_G"] += int(fq(eng["upper_G"][m, j], D) != r["upper_G"])
        bad["noref_G"] += int(fq(eng["lower_G_noref"][m, j], D) != rn["lower_G"]) + int(
            fq(eng["upper_G_noref"][m, j], D) != rn["upper_G"])
        bad["uniform"] += sum(int(fq(eng[k][m, c], Du) != r[v]) for k, v in
                              (("lower_u", "lower_u"), ("upper_u", "upper_u"), ("owned_u", "owned_u")))
        bad["uniform"] += sum(int(fq(eng[k][m, c], Du) != rn[v]) for k, v in
                              (("lower_u_noref", "lower_u"), ("upper_u_noref", "upper_u")))
        bad["base0"] += sum(int(fq(eng[k][m, j], D) != r[v]) for k, v in
                            (("lower_b0", "lower_b0"), ("upper_b0", "upper_b0"), ("owned_b0", "owned_b0")))
        bad["base0"] += sum(int(fq(eng[k][m, j], D) != rn[v]) for k, v in
                            (("lower_b0_noref", "lower_b0"), ("upper_b0_noref", "upper_b0")))
        bad["equal_split"] += int(fq(eng["equal_u"][m, c], Du * Lc) != r["equal_u"]) + int(
            fq(eng["equal_b0"][m, j], D * Lc) != r["equal_b0"])
    em = {k: Fraction(v) for k, v in bad.items()}
    em["sets_compared"] = Fraction(1 << P.n)
    return decide("exact-identity", "the exact engine equals the Fraction route at one member (every set)", em,
                  [(k, k, "==", 0) for k in bad], notes=f"tuple {P.key(c)}")


# ---- Codex's deciding Lean: the executable twins (2026-11-01, track N, lane KL) ---------------------------------------

KIND_CEIL = "regrouping-ceiling"
KIND_SEP = "cut-separability"
KIND_PROG = "recovered-program"
KIND_PATH = "finite-path"
_SEP_BRUTE_MAX = 1 << 12


def _as_product(table, c=None):
    """(Product, member) from a `Lattice` (a corner bitmask or label) or a `Product` (a flat index or level labels)."""
    if isinstance(table, Lattice):
        P = Product.from_lattice(table)
        return P, (None if c is None else P.lattice_corner(table.corner(c)))
    if isinstance(table, Product):
        return table, (None if c is None else table.point(c))
    raise Refusal("product-shape", f"a Lattice or a Product, not {type(table).__name__}")


def _strict(r, rule: str = "sign") -> Fraction:
    if rule != "sign":
        raise Refusal("non-strict-threshold", "Codex's ceiling, gap and boundary theorems are stated for a strict "
                                              "threshold f > r; CLOSE (x >= M - tol) is outside them")
    return q(r)


def _sigma(P: Product, c: int, sigma) -> int:
    """The orientation: the served side at c (a tie refused), or a declared +1 / -1 for an unoriented statement."""
    if sigma is None:
        return P.oriented(c)[0]
    if isinstance(sigma, bool) or sigma not in (1, -1):
        raise Refusal("orientation", f"{sigma!r}: declare +1 or -1")
    return sigma


def _cut_axes(P: Product, Sm: int) -> tuple:
    """For the cut S | T: the S axes, the T axes, and for every flat tuple its (u, v) -- the C-order indices of its S
    levels and its T levels."""
    sa = [i for i in range(P.n) if Sm >> i & 1]
    ta = [i for i in range(P.n) if not Sm >> i & 1]
    us, vs = [], []
    for x in P.vertices():
        t = P.tuple_of(x)
        u = v = 0
        for i in sa:
            u = u * P.shape[i] + t[i]
        for i in ta:
            v = v * P.shape[i] + t[i]
        us.append(u)
        vs.append(v)
    return sa, ta, us, vs


def cut_terms(table, c, S: Iterable, sigma=None) -> dict:
    """THE DEFINITION ROUTE for one member c and one retained set S, by direct enumeration of every reference b in X,
    on the oriented statistic s f (s = sigma_c, or declared):
      own(b) = f(c_S, b_T), src(b) = f(b_S, c_T) - f(b) (Codex's sourceDrop d), loc(b) = f(c) - own(b) (localDrop),
      delta(b) = src(b) - loc(b) (the interaction across the cut on the rectangle c, (c_S, b_T), (b_S, c_T), b),
      cutBound_b = min(own(b), f(c) - src(b)) (the two-block regrouping's allocation bound at b, `cut_lower_eq`);
    m = min own, D = max src, C = min_b cutBound_b, and G by three routes (m - C, D - (f(c) - m), and the localized
    max_b [delta(b) - (own(b) - m)]), with every argument attaining an extremum (the lowest flat index in a tie)."""
    P, c = _as_product(table, c)
    s = _sigma(P, c, sigma)
    Sm = P.mask(S)
    Tm = ((1 << P.n) - 1) ^ Sm
    fc = s * P.values[c]
    own = [s * P.values[P.mixed(c, Sm, b)] for b in P.vertices()]
    src = [s * P.values[P.mixed(c, Tm, b)] - s * P.values[b] for b in P.vertices()]
    m = min(own)
    cut = [min(o, fc - d) for o, d in zip(own, src)]
    C = min(cut)
    D = max(src)
    loc = [d - (fc - o) - (o - m) for o, d in zip(own, src)]
    G_loc = max(loc)
    delta = [d - (fc - o) for o, d in zip(own, src)]
    first = lambda xs, v: next(i for i, x in enumerate(xs) if x == v)
    return {"member": c, "sigma": s, "S": Sm, "f_c": fc, "m": m, "m_base": first(own, m), "D": D,
            "D_base": first(src, D), "C": C, "C_base": first(cut, C), "C_sharp": fc - D, "C_parent": min(m, fc - D),
            "G": m - C, "G_eq": D - (fc - m), "G_loc": G_loc, "G_loc_base": first(loc, G_loc),
            "modulation_least": max(delta), "references": len(own)}


def cut_identities(table, c, S: Iterable, r=0, sigma=None, rule: str = "sign") -> Verdict:
    """Codex's theorems at one member and set, every residual exactly zero: C = min(m, f(c) - D) (`uniformCut_eq`) and
    C = f(c) - D (`uniformCut_sharp`, C taken as the minimum over every reference of the cut bound); G = D - (f(c) - m)
    (`certificateGap_eq`) and G >= 0 (`certificateGap_nonneg`); the gap localized, G = max_b [delta(b) - (f(c_S, b_T)
    - m)] (`gap_eq_max_modulation_excess`); G <= max_b delta(b) (`certificateGap_le_of_modulation` at the least
    uniform modulation); C > r implies S sufficient (`sharp_drop_implies_sufficient`)."""
    t = cut_terms(table, c, S, sigma)
    r = _strict(r, rule)
    em = {"f_c": t["f_c"], "completion_min": t["m"], "omitted_drop": t["D"], "ceiling": t["C"],
          "sharp_residual": t["C"] - t["C_sharp"], "parent_residual": t["C"] - t["C_parent"],
          "gap": t["G"], "gap_eq_residual": t["G"] - t["G_eq"], "gap_localized_residual": t["G"] - t["G_loc"],
          "modulation_least": t["modulation_least"], "modulation_slack": t["modulation_least"] - t["G"],
          "implication_violated": Fraction(int(t["C"] > r and not t["m"] > r)), "references": Fraction(t["references"])}
    P, cc = _as_product(table, c)
    return decide("exact-identity", "the uniform cut and its gap: C = min(m, f(c) - D) = f(c) - D; G = D - (f(c) - m) = "
                  "max_b [delta(b) - (own(b) - m)] >= 0; G <= max delta; C > r => sufficient", em,
                  [("uniformCut_eq", "parent_residual", "==", 0), ("uniformCut_sharp", "sharp_residual", "==", 0),
                   ("certificateGap_eq", "gap_eq_residual", "==", 0), ("certificateGap_nonneg", "gap", ">=", 0),
                   ("the gap localized", "gap_localized_residual", "==", 0),
                   ("modulation bounds the gap", "modulation_slack", ">=", 0),
                   ("sharp_drop_implies_sufficient", "implication_violated", "==", 0)],
                  notes=f"member {P.key(cc)}, S = {P.coalition(P.mask(S))}")


def uniform_cut(table, c, S: Iterable, r=0, sigma=None, rule: str = "sign") -> Verdict:
    """THE ALL-REFERENCE REGROUPING CEILING (Codex's `exists_compatible_certificate_iff_drop`): some grouping of the
    factors with preimage S certifies f > r under EVERY reference distribution iff D < f(c) - r, i.e. the uniform cut
    C = f(c) - D clears r. A refusal is a result: no compatible regrouping rescues S at c, whatever its grain. Emits m
    (sufficiency is m > r), D, C, both slacks, the gap and the reference attaining D."""
    t = cut_terms(table, c, S, sigma)
    r = _strict(r, rule)
    P, cc = _as_product(table, c)
    em = {"f_c": t["f_c"], "completion_min": t["m"], "omitted_drop": t["D"], "ceiling": t["C"], "threshold": r,
          "ceiling_slack": t["C"] - r, "drop_slack": t["f_c"] - r - t["D"], "gap": t["G"],
          "sufficient": Fraction(int(t["m"] > r)), "drop_base": Fraction(t["D_base"]), "sigma": Fraction(t["sigma"])}
    return decide(KIND_CEIL, "every reference and every compatible regrouping: C = f(c) - D > r (D < f(c) - r)", em,
                  [("the uniform cut clears", "ceiling", ">", r)],
                  notes=f"member {P.key(cc)}, S = {P.coalition(P.mask(S))}, D attained at reference {P.key(t['D_base'])}")


def cut_gap(table, c, S: Iterable, eps=0, sigma=None) -> tuple:
    """THE CERTIFICATE GAP G = m - C and its FOUR-PROMPT RECTANGLE WITNESS at the reference b* attaining D (where G =
    delta(b*) - (own(b*) - m)): the members c, (c_S, b*_T), (b*_S, c_T) and b*, with their oriented values. The decisive
    predicate is G <= eps (eps = 0: the ceiling is exact, C = m). Returns (verdict, the rectangle as flat indices)."""
    t = cut_terms(table, c, S, sigma)
    P, cc = _as_product(table, c)
    s, Sm = t["sigma"], t["S"]
    Tm = ((1 << P.n) - 1) ^ Sm
    b = t["D_base"]
    rect = {"c": cc, "c_S_b_T": P.mixed(cc, Sm, b), "b_S_c_T": P.mixed(cc, Tm, b), "b": b}
    val = {k: s * P.values[x] for k, x in rect.items()}
    delta = val["b_S_c_T"] - val["b"] - val["c"] + val["c_S_b_T"]
    em = {"gap": t["G"], "eps": q(eps), "completion_min": t["m"], "omitted_drop": t["D"], "f_c": t["f_c"],
          "rect_c": val["c"], "rect_c_S_b_T": val["c_S_b_T"], "rect_b_S_c_T": val["b_S_c_T"], "rect_b": val["b"],
          "delta_at_witness": delta, "own_minus_m_at_witness": val["c_S_b_T"] - t["m"],
          "witness_residual": t["G"] - (delta - (val["c_S_b_T"] - t["m"])),
          "modulation_least": t["modulation_least"]}
    v = decide(KIND_CEIL, "the certificate gap G = m - C, localized on one rectangle (G <= eps)", em,
               [("the gap is within eps", "gap", "<=", q(eps)), ("the rectangle attains the gap", "witness_residual", "==", 0)],
               notes=f"member {P.key(cc)}, S = {P.coalition(Sm)}, rectangle {P.key(rect['c'])} / {P.key(rect['c_S_b_T'])}"
                     f" / {P.key(rect['b_S_c_T'])} / {P.key(rect['b'])}")
    return v, rect


@dataclass(frozen=True)
class CutField:
    """THE INTERACTION FIELD at (member c, retained set S) on a declared product: per reference b (flat order) the
    unoriented own(b) = f(c_S, b_T) and src(b) = f(b_S, c_T) - f(b), with f(c). Every entry is linear in f, so two
    fields on the SAME assignments (one product grid, one member, one set) compose by addition BEFORE any bound is
    taken (`bound`); the bounds themselves (m, D, C, G) do not add (Codex's composition counterexample)."""

    factors: tuple
    levels: tuple
    member: int
    S: int
    f_c: Fraction
    own: tuple
    src: tuple

    def _same(self, o: "CutField"):
        if not isinstance(o, CutField) or (self.factors, self.levels, self.member, self.S) != (o.factors, o.levels, o.member, o.S):
            raise Refusal("field-assignments-differ", "fields compose only on the same product, member and retained set")

    def __add__(self, o: "CutField") -> "CutField":
        self._same(o)
        return CutField(self.factors, self.levels, self.member, self.S, self.f_c + o.f_c,
                        tuple(a + b for a, b in zip(self.own, o.own)), tuple(a + b for a, b in zip(self.src, o.src)))

    def scaled(self, k) -> "CutField":
        k = q(k)
        return CutField(self.factors, self.levels, self.member, self.S, k * self.f_c,
                        tuple(k * a for a in self.own), tuple(k * a for a in self.src))

    def delta(self) -> tuple:
        return tuple(d - (self.f_c - o) for o, d in zip(self.own, self.src))

    def bound(self, sigma=None) -> dict:
        """m, D, C = s f(c) - D, G = m - C on the oriented field (s = the sign of f(c), a tie refused, or declared)."""
        if sigma is None:
            if self.f_c == 0:
                raise Refusal("margin-not-decided", "f(c) = 0: declare the orientation")
            sigma = 1 if self.f_c > 0 else -1
        elif isinstance(sigma, bool) or sigma not in (1, -1):
            raise Refusal("orientation", repr(sigma))
        m = min(sigma * o for o in self.own)
        D = max(sigma * d for d in self.src)
        C = sigma * self.f_c - D
        return {"sigma": sigma, "f_c": sigma * self.f_c, "m": m, "D": D, "C": C, "G": m - C}


def cut_field(table, c, S: Iterable) -> CutField:
    P, c = _as_product(table, c)
    Sm = P.mask(S)
    Tm = ((1 << P.n) - 1) ^ Sm
    return CutField(P.factors, P.levels, c, Sm, P.values[c], tuple(P.values[P.mixed(c, Sm, b)] for b in P.vertices()),
                    tuple(P.values[P.mixed(c, Tm, b)] - P.values[b] for b in P.vertices()))


def field_tie(a: CutField, b: CutField, theorem: str = "two interaction fields equal entry by entry") -> Verdict:
    """Two fields on the same assignments compared exactly: f(c), every own and every src entry."""
    a._same(b)
    bad = int(a.f_c != b.f_c) + sum(int(x != y) for x, y in zip(a.own, b.own)) + sum(int(x != y) for x, y in zip(a.src, b.src))
    em = {"entries": Fraction(1 + len(a.own) + len(a.src)), "mismatches": Fraction(bad)}
    return decide("exact-identity", theorem, em, [("every entry equal", "mismatches", "==", 0)])


def regroup(table, blocks: Mapping) -> Product:
    """Codex's COARSE GRAIN g^pi: the product whose factors are the declared blocks (a partition of the factors, each
    block retaining the complete tuple of its factors' levels, labelled '+'-joined in C-order). f is unchanged on every
    tuple; only the grain at which coalitions are formed changes."""
    P, _ = _as_product(table)
    seen = []
    for bname, fs in blocks.items():
        if not fs:
            raise Refusal("regroup-not-a-partition", f"block {bname} is empty")
        seen += [str(f) for f in fs]
        P.mask(fs)
    if sorted(seen) != sorted(P.factors) or len(seen) != len(set(seen)):
        raise Refusal("regroup-not-a-partition", f"blocks {dict(blocks)} do not partition {P.factors}")
    order = [[P.factors.index(str(f)) for f in sorted(fs, key=lambda f: P.factors.index(str(f)))] for fs in blocks.values()]
    levs = {str(b): ["+".join(P.levels[i][x] for i, x in zip(ix, t)) for t in itertools.product(*[range(P.shape[i]) for i in ix])]
            for b, ix in zip(blocks, order)}
    table_ = {}
    for x in P.vertices():
        t = P.tuple_of(x)
        table_[tuple("+".join(P.levels[i][t[i]] for i in ix) for ix in order)] = P.values[x]
    return Product.of(levs, table_)


def regroup_point(table, blocks: Mapping, c) -> int:
    """The coarse tuple of the fine member c."""
    P, c = _as_product(table, c)
    t = P.tuple_of(c)
    R = regroup(P, blocks)
    order = [[P.factors.index(str(f)) for f in sorted(fs, key=lambda f: P.factors.index(str(f)))] for fs in blocks.values()]
    return R.point(tuple("+".join(P.levels[i][t[i]] for i in ix) for ix in order))


def coarse_identity(table, blocks: Mapping, c, base) -> Verdict:
    """Codex's `coarse_interaction` at one member and base tuple: the coarse expansion is the fine one summed over the
    fibres, a^pi_R = sum_{T : pi(T) = R} a_T, and the owned values are conserved, g^pi(R) = g(pi^-1(R))."""
    P, c = _as_product(table, c)
    b = P.point(base)
    R = regroup(P, blocks)
    cR, bR = regroup_point(P, blocks, c), regroup_point(P, blocks, b)
    fine = P.expansion(b, c)
    coarse = R.expansion(bR, cR)
    bm = [P.mask(fs) for fs in blocks.values()]
    agg = [Fraction(0)] * (1 << R.n)
    for T, a in enumerate(fine):
        agg[sum(1 << k for k, mk in enumerate(bm) if T & mk)] += a
    own_f, own_c = P.owned_values(b, c), R.owned_values(bR, cR)
    pre = lambda Rm: sum((mk for k, mk in enumerate(bm) if Rm >> k & 1), 0)
    em = {"coarse_sets": Fraction(1 << R.n), "aggregation_mismatches": Fraction(sum(int(x != y) for x, y in zip(agg, coarse))),
          "owned_mismatches": Fraction(sum(int(own_c[Rm] != own_f[pre(Rm)]) for Rm in range(1 << R.n)))}
    return decide("exact-identity", "the coarse grain: a^pi_R = sum_{pi(T) = R} a_T and g^pi(R) = g(pi^-1 R)", em,
                  [("coarse_interaction", "aggregation_mismatches", "==", 0), ("coarse_owned", "owned_mismatches", "==", 0)],
                  notes=f"member {P.key(c)}, base {P.key(b)}, blocks {dict(blocks)}")


# -- cut separability --------------------------------------------------------------------------------------------------

def separability_terms(table, S: Iterable) -> dict:
    """THE DEFINITION ROUTE for the cut S | T (small products only): every rectangle (u, u', v, v') of S levels by T
    levels and its interaction f(u, v) - f(u, v') - f(u', v) + f(u', v'), the maximum |interaction| E_S with a
    rectangle attaining it, and at every anchor a the anchored residual eps_a = max_b |delta_a(b)|, with the least."""
    P, _ = _as_product(table)
    Sm = P.mask(S)
    sa, ta, us, vs = _cut_axes(P, Sm)
    p, qn = prod(P.shape[i] for i in sa), prod(P.shape[i] for i in ta)
    if p * p * qn * qn > _SEP_BRUTE_MAX * _SEP_BRUTE_MAX:
        raise Refusal("scan-too-large", f"{p}x{qn} cut: the definition route enumerates (p q)^2 rectangles")
    F = [[None] * qn for _ in range(p)]
    for x in P.vertices():
        F[us[x]][vs[x]] = P.values[x]
    E, wit = Fraction(0), None
    for u, u2, v, v2 in itertools.product(range(p), range(p), range(qn), range(qn)):
        a = abs(F[u][v] - F[u][v2] - F[u2][v] + F[u2][v2])
        if a > E:
            E, wit = a, (u, u2, v, v2)
    eps = {}
    for x in P.vertices():
        ua, va = us[x], vs[x]
        eps[x] = max(abs(F[u][va] - F[u][v] - F[ua][va] + F[ua][v]) for u in range(p) for v in range(qn))
    best = min(eps.values())
    return {"S": Sm, "p": p, "q": qn, "E": E, "witness": wit, "eps": eps, "eps_min": best,
            "eps_min_anchor": next(x for x in P.vertices() if eps[x] == best)}


def _cut_matrix(P: Product, Sm: int, A: np.ndarray) -> tuple:
    sa = [i for i in range(P.n) if Sm >> i & 1]
    ta = [i for i in range(P.n) if not Sm >> i & 1]
    p, qn = prod(P.shape[i] for i in sa), prod(P.shape[i] for i in ta)
    return np.ascontiguousarray(np.transpose(A, sa + ta)).reshape(p, qn), sa, ta


def _flat_uv(P: Product, sa: list, ta: list, u: int, v: int) -> int:
    t = [0] * P.n
    for i in reversed(sa):
        t[i] = u % P.shape[i]
        u //= P.shape[i]
    for i in reversed(ta):
        t[i] = v % P.shape[i]
        v //= P.shape[i]
    return P.flat(t)


def _scaled(P: Product, mult: int) -> tuple:
    """(the values x D as an integer array in P's shape, D, machine): int64 only when mult x B < 2^63 (B the largest
    scaled magnitude; `mult` the declared bound on the intermediates' growth), Python integers otherwise."""
    D = _common_scale(P.values)
    B = max(abs(int(v * D)) for v in P.values)
    machine = mult * B < _MACHINE_BOUND
    return _int_array(P, D, machine), D, machine


def separability_engine(table, sets: Sequence | None = None, anchor=0, force: str | None = None) -> dict:
    """THE EXACT INTEGER LOCATE of cut separability: for every declared retained set S (default: one per unordered
    nontrivial cut, the side holding factor 0), E_S with its rectangle, and the anchored residual eps_a at EVERY anchor
    a (the least, its anchor, and the one at `anchor`). Per cut the smaller side indexes the loop: for a pair of rows
    (u, u') the differences Delta(v) = f(u, v) - f(u', v) give the rectangle span max Delta - min Delta, and at an
    anchor a = (u', v_a) the residual max_u max(max Delta - Delta(v_a), Delta(v_a) - min Delta). Intermediates are
    at most 4 B: int64 under that bound, Python integers otherwise (`force` overrides)."""
    P, _ = _as_product(table)
    a0 = P.point(anchor)
    A, Dsc, machine = _scaled(P, 4)
    if force == "object":
        A, machine = _int_array(P, Dsc, False), False
    elif force is not None:
        raise Refusal("engine-force", str(force))
    full = (1 << P.n) - 1
    if sets is None:
        sets = [m for m in range(1, full) if m & 1]
    out = {"D": Dsc, "machine": bool(machine), "cuts": {}}
    for S in sets:
        Sm = P.mask(S) if not isinstance(S, (int, np.integer)) else int(S)
        M, sa, ta = _cut_matrix(P, Sm, A)
        swap = M.shape[0] > M.shape[1]
        W = M.T if swap else M
        p, qn = W.shape
        E, wit = 0, None
        eps = np.empty((p, qn), dtype=W.dtype)
        for uc in range(p):
            Dl = W - W[uc]
            mx, mn = Dl.max(axis=1), Dl.min(axis=1)
            span = mx - mn
            k = int(np.argmax(span))
            if wit is None or span[k] > E:
                E, wit = int(span[k]), (k, uc, int(np.argmax(Dl[k])), int(np.argmin(Dl[k])))
            eps[uc] = np.maximum((mx[:, None] - Dl).max(axis=0), (Dl - mn[:, None]).max(axis=0))
        u, u2, v, v2 = wit
        rect = [(u, v), (u, v2), (u2, v), (u2, v2)]
        rect = [_flat_uv(P, sa, ta, *((b, a) if swap else (a, b))) for a, b in rect]
        flat_eps = {}
        for x in P.vertices():
            t = P.tuple_of(x)
            uu = vv = 0
            for i in sa:
                uu = uu * P.shape[i] + t[i]
            for i in ta:
                vv = vv * P.shape[i] + t[i]
            flat_eps[x] = int(eps[vv, uu] if swap else eps[uu, vv])
        best = min(flat_eps.values())
        out["cuts"][Sm] = {"S": Sm, "p": M.shape[0], "q": M.shape[1], "E": Fraction(E, Dsc), "rectangle": rect,
                           "eps_min": Fraction(best, Dsc), "eps_min_anchor": min(x for x, e in flat_eps.items() if e == best),
                           "eps_at_anchor": Fraction(flat_eps[a0], Dsc), "anchor": a0,
                           "eps_by_anchor": flat_eps}
    return out


def cut_separability(table, S: Iterable, eps=None, eng: dict | None = None) -> tuple:
    """CUT SEPARABILITY of S | T on the declared statistic: exact (eps None: E_S = 0, f = A(u) + B(v), every straddling
    anchored coefficient zero) or within eps (the anchored decomposition at the best anchor has uniform residual <= eps).
    Emits E_S, the certified bracket [E_S / 4, min_a eps_a] for the best additive approximation's uniform error, the
    residual at the declared anchor, and a rectangle attaining E_S. Returns (verdict, the anchored decomposition at
    the best anchor a: A(u) = f(u, a_T), B(v) = f(a_S, v) - f(a), keyed by level labels)."""
    P, _ = _as_product(table)
    Sm = P.mask(S)
    eng = eng if eng is not None and Sm in eng.get("cuts", {}) else separability_engine(P, [Sm])
    r = eng["cuts"][Sm]
    a = r["eps_min_anchor"]
    Tm = ((1 << P.n) - 1) ^ Sm
    em = {"rect_norm": r["E"], "lower_bracket": r["E"] / 4, "upper_bracket": r["eps_min"],
          "eps_at_anchor": r["eps_at_anchor"], "rect_ff": P.values[r["rectangle"][0]], "rect_fs": P.values[r["rectangle"][1]],
          "rect_sf": P.values[r["rectangle"][2]], "rect_ss": P.values[r["rectangle"][3]],
          "bracket_ordered": Fraction(int(r["E"] / 4 <= r["eps_min"] <= r["E"]))}
    em["rect_residual"] = abs(em["rect_ff"] - em["rect_fs"] - em["rect_sf"] + em["rect_ss"]) - r["E"]
    claims = [("E_S / 4 <= min eps_a <= E_S", "bracket_ordered", "==", 1),
              ("the rectangle attains E_S", "rect_residual", "==", 0)]
    if eps is None:
        claims.append(("rectangular-additive across the cut", "rect_norm", "==", 0))
        th = "the statistic is exactly additive across S | T: f(u, v) = f(u, a_T) + f(a_S, v) - f(a)"
    else:
        em["eps"] = q(eps)
        claims.append(("within eps of the anchored decomposition", "upper_bracket", "<=", q(eps)))
        th = "the statistic is additive across S | T within eps (the anchored decomposition at the best anchor)"
    seen_u, seen_v, A_, B_ = set(), set(), {}, {}
    fa = P.values[a]
    for x in P.vertices():
        ku, kv = P.mixed(x, Sm, a), P.mixed(x, Tm, a)
        lu = "|".join(P.labels_of(x)[i] for i in range(P.n) if Sm >> i & 1)
        lv = "|".join(P.labels_of(x)[i] for i in range(P.n) if Tm >> i & 1)
        if lu not in seen_u:
            seen_u.add(lu)
            A_[lu] = P.values[ku]
        if lv not in seen_v:
            seen_v.add(lv)
            B_[lv] = P.values[kv] - fa
    v = decide(KIND_SEP, th, em, claims, notes=f"S = {P.coalition(Sm)}, rectangle "
               + " / ".join(P.key(x) for x in r["rectangle"]) + f", best anchor {P.key(a)}")
    return v, {"anchor": a, "A": A_, "B": B_}


def straddling_anchored(table, S: Iterable, anchor) -> Verdict:
    """The anchored expansion at `anchor` restricted to the STRADDLING coalitions (meeting both S and T): every one
    zero iff the cut is separable (they sum to -delta_anchor). Emits the count of nonzero straddling coefficients and
    the largest |coefficient|."""
    P, _ = _as_product(table)
    Sm = P.mask(S)
    Tm = ((1 << P.n) - 1) ^ Sm
    tab = P.anchored(anchor)
    vals = [abs(v) for T, rows in tab.items() if T & Sm and T & Tm for v in rows.values()]
    em = {"straddling_coefficients": Fraction(len(vals)), "nonzero": Fraction(sum(1 for v in vals if v != 0)),
          "max_abs": max(vals, default=Fraction(0))}
    return decide(KIND_SEP, "every straddling anchored coefficient vanishes", em, [("none nonzero", "nonzero", "==", 0)],
                  notes=f"S = {P.coalition(Sm)}, anchor {P.key(P.point(anchor))}")


# -- the uniform-cut engine --------------------------------------------------------------------------------------------

def cut_engine(table, sets: Sequence | None = None, r=0, force: str | None = None) -> dict:
    """THE EXACT INTEGER LOCATE of the uniform cut at every member and every retained set (default all 2^n): on the
    cut matrix F[u, v], with s the member's orientation, m(c) = min_v s F[u_c, v], D(c) = max_u (s F[u, v_c] -
    min_v s F[u, v]) (a function of the member's T levels alone), C = s f(c) - D, G = m - C, and the reference b*
    attaining D (its S levels the maximizing u, its T levels the minimizing v of that row). Intermediates are at most
    4 B (int64 under that bound). A tied member is marked sigma 0 and left out. Emits, per set, the integer arrays
    over the members (at the scale D) and the counts of every theorem check (C <= m; C > r => m > r)."""
    P, _ = _as_product(table)
    r = _strict(r)
    A, Dsc, machine = _scaled(P, 4)
    if force == "object":
        A, machine = _int_array(P, Dsc, False), False
    elif force == "int64":
        A, machine = _int_array(P, Dsc, True), True
    elif force is not None:
        raise Refusal("engine-force", str(force))
    rs = r * Dsc
    if rs.denominator != 1:
        raise Refusal("threshold-scale", f"r x D = {rs} is not an integer")
    rs = int(rs)
    flat = A.reshape(-1)
    sig = np.array([(v > 0) - (v < 0) for v in P.values], dtype=np.int64)
    sets = list(range(1 << P.n)) if sets is None else [P.mask(S) if not isinstance(S, (int, np.integer)) else int(S) for S in sets]
    out = {"D": Dsc, "machine": bool(machine), "sigma": sig, "n": P.n, "size": P.size, "sets": sets, "per_set": {},
           "violations": {"gap_negative": 0, "ceiling_not_sufficient": 0}, "r_scaled": rs}
    for Sm in sets:
        M, sa, ta = _cut_matrix(P, Sm, A)
        p, qn = M.shape
        res = {}
        for s in (1, -1):
            W = s * M
            rowmin = W.min(axis=1)
            vmin = W.argmin(axis=1)
            Dv = (W - rowmin[:, None]).max(axis=0)
            ustar = (W - rowmin[:, None]).argmax(axis=0)
            res[s] = (rowmin, vmin, Dv, ustar)
        us = np.empty(P.size, dtype=np.int64)
        vs = np.empty(P.size, dtype=np.int64)
        idx = np.arange(P.size).reshape(P.shape)
        T = np.ascontiguousarray(np.transpose(idx, sa + ta)).reshape(p, qn)
        us[T.reshape(-1)] = np.repeat(np.arange(p), qn)
        vs[T.reshape(-1)] = np.tile(np.arange(qn), p)
        dt = flat.dtype
        m_ = np.empty(P.size, dtype=dt)
        D_ = np.empty(P.size, dtype=dt)
        wb = np.empty(P.size, dtype=np.int64)
        for s in (1, -1):
            sel = sig == s
            rowmin, vmin, Dv, ustar = res[s]
            m_[sel] = rowmin[us[sel]]
            D_[sel] = Dv[vs[sel]]
            u_ = ustar[vs[sel]]
            wb[sel] = T[u_, vmin[u_]]
        tied = sig == 0
        m_[tied] = 0
        D_[tied] = 0
        wb[tied] = -1
        fc = sig * flat
        C_ = fc - D_
        G_ = m_ - C_
        live = ~tied
        out["violations"]["gap_negative"] += int(np.count_nonzero(live & (G_ < 0)))
        out["violations"]["ceiling_not_sufficient"] += int(np.count_nonzero(live & (C_ > rs) & ~(m_ > rs)))
        out["per_set"][Sm] = {"m": m_, "D_drop": D_, "C": C_, "G": G_, "drop_base": wb}
    return out


def cut_engine_tie(table, eng: dict, c, S: Iterable) -> Verdict:
    """The engine at one member and set against `cut_terms` (the definition route: every reference enumerated, C as the
    minimum of the cut bounds), exactly: m, D, C, G, and the engine's reference attaining D."""
    P, c = _as_product(table, c)
    Sm = P.mask(S)
    if Sm not in eng["per_set"]:
        raise Refusal("engine-member", f"set {P.coalition(Sm)} was not scanned")
    if int(eng["sigma"][c]) == 0:
        raise Refusal("margin-not-decided", f"member {P.key(c)} is tied")
    t = cut_terms(P, c, P.names(Sm))
    e = eng["per_set"][Sm]
    Dsc = eng["D"]
    fq = lambda a: Fraction(int(a[c]), Dsc)
    s, Tm = t["sigma"], ((1 << P.n) - 1) ^ Sm
    wb = int(e["drop_base"][c])
    src_w = s * P.values[P.mixed(c, Tm, wb)] - s * P.values[wb]
    bad = {"m": int(fq(e["m"]) != t["m"]), "D": int(fq(e["D_drop"]) != t["D"]), "C": int(fq(e["C"]) != t["C"]),
           "G": int(fq(e["G"]) != t["G"]), "drop_base_attains": int(src_w != t["D"])}
    em = {k: Fraction(v) for k, v in bad.items()}
    return decide("exact-identity", "the cut engine equals the definition route at one member and set", em,
                  [(k, k, "==", 0) for k in bad], notes=f"member {P.key(c)}, S = {P.coalition(Sm)}")


# -- hybrid admission, restored boundary edges ----------------------------------------------------------------------------

def hybrid_admission(table, admitted, search_cap: int = 200_000) -> Verdict:
    """A declared family A inside the product grid admits every hybrid (c_U, b_{E-U}) of its members iff A is the product
    of its coordinate projections (closure builds every projection tuple coordinate by coordinate; a product is closed).
    `admitted`: flat indices or level-label tuples, or a predicate on level-label tuples. Emits |A|, the projections'
    product and, when they differ, a two-member witness whose hybrid leaves A (a bounded search)."""
    P, _ = _as_product(table)
    if callable(admitted):
        Aset = {x for x in P.vertices() if admitted(P.labels_of(x))}
    else:
        Aset = {P.point(x) for x in admitted}
    if not Aset:
        raise Refusal("empty-family", "the admitted family has no member")
    proj = [{P.tuple_of(x)[i] for x in Aset} for i in range(P.n)]
    rect = prod(len(p) for p in proj)
    wit, tried = None, 0
    if rect != len(Aset):
        mem = sorted(Aset)
        for c in mem:
            for b in mem:
                for U in range(1, (1 << P.n) - 1):
                    tried += 1
                    h = P.mixed(c, U, b)
                    if h not in Aset:
                        wit = (c, b, U, h)
                        break
                    if tried >= search_cap:
                        break
                if wit or tried >= search_cap:
                    break
            if wit or tried >= search_cap:
                break
    em = {"admitted": Fraction(len(Aset)), "projection_product": Fraction(rect), "missing": Fraction(rect - len(Aset)),
          "product_size": Fraction(P.size), "witness_found": Fraction(int(wit is not None))}
    notes = "" if wit is None else (f"hybrid of {P.key(wit[0])} on {P.coalition(wit[2])} with {P.key(wit[1])} is "
                                    f"{P.key(wit[3])}, not admitted")
    return decide(KIND_SUFF, "the admitted family is closed under hybrids (a product of its projections)", em,
                  [("every hybrid admitted", "missing", "==", 0)], notes=notes)


def minimal_sufficient(table, c, S: Iterable, r=0, sigma=None, admitted=None) -> tuple:
    """INCLUSION-MINIMAL SUFFICIENCY with its RESTORED BOUNDARY EDGES (`minimal_iff_witnesses`,
    `minimal_has_restored_boundary`): S is sufficient at c, and for every i in S a witness y agrees with c on S - {i},
    differs at i and violates; its re-anchoring z = (c_S, y_T) passes, and z, y differ exactly at i. On a `Product` the
    predicate is s f > r (the most violating witness is chosen); on `Answers` it is the answer at c. `admitted` (flat
    indices) restricts the completions and requires every restored hybrid to be admitted (`boundary_on_admitted_domain`).
    Also emitted, not decisive: how many one-factor changes of c itself violate (zero: the re-anchoring is essential).
    Returns (verdict, the edges: factor, z, y and their values)."""
    if isinstance(table, Lattice):
        table, c = _as_product(table, c)
    c = table.point(c)
    Sm = table.mask(S)
    cat = isinstance(table, Answers)
    if cat:
        ok = lambda x: table.values[x] == table.values[c]
        val = lambda x: Fraction(int(ok(x)))
    else:
        s = _sigma(table, c, sigma)
        r = _strict(r)
        ok = lambda x: s * table.values[x] > r
        val = lambda x: s * table.values[x]
    Aset = None if admitted is None else {table.point(x) for x in admitted}
    inA = (lambda x: True) if Aset is None else (lambda x: x in Aset)
    if not inA(c):
        raise Refusal("member-not-admitted", table.key(c))
    cube = [x for x in table.subcube(c, Sm) if inA(x)]
    fails = [x for x in cube if not ok(x)]
    ct = table.tuple_of(c)
    edges, missing, bad, outside = [], 0, 0, 0
    for i in range(table.n):
        if not Sm >> i & 1:
            continue
        cands = [y for y in table.subcube(c, Sm ^ (1 << i)) if inA(y) and not ok(y)]
        if not cands:
            missing += 1
            edges.append({"factor": table.factors[i], "witness": None})
            continue
        y = min(cands, key=lambda x: (val(x), x)) if not cat else cands[0]
        z = table.mixed(c, Sm, y)
        diff = [k for k in range(table.n) if table.tuple_of(z)[k] != table.tuple_of(y)[k]]
        good = ok(z) and diff == [i] and table.tuple_of(y)[i] != ct[i]
        bad += int(not good)
        outside += int(not inA(z))
        edges.append({"factor": table.factors[i], "z": z, "y": y, "z_key": table.key(z), "y_key": table.key(y),
                      "z_value": val(z), "y_value": val(y), "difference_set": [table.factors[k] for k in diff]})
    one = sum(1 for i in range(table.n) for x in range(table.shape[i]) if x != ct[i]
              and inA(table.flat(ct[:i] + (x,) + ct[i + 1:])) and not ok(table.flat(ct[:i] + (x,) + ct[i + 1:])))
    em = {"subcube_failures": Fraction(len(fails)), "retained": Fraction(bin(Sm).count("1")),
          "witnesses_missing": Fraction(missing), "edges_bad": Fraction(bad), "edges_not_admitted": Fraction(outside),
          "c_one_factor_violations": Fraction(one)}
    claims = [("S is sufficient at c", "subcube_failures", "==", 0),
              ("every retained factor has a removal witness", "witnesses_missing", "==", 0),
              ("every restored edge is a one-factor boundary", "edges_bad", "==", 0)]
    if Aset is not None:
        claims.append(("every restored hybrid is admitted", "edges_not_admitted", "==", 0))
    return decide(KIND_SUFF, "S is inclusion-minimal sufficient, with a restored one-factor boundary per retained factor",
                  em, claims, notes=f"member {table.key(c)}, S = {table.coalition(Sm)}"), edges


# -- the recovered summary program --------------------------------------------------------------------------------------

def _served(table, labels: Mapping | None):
    if isinstance(table, Lattice):
        table, _ = _as_product(table)
    if isinstance(table, Answers):
        return table, (lambda x: table.values[x])
    if labels is None:
        labels = {1: "+", -1: "-"}
    return table, (lambda x: labels[table.oriented(x)[0]])


def _skey(G: _Grid, Sm: int, x: int) -> str:
    return "|".join(G.labels_of(x)[i] for i in range(G.n) if Sm >> i & 1)


def program_reproduces(program: Mapping, table, labels: Mapping | None = None, observation: Mapping | None = None) -> Verdict:
    """A RECOVERED SUMMARY PROGRAM {'factors': retained factors, 'table': {their level labels '|'-joined: answer}}
    run on EVERY member of the family and compared with the served answer there; with `observation` ({member: label},
    keyed by flat index or level-label tuple), the READ premise of Codex's `deciding_cover_program` checked at every
    member: the observation equals the served answer (e.g. a certified top token against the margin's served side)."""
    G, served = _served(table, labels)
    Sm = G.mask(program["factors"])
    miss, absent = 0, 0
    for x in G.vertices():
        k = _skey(G, Sm, x)
        if k not in program["table"]:
            absent += 1
        elif program["table"][k] != served(x):
            miss += 1
    em = {"members": Fraction(G.size), "program_cells": Fraction(len(program["table"])), "cells_absent": Fraction(absent),
          "reproduction_mismatches": Fraction(miss)}
    claims = [("every member reproduced", "reproduction_mismatches", "==", 0), ("the program covers every member",
                                                                                "cells_absent", "==", 0)]
    if observation is not None:
        obs = {G.point(k): v for k, v in observation.items()}
        if set(obs) != set(G.vertices()):
            raise Refusal("observation-incomplete", f"{len(obs)} of {G.size} members observed")
        em["read_mismatches"] = Fraction(sum(int(obs[x] != served(x)) for x in G.vertices()))
        claims.append(("the observation is the served answer at every member (read)", "read_mismatches", "==", 0))
    return decide(KIND_PROG, "the summary program reproduces the served answer at every member", em, claims,
                  notes=f"retained {G.coalition(Sm)}")


def summary_program(table, S: Iterable, labels: Mapping | None = None, observation: Mapping | None = None) -> tuple:
    """THE RECOVERED SUMMARY PROGRAM of the uniform cover S (`deciding_cover_program` with q(x) = x_S; its keep premise
    holds by construction): the table from S's level tuples to the served answer, defined iff S is a junta (two members
    agreeing on S with different answers are emitted otherwise), then run on every member (`program_reproduces`).
    Returns (verdict, program)."""
    G, served = _served(table, labels)
    Sm = G.mask(S)
    cells, clash = {}, None
    for x in G.vertices():
        k, a = _skey(G, Sm, x), served(x)
        if k in cells and cells[k][0] != a and clash is None:
            clash = (cells[k][1], x)
        cells.setdefault(k, (a, x))
    prog = {"factors": list(G.names(Sm)), "table": {k: a for k, (a, _) in cells.items()}}
    rep = program_reproduces(prog, G, labels, observation)
    em = {**rep.emitted, "junta_clash": Fraction(int(clash is not None))}
    claims = [(p.name, p.lhs, p.op, p.rhs) for p in rep.predicates] + [("S is a junta of the served answer", "junta_clash", "==", 0)]
    notes = f"retained {G.coalition(Sm)}" + ("" if clash is None else
                                            f"; {G.key(clash[0])} and {G.key(clash[1])} agree on S and differ in answer")
    return decide(KIND_PROG, "the recovered summary program of a uniform cover", em, claims, notes=notes), prog


def program_rule_tie(program: Mapping, rule: Mapping, theorem: str = "the program equals the declared rule") -> Verdict:
    """A program table against a declared rule table on the same cells (categorical labels), exactly."""
    a, b = set(program["table"]), set(rule)
    if a != b:
        raise Refusal("rule-cells-differ", f"only program: {sorted(a - b)}; only rule: {sorted(b - a)}")
    bad = [k for k in sorted(a) if program["table"][k] != rule[k]]
    em = {"cells": Fraction(len(a)), "mismatches": Fraction(len(bad))}
    return decide(KIND_PROG, theorem, em, [("every cell equal", "mismatches", "==", 0), ("something compared", "cells", ">", 0)],
                  notes=("" if not bad else f"differs at {bad[:4]}"))


# -- finite transducers, paths and first hits ----------------------------------------------------------------------------

@dataclass(frozen=True)
class Transducer:
    """A deterministic event transducer on a declared FINITE carrier, as tables: step[(x, e)], out[(x, e)], obs[x].
    `full_trace(x, w)` is `Simulation.fullTrace` (ours): (obs x, ((out, obs after), ...) along the word)."""

    states: tuple
    events: tuple
    step: Mapping
    out: Mapping
    obs: Mapping

    @staticmethod
    def of(states: Sequence, events: Sequence, step: Callable, out: Callable, obs: Callable) -> "Transducer":
        st, ev = tuple(states), tuple(events)
        if len(set(st)) != len(st) or len(set(ev)) != len(ev):
            raise Refusal("duplicate-component", "states and events must be distinct")
        S = set(st)
        stp, ou = {}, {}
        for x in st:
            for e in ev:
                y = step(x, e)
                if y not in S:
                    raise Refusal("transition-leaves-carrier", f"{x!r} --{e!r}--> {y!r}")
                stp[(x, e)], ou[(x, e)] = y, out(x, e)
        return Transducer(st, ev, stp, ou, {x: obs(x) for x in st})

    def run(self, x, word: Sequence):
        for e in word:
            x = self.step[(x, e)]
        return x

    def full_trace(self, x, word: Sequence) -> tuple:
        o0, tr = self.obs[x], []
        for e in word:
            o = self.out[(x, e)]
            x = self.step[(x, e)]
            tr.append((o, self.obs[x]))
        return o0, tuple(tr)


UNIT = ()


def close_loop(C: Transducer, policy) -> Transducer:
    """Codex's `closeLoop`: a policy reading the protected observation selects the event; the unit-event transducer
    steps by it and EMITS it beside the output."""
    pi = policy if callable(policy) else (lambda o: policy[o])
    step, out = {}, {}
    for x in C.states:
        e = pi(C.obs[x])
        if e not in C.events:
            raise Refusal("policy-event-undeclared", f"policy at {C.obs[x]!r} selects {e!r}")
        step[(x, UNIT)] = C.step[(x, e)]
        out[(x, UNIT)] = (e, C.out[(x, e)])
    return Transducer(C.states, (UNIT,), step, out, dict(C.obs))


def lockstep(C: Transducer, R: Transducer, q, invariant=None, depth: int = 0) -> Verdict:
    """The premises of `Simulation.lockstep_trace` (ours; Codex's `joint_fullTrace` is its joint-closure form) on an
    invariant set I, each checked at every state and event: I closed under every event, q(step x e) = R.step(q x, e),
    out x e = R.out(q x, e), obs x = R.obs(q x). With `depth` k, the full traces of every word of length <= k from
    every state of I are compared too (a confirm)."""
    qq = q if callable(q) else (lambda x: q[x])
    I = list(C.states) if invariant is None else list(invariant)
    Is = set(I)
    bad = {"not_invariant": 0, "summary_outside": 0, "step": 0, "out": 0, "obs": 0, "traces": 0}
    wit = None
    for x in I:
        z = qq(x)
        if z not in R.obs:
            bad["summary_outside"] += 1
            continue
        bad["obs"] += int(C.obs[x] != R.obs[z])
        for e in C.events:
            y = C.step[(x, e)]
            bad["not_invariant"] += int(y not in Is)
            if (x, e) not in C.out or (z, e) not in R.step:
                bad["step"] += 1
                continue
            if qq(y) != R.step[(z, e)]:
                bad["step"] += 1
                wit = wit or (x, e)
            bad["out"] += int(C.out[(x, e)] != R.out[(z, e)])
    if depth and not any(bad.values()):
        for k in range(1, depth + 1):
            for w in itertools.product(C.events, repeat=k):
                for x in I:
                    bad["traces"] += int(C.full_trace(x, w) != R.full_trace(qq(x), w))
    em = {k: Fraction(v) for k, v in bad.items()}
    em["states"] = Fraction(len(I))
    return decide(KIND_PROG, "the recovered transducer runs in lockstep with the source on its invariant image", em,
                  [(k, k, "==", 0) for k in bad] + [("an inhabited invariant set", "states", ">", 0)],
                  notes="" if wit is None else f"first step violation at {wit!r}")


def factors_through(fn, q, domain: Iterable) -> Verdict:
    """fn is a function of q on the domain (`Simulation.factors_iff_fiber_constant`; `no_factor_of_witness` refutes
    otherwise): no two states with one summary value take different fn values. Emits the fibres with more than one
    value and a witness pair."""
    fnn = fn if callable(fn) else (lambda x: fn[x])
    qq = q if callable(q) else (lambda x: q[x])
    seen, clash, nbad = {}, None, set()
    for x in domain:
        k, v = qq(x), fnn(x)
        if k in seen and seen[k][0] != v:
            nbad.add(k)
            clash = clash or (seen[k][1], x)
        seen.setdefault(k, (v, x))
    em = {"fibres": Fraction(len(seen)), "fibres_split": Fraction(len(nbad))}
    return decide(KIND_PROG, "the function factors through the summary", em, [("no fibre split", "fibres_split", "==", 0),
                                                                            ("an inhabited domain", "fibres", ">", 0)],
                  notes="" if clash is None else f"{clash[0]!r} and {clash[1]!r} share a summary and differ")


def _unit_step(step):
    if isinstance(step, Transducer):
        if step.events != (UNIT,):
            raise Refusal("not-unit-event", "a path verdict runs a unit-event transducer (close the loop first)")
        return {x: step.step[(x, UNIT)] for x in step.states}
    return dict(step)


def finite_path(step, regions: Sequence, domain: Iterable | None = None, claim: str = "exists") -> Verdict:
    """A PATH through regions A_0, ..., A_n of a finite transition table: some ONE state x with step^t(x) in A_t for
    every t (Codex's `pathRegion`). Also emitted, not decisive: how many of the n edges A_t -> A_{t+1} have SOME
    witness -- edge witnesses do not compose into a path (`pairwise_edges_do_not_make_path`). claim = "exists" or
    "none"."""
    F = _unit_step(step)
    dom = list(F) if domain is None else list(domain)
    A = [set(a) for a in regions]
    starts, first = 0, None
    for x in dom:
        y, ok, traj = x, True, [x]
        for t, At in enumerate(A):
            if y not in At:
                ok = False
                break
            if t < len(A) - 1:
                y = F[y]
                traj.append(y)
        if ok:
            starts += 1
            first = first or traj
    edges = sum(1 for t in range(len(A) - 1) if any(F[x] in A[t + 1] for x in A[t] if x in F))
    em = {"path_starts": Fraction(starts), "edges_with_witness": Fraction(edges), "edges": Fraction(len(A) - 1)}
    if claim == "exists":
        c = [("a common trajectory exists", "path_starts", ">", 0)]
    elif claim == "none":
        c = [("no trajectory crosses every region", "path_starts", "==", 0)]
    else:
        raise Refusal("unknown-claim", claim)
    return decide(KIND_PATH, "a single trajectory through the declared regions", em, c,
                  notes="" if first is None else f"witness trajectory {first!r}")


def path_pullback(F, U, q, invariant: Iterable, regions: Sequence) -> Verdict:
    """Codex's `iterate_image` and `path_pullback` on a finite invariant set I with q(F x) = U(q x): at every state of I
    and every t <= n, q(F^t x) = U^t(q x), and x crosses the pulled-back regions q^-1(A_t) iff q(x) crosses A_t. The
    commutation and invariance are the premises, checked at every state."""
    Fm, Um = _unit_step(F), _unit_step(U)
    qq = q if callable(q) else (lambda x: q[x])
    I = list(invariant)
    Is = set(I)
    A = [set(a) for a in regions]
    bad = {"not_invariant": 0, "commutation": 0, "iterate": 0, "path_mismatch": 0}
    for x in I:
        bad["not_invariant"] += int(Fm[x] not in Is)
        bad["commutation"] += int(qq(Fm[x]) != Um[qq(x)])
    if not bad["not_invariant"] and not bad["commutation"]:
        for x in I:
            y, z, src_ok, rec_ok = x, qq(x), True, True
            for t, At in enumerate(A):
                bad["iterate"] += int(qq(y) != z)
                src_ok &= qq(y) in At
                rec_ok &= z in At
                y, z = Fm[y], Um[z]
            bad["path_mismatch"] += int(src_ok != rec_ok)
    em = {k: Fraction(v) for k, v in bad.items()}
    em["states"] = Fraction(len(I))
    return decide(KIND_PATH, "paths pull back through the recovered image: (F^n)^-1 q^-1 A = q^-1 (U^n)^-1 A on I", em,
                  [(k, k, "==", 0) for k in bad] + [("an inhabited invariant set", "states", ">", 0)])


def first_hit(step, H: Iterable, x, horizon: int):
    """The least n <= horizon with step^n(x) in H, or None."""
    F, Hs = _unit_step(step), set(H)
    for n in range(horizon + 1):
        if x in Hs:
            return n
        x = F[x]
    return None


def rank_first_hit(step, H: Iterable, rank, domain: Iterable) -> Verdict:
    """Codex's `rank_firstHit`: if a natural rank strictly decreases at every admitted non-halting step (and the domain
    is invariant), every state hits H within rank(x) steps. The premise is checked at every state; the bound is then
    confirmed by running each state for rank(x) steps."""
    F, Hs = _unit_step(step), set(H)
    rk = rank if callable(rank) else (lambda x: rank[x])
    dom = list(domain)
    Ds = set(dom)
    bad = {"not_invariant": 0, "rank_not_natural": 0, "rank_not_decreasing": 0, "bound_exceeded": 0}
    for x in dom:
        rx = rk(x)
        bad["rank_not_natural"] += int(not (isinstance(rx, int) and not isinstance(rx, bool) and rx >= 0))
        if x not in Hs:
            bad["not_invariant"] += int(F[x] not in Ds)
            if F[x] in Ds:
                bad["rank_not_decreasing"] += int(not rk(F[x]) < rx)
    worst = 0
    if not any(bad.values()):
        for x in dom:
            n = first_hit(F, Hs, x, rk(x))
            bad["bound_exceeded"] += int(n is None)
            worst = max(worst, n or 0)
    em = {k: Fraction(v) for k, v in bad.items()}
    em.update({"states": Fraction(len(dom)), "longest_first_hit": Fraction(worst)})
    return decide(KIND_PATH, "a strictly decreasing rank bounds the first hit by the rank", em,
                  [(k, k, "==", 0) for k in bad] + [("an inhabited domain", "states", ">", 0)])


# -- program agreement between two served tables (track M, lane PC) ----------------------------------------------------

KIND_AGREE = "program-agreement"
KIND_NU = "nuisance-count"
_BINDINGS = ("certified", "typed")


@dataclass(frozen=True)
class Side:
    """One model's SERVED TABLE on a declared product: `table` (`Answers`, the model's own labels), `decode` ({label:
    its declared string under the model's own tokenizer}, covering every served label) and `binding` (per member in flat
    order, (status, label, citation): 'certified' with the label the certificate proves, or 'typed' with None)."""

    name: str
    table: Answers
    decode: Mapping
    binding: tuple

    @staticmethod
    def of(name: str, table: Answers, decode: Mapping, binding: Mapping) -> "Side":
        if not isinstance(table, Answers):
            raise Refusal("side-shape", "a side's table is an `Answers` table on the declared product")
        dec = {}
        for k, s in decode.items():
            if not isinstance(s, str):
                raise Refusal("decode-not-string", f"{name}: {k!r} -> {s!r}")
            dec[k] = s
        missing = sorted({repr(a) for a in table.values if a not in dec})
        if missing:
            raise Refusal("decode-incomplete", f"{name}: served labels without a declared string: {missing[:4]}")
        bind = [None] * table.size
        for x, b in binding.items():
            i = table.point(x)
            if bind[i] is not None:
                raise Refusal("binding-shape", f"{name}: member {table.key(i)} bound twice")
            if not (isinstance(b, tuple) and len(b) == 3) or b[0] not in _BINDINGS:
                raise Refusal("unknown-binding", f"{name}: member {table.key(i)}: {b!r} (a status in {_BINDINGS})")
            if b[0] == "certified" and b[1] is None:
                raise Refusal("binding-shape", f"{name}: member {table.key(i)}: a certified binding names its label")
            bind[i] = b
        if any(b is None for b in bind):
            raise Refusal("binding-incomplete", f"{name}: {sum(b is None for b in bind)} of {table.size} members unbound")
        return Side(str(name), table, dec, tuple(bind))

    def served(self) -> tuple:
        """The labels the table serves, in first-occurrence order."""
        return tuple(dict.fromkeys(self.table.values))


@dataclass(frozen=True)
class Correspondence:
    """psi from side `a`'s labels to side `b`'s: `pairs` {a label: b label, or None where no b label has its string}
    over the labels `a` declares a string for; `rule` names the declaration ('string')."""

    a: str
    b: str
    pairs: Mapping
    rule: str = "string"

    def image(self, label):
        """psi(label); a label without a counterpart maps to a marker equal to no label of b (one marker per label, so
        psi never merges two answers through their markers)."""
        if label not in self.pairs:
            raise Refusal("correspondence-incomplete", f"{label!r} has no declared image")
        v = self.pairs[label]
        return ("no-counterpart", label) if v is None else v


def _string_pairs(A: Side, B: Side) -> dict:
    by_str = {}
    for b, s in B.decode.items():
        by_str.setdefault(s, []).append(b)
    served = set(A.served())
    pairs = {}
    for a, s in A.decode.items():
        hits = by_str.get(s, [])
        if len(hits) > 1:
            if a in served:
                raise Refusal("decode-ambiguous", f"{B.name}: labels {hits[:3]} share the string {s!r} that {A.name} serves")
            continue
        pairs[a] = hits[0] if hits else None
    return pairs


def _check_psi(A: Side, B: Side, psi: Correspondence) -> None:
    """psi must be the string identity at every label A serves, and must not merge two of them."""
    want = _string_pairs(A, B)
    for a in A.served():
        if a not in psi.pairs or psi.pairs[a] != want[a]:
            got = psi.pairs.get(a, "(absent)")
            raise Refusal("correspondence-not-string-identity",
                          f"{A.name} {a!r} ({A.decode[a]!r}) -> {got!r}; the string identity gives {want[a]!r}")
    strs = {}
    for a in A.served():
        s = A.decode[a]
        if s in strs:
            raise Refusal("correspondence-merges", f"{A.name}: served labels {strs[s]!r} and {a!r} share the string {s!r}")
        strs[s] = a


def string_correspondence(A: Side, B: Side, declared: Mapping | None = None) -> Correspondence:
    """psi DECLARED BY STRING: psi(a) = the label of B whose declared string equals a's, built from the two decode maps
    alone -- never from the tables' co-occurrence. Refused: a string that two of B's labels share where A serves it
    (`decode-ambiguous`); two of A's SERVED labels with one string, which psi would merge (`correspondence-merges`); an
    explicitly `declared` map differing from the string identity at any pair it names
    (`correspondence-not-string-identity`: a fitted or relabelling map)."""
    pairs = _string_pairs(A, B)
    if declared is not None:
        for a, b in declared.items():
            if a not in A.decode or b not in B.decode or A.decode[a] != B.decode[b] or pairs.get(a) != b:
                raise Refusal("correspondence-not-string-identity",
                              f"{A.name} {a!r} ({A.decode.get(a)!r}) -> {B.name} {b!r} ({B.decode.get(b)!r})")
    psi = Correspondence(A.name, B.name, pairs, "string")
    _check_psi(A, B, psi)
    return psi


def _cells(G: _Grid, Sm: int) -> dict:
    cells = {}
    for x in G.vertices():
        cells.setdefault(_skey(G, Sm, x), []).append(x)
    return cells


def _nu(values: Sequence, G: _Grid, Sm: int) -> tuple:
    """(nu_S, the majority program {cell key: answer}): per S-cell, its size less its largest one-answer count; the
    cell's program entry is the first-occurring of its most frequent answers."""
    nu, prog = 0, {}
    for k, xs in _cells(G, Sm).items():
        counts = {}
        for x in xs:
            counts[values[x]] = counts.get(values[x], 0) + 1
        best = max(counts.values())
        prog[k] = next(values[x] for x in xs if counts[values[x]] == best)
        nu += len(xs) - best
    return nu, prog


def nuisance_count(table, S: Iterable, labels: Mapping | None = None) -> tuple:
    """PJ's D2 as a verdict (kind `nuisance-count`). For the declared factor set S: nu_S = sum over the S-cells of
    (size - the largest one-answer count). The cell-majority program, RUN on every member, disagrees with the table at
    exactly nu_S members (attainment, checked); nu_S = 0 iff S is a junta (tied to `factors_through`). That nu_S is the
    LEAST disagreement of the table with any program of S is D2's written proof (a constant meets a cell at most at the
    cell's majority count); the gate confirms it by enumerating every program of S. Returns (verdict, program)."""
    G, served = _served(table, labels)
    Sm = G.mask(S)
    vals = [served(x) for x in G.vertices()]
    nu, prog = _nu(vals, G, Sm)
    run = sum(int(prog[_skey(G, Sm, x)] != vals[x]) for x in G.vertices())
    ft = factors_through(lambda x: vals[x], lambda x: _skey(G, Sm, x), G.vertices())
    em = {"members": Fraction(G.size), "cells": Fraction(len(prog)), "nu": Fraction(nu),
          "majority_program_disagreements": Fraction(run), "attainment_gap": Fraction(run - nu),
          "junta_fibres_split": ft.emitted["fibres_split"],
          "nu_zero_iff_junta_violation": Fraction(int((nu == 0) != ft.holds))}
    shown = ", ".join(f"{k or '()'}: {v!r}" for k, v in sorted(prog.items())[:8])
    v = decide(KIND_NU, "nu_S: the least disagreement of the served table with any program of S (D2)", em,
               [("the majority program attains nu", "attainment_gap", "==", 0),
                ("nu = 0 iff S is a junta", "nu_zero_iff_junta_violation", "==", 0)],
               notes=f"S = {G.coalition(Sm)}; majority program {shown}")
    return v, {"factors": list(G.names(Sm)), "table": prog}


def _binding_counts(side: Side) -> tuple:
    cert = sum(int(b[0] == "certified") for b in side.binding)
    mism = sum(int(b[0] == "certified" and b[1] != side.table.values[x]) for x, b in enumerate(side.binding))
    return cert, side.table.size - cert, mism


def program_agreement(A: Side, B: Side, psi: Correspondence, S: Iterable, require: str = "certified") -> Verdict:
    """TWO MODELS SERVE ONE PROGRAM OF S on the declared product under the declared correspondence (kind
    `program-agreement`): psi(A(x)) = B(x) at every member; both tables programs of S (nu_S = 0), their recovered
    programs equal cell by cell under psi; every certified binding proving its table's label; and, with
    `require="certified"`, every member of both sides certified. psi is re-checked against the two decode maps (the
    string identity, no merge). Emitted at every call: the agreements and disagreements (the disagreeing members in the
    notes), both sides' binding counts, nu_S of psi o A, A and B, and D2's lower bound |nu_S(psi o A) - nu_S(B)| on the
    disagreements -- a theorem check that holds whatever the tables (nu_S is a distance to the set of programs of S)."""
    if require not in ("certified", "typed"):
        raise Refusal("unknown-binding-requirement", f"{require!r}: 'certified' or 'typed'")
    GA, GB = A.table, B.table
    if (GA.factors, GA.levels) != (GB.factors, GB.levels):
        raise Refusal("family-differs", f"{A.name} on {GA.factors} {GA.levels}; {B.name} on {GB.factors} {GB.levels}")
    if (psi.a, psi.b) != (A.name, B.name):
        raise Refusal("correspondence-sides", f"psi maps {psi.a} -> {psi.b}; the verdict compares {A.name} -> {B.name}")
    _check_psi(A, B, psi)
    Sm = GA.mask(S)
    img = [psi.image(a) for a in GA.values]
    bvals = list(GB.values)
    dis = [x for x in GA.vertices() if img[x] != bvals[x]]
    ca, ta, ma = _binding_counts(A)
    cb, tb, mb = _binding_counts(B)
    nu_psiA, pA = _nu(img, GA, Sm)
    nu_A, _ = _nu(list(GA.values), GA, Sm)
    nu_B, pB = _nu(bvals, GB, Sm)
    lower = abs(nu_psiA - nu_B)
    em = {"members": Fraction(GA.size), "agreements": Fraction(GA.size - len(dis)), "disagreements": Fraction(len(dis)),
          "certified_A": Fraction(ca), "typed_A": Fraction(ta), "certified_B": Fraction(cb), "typed_B": Fraction(tb),
          "binding_mismatches": Fraction(ma + mb), "nu_A": Fraction(nu_A), "nu_psiA": Fraction(nu_psiA),
          "nu_B": Fraction(nu_B), "psi_count_change": Fraction(nu_psiA - nu_A), "d2_lower_bound": Fraction(lower),
          "d2_bound_violation": Fraction(int(len(dis) < lower))}
    claims = [("no member disagrees", "disagreements", "==", 0),
              ("every certified binding proves its table's label", "binding_mismatches", "==", 0),
              ("psi keeps A's count (no merge)", "psi_count_change", "==", 0),
              ("D2: the disagreements reach |nu_S(psi A) - nu_S(B)| (theorem check)", "d2_bound_violation", "==", 0),
              (f"{A.name} serves a program of S", "nu_psiA", "==", 0), (f"{B.name} serves a program of S", "nu_B", "==", 0)]

    def dec(v):
        return f"{v[0]}:{A.decode.get(v[1])!r}" if isinstance(v, tuple) else repr(B.decode.get(v, v))
    notes = [f"S = {GA.coalition(Sm)}"]
    if nu_psiA == 0 and nu_B == 0:
        cells = sorted(set(pA) | set(pB))
        em["program_cell_mismatches"] = Fraction(sum(int(pA.get(k) != pB.get(k)) for k in cells))
        claims.append(("the two recovered programs equal under psi, cell by cell", "program_cell_mismatches", "==", 0))
        notes.append("programs " + "; ".join(f"{k or '()'}: {dec(pA.get(k))} / {dec(pB.get(k))}" for k in cells[:8]))
    if require == "certified":
        claims += [(f"every member of {A.name} certified", "typed_A", "==", 0),
                   (f"every member of {B.name} certified", "typed_B", "==", 0)]
    if dis:
        notes.append("disagree at " + ", ".join(f"{GA.key(x)} ({dec(img[x])} vs {dec(bvals[x])})" for x in dis[:8]))
    return decide(KIND_AGREE, f"{A.name} and {B.name} serve one program of S on the declared product under psi", em,
                  claims, notes="; ".join(notes))


# -- program agreement among n served tables (track M, lane A3) ---------------------------------------------------------

KIND_AGREE_N = "program-agreement-n"


def _string_tables(sides: Sequence) -> list:
    """Each side's served table read as STRINGS: member by member, the served label's declared string."""
    return [[s.decode[a] for a in s.table.values] for s in sides]


def _composition(sides: Sequence, psi: Mapping) -> tuple:
    """(checked, violations) of psi_jk(psi_ij(a)) = psi_ik(a) over every ordered triple of distinct sides and every
    label side i serves, wherever psi_ij(a) has a counterpart that psi_jk declares."""
    n, checked, bad = len(sides), 0, 0
    for i, j, k in itertools.permutations(range(n), 3):
        for a in sides[i].served():
            b = psi[i, j].pairs.get(a)
            if b is None or b not in psi[j, k].pairs:
                continue
            checked += 1
            bad += int(psi[j, k].pairs[b] != psi[i, k].pairs.get(a, ("absent", a)))
    return checked, bad


def _route(sides: Sequence, psi: Mapping, strs: Sequence) -> int:
    """The members and ordered pairs at which psi-agreement differs from string equality."""
    bad = 0
    for (i, j), p in psi.items():
        A, B = sides[i].table.values, sides[j].table.values
        bad += sum(int((p.image(A[x]) == B[x]) != (strs[i][x] == strs[j][x])) for x in range(len(A)))
    return bad


def program_agreement_n(sides: Sequence, S: Iterable, require: str = "certified") -> Verdict:
    """N MODELS SERVE ONE PROGRAM OF S on the declared product under the correspondence declared by string (kind
    `program-agreement-n`). Every ordered pair's psi is built here by `string_correspondence` from the two decode maps
    alone -- never taken from the caller -- and every ordered pair's `program_agreement` is issued (at
    require='typed': the certification requirement is checked once per side, so a typed member fails that side's
    predicate alone). A second route uses no psi: each side's table read as STRINGS is compared member by member, each
    side's nu_S is computed on its string table and, when every nu_S is 0, the recovered string programs cell by cell.
    Holds iff every ordered pair holds, no member's strings differ, every nu_S is 0, the string programs are equal, no
    binding mismatches, and (require='certified') every member of every side is certified. Emitted at every call: per
    ordered pair its agreements, D2 lower bound and slack (disagreements less the bound; 0 with one side's nu_S = 0
    says that side's program is a nearest program of S to the other's table); per side nu_S and the binding counts;
    the members whose strings differ, named in the notes; and three theorem checks that hold whatever the tables --
    D2 at every ordered pair, COMPOSITION psi_jk(psi_ij(a)) = psi_ik(a), and ROUTE: psi-agreement equals string
    equality at every ordered pair and member (under unique decodes on the served strings they are one statement, so
    agreement is transitive through the strings)."""
    if require not in ("certified", "typed"):
        raise Refusal("unknown-binding-requirement", f"{require!r}: 'certified' or 'typed'")
    sides = list(sides)
    if len(sides) < 2:
        raise Refusal("agreement-sides", f"{len(sides)} side(s): an agreement compares at least two")
    names = [s.name for s in sides]
    if len(set(names)) != len(names):
        raise Refusal("agreement-sides", f"two sides share a name: {names}")
    G = sides[0].table
    for s in sides[1:]:
        if (s.table.factors, s.table.levels) != (G.factors, G.levels):
            raise Refusal("family-differs", f"{names[0]} on {G.factors} {G.levels}; {s.name} on {s.table.factors} "
                          f"{s.table.levels}")
    Sm = G.mask(S)
    order = list(itertools.permutations(range(len(sides)), 2))
    psi = {(i, j): string_correspondence(sides[i], sides[j]) for i, j in order}
    pv = {(i, j): program_agreement(sides[i], sides[j], psi[i, j], S, "typed") for i, j in order}
    strs = _string_tables(sides)
    differ = [x for x in G.vertices() if len({t[x] for t in strs}) > 1]
    nus = [_nu(t, G, Sm) for t in strs]
    comp_n, comp_bad = _composition(sides, psi)
    em = {"members": Fraction(G.size), "sides": Fraction(len(sides)), "ordered_pairs": Fraction(len(order)),
          "pairs_failing": Fraction(sum(int(not v.holds) for v in pv.values())),
          "all_agree": Fraction(G.size - len(differ)), "strings_differ": Fraction(len(differ)),
          "binding_mismatches": Fraction(sum(_binding_counts(s)[2] for s in sides)),
          "composition_checked": Fraction(comp_n), "composition_violations": Fraction(comp_bad),
          "route_mismatches": Fraction(_route(sides, psi, strs)),
          "d2_violations": Fraction(sum(int(v.emitted["d2_bound_violation"]) for v in pv.values()))}
    for (i, j), v in pv.items():
        tag = f"{names[i]}->{names[j]}"
        em[f"agreements[{tag}]"] = v.emitted["agreements"]
        em[f"d2_lower[{tag}]"] = v.emitted["d2_lower_bound"]
        em[f"d2_slack[{tag}]"] = v.emitted["disagreements"] - v.emitted["d2_lower_bound"]
    for s, (nu, _) in zip(sides, nus):
        c, t, _m = _binding_counts(s)
        em[f"nu[{s.name}]"], em[f"certified[{s.name}]"], em[f"typed[{s.name}]"] = Fraction(nu), Fraction(c), Fraction(t)
    claims = [("every ordered pair serves one program of S under psi", "pairs_failing", "==", 0),
              ("no member's strings differ across the sides", "strings_differ", "==", 0)]
    claims += [(f"{n} serves a program of S", f"nu[{n}]", "==", 0) for n in names]
    notes = [f"S = {G.coalition(Sm)}; sides {', '.join(names)}"]
    if all(nu == 0 for nu, _ in nus):
        cells = sorted(set().union(*(p for _, p in nus)))
        em["program_cell_mismatches"] = Fraction(sum(int(len({p.get(k) for _, p in nus}) > 1) for k in cells))
        claims.append(("the recovered string programs equal cell by cell", "program_cell_mismatches", "==", 0))
        notes.append("programs " + "; ".join(f"{k or '()'}: " + " / ".join(repr(p.get(k)) for _, p in nus)
                                             for k in cells[:8]))
    claims += [("every certified binding proves its table's label", "binding_mismatches", "==", 0),
               ("D2 at every ordered pair (theorem check)", "d2_violations", "==", 0),
               ("composition: psi_jk(psi_ij(a)) = psi_ik(a) (theorem check)", "composition_violations", "==", 0),
               ("route: psi-agreement is string equality at every pair and member (theorem check)",
                "route_mismatches", "==", 0)]
    if require == "certified":
        claims += [(f"every member of {n} certified", f"typed[{n}]", "==", 0) for n in names]
    if differ:
        notes.append("strings differ at " + ", ".join(f"{G.key(x)} (" + ", ".join(f"{n} {t[x]!r}" for n, t in
                                                                                  zip(names, strs)) + ")"
                                                      for x in differ[:8]))
    failing = [f"{names[i]}->{names[j]}" for (i, j), v in pv.items() if not v.holds]
    if failing:
        notes.append("pairs failing " + ", ".join(failing))
    return decide(KIND_AGREE_N, f"{', '.join(names)} serve one program of S on the declared product under psi by string",
                  em, claims, notes="; ".join(notes))

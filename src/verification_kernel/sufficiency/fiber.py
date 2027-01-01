"""sufficiency/fiber.py — TIER 0: the finite fiber test (FM.242).

The cheapest and most general form of the sufficiency question. Needs no model, no Jacobian, no
forward — it runs on ANY banked census today.

FM.242 (the finite factorization theorem):

    F = G∘ρ   ⟺   [ρ(x) = ρ(x′) ⟹ F(x) = F(x′)]

i.e. `ρ` is sufficient for `F` exactly when `F` is CONSTANT ON EVERY FIBER of `ρ`. The exact
decomposition of that statement on a finite population is the law of total variance, which holds by
construction (it is an identity, not a fit — the residual → 0 discipline applies to the identity
itself, and `r_alg` reports it):

    Var(F) = E[Var(F|ρ)]  +  Var(E[F|ρ])
             ‾‾‾‾‾‾‾‾‾‾‾     ‾‾‾‾‾‾‾‾‾‾‾
             the SUFFICIENCY   carried
             RESIDUAL          by ρ

The WITHIN-FIBER term is the sufficiency residual. Zero ⟺ ρ determines F on the observed population.

WHY THIS DRAWER EXISTS AT ALL. Every ATLAS reader answers "does this account CLOSE?" (the terminal
fan, the neuron partition, the minimum deciding set, the bridge Gram, the preactivation account).
Closure is an identity at grain `G`. Sufficiency is a statement about grain `G+1`, and a closing
account implies NOTHING about it. FM §19.9's residual tuple has a slot for exactly this — `r_parent`,
the no-bypass/future-fiber residual — and no banked ATLAS result has ever reported it.

THE TWO GUARDS, both load-bearing:

  * `singleton_share` — a partition of singletons has `within == 0` BY CONSTRUCTION and proves
    nothing (the FM.720/FM.294 tautology trap). An all-singleton partition VOIDs; a partially
    singleton one reports its share so the reader can see the tautology creeping in. Binning is
    part of the object: a finer binning trivially drives `within` toward zero.
  * `max_within_fiber_spread` — the TAIL, not the mean. A set-level claim carried by a few members
    must not be summarised by an average.

NO VERDICTS, NO EPSILONS. There is no `sufficient: bool` field. A zero total variance, an empty
input, a non-finite value, an all-singleton partition, or a binning with no populated fibers returns
a typed `Void` with a reason code — never `1e-12`.

THE ONE RULE OF EVIDENCE: this module is pure arithmetic on caller-supplied banked arrays. It never
runs a model, never installs a hook, never mutates a parameter.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from itertools import permutations

import numpy as np

from .void import Void, is_void

__all__ = ["FiberResidual", "NullBand", "fiber_residual", "fiber_residual_null"]

# Exhaustive permutation enumeration is used whenever the full symmetric group is no larger than
# this (N ≤ 7). Beyond it the null is a SEEDED finite Monte Carlo with the plus-one rule.
_MAX_EXACT_PERMUTATIONS = 5040


# ================================================================== the returned records
@dataclass
class FiberResidual:
    """The exact law-of-total-variance decomposition on the supplied finite population.

    Every numeric field is either an exact value or a `Void`. `within`/`between`/`total`/
    `residual_share`/`max_within_fiber_spread` are per output column (shape `(m,)`) when `future` is
    a matrix. `void` is `None` on a live read and a `Void` when the object refuses (and then EVERY
    score field is that same `Void` — a refused object never leaks a number).
    """

    within: object                  # E[Var(F|ρ)] — THE SUFFICIENCY RESIDUAL
    between: object                 # Var(E[F|ρ]) — carried by ρ
    total: object                   # Var(F)
    residual_share: object          # within / total, only when total > 0
    n_fibers: int
    fiber_sizes: np.ndarray
    singleton_share: float          # THE VACUITY GUARD
    max_within_fiber_spread: object # the tail (max over fibers of the within-fiber peak-to-peak)
    r_alg: object                   # |within + between − total| — the identity's closure residual
    binning_spec: str
    n: int
    n_outputs: int
    void: object = None

    @property
    def pooled_within(self):
        """`within` summed over output columns — the scalar the permutation null runs on."""
        if is_void(self.within):
            return self.within
        return float(np.sum(self.within))


@dataclass
class NullBand:
    """The label-permutation null for the pooled within-fiber residual.

    Permuting ρ's labels against F destroys any relation while preserving BOTH marginals. The band's
    REACHABLE RANGE (`null_min` … `null_max`) is reported so a bar can be checked against it BEFORE
    it is frozen (napkin 20b): a partition whose `within` cannot fall below some floor gives a
    vacuous bar, and a null that cannot move the statistic at all VOIDs as `zero_width_null` —
    the exact FM.365/FM.366 defect this drawer refuses to reproduce.
    """

    observed: object
    draws: np.ndarray
    null_min: object
    null_p05: object
    null_p50: object
    null_p95: object
    null_max: object
    p_low: object                   # (1 + #{null ≤ obs}) / (1 + n) — the sufficiency direction
    p_high: object                  # (1 + #{null ≥ obs}) / (1 + n)
    n_draws: int
    exact: bool
    seed: int
    binning_spec: str
    void: object = None

    @property
    def reachable_range(self):
        """The (min, max) the statistic actually REACHES under the null. Print this before freezing
        any bar — a bar outside it can never fail."""
        if is_void(self.null_min):
            return self.null_min
        return (float(self.null_min), float(self.null_max))


# ================================================================== binning (part of the object)
def _as_2d(a):
    a = np.asarray(a)
    return a[:, None] if a.ndim == 1 else a


def _fiber_keys(rho, binning):
    """Map ρ (N,) or (N,k) to a hashable fiber key per row, under the DECLARED coarsening.

    `binning=None` gives exact-value fibers (bit-exact float equality / categorical identity).
    `("quantile", B)` / `("width", B)` coarsen each column into B bins; a callable receives the raw
    ρ and must return a per-row key. The spec string is returned and travels with the record — the
    residual is only defined relative to its declared coarsening."""
    R = _as_2d(rho)
    if callable(binning):
        keys = np.asarray(binning(rho), dtype=object).ravel()
        if keys.shape[0] != R.shape[0]:
            raise ValueError(f"binning callable returned {keys.shape[0]} keys for {R.shape[0]} rows")
        return [tuple([k]) if not isinstance(k, tuple) else k for k in keys], "callable"
    if binning is None:
        if R.dtype.kind in "fc":                                     # exact float fibers (bit-exact)
            cols = [R[:, j] for j in range(R.shape[1])]
        else:                                                        # categorical / integer
            cols = [R[:, j] for j in range(R.shape[1])]
        return [tuple(row) for row in zip(*cols)], "exact"
    if not (isinstance(binning, (tuple, list)) and len(binning) == 2):
        raise ValueError(f"binning must be None, a callable, or (kind, B); got {binning!r}")
    kind, B = binning[0], int(binning[1])
    if kind not in ("quantile", "width"):
        raise ValueError(f"binning kind must be 'quantile' or 'width'; got {kind!r}")
    if B < 1:
        raise ValueError(f"binning bin count must be >= 1; got {B}")
    if R.dtype.kind not in "fiu":
        raise ValueError("quantile/width binning needs a numeric rho")
    Rf = R.astype(np.float64)
    idx = np.zeros(Rf.shape, dtype=np.int64)
    for j in range(Rf.shape[1]):
        col = Rf[:, j]
        if kind == "quantile":
            edges = np.quantile(col, np.linspace(0.0, 1.0, B + 1)[1:-1]) if B > 1 else np.array([])
        else:
            lo, hi = float(col.min()), float(col.max())
            edges = np.linspace(lo, hi, B + 1)[1:-1] if B > 1 and hi > lo else np.array([])
        idx[:, j] = np.searchsorted(edges, col, side="right")
    return [tuple(int(v) for v in row) for row in idx], f"{kind}:{B}"


# ================================================================== Tier 0 — the fiber residual
def fiber_residual(rho, future, *, binning=None, weights=None):
    """THE SUFFICIENCY RESIDUAL of the proposed coordinate `ρ` for the higher-grain quantity `F`
    (FM.242), exact on the supplied finite population — no estimation, no fit.

    `rho`     : (N,) or (N,k) — the proposed coordinate's value per state (float or categorical).
    `future`  : (N,) or (N,m) — the future / higher-grain quantity.
    `binning` : the DECLARED coarsening (see `_fiber_keys`). It is part of the object: report it.
    `weights` : optional non-negative population weights.

    Returns a `FiberResidual`. The identity `within + between == total` closes to the fp floor by
    construction and is RETURNED as `r_alg` — a nonzero `r_alg` is a bug in this reader, not a
    finding about the data.

    VOIDs (typed, never epsilonised): empty input; any non-finite value; zero weight mass; a binning
    with no populated fibers; an ALL-SINGLETON partition (`within == 0` by construction — the
    tautology trap); zero total variance (there is nothing for ρ to explain)."""
    R = _as_2d(np.asarray(rho))
    F = _as_2d(np.asarray(future, np.float64)).astype(np.float64)
    n = R.shape[0]
    m = F.shape[1] if F.size else 0
    void_stub = dict(n_fibers=0, fiber_sizes=np.zeros(0, np.int64), singleton_share=float("nan"),
                     n=n, n_outputs=m)

    def _voided(v, spec="exact"):
        return FiberResidual(within=v, between=v, total=v, residual_share=v,
                             max_within_fiber_spread=v, r_alg=v, binning_spec=spec,
                             void=v, **void_stub)

    if n == 0 or F.shape[0] == 0:
        return _voided(Void("empty_input", {"n": int(n)}))
    if F.shape[0] != n:
        raise ValueError(f"rho has {n} rows but future has {F.shape[0]}")
    if not np.all(np.isfinite(F)) or (R.dtype.kind in "fc" and not np.all(np.isfinite(R.astype(np.float64)))):
        return _voided(Void("non_finite_input", {"n": int(n)}))

    w = np.ones(n, np.float64) if weights is None else np.asarray(weights, np.float64).ravel()
    if w.shape[0] != n:
        raise ValueError(f"weights has {w.shape[0]} entries for {n} rows")
    if not np.all(np.isfinite(w)) or np.any(w < 0.0):
        return _voided(Void("non_finite_input", {"where": "weights"}))
    W = float(w.sum())
    if W <= 0.0:
        return _voided(Void("zero_weight_mass", {"weight_sum": W}))
    w = w / W

    keys, spec = _fiber_keys(R, binning)
    groups = {}
    for i, k in enumerate(keys):
        groups.setdefault(k, []).append(i)
    n_fibers = len(groups)
    # `_fiber_keys` emits exactly one key per row and n > 0 here, so at least one fiber is always
    # populated. If this ever trips it is a BUG IN THIS READER, not a finding about the data — so it
    # raises rather than VOIDing (a VOID reason that can never fire would be a decorative contract).
    if not (n_fibers > 0):
        raise AssertionError("internal: a non-empty input produced zero populated fibers")

    sizes = np.array([len(ix) for ix in groups.values()], np.int64)
    n_singletons = int(np.sum(sizes == 1))
    singleton_share = float(np.sum(sizes[sizes == 1])) / float(n)

    # --- the exact law-of-total-variance decomposition (weighted) ---
    mean = (w[:, None] * F).sum(axis=0)                              # E[F]
    within = np.zeros(m, np.float64)
    between = np.zeros(m, np.float64)
    spread = np.zeros(m, np.float64)
    for ix in groups.values():
        ix = np.asarray(ix, np.int64)
        Wg = float(w[ix].sum())
        if Wg <= 0.0:
            continue
        wg = w[ix] / Wg
        mg = (wg[:, None] * F[ix]).sum(axis=0)                       # E[F | ρ = key]
        dg = F[ix] - mg
        within += Wg * (wg[:, None] * dg * dg).sum(axis=0)           # Wg · Var(F | fiber)
        between += Wg * (mg - mean) ** 2                             # Wg · (E[F|fiber] − E[F])²
        spread = np.maximum(spread, F[ix].max(axis=0) - F[ix].min(axis=0))   # the TAIL, not the mean
    total = (w[:, None] * (F - mean) ** 2).sum(axis=0)               # Var(F)
    r_alg = float(np.max(np.abs(within + between - total))) if m else 0.0

    common = dict(n_fibers=n_fibers, fiber_sizes=sizes, singleton_share=singleton_share,
                  n=n, n_outputs=m, binning_spec=spec)

    # --- THE VACUITY GUARD, before any score is emitted ---
    if n_singletons == n_fibers:
        v = Void("singleton_partition",
                 {"n_fibers": n_fibers, "n": int(n), "binning": spec,
                  "note": "within == 0 by construction; the partition proves nothing"})
        return FiberResidual(within=v, between=v, total=v, residual_share=v,
                             max_within_fiber_spread=v, r_alg=v, void=v, **common)
    if float(np.max(total)) <= 0.0:
        v = Void("zero_total_variation", {"total": total.tolist(), "binning": spec})
        return FiberResidual(within=v, between=v, total=v, residual_share=v,
                             max_within_fiber_spread=v, r_alg=v, void=v, **common)

    if float(np.min(total)) <= 0.0:      # a per-column zero denominator: refuse the RATIO, not the read
        share = Void("zero_total_variation",
                     {"zero_columns": np.flatnonzero(total <= 0.0).tolist(),
                      "total": total.tolist()})
    else:
        share = within / total

    return FiberResidual(within=within, between=between, total=total, residual_share=share,
                         max_within_fiber_spread=spread, r_alg=r_alg, void=None, **common)


# ================================================================== the permutation null
def fiber_residual_null(rho, future, *, n_draws=1000, seed=0, binning=None, weights=None,
                        max_exact=_MAX_EXACT_PERMUTATIONS):
    """The label-permutation null for the pooled within-fiber residual.

    Permuting ρ's labels against F destroys any relation while preserving BOTH marginals — so the
    null answers "how small would `within` be by chance, at this partition, on this F?". EXACT by
    enumeration when `N! <= max_exact`; otherwise a SEEDED finite Monte Carlo with the plus-one rule
    `p = (1 + #{null ≤ obs}) / (1 + n)`.

    The band's REACHABLE RANGE is a returned field. Print it before freezing any bar (napkin 20b).
    A null that cannot move the statistic VOIDs as `zero_width_null` rather than manufacturing a
    p-value out of a zero-width band (FM.365/FM.366)."""
    obs_rec = fiber_residual(rho, future, binning=binning, weights=weights)
    R = _as_2d(np.asarray(rho))
    n = R.shape[0]
    spec = obs_rec.binning_spec

    if obs_rec.void is not None:      # a VOID observation cannot be nulled — propagate its reason
        v = obs_rec.void
        return NullBand(observed=v, draws=np.zeros(0, np.float64), null_min=v, null_p05=v,
                        null_p50=v, null_p95=v, null_max=v, p_low=v, p_high=v, n_draws=0,
                        exact=False, seed=int(seed), binning_spec=spec, void=v)

    obs = obs_rec.pooled_within
    exact = math.factorial(n) <= int(max_exact)
    if exact:
        perms = list(permutations(range(n)))
    else:
        rng = np.random.default_rng(int(seed))
        perms = [rng.permutation(n) for _ in range(int(n_draws))]

    draws = np.empty(len(perms), np.float64)
    for j, p in enumerate(perms):
        rec = fiber_residual(R[np.asarray(p, np.int64)], future, binning=binning, weights=weights)
        draws[j] = float("nan") if rec.void is not None else rec.pooled_within
    finite = draws[np.isfinite(draws)]
    # Permuting ρ preserves the KEY MULTISET, so the partition's shape is identical on every draw:
    # a non-VOID observation guarantees non-VOID draws. A violation is a reader bug, not data.
    if not (finite.size == draws.size):
        raise AssertionError("internal: a permuted draw VOIDed where the observation did not")

    lo, hi = float(finite.min()), float(finite.max())
    nd = int(finite.size)
    if hi <= lo:      # the null CANNOT move the statistic — a vacuous bar by construction
        v = Void("zero_width_null", {"value": lo, "n_draws": nd, "binning": spec,
                                     "note": "the permutation is an invariance of the statistic"})
        return NullBand(observed=obs, draws=draws, null_min=v, null_p05=v, null_p50=v, null_p95=v,
                        null_max=v, p_low=v, p_high=v, n_draws=nd, exact=exact, seed=int(seed),
                        binning_spec=spec, void=v)

    return NullBand(
        observed=obs, draws=draws,
        null_min=lo, null_p05=float(np.quantile(finite, 0.05)),
        null_p50=float(np.quantile(finite, 0.50)), null_p95=float(np.quantile(finite, 0.95)),
        null_max=hi,
        p_low=float((1 + int(np.sum(finite <= obs))) / (1 + nd)),
        p_high=float((1 + int(np.sum(finite >= obs))) / (1 + nd)),
        n_draws=nd, exact=exact, seed=int(seed), binning_spec=spec, void=None)

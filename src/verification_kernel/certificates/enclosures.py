"""recovered/enclosures.py -- EXACT ENCLOSURES OF THE TRANSFORMER PRIMITIVES (2026-10-31).

The certificate kernel (`certificates.py`) certifies polynomial, rational, ReLU-readout and cone facts. A transformer
also runs exp (the softmax), the reciprocal square root (the LayerNorm radius 1/sqrt(var + eps)), tanh and GELU. This
module encloses each between EXACT RATIONALS on a declared exact input interval, for the REAL function -- not the
float kernel that computes it -- so a later lane can carry a declared box through attention, normalization and the
MLP. Every method returns a `Verdict` (`certificates.decide`) emitting `lo` and `hi` with lo <= f(x) <= hi for every
x in [a, b], and the premises its written theorems need, compared as decisive predicates. `--recovered-enclosures-check`
gates it on planted inputs against an independent high-precision evaluator.

WHAT EACH METHOD ENCLOSES (a verdict checks its written theorem's premises as decisive predicates, never re-derives
its conclusion; the theorems, T3, are in `mechanics/developments/RECOVERED_COMPUTATION_CORE_PROOFS.md`):

  exp      the Taylor series after halving, with its Lagrange remainder; relative on both sides of zero
  tanh     through expm1(2x); 1 + tanh(u) = 2 / (1 + e^(-2u)) where a tail must stay relative (the tanh GELU)
  logistic sigma(x) = 1 / (1 + e^-x), increasing: opposite exp bounds at the two ends
  erf      the alternating series cut where its terms decrease, the erfc tail bound past it
  rsqrt    Newton's iteration PROPOSES; lo and hi stand only when the exact squaring checks compare
  pi       Machin's formula; sqrt 2, 1/sqrt 2, sqrt(2/pi), 2/sqrt pi and 1/sqrt(2 pi) through the rsqrt check against the
           ENCLOSED pi -- a constant never enters as a float
  softmax  each entry at OPPOSITE endpoints of the score box (the all-low and all-high corners are not a bound); sum lo
           <= 1 <= sum hi checked
  GELU     both forms unimodal: the maximum at an endpoint, the minimum at the bracketed critical point
  G_NR     the serving engine's GELU (`erf.ts`'s 24 Chebyshev coefficients) as the real function of its printed formula
           (`gelu_cheb_formula`): the formula's outward interval evaluation on each sign branch and on `pieces`
           subintervals, the hull taken (inclusion isotonicity)

THE KINDS. `series-enclosure` (a constant from a series and its proved remainder), `monotone-enclosure` (a monotone
function's range from series enclosures at the two endpoints), `squaring-verified-enclosure` (a square-root
quantity accepted by exact squaring), `softmax-enclosure` (a row on a box of scores, opposite endpoints, sum checked),
`unimodal-enclosure` (one interior minimum, bracketed by certified signs), `interval-extension-enclosure` (a printed
formula's outward interval evaluation, inclusion isotonicity the theorem: G_NR).

PRECISION. `bits` is the knob: every intermediate is rounded OUTWARD to about bits + 8 significant bits (more where a
range reduction amplifies) and every series is cut at that tolerance, so a bound is sound at any bits >= 1 and its
width shrinks roughly as 2^-bits. Arguments past the horizon |x| > 2^16 are refused by `exp_enclosure` (the exact
rational would pass 94 000 bits); inside the composites they are clamped monotonically, which stays sound.

BLIND CLASS. A verdict encloses the real function on the interval it was handed. It cannot see whether the interval
holds the net's actual operands (the instance's binding), nor what a float kernel computes: a deployed exp, rsqrt or
GELU approximates the real function, and that distance is a separate, declared bound. The erf GELU's bound is
ABSOLUTE (about 2^-bits), not relative, on its negative side: 1 + erf(x / sqrt 2) is a difference near cancellation
there, and past x^2 / 2 >= 0.7 (w + 4) it is the one-sided [0, erfc tail bound]. (The tanh GELU stays relative: it
runs through 1 + tanh u = 2 / (1 + e^(-2u)).)
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import Callable, Sequence

from .core import Refusal, Verdict, decide, q, qvec

GELU_TANH_K = Fraction(44715, 1000000)   # the 0.044715 of the tanh-approximation GELU, exact as written
CONSTANTS = ("pi", "e", "sqrt2", "1/sqrt2", "sqrt(2/pi)", "2/sqrt(pi)", "1/sqrt(2pi)")

_HALF = Fraction(1, 2)
_GUARD = 8
_HORIZON = Fraction(1 << 16)


# ---- outward rounding --------------------------------------------------------------------------------------------

def _precision(bits) -> int:
    if isinstance(bits, bool) or not isinstance(bits, int) or bits < 1:
        raise Refusal("bad-precision", f"bits must be an int >= 1, got {bits!r}")
    return bits + _GUARD


def _round(x: Fraction, w: int, up: bool) -> Fraction:
    """x to `w` significant bits, toward +inf when `up` else toward -inf -- the only rounding this module does."""
    if x == 0:
        return x
    n, d = x.numerator, x.denominator
    s = w - (abs(n).bit_length() - d.bit_length())
    if s >= 0:
        m = n << s
        return Fraction(-((-m) // d) if up else m // d, 1 << s)
    d <<= -s
    return Fraction((-((-n) // d) if up else n // d) << -s)


def _dn(x: Fraction, w: int) -> Fraction:
    return _round(x, w, False)


def _up(x: Fraction, w: int) -> Fraction:
    return _round(x, w, True)


def _mag(x: Fraction) -> int:
    """An integer >= log2 |x| (0 for |x| <= 1): the extra bits an argument keeps so its rounding moves f by ~2^-w."""
    return max(0, abs(x.numerator).bit_length() - x.denominator.bit_length() + 1)


def _imul(x: tuple, y: tuple, w: int) -> tuple:
    ps = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
    return _dn(min(ps), w), _up(max(ps), w)


def _interval(a, b=None) -> tuple:
    a = q(a)
    b = a if b is None else q(b)
    if a > b:
        raise Refusal("empty-interval", f"[{a}, {b}]")
    return a, b


class _Premises:
    """The premises of the written series theorems, gathered over every evaluation one verdict makes and emitted with
    it as decisive predicates: the Lagrange constant 2 needs the reduced argument r <= 1/2 (`reduced_radius`, the
    largest seen); the alternating bracket needs N + 1 >= x^2 at the cut (`series_decrease_margin`, the smallest);
    the erfc tail bound needs x > 0 (`tail_argument_min`). `terms`, the longest series, is emitted unpredicated."""

    _SPEC = (("reduced_radius", max, "Lagrange premise r <= 1/2", "<=", _HALF),
             ("series_decrease_margin", min, "alternating premise N + 1 - x^2 >= 0", ">=", 0),
             ("tail_argument_min", min, "erfc tail premise x > 0", ">", 0),
             ("terms", max, None, None, None))

    def __init__(self):
        self.seen = {}

    def see(self, key: str, value) -> None:
        pick = next(s[1] for s in self._SPEC if s[0] == key)
        v = Fraction(value)
        self.seen[key] = v if key not in self.seen else pick(self.seen[key], v)

    def claims(self, em: dict) -> list:
        out = []
        for key, _, name, op, rhs in self._SPEC:
            if key in self.seen:
                em[key] = self.seen[key]
                if name:
                    out.append((name, key, op, rhs))
        return out


# ---- exp and tanh ------------------------------------------------------------------------------------------------

def _expm1_nonneg(x: Fraction, w: int, pr: _Premises) -> tuple:
    """lo <= expm1(x) <= hi for exact x >= 0: halve, sum, bound the remainder, undo the halving."""
    if x == 0:
        return Fraction(0), Fraction(0)
    r, s = x, 0
    while r > _HALF:
        r, s = r / 2, s + 1
    ww = w + s                                    # each undoing step at most doubles the relative width
    tol = r / (1 << ww)
    S, t, n = Fraction(0), r, 1                   # S = sum_{1 <= m < n} r^m / m!,  t = r^n / n!
    while 2 * t > tol:
        S, n = S + t, n + 1
        t = t * r / n
    pr.see("reduced_radius", r)
    pr.see("terms", n)
    lo, hi = _dn(S, ww), _up(S + 2 * t, ww)       # 0 <= R_n = e^xi r^n / n! <= 2 t
    for _ in range(s):
        lo, hi = _dn(lo * (lo + 2), ww), _up(hi * (hi + 2), ww)
    return lo, hi


def _exp_pt(x: Fraction, w: int, pr: _Premises) -> tuple:
    if x >= 0:
        lo, hi = _expm1_nonneg(x, w, pr)
        return _dn(1 + lo, w), _up(1 + hi, w)
    lo, hi = _expm1_nonneg(-x, w, pr)
    return _dn(1 / (1 + hi), w), _up(1 / (1 + lo), w)


def _exp_lo(x: Fraction, w: int, pr: _Premises) -> Fraction:
    """A lower bound of e^x, the argument rounded down first; clamped at the horizon (0 below -2^16, e^(2^16) above)."""
    if x < -_HORIZON:
        return Fraction(0)
    x = min(x, _HORIZON)
    return _exp_pt(_dn(x, w + _mag(x)), w, pr)[0]


def _exp_hi(x: Fraction, w: int, pr: _Premises):
    """An upper bound of e^x, the argument rounded up first; e^(-2^16) below the horizon, None (unbounded) above."""
    if x > _HORIZON:
        return None
    x = max(x, -_HORIZON)
    return _exp_pt(_up(x, w + _mag(x)), w, pr)[1]


def _tanh_pt(x: Fraction, w: int, pr: _Premises) -> tuple:
    if x < 0:
        lo, hi = _tanh_pt(-x, w, pr)
        return -hi, -lo
    cap = Fraction(w + 2, 2)                      # 1 - tanh(cap) < 2 e^-(w+2) < 2^-(w+1): past it [tanh(cap), 1]
    if x > cap:
        return _tanh_pt(cap, w, pr)[0], Fraction(1)
    lo, hi = _expm1_nonneg(2 * x, w, pr)
    return _dn(lo / (lo + 2), w), _up(hi / (hi + 2), w)


def _one_plus_tanh(u: tuple, w: int, pr: _Premises) -> tuple:
    """1 + tanh over the interval u: 2 / (1 + e^(-2u)), increasing in u and relative on both tails."""
    e_hi = _exp_hi(-2 * u[0], w, pr)
    lo = Fraction(0) if e_hi is None else _dn(2 / (1 + e_hi), w)
    return lo, _up(2 / (1 + _exp_lo(-2 * u[1], w, pr)), w)


# ---- erf ---------------------------------------------------------------------------------------------------------

def _in_erf_tail(x: Fraction, w: int) -> bool:
    return x * x >= Fraction(7, 10) * (w + 4)     # e^(-x^2) <= 2^-(w+4) (ln 2 < 7/10): the tail is as tight


def _erfc_tail_hi(x: Fraction, w: int, pr: _Premises) -> Fraction:
    """0 < erfc(x) < e^(-x^2) / (x sqrt pi) for x > 0 (erfc = (2/sqrt pi) int_x^inf e^(-t^2), and t/x >= 1 there)."""
    pr.see("tail_argument_min", x)
    return _up(_exp_hi(-x * x, w, pr) * _const("2/sqrt(pi)", w)[1] / (2 * x), w)


def _erf_nonneg(x: Fraction, w: int, pr: _Premises) -> tuple:
    if x == 0:
        return Fraction(0), Fraction(0)
    if _in_erf_tail(x, w):
        return max(Fraction(0), _dn(1 - _erfc_tail_hi(x, w, pr), w)), Fraction(1)
    k = _const("2/sqrt(pi)", w)
    x2 = x * x
    tol = min(x, Fraction(1)) / (1 << w)
    S, p, n, sign = Fraction(0), x, 0, 1          # p = x^(2n+1) / n!, the term t_n = p / (2n + 1)
    t = x
    while n + 1 < x2 or t > tol:
        S, n, sign = S + sign * t, n + 1, -sign
        p = p * x2 / n
        t = p / (2 * n + 1)
    pr.see("series_decrease_margin", n + 1 - x2)
    pr.see("terms", n)
    lo, hi = _imul((min(S, S + sign * t), max(S, S + sign * t)), k, w)   # the limit lies between S_n and S_(n+1)
    return max(Fraction(0), lo), min(Fraction(1), hi)


def _erf_pt(x: Fraction, w: int, pr: _Premises) -> tuple:
    if x < 0:
        lo, hi = _erf_nonneg(-x, w, pr)
        return -hi, -lo
    return _erf_nonneg(x, w, pr)


def _erf_lo(x: Fraction, w: int, pr: _Premises) -> Fraction:
    return _erf_pt(_dn(x, w + _mag(x)), w, pr)[0]


def _erf_hi(x: Fraction, w: int, pr: _Premises) -> Fraction:
    return _erf_pt(_up(x, w + _mag(x)), w, pr)[1]


# ---- the reciprocal square root, verified by squaring ------------------------------------------------------------

def _rsqrt_newton(v: Fraction, w: int) -> tuple:
    """Newton's iterate for 1/sqrt(v), v > 0, and its step count: a PROPOSAL; the squaring check decides."""
    e = v.numerator.bit_length() - v.denominator.bit_length()       # 2^(e-1) < v < 2^(e+1)
    t = (e + 2) // 2
    y = Fraction(1, 1 << t) if t >= 0 else Fraction(1 << -t)        # v y^2 in (1/8, 1): the iterates rise to 1/sqrt v
    for steps in range(1, 200):
        nxt = _dn(y * (3 - v * y * y) / 2, w)
        if abs(nxt - y) <= y / (1 << (w - 2)):
            return nxt, steps
        y = nxt
    return y, steps


def _rsqrt_bounds(v_lo: Fraction, v_hi: Fraction, w: int) -> tuple:
    """(lo, hi, newton_steps, repairs): Newton proposes at v_hi (for lo) and v_lo (for hi), each nudged outward by
    2^-(w-4) and widened until the exact squaring check accepts it."""
    y, s1 = _rsqrt_newton(v_hi, w)
    z, s2 = _rsqrt_newton(v_lo, w)
    repairs, gap = 0, Fraction(1, 1 << (w - 4))
    lo = _dn(y * (1 - gap), w)
    while lo > 0 and lo * lo * v_hi > 1:
        gap, repairs = 2 * gap, repairs + 1
        lo = _dn(y * (1 - gap), w) if gap < 1 else Fraction(0)
    gap = Fraction(1, 1 << (w - 4))
    hi = _up(z * (1 + gap), w)
    while hi * hi * v_lo < 1:
        gap, repairs = 2 * gap, repairs + 1
        hi = _up(z * (1 + gap), w)
    return lo, hi, s1 + s2, repairs


def _squaring_claims(em: dict, lo: Fraction, hi: Fraction, v_lo: Fraction, v_hi: Fraction, m=1) -> list:
    """The squaring predicates for m / sqrt(v) on [v_lo, v_hi], emitted into `em`."""
    em["lo_sq_v_hi"] = (lo / m) ** 2 * v_hi
    em["hi_sq_v_lo"] = (hi / m) ** 2 * v_lo
    em["v_lo"], em["v_hi"] = v_lo, v_hi
    return [("radicand positive", "v_lo", ">", 0),
            ("lower bound nonnegative", "lo", ">=", 0),
            ("ordered", "hi", ">=", lo),
            ("lower bound by squaring", "lo_sq_v_hi", "<=", 1),
            ("upper bound by squaring", "hi_sq_v_lo", ">=", 1)]


# ---- the constants -----------------------------------------------------------------------------------------------

@lru_cache(maxsize=None)
def _arctan_recip(m: int, w: int) -> tuple:
    """arctan(1/m), m >= 2, between consecutive partial sums of sum (-1)^n / ((2n+1) m^(2n+1)) (terms decreasing)."""
    tol = Fraction(1, 1 << (w + 6))
    S, n, sign, t = Fraction(0), 0, 1, Fraction(1, m)
    while t > tol:
        S, n, sign = S + sign * t, n + 1, -sign
        t = Fraction(1, (2 * n + 1) * m ** (2 * n + 1))
    return min(S, S + sign * t), max(S, S + sign * t), n


@lru_cache(maxsize=None)
def _pi(w: int) -> tuple:
    a_lo, a_hi, _ = _arctan_recip(5, w)
    b_lo, b_hi, _ = _arctan_recip(239, w)
    return _dn(16 * a_lo - 4 * b_hi, w), _up(16 * a_hi - 4 * b_lo, w)


def _radicand(name: str, w: int) -> tuple:
    """(v_lo, v_hi, m): the constant is m / sqrt(v) with v in [v_lo, v_hi] (pi's enclosure where pi enters)."""
    p_lo, p_hi = _pi(w)
    return {"1/sqrt2": (Fraction(2), Fraction(2), 1), "sqrt2": (Fraction(2), Fraction(2), 2),
            "sqrt(2/pi)": (p_lo / 2, p_hi / 2, 1), "2/sqrt(pi)": (p_lo, p_hi, 2),
            "1/sqrt(2pi)": (2 * p_lo, 2 * p_hi, 1)}[name]


@lru_cache(maxsize=None)
def _const(name: str, w: int) -> tuple:
    """(lo, hi) of a named constant at working precision w -- the enclosure `constant_enclosure` certifies."""
    if name == "pi":
        return _pi(w)
    if name == "e":
        return _exp_pt(Fraction(1), w, _Premises())
    v_lo, v_hi, m = _radicand(name, w)
    lo, hi, _, _ = _rsqrt_bounds(v_lo, v_hi, w)
    return m * lo, m * hi


def constant_enclosure(name: str, bits: int = 64, claims: Sequence[tuple] = ()) -> Verdict:
    """One of `CONSTANTS` between rationals. pi: Machin's alternating partial sums (`series-enclosure`); e: exp(1)
    by the halved Taylor series (`series-enclosure`); the square-root constants m / sqrt(v): Newton proposes, the
    exact squaring check against pi's enclosure accepts (`squaring-verified-enclosure`). Emits `lo`, `hi`, `width`."""
    w = _precision(bits)
    if name not in CONSTANTS:
        raise Refusal("unknown-constant", f"{name!r}; known: {', '.join(CONSTANTS)}")
    lo, hi = _const(name, w)
    em = {"lo": lo, "hi": hi, "width": hi - lo}
    if name == "pi":
        em["terms"] = Fraction(max(_arctan_recip(5, w)[2], _arctan_recip(239, w)[2]))
        em["arctan_argument_max"] = Fraction(1, 5)
        return decide("series-enclosure", "Machin: pi = 16 arctan(1/5) - 4 arctan(1/239), alternating partial sums",
                      em, [("ordered", "hi", ">=", lo),
                           ("alternating premise: arguments inside (0, 1)", "arctan_argument_max", "<", 1), *claims])
    if name == "e":
        pr = _Premises()
        _exp_pt(Fraction(1), w, pr)
        return decide("series-enclosure", "e = exp(1): halved Taylor series with its Lagrange remainder", em,
                      [("ordered", "hi", ">=", lo), *pr.claims(em), *claims])
    v_lo, v_hi, m = _radicand(name, w)
    if name in ("sqrt(2/pi)", "2/sqrt(pi)", "1/sqrt(2pi)"):
        em["pi_lo"], em["pi_hi"] = _pi(w)
    return decide("squaring-verified-enclosure", f"{name} = {m} / sqrt(v): Newton proposes, exact squaring accepts",
                  em, [*_squaring_claims(em, lo, hi, v_lo, v_hi, m), *claims])


# ---- the monotone primitives -------------------------------------------------------------------------------------

def exp_enclosure(a, b=None, bits: int = 64, claims: Sequence[tuple] = ()) -> Verdict:
    """exp on [a, b] (b omitted: the point a). exp is increasing: lo encloses exp(a) from below, hi exp(b) from above,
    each by the halved Taylor series and its Lagrange remainder. Emits `lo`, `hi`, `width`, `terms` and the premise
    `reduced_radius`; refuses |x| > 2^16 (`beyond-exp-horizon`)."""
    a, b = _interval(a, b)
    w = _precision(bits)
    if max(abs(a), abs(b)) > _HORIZON:
        raise Refusal("beyond-exp-horizon", f"[{a}, {b}] leaves |x| <= 2^16")
    pr = _Premises()
    lo = _exp_pt(_dn(a, w + _mag(a)), w, pr)[0]
    hi = _exp_pt(_up(b, w + _mag(b)), w, pr)[1]
    em = {"lo": lo, "hi": hi, "width": hi - lo}
    return decide("monotone-enclosure", "exp increasing; halved Taylor series with its Lagrange remainder", em,
                  [("ordered", "hi", ">=", lo), ("positive", "lo", ">", 0), *pr.claims(em), *claims])


def tanh_enclosure(a, b=None, bits: int = 64, claims: Sequence[tuple] = ()) -> Verdict:
    """tanh on [a, b]: increasing, tanh(x) = expm1(2x) / (expm1(2x) + 2) at each endpoint, odd. Emits `lo`, `hi`,
    `width` and the exp premises."""
    a, b = _interval(a, b)
    w = _precision(bits)
    pr = _Premises()
    lo = _tanh_pt(_dn(a, w + _mag(a)), w, pr)[0]
    hi = _tanh_pt(_up(b, w + _mag(b)), w, pr)[1]
    em = {"lo": lo, "hi": hi, "width": hi - lo}
    return decide("monotone-enclosure", "tanh increasing; tanh = expm1(2x) / (expm1(2x) + 2)", em,
                  [("ordered", "hi", ">=", lo), ("above -1", "lo", ">=", -1), ("below 1", "hi", "<=", 1),
                   *pr.claims(em), *claims])


def logistic_enclosure(a, b=None, bits: int = 64, claims: Sequence[tuple] = ()) -> Verdict:
    """The logistic sigma(x) = 1 / (1 + e^-x) on [a, b] (a squeeze-excitation gate, 2026-10-31): increasing, so lo
    encloses sigma(a) from below through an UPPER bound of e^-a, hi sigma(b) from above through a LOWER bound of e^-b
    (each by the halved Taylor series and its Lagrange remainder, relative on both sides); past the exp horizon the
    clamp is monotone (lo = 0, or e^-b's lower bound 0). Emits `lo`, `hi`, `width` and the exp premises."""
    a, b = _interval(a, b)
    w = _precision(bits)
    pr = _Premises()
    e_hi = _exp_hi(-a, w, pr)
    lo = Fraction(0) if e_hi is None else _dn(1 / (1 + e_hi), w)
    hi = _up(1 / (1 + _exp_lo(-b, w, pr)), w)
    em = {"lo": lo, "hi": hi, "width": hi - lo}
    return decide("monotone-enclosure", "logistic increasing; sigma = 1 / (1 + e^-x), exp by its halved Taylor series",
                  em, [("ordered", "hi", ">=", lo), ("nonnegative", "lo", ">=", 0), ("at most 1", "hi", "<=", 1),
                       *pr.claims(em), *claims])


def erf_enclosure(a, b=None, bits: int = 64, claims: Sequence[tuple] = ()) -> Verdict:
    """erf on [a, b]: increasing, its alternating Taylor series cut where the terms decrease (or the erfc tail bound)
    at each endpoint, 2/sqrt(pi) enclosed. Emits `lo`, `hi`, `width` and the series premises."""
    a, b = _interval(a, b)
    w = _precision(bits)
    pr = _Premises()
    lo, hi = _erf_lo(a, w, pr), _erf_hi(b, w, pr)
    em = {"lo": lo, "hi": hi, "width": hi - lo}
    return decide("monotone-enclosure", "erf increasing; alternating Taylor series past its peak, erfc tail", em,
                  [("ordered", "hi", ">=", lo), ("above -1", "lo", ">=", -1), ("below 1", "hi", "<=", 1),
                   *pr.claims(em), *claims])


def rsqrt_enclosure(a, b=None, eps=0, bits: int = 64, claims: Sequence[tuple] = ()) -> Verdict:
    """1/sqrt(v + eps) for v in [a, b] -- the LayerNorm radius, v the variance and eps the declared epsilon (exact:
    "1e-5" is 1/100000). Decreasing: lo at v_hi = b + eps, hi at v_lo = a + eps, each Newton's proposal accepted only
    by the exact squaring check, which the verdict compares on the declared box. Refuses v_lo <= 0."""
    a, b = _interval(a, b)
    e = q(eps)
    w = _precision(bits)
    v_lo, v_hi = a + e, b + e
    if not v_lo > 0:
        raise Refusal("nonpositive-radicand", f"var + eps reaches {v_lo}")
    lo, hi, steps, repairs = _rsqrt_bounds(_dn(v_lo, w + 2), _up(v_hi, w + 2), w)
    em = {"lo": lo, "hi": hi, "width": hi - lo, "newton_steps": Fraction(steps), "repairs": Fraction(repairs)}
    return decide("squaring-verified-enclosure", "1/sqrt decreasing; Newton proposes, exact squaring accepts", em,
                  [*_squaring_claims(em, lo, hi, v_lo, v_hi), *claims])


def rsqrt_check(v_lo, v_hi, lo, hi, claims: Sequence[tuple] = ()) -> Verdict:
    """The squaring check on a CALLER's claimed bounds: lo <= 1/sqrt(v) <= hi for every v in [v_lo, v_hi] iff
    lo >= 0, hi >= lo, lo^2 v_hi <= 1 and hi^2 v_lo >= 1. A guess (Newton's iterate, a float's lift) is a bound only
    once this holds."""
    v_lo, v_hi = _interval(v_lo, v_hi)
    lo, hi = q(lo), q(hi)
    if not v_lo > 0:
        raise Refusal("nonpositive-radicand", f"v reaches {v_lo}")
    em = {"lo": lo, "hi": hi, "width": hi - lo}
    return decide("squaring-verified-enclosure", "claimed 1/sqrt bounds, exact squaring", em,
                  [*_squaring_claims(em, lo, hi, v_lo, v_hi), *claims])


# ---- the softmax row ---------------------------------------------------------------------------------------------

def softmax_row_enclosure(s_lo: Sequence, s_hi: Sequence, bits: int = 64, claims: Sequence[tuple] = ()) -> Verdict:
    """The softmax of one row on the box s_lo[i] <= s_i <= s_hi[i] (the scores as they enter the exp: scaled, masked
    entries left out by the caller). Per entry, from OPPOSITE endpoints:

      lo[i] = 1 / (1 + sum_{j != i} exp(s_hi[j] - s_lo[i])),   hi[i] = 1 / (1 + sum_{j != i} exp(s_lo[j] - s_hi[i])),

    each the exact extremum of p_i over the box (attained at a corner). Emits `lo[i]`, `hi[i]`, `sum_lo`, `sum_hi`,
    `min_lo`, `max_hi`, `min_gap`; the sum constraint sum lo <= 1 <= sum hi is a decisive predicate."""
    lo_v, hi_v = qvec(s_lo), qvec(s_hi)
    if not lo_v or len(lo_v) != len(hi_v):
        raise Refusal("shape", "s_lo and s_hi must be nonempty and of one length")
    if any(l > h for l, h in zip(lo_v, hi_v)):
        raise Refusal("bad-box", "s_lo must be coordinatewise <= s_hi")
    w = _precision(bits)
    pr = _Premises()
    n = len(lo_v)
    em = {}
    for i in range(n):
        ups = [_exp_hi(hi_v[j] - lo_v[i], w, pr) for j in range(n) if j != i]
        dns = [_exp_lo(lo_v[j] - hi_v[i], w, pr) for j in range(n) if j != i]
        em[f"lo[{i}]"] = Fraction(0) if None in ups else _dn(1 / (1 + sum(ups, Fraction(0))), w)
        em[f"hi[{i}]"] = _up(1 / (1 + sum(dns, Fraction(0))), w)
    los = [em[f"lo[{i}]"] for i in range(n)]
    his = [em[f"hi[{i}]"] for i in range(n)]
    em.update(sum_lo=sum(los, Fraction(0)), sum_hi=sum(his, Fraction(0)), min_lo=min(los), max_hi=max(his),
              min_gap=min(h - l for l, h in zip(los, his)))
    return decide("softmax-enclosure", "p_i rises in s_i, falls in s_j: opposite endpoints per entry", em,
                  [("sum constraint, lower side", "sum_lo", "<=", 1), ("sum constraint, upper side", "sum_hi", ">=", 1),
                   ("entries nonnegative", "min_lo", ">=", 0), ("entries at most one", "max_hi", "<=", 1),
                   ("each entry ordered", "min_gap", ">=", 0), *pr.claims(em), *claims])


# ---- GELU: unimodal, its minimum bracketed by certified signs ----------------------------------------------------

def _gelu_tanh_u(x: Fraction, w: int) -> tuple:
    """u(x) = c (x + k x^3), c = sqrt(2/pi) enclosed (to |p| more bits, so u is tight in absolute terms)."""
    p = x + GELU_TANH_K * x ** 3
    wp = w + _mag(p)
    return _imul(_const("sqrt(2/pi)", wp), (p, p), wp)


def _gelu_tanh_point(x: Fraction, w: int, pr: _Premises) -> tuple:
    return _imul((x / 2, x / 2), _one_plus_tanh(_gelu_tanh_u(x, w), w, pr), w)


def _gelu_tanh_dsign(x: Fraction, w: int, pr: _Premises) -> tuple:
    """w(x) = 1 + e^(2u) + 2 x u'(x), u' = c (1 + 3 k x^2) -- the sign of g' (called on [-1, -1/2], u bounded)."""
    u = _gelu_tanh_u(x, w)
    e = (_exp_lo(2 * u[0], w, pr), _exp_hi(2 * u[1], w, pr))
    du = _imul(_const("sqrt(2/pi)", w), (1 + 3 * GELU_TANH_K * x * x,) * 2, w)
    t = _imul((2 * x, 2 * x), du, w)
    return _dn(1 + e[0] + t[0], w), _up(1 + e[1] + t[1], w)


def _gelu_tanh_floor(j0: Fraction, j1: Fraction, w: int, pr: _Premises) -> Fraction:
    """g >= (j0/2)(1 + tanh u(j1)) on [j0, j1], j1 <= 0: x >= j0 < 0 and 0 < 1 + tanh u(x) <= 1 + tanh u(j1)."""
    return _dn(j0 / 2 * _one_plus_tanh(_gelu_tanh_u(j1, w), w, pr)[1], w)


def _gelu_erf_arg(x: Fraction, w: int) -> tuple:
    wx = w + _mag(x)
    return _imul((x, x), _const("1/sqrt2", wx), wx)


def _gelu_erf_point(x: Fraction, w: int, pr: _Premises) -> tuple:
    """(x/2)(1 + erf y); far into the negative tail 1 + erf(y) = erfc(|y|) takes the tail bound itself, so the
    width there is the tail's size rather than 2^-w."""
    y = _gelu_erf_arg(x, w)
    yh = _up(y[1], w + _mag(y[1]))
    s_hi = _erfc_tail_hi(-yh, w, pr) if yh < 0 and _in_erf_tail(yh, w) else 1 + _erf_hi(y[1], w, pr)
    return _imul((x / 2, x / 2), (1 + _erf_lo(y[0], w, pr), s_hi), w)


def _gelu_erf_dsign(x: Fraction, w: int, pr: _Premises) -> tuple:
    """g'(x) = Phi(x) + x phi(x) itself, Phi = (1 + erf(x / sqrt 2)) / 2, phi = e^(-x^2/2) / sqrt(2 pi)."""
    y = _gelu_erf_arg(x, w)
    Phi = ((1 + _erf_lo(y[0], w, pr)) / 2, (1 + _erf_hi(y[1], w, pr)) / 2)
    h = -x * x / 2
    phi = _imul((_exp_lo(h, w, pr), _exp_hi(h, w, pr)), _const("1/sqrt(2pi)", w), w)
    t = _imul((x, x), phi, w)
    return _dn(Phi[0] + t[0], w), _up(Phi[1] + t[1], w)


def _gelu_erf_floor(j0: Fraction, j1: Fraction, w: int, pr: _Premises) -> Fraction:
    """g >= (j0/2)(1 + erf(j1 / sqrt 2)) on [j0, j1], j1 <= 0 (the same argument, erf increasing)."""
    return _dn(j0 / 2 * (1 + _erf_hi(_gelu_erf_arg(j1, w)[1], w, pr)), w)


@dataclass(frozen=True)
class _Unimodal:
    """One GELU form: `point` encloses g at an exact point; `dsign` encloses a function with the sign of g' that the
    written theorem proves strictly increasing; `floor` bounds g below on [j0, j1] with j1 <= 0."""

    theorem: str
    point: Callable
    dsign: Callable
    floor: Callable


_FORMS = {
    "tanh": _Unimodal("GELU (tanh form) unimodal: sign g' = sign w, w = 1 + e^(2u) + 2x u' strictly increasing",
                      _gelu_tanh_point, _gelu_tanh_dsign, _gelu_tanh_floor),
    "erf": _Unimodal("GELU (erf form) unimodal: sign g' = sign(Phi/phi + x), strictly increasing (Mills)",
                     _gelu_erf_point, _gelu_erf_dsign, _gelu_erf_floor),
}


@lru_cache(maxsize=None)
def _bracket(form: str, w: int) -> tuple:
    """(m_lo, m_hi, dsign_hi(m_lo), dsign_lo(m_hi)): bisection of [-1, -1/2] that moves an end only on a CERTIFIED
    sign (the enclosure of dsign excludes 0) and stops at width 2^-(bits+2) or at the first undecided midpoint."""
    f = _FORMS[form]
    pr = _Premises()
    m_lo, m_hi = Fraction(-1), Fraction(-1, 2)
    left, right = f.dsign(m_lo, w, pr)[1], f.dsign(m_hi, w, pr)[0]
    target = Fraction(1, 1 << (w - _GUARD + 2))
    while m_hi - m_lo > target:
        mid = (m_lo + m_hi) / 2
        d = f.dsign(mid, w, pr)
        if d[1] < 0:
            m_lo, left = mid, d[1]
        elif d[0] > 0:
            m_hi, right = mid, d[0]
        else:
            break
    return m_lo, m_hi, left, right


def _unimodal_enclosure(form: str, a, b, bits: int, claims: Sequence[tuple], consts: Sequence[str]) -> Verdict:
    f = _FORMS[form]
    a, b = _interval(a, b)
    w = _precision(bits)
    pr = _Premises()
    m_lo, m_hi, left, right = _bracket(form, w)
    ga, gb = f.point(a, w, pr), f.point(b, w, pr)
    if b <= m_lo:                                 # all left of x*: decreasing, the minimum at b
        lo, side = gb[0], -1
    elif a >= m_hi:                               # all right of x*: increasing, the minimum at a
        lo, side = ga[0], 1
    else:                                         # the minimizer clamp(x*, a, b) lies in [a, b] meet [m_lo, m_hi]
        lo, side = f.floor(max(a, m_lo), min(b, m_hi), w, pr), 0
    hi = max(ga[1], gb[1])                        # unimodal with a minimum: the maximum is at an endpoint
    em = {"lo": lo, "hi": hi, "width": hi - lo, "bracket_lo": m_lo, "bracket_hi": m_hi,
          "dsign_hi_at_bracket_lo": left, "dsign_lo_at_bracket_hi": right, "side": Fraction(side)}
    for name in consts:
        em[f"{name}_lo"], em[f"{name}_hi"] = _const(name, w)
    return decide("unimodal-enclosure", f.theorem, em,
                  [("decreasing left of the bracket", "dsign_hi_at_bracket_lo", "<", 0),
                   ("increasing right of the bracket", "dsign_lo_at_bracket_hi", ">", 0),
                   ("ordered", "hi", ">=", lo), *pr.claims(em), *claims])


def gelu_tanh_enclosure(a, b=None, bits: int = 64, claims: Sequence[tuple] = ()) -> Verdict:
    """g(x) = (x/2)(1 + tanh u), u = c (x + k x^3), c = sqrt(2/pi), k = 0.044715 -- the GPT-2 GELU as a real function.

    UNIMODAL (the written theorem). With E = e^(2u): 1 + tanh u = 2E / (1 + E) and sech^2 u = 4E / (1 + E)^2, so
    g'(x) = E / (1 + E)^2 * w(x), w(x) = 1 + E + 2x u'(x), u' = c (1 + 3k x^2) > 0, and
    w'(x) = 2u'(1 + E) + 12 c k x^2 > 0. w is strictly increasing with one zero x* (~ -0.7518): g falls on
    (-inf, x*] and rises on [x*, inf). The bracket is certified by w(m_lo) < 0 < w(m_hi); `side` is -1, 0 or 1 as
    [a, b] lies left of the bracket, meets it, or lies right of it. Emits `lo`, `hi`, the bracket, its two signs."""
    return _unimodal_enclosure("tanh", a, b, bits, claims, ("sqrt(2/pi)",))


def gelu_erf_enclosure(a, b=None, bits: int = 64, claims: Sequence[tuple] = ()) -> Verdict:
    """g(x) = (x/2)(1 + erf(x / sqrt 2)) = x Phi(x) -- the exact GELU as a real function.

    UNIMODAL (the written theorem). g'(x) = Phi(x) + x phi(x) = phi(x) w(x), w = Phi/phi + x, and
    w'(x) = 2 + x Phi(x)/phi(x) > 1, since for x < 0 the Mills bound Phi(x) = int_{|x|}^inf phi < phi(x)/|x| gives
    x Phi/phi > -1. w is strictly increasing with one zero x* (~ -0.7518); the rest as `gelu_tanh_enclosure`, the
    bracket certified by g'(m_lo) < 0 < g'(m_hi)."""
    return _unimodal_enclosure("erf", a, b, bits, claims, ("1/sqrt2",))


# ---- G_NR: the serving engine's Chebyshev-erfc GELU, by interval evaluation of its printed formula ---------------

def gelu_cheb_formula(Ar, x, sign: int, cof: Sequence):
    """The engine's GELU (`erf.ts`'s erfccheb, then `ops.gelu`) written ONCE against an arithmetic `Ar`, on the sign
    branch the formula takes (`sign` +1: x >= 0, -1: x < 0), in the printed operation order:

      xs = x / sqrt 2;  z = |xs|;  t = 2 / (2 + z);  ty = 4 t - 2;  d = dd = 0;
      for j = 23 .. 1:  (d, dd) = ((ty d - dd) + c_j, d);
      c = t exp((-(z z) + (c_0 + ty d) / 2) - dd);  erf = 1 - c  (x >= 0)  or  c - 1  (x < 0);
      g = (x / 2)(1 + erf).

    `Ar` supplies const, neg, add, sub, mul, add_c (a + constant), rsub_c (constant - a), rdiv (constant / a,
    a > 0), scale (by a power of two), mul_s12 (by 1/sqrt 2: the real constant, or Math.SQRT1_2 natively) and exp.
    The exact-rational interval arithmetic (`_ChebQ`), the float interval and derivative arithmetics (`composer`,
    `affine`) and the native running-error arithmetic (`native_bounds.gelu_cheb_contact`) all run this one text."""
    xs = Ar.mul_s12(x)
    z = xs if sign > 0 else Ar.neg(xs)
    t = Ar.rdiv(2, Ar.add_c(z, 2))
    ty = Ar.add_c(Ar.scale(t, 4), -2)
    d = dd = Ar.const(0)
    for j in range(len(cof) - 1, 0, -1):
        d, dd = Ar.add_c(Ar.sub(Ar.mul(ty, d), dd), cof[j]), d
    e = Ar.sub(Ar.add(Ar.neg(Ar.mul(z, z)), Ar.scale(Ar.add_c(Ar.mul(ty, d), cof[0]), 0.5)), dd)
    c = Ar.mul(t, Ar.exp(e))
    erf = Ar.rsub_c(1, c) if sign > 0 else Ar.add_c(c, -1)
    return Ar.mul(Ar.scale(x, 0.5), Ar.add_c(erf, 1))


class _ChebQ:
    """Exact-rational outward interval arithmetic at working precision w for `gelu_cheb_formula`: an interval is a
    pair (lo, hi) of Fractions; every result is rounded outward; exp through the halved Taylor series."""

    def __init__(self, w: int, pr: _Premises):
        self.w, self.pr = w, pr
        self.s12 = _const("1/sqrt2", w)

    def const(self, c):
        c = Fraction(c)
        return c, c

    @staticmethod
    def neg(a):
        return -a[1], -a[0]

    def add(self, a, b):
        return _dn(a[0] + b[0], self.w), _up(a[1] + b[1], self.w)

    def sub(self, a, b):
        return _dn(a[0] - b[1], self.w), _up(a[1] - b[0], self.w)

    def mul(self, a, b):
        return _imul(a, b, self.w)

    def add_c(self, a, c):
        c = Fraction(c)
        return _dn(a[0] + c, self.w), _up(a[1] + c, self.w)

    def rsub_c(self, c, a):
        c = Fraction(c)
        return _dn(c - a[1], self.w), _up(c - a[0], self.w)

    def rdiv(self, c, a):
        if not a[0] > 0:
            raise Refusal("nonpositive-divisor", f"{c} / [{a[0]}, {a[1]}]")
        c = Fraction(c)
        return _dn(c / a[1], self.w), _up(c / a[0], self.w)

    @staticmethod
    def scale(a, p):
        p = Fraction(p)
        return a[0] * p, a[1] * p

    def mul_s12(self, a):
        return _imul(a, self.s12, self.w + _mag(max(abs(a[0]), abs(a[1]))))

    def exp(self, a):
        hi = _exp_hi(a[1], self.w, self.pr)
        if hi is None:
            raise Refusal("beyond-exp-horizon", "the G_NR exponent leaves |x| <= 2^16")
        return _exp_lo(a[0], self.w, self.pr), hi


def gelu_cheb_enclosure(a, b=None, cof: Sequence = (), bits: int = 64, pieces: int = 1,
                        claims: Sequence[tuple] = ()) -> Verdict:
    """G_NR on [a, b] -- the serving engine's GELU as the REAL function of its printed formula (`gelu_cheb_formula`;
    the 24 Chebyshev coefficients `cof` exact, as stored: floats are lifted by their exact dyadic value, the one
    typed lift this method makes). [a, b] is split at 0 (the formula's two branches) and each part into `pieces`
    equal subintervals; each is evaluated in exact outward interval arithmetic and the hull taken. The theorem is
    inclusion isotonicity (every operation's interval holds the real image of every operand inside its operands'
    intervals), so lo <= g(x) <= hi on [a, b]; no monotonicity or unimodality of G_NR is used. Emits `lo`, `hi`,
    `width`, `coefficients`, `pieces_evaluated` and the exp premises; refuses an empty coefficient list."""
    a, b = _interval(a, b)
    if isinstance(pieces, bool) or not isinstance(pieces, int) or pieces < 1:
        raise Refusal("bad-pieces", repr(pieces))
    cq = tuple(Fraction(float(c)) if isinstance(c, float) else q(c) for c in cof)
    if len(cq) < 2:
        raise Refusal("chebyshev-coefficients", f"{len(cq)} coefficients; the recurrence needs at least 2")
    w = _precision(bits)
    pr = _Premises()
    Ar = _ChebQ(w, pr)
    parts = []
    if a < 0:
        parts.append((a, min(b, Fraction(0)) if b >= 0 else b, -1))
    if b >= 0:
        parts.append((max(a, Fraction(0)), b, 1))
    los, his, n = [], [], 0
    for lo_, hi_, sg in parts:
        for k in range(pieces):
            x0 = lo_ + (hi_ - lo_) * k / pieces
            x1 = lo_ + (hi_ - lo_) * (k + 1) / pieces
            v = gelu_cheb_formula(Ar, (x0, x1), sg, cq)
            los.append(v[0])
            his.append(v[1])
            n += 1
    lo, hi = min(los), max(his)
    em = {"lo": lo, "hi": hi, "width": hi - lo, "coefficients": Fraction(len(cq)), "pieces_evaluated": Fraction(n)}
    return decide("interval-extension-enclosure",
                  "G_NR's printed formula by outward interval evaluation on each sign branch (inclusion isotonicity)",
                  em, [("ordered", "hi", ">=", lo), ("every branch piece evaluated", "pieces_evaluated", ">=", 1),
                       *pr.claims(em), *claims])

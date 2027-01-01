"""Sharp continuity bound for the normalized finite-channel causal-primitives score."""

from math import isfinite, log, log1p
from operator import index


def causal_score_modulus(alphabet_size, row_tv):
    """Return the attained maximum score change at a supplied row-TV budget.

    The two stochastic channels use the same alphabet and uniform interventions.
    This evaluates the real theorem numerically. The return value is in [0, 1].
    """
    n = index(alphabet_size)
    if n < 2 or not isfinite(row_tv) or row_tv < 0:
        raise ValueError("Expected at least two states and a finite nonnegative TV budget")
    if row_tv == 0:
        return 0.0
    if row_tv >= (n - 1) / n:
        return 1.0
    entropy = -row_tv * log(row_tv) - (1 - row_tv) * log1p(-row_tv)
    return (entropy + row_tv * log(n - 1)) / log(n)


def causal_score_modulus_interval(alphabet_size, row_tv):
    """Enclose the ideal uniform-intervention score modulus for an exact rational TV budget.

    The endpoints are decimal strings, including at zero and at saturation.
    Each logarithm is correctly rounded to nearest by Decimal, then widened by
    one representable step on either side. All other operations round outwards.
    """
    from decimal import Context, Decimal, MAX_EMAX, MIN_EMIN, ROUND_CEILING, ROUND_FLOOR
    from fractions import Fraction

    n = index(alphabet_size)
    if n < 2 or isinstance(row_tv, bool) or not isinstance(row_tv, (int, str, Fraction)):
        raise ValueError("Supply at least two states and an exact rational TV budget")
    p = Fraction(row_tv)
    if p < 0:
        raise ValueError("The TV budget must be nonnegative")
    if p == 0:
        return {"lower": "0", "upper": "0"}
    if p >= Fraction(n - 1, n):
        return {"lower": "1", "upper": "1"}

    down = Context(prec=50, rounding=ROUND_FLOOR, Emax=MAX_EMAX, Emin=MIN_EMIN)
    up = down.copy()
    up.rounding = ROUND_CEILING

    def decimal_bound(rational, ctx):
        return ctx.divide(Decimal(rational.numerator), Decimal(rational.denominator))

    def log_bounds(rational):
        if rational == 1:
            return Decimal(0), Decimal(0)
        lo = down.next_minus(down.ln(decimal_bound(rational, down)))
        hi = up.next_plus(up.ln(decimal_bound(rational, up)))
        return max(Decimal(0), lo), hi

    # Every factor and ln argument is nonnegative and every ln argument is at least one.
    q = 1 - p
    lo, hi = Decimal(0), Decimal(0)
    for weight, arg in ((p, 1 / p), (q, 1 / q), (p, Fraction(n - 1))):
        log_lo, log_hi = log_bounds(arg)
        lo = down.add(lo, down.multiply(decimal_bound(weight, down), log_lo))
        hi = up.add(hi, up.multiply(decimal_bound(weight, up), log_hi))
    norm_lo, norm_hi = log_bounds(Fraction(n))
    return {"lower": str(max(Decimal(0), down.divide(lo, norm_hi))),
            "upper": str(min(Decimal(1), up.divide(hi, norm_lo)))}

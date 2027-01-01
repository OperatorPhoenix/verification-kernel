"""sufficiency/void.py — the TYPED VOID (the drawer's single most load-bearing type).

FM records the same defect across five drawers (the S3 class): a zero-width null laundered into a
`K=3` verdict (FM.365/FM.366), a `1e-12` denominator floor feeding hard `±0.05` labels (FM.429), a
signed ratio that is not in `[0,1]` (FM.426). Every one of them is the same move — a degenerate
denominator replaced by an epsilon so that a NUMBER comes out, and the number then carries a verdict.

This drawer does not do that. A zero norm, an empty fiber, a singular Gram, a zero total variance, or
an acyclic tape produces a `Void` — a first-class value with a REASON CODE and the diagnostic that
proves the degeneracy — never `1e-12`, never `1e-300`, never `nan`.

A `Void` is falsy, prints as `VOID(reason)`, and is NOT a float: arithmetic on it raises. That is
deliberate. A caller who wants a number must first decide what a degenerate case means; the reader
refuses to decide for them.
"""
from __future__ import annotations

from dataclasses import dataclass, field


# The complete reason vocabulary. A reason code outside this set is a bug (constructor enforces it) —
# the codes are part of the drawer's contract, not free-form prose.
VOID_REASONS = frozenset({
    # --- Tier 0 (fiber) ---
    "empty_input",              # no rows
    "non_finite_input",         # a NaN/inf in rho, future, or weights
    "zero_weight_mass",         # the population weights sum to zero
    "singleton_partition",      # EVERY fiber is a singleton: within == 0 by construction, proves
                                # nothing (the FM.720/FM.294 tautology trap)
    "zero_total_variation",     # Var(F) == 0: there is nothing for rho to explain
    "zero_width_null",          # the permutation null cannot move the statistic (FM.365/FM.366)
    # --- Tier 1 (axis) ---
    "zero_norm_axis",           # ‖d‖ == 0: there is no axis
    "adjoint_failed",           # the supplied rmatvec is not the adjoint of matvec (FM.399)
    "zero_operator_scale",      # σ₁(J) == 0: the operator is zero, so residual/scale is 0/0
    "singular_gram",            # G = SᵀS is singular / ill-conditioned — NOT pseudo-inverted
    # --- Tier 2 (residue) ---
    "no_cycles",                # a tree/forest tape: dim ker(B) == 0, so the tape carries NO
                                # information about sufficiency (R_C == 0 is not a pass here)
    "empty_tape",               # no edges
})


@dataclass(frozen=True)
class Void:
    """A typed absence. `reason` is one of `VOID_REASONS`; `detail` carries the diagnostic that
    PROVES the degeneracy (the condition number, the zero total, the null's width, …) so the caller
    can see exactly which denominator vanished."""

    reason: str
    detail: dict = field(default_factory=dict)

    def __post_init__(self):
        if self.reason not in VOID_REASONS:
            raise ValueError(f"Void: unknown reason code {self.reason!r} "
                             f"(the vocabulary is the contract; add it to VOID_REASONS)")

    def __bool__(self):
        return False

    def __repr__(self):
        if not self.detail:
            return f"VOID({self.reason})"
        bits = ", ".join(f"{k}={v!r}" for k, v in sorted(self.detail.items()))
        return f"VOID({self.reason}; {bits})"

    __str__ = __repr__

    # Arithmetic on a Void is a HARD error — the whole point is that no number comes out. A caller
    # that tries `void * 2` has silently assumed a value; make it loud.
    def _no_arith(self, *_a, **_k):
        raise TypeError(f"arithmetic on {self!r}: this quantity has no value — the caller must "
                        f"decide what {self.reason!r} means before computing with it")

    __add__ = __radd__ = __sub__ = __rsub__ = _no_arith
    __mul__ = __rmul__ = __truediv__ = __rtruediv__ = _no_arith
    __float__ = _no_arith


def is_void(x):
    """True iff `x` is a typed VOID. Use this, never `if not x` (a legitimate 0.0 is also falsy —
    and telling a real zero residual from a refused one is exactly what this drawer is for)."""
    return isinstance(x, Void)

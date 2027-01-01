"""lifts/pushforward.py — the FM.766 signed-measure pushforward (C105; the ONE new arithmetic).

The signed-fan half of the lift schema. A complete fine fan is a finite signed measure `mu` on an
index set `Omega`; a declared coarsening `pi: Omega -> G` has the pushforward parent

    (pi_# mu)(g) = Σ_{omega: pi(omega)=g} mu(omega).                                   (FM.766)

FM.766's three exact facts, which this module computes and the schema's guard 9 enforces:

  * NET IS CONSERVED:            Σ_g (pi_# mu)(g) = Σ_omega mu(omega) = M.
  * TOTAL VARIATION CONTRACTS:   ‖pi_# mu‖₁ ≤ ‖mu‖₁     (coarsening cannot CREATE total variation).
  * CONDITIONING CONTRACTS:      kappa(pi_# mu) ≤ kappa(mu)   for M ≠ 0;  VOID at M = 0.

"Refinement can reveal cancellation hidden by a coarsening, while coarsening cannot create additional
total variation." The `refinement_jump` NAMES that hidden mass: the TV a coarsening hides is exactly
the contraction it produces, `tv_child − tv_parent`, and the kappa it hides is `kappa_child −
kappa_parent`. A ZERO jump is a positive fact (this coarsening hid nothing), recorded, not omitted.

`kappa` here is the C100/FM.353 gross-signed-mass condition number `(P + |N|)/M = ‖mu‖₁/|M|`. At zero
net it is UNDEFINED; this module returns a typed `LiftVoid("zero_net")` — never `inf`, never a
fabricated 0 (the FM.365/FM.366 defect the drawer refuses to reproduce).

THE ONE RULE OF EVIDENCE. Pure arithmetic on a caller-supplied fan mapping. No model, no hook, no
forward.
"""
from __future__ import annotations

import math
from typing import Any, Callable, Mapping

from .schema import LiftVoid, is_lift_void

__all__ = [
    "signed_pushforward", "total_variation", "net_mass", "kappa", "signed_tv_clause",
]


def _fan_items(fan: Mapping[Any, float]):
    """Validate and yield (index, float) pairs; raise on a non-finite value (a fan is exact input)."""
    for k, v in fan.items():
        fv = float(v)
        if not math.isfinite(fv):
            raise ValueError(f"signed fan has a non-finite value at {k!r}: {v!r}")
        yield k, fv


def signed_pushforward(fan: Mapping[Any, float],
                       coarsening: Mapping[Any, Any] | Callable[[Any], Any]) -> dict:
    """The FM.766 pushforward `(pi_# mu)(g) = Σ_{pi(omega)=g} mu(omega)`.

    `fan`        : the fine signed measure, index -> signed mass.
    `coarsening` : a mapping index -> group key, or a callable index -> group key. EVERY index must map
                   (a missing index raises — a partial coarsening is not a declared map).

    Returns the parent fan (group key -> summed mass) as a plain dict. Deterministic group order is
    the first-seen order of the fine indices."""
    call = coarsening if callable(coarsening) else None
    parent: dict = {}
    for idx, mass in _fan_items(fan):
        if call is not None:
            g = call(idx)
        else:
            if idx not in coarsening:
                raise KeyError(f"coarsening does not map fine index {idx!r} (a lift owes a TOTAL map)")
            g = coarsening[idx]
        parent[g] = parent.get(g, 0.0) + mass
    return parent


def total_variation(fan: Mapping[Any, float]) -> float:
    """`‖mu‖₁ = Σ |mu(omega)|` — the gross signed mass."""
    return float(sum(abs(v) for _, v in _fan_items(fan)))


def net_mass(fan: Mapping[Any, float]) -> float:
    """`M = Σ mu(omega)` — the net, conserved by any pushforward."""
    return float(sum(v for _, v in _fan_items(fan)))


def kappa(fan: Mapping[Any, float]):
    """`kappa = ‖mu‖₁ / |M|` (FM.353 gross-signed-mass condition number). A typed `LiftVoid("zero_net")`
    when the net is zero (kappa is undefined — FM.766 "conditioning is VOID at zero net"), never inf."""
    m = net_mass(fan)
    tv = total_variation(fan)
    if m == 0.0:
        return LiftVoid("zero_net", {"total_variation": tv})
    return tv / abs(m)


def signed_tv_clause(child_fan: Mapping[Any, float],
                     coarsening: Mapping[Any, Any] | Callable[[Any], Any],
                     *, net_tol: float = 1e-12) -> dict:
    """The complete signed-TV clause for one coarsening of a signed fan (FM.766 / guard 9).

    Returns a dict with exactly the schema's clause fields:
      signed_tv_child, signed_tv_parent, tv_contraction, net_mass, net_conservation_residual,
      kappa_child, kappa_parent, refinement_jump {tv, kappa}, tv_void_reason, parent_fan.

    `tv_contraction = signed_tv_child − signed_tv_parent ≥ 0` (FM.766). `kappa_parent ≤ kappa_child`
    for nonzero net; at zero net both kappas are VOID and `tv_void_reason='zero_net'`. The
    `refinement_jump` names the hidden cancellation: `{tv: tv_contraction, kappa: kappa_child −
    kappa_parent}` (a zero jump = nothing hidden by this coarsening)."""
    if not child_fan:
        raise ValueError("signed_tv_clause: empty fan (no cells to coarsen)")
    parent_fan = signed_pushforward(child_fan, coarsening)

    tv_c = total_variation(child_fan)
    tv_p = total_variation(parent_fan)
    m_c = net_mass(child_fan)
    m_p = net_mass(parent_fan)
    net_conservation_residual = abs(m_c - m_p)   # → 0 exactly by FM.766 (a nonzero here is a reader bug)

    kc = kappa(child_fan)
    kp = kappa(parent_fan)

    if is_lift_void(kc) or is_lift_void(kp):
        # zero net → kappa undefined at one or both grains (net is conserved, so both, up to net_tol)
        return dict(
            signed_tv_child=tv_c, signed_tv_parent=tv_p, tv_contraction=tv_c - tv_p,
            net_mass=m_c, net_conservation_residual=net_conservation_residual,
            kappa_child=kc, kappa_parent=kp,
            refinement_jump={"tv": tv_c - tv_p, "kappa": None},
            tv_void_reason="zero_net", parent_fan=parent_fan,
        )

    return dict(
        signed_tv_child=tv_c, signed_tv_parent=tv_p, tv_contraction=tv_c - tv_p,
        net_mass=m_c, net_conservation_residual=net_conservation_residual,
        kappa_child=float(kc), kappa_parent=float(kp),
        refinement_jump={"tv": tv_c - tv_p, "kappa": float(kc) - float(kp)},
        tv_void_reason=None, parent_fan=parent_fan,
    )

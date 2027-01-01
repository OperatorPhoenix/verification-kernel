"""lifts/adapters.py — three live adopters (attach a LiftRecord over an existing reader).

The pilots' SCIENCE is unchanged: attaching a lift record is a PURE ADD. Each adapter PASSES THROUGH
the reader's own closure residual (it never recomputes the fan or the margin — the `_check_lift_schema`
adapter-tie cell enforces `adapter residual == reader residual` at 0.0) and computes ONLY the FM.766
pushforward / signed-TV clause and the parent-recovery residual (the schema's own new arithmetic).

PILOT A — the fan head/neuron pushforward (`score_fan.pattern_margin` / `readers.from_weights_fan`):
the signed-fan case. `attach_fan_lift` wraps a `{component -> scalar}` fan and a declared coarsening,
exercises the signed-TV clause, and recovers the declared parent under the NAMED map.

PILOT B — the telescope tape lift (`telescope.attribution.attribute_step` / `telescope.lift.
noise_lift_state`): the grain×time case (FM.765/FM.767). `attach_telescope_lift` wraps the three-term
step or the R1 noise-lift state; the parent recovery is the fixed-branch (no-`J_t`) recovery for the
three-term, and the checkpoint-delta tie for the noise lift. `edge_kind = "recomposes"` ⟹ the identity
family REQUIRES `committee` and `branch` (the G1 coordinate whose omission is the smooth-account trap).

ADOPTER C — the exact score quotient (`sufficiency.state_fiber.ScoreFiberQuotient`):
`attach_score_quotient_lift` wraps only the already-read exact quotient, passes through score closure,
independently reconstructs exact membership for the parent bar, and preserves all nine FM.767 identity
coordinates. It accepts no future quantity and carries no FM.766 signed-TV fields.

THE ONE RULE OF EVIDENCE. The adapters read banked reader OUTPUTS; they run no model and install no
hook. The reader that produced the wrapped object is where the from-weights recompute happened.
"""
from __future__ import annotations

import math
from copy import deepcopy
from typing import Any, Callable, Mapping

from ..protocol.manifest import manifest_digest
from ..sufficiency.state_fiber import ScoreFiberQuotient, validate_score_fiber_quotient
from .pushforward import signed_tv_clause, signed_pushforward
from .schema import (
    IDENTITY_SCHEMA_VERSION,
    SCHEMA_VERSION,
    LiftRecord,
    LiftVoid,
    refused_record,
)

__all__ = ["attach_fan_lift", "attach_telescope_lift", "attach_score_quotient_lift"]


_SCORE_QUOTIENT_EDGE = "score.quotients.state_fiber"
_MEMBERSHIP_ERRORS = frozenset({"EXACT_MEMBERSHIP", "FIBER_KEY_MEMBERSHIP"})
_RECOVERABLE_QUOTIENT_ERRORS = frozenset({
    "EXACT_MEMBERSHIP", "FIBER_KEY_MEMBERSHIP", "SCORE_CLOSURE", "QUOTIENT_DIGEST",
})


def _parent_recovery_residual(pushforward: Mapping[Any, float],
                              declared_parent: Mapping[Any, float]) -> float:
    """‖pi_G(child) − parent‖_∞ over the union of group keys — the FM.245 parent-recovery bar. A
    coarsening named X but COMPUTED as Y makes the declared parent's keys/values disagree with the
    pushforward, so this fires (the wrong-grouping control)."""
    keys = set(pushforward) | set(declared_parent)
    return max((abs(float(pushforward.get(g, 0.0)) - float(declared_parent.get(g, 0.0))) for g in keys),
               default=0.0)


def attach_fan_lift(child_fan: Mapping[Any, float],
                    coarsening: Mapping[Any, Any] | Callable[[Any], Any],
                    *, lift_id: str, child_grain: str, parent_grain: str,
                    coarsening_name: str, coarsening_kind: str,
                    declared_parent: Mapping[Any, float],
                    child_residual: float, read_identity_digest: str,
                    identity: Mapping[str, Any], scored: bool = True,
                    reference_consumer: bool = False,
                    edge_kind: str = "pushes_forward", residual_floor: float = 0.0,
                    maturity: str = "OPEN_AUTHORITY",
                    fm_refs: tuple = ("FM.245", "FM.766"),
                    theory_refs: tuple = ("C102", "C105")) -> LiftRecord:
    """Attach a `LiftRecord` to a signed component fan (PILOT A).

    `child_fan`        : the reader's `{component -> scalar}` fan (e.g. `pattern_margin(...)["fan"]`).
    `coarsening`       : the DECLARED map — index -> group, or callable. The pushforward is computed
                         under THIS map; `coarsening_name` is its name-for-the-record.
    `declared_parent`  : the reader's INDEPENDENT coarse-grain object (the first-class parent artifact).
                         `parent_residual` is `‖pushforward − declared_parent‖`.
    `child_residual`   : the reader's OWN closure (e.g. `err_margin`), passed through UNCHANGED.

    The signed-TV clause (FM.766) is computed from `child_fan` under `coarsening`. Returns an unvalidated
    `LiftRecord`; call `validate_lift` to trust it."""
    clause = signed_tv_clause(child_fan, coarsening)
    pushforward = clause.pop("parent_fan")
    clause.pop("net_conservation_residual", None)
    parent_residual = _parent_recovery_residual(pushforward, declared_parent)

    child_artifact = {"grain": child_grain, "read_identity_digest": read_identity_digest,
                      "n_cells": len(child_fan)}
    parent_artifact = {"grain": parent_grain, "read_identity_digest": read_identity_digest,
                       "coarsening": coarsening_name, "n_groups": len(pushforward)}

    return LiftRecord(
        schema_version=SCHEMA_VERSION, lift_id=lift_id, edge_kind=edge_kind,
        child_artifact=child_artifact, parent_artifact=parent_artifact,
        coarsening_map={"name": coarsening_name, "kind": coarsening_kind},
        child_residual=float(child_residual), parent_residual=float(parent_residual),
        residual_floor=float(residual_floor),
        signed_tv_child=clause["signed_tv_child"], signed_tv_parent=clause["signed_tv_parent"],
        tv_contraction=clause["tv_contraction"], net_mass=clause["net_mass"],
        kappa_child=clause["kappa_child"], kappa_parent=clause["kappa_parent"],
        refinement_jump=clause["refinement_jump"], tv_void_reason=clause["tv_void_reason"],
        identity=dict(identity), identity_schema_version=IDENTITY_SCHEMA_VERSION, scored=scored,
        reference_consumer=reference_consumer,
        maturity=maturity, fm_refs=tuple(fm_refs), theory_refs=tuple(theory_refs),
    )


def attach_telescope_lift(step: Any, *, lift_id: str,
                          coarsening_name: str = "drop_branch",
                          read_identity_digest: str, identity: Mapping[str, Any],
                          reference_consumer: bool = False,
                          residual_floor: float = 0.0, maturity: str = "OPEN_AUTHORITY",
                          fm_refs: tuple = ("FM.245", "FM.765", "FM.767"),
                          theory_refs: tuple = ("C102", "C101", "C106")) -> LiftRecord:
    """Attach a `LiftRecord` to a telescope tape lift (PILOT B) — a `ThreeTerm` (FM.765) or a
    `NoiseLiftState` (FM.255–256 R1 lift). Duck-typed so this module imports nothing heavy.

    ThreeTerm: `child_residual = r_alg` (the three-term closure); `parent_residual = branch_jump_norm`
    — the drop-branch coarsening recovers the fixed-branch parent iff `J_t ≡ 0` (a no-branch step
    recovers the parent exactly; a branch step correctly does NOT, and the record then refuses — the
    G1 lesson made a residual). NoiseLiftState: `child_residual = reassembly_residual` (the substrate
    split's closure); `parent_residual = 0.0` (the checkpoint-delta tie — `dtheta` reproduces
    `θ_{t+1} − θ_t` by construction). `edge_kind = "recomposes"` (TIME) ⟹ committee+branch required."""
    if hasattr(step, "branch_jump_norm"):                       # a telescope.attribution.ThreeTerm
        child_residual = float(step.r_alg)
        parent_residual = float(step.branch_jump_norm)
        child_grain, parent_grain = "hybrid_three_term", "fixed_branch_step"
    elif hasattr(step, "reassembly_residual"):                  # a telescope.lift.NoiseLiftState
        child_residual = float(step.reassembly_residual)
        parent_residual = 0.0                                   # dtheta ties the checkpoint delta exactly
        child_grain, parent_grain = "substrate_split", "checkpoint_delta"
    else:
        raise TypeError("attach_telescope_lift: step must expose branch_jump_norm (ThreeTerm) or "
                        "reassembly_residual (NoiseLiftState)")

    child_artifact = {"grain": child_grain, "read_identity_digest": read_identity_digest}
    parent_artifact = {"grain": parent_grain, "read_identity_digest": read_identity_digest,
                       "coarsening": coarsening_name}
    return LiftRecord(
        schema_version=SCHEMA_VERSION, lift_id=lift_id, edge_kind="recomposes",
        child_artifact=child_artifact, parent_artifact=parent_artifact,
        coarsening_map={"name": coarsening_name, "kind": "drop_coordinate"},
        child_residual=child_residual, parent_residual=parent_residual,
        residual_floor=float(residual_floor),
        identity=dict(identity), identity_schema_version=IDENTITY_SCHEMA_VERSION, scored=False,
        reference_consumer=reference_consumer,
        maturity=maturity, fm_refs=tuple(fm_refs), theory_refs=tuple(theory_refs),
    )


def _quotient_refusal(lift_id: str, *, upstream: object | None = None,
                      errors: tuple[str, ...] = ()) -> LiftRecord:
    """Preserve a quotient refusal without manufacturing either numerical residual bar."""
    if upstream is not None:
        raw_detail = getattr(upstream, "detail", {})
        detail = {
            "upstream_type": type(upstream).__name__,
            "reason": str(getattr(upstream, "reason", "unknown")),
            "detail": deepcopy(dict(raw_detail)) if isinstance(raw_detail, Mapping) else repr(raw_detail),
        }
    else:
        detail = {
            "upstream_type": "ScoreFiberQuotient",
            "reason": "integrity_refusal",
            "errors": list(errors),
        }
    return refused_record(
        lift_id,
        LiftVoid("upstream_refusal", detail=detail),
        edge_kind="quotients",
    )


def attach_score_quotient_lift(
    quotient: ScoreFiberQuotient,
    *,
    lift_id: str,
) -> LiftRecord:
    """Realize ``score.quotients.state_fiber`` as a quotient-only ``LiftRecord``.

    The adapter consumes the already-read exact quotient and nothing else.  It passes through the
    quotient's score-closure bar, uses :func:`validate_score_fiber_quotient`'s independent
    descriptor reconstruction for the parent-membership bar, and carries all nine FM.767 identity
    coordinates unchanged.  Future rows and ``FiberResidual`` arithmetic are intentionally absent.
    """
    if not isinstance(quotient, ScoreFiberQuotient):
        raise TypeError("attach_score_quotient_lift: quotient must be a ScoreFiberQuotient")
    if quotient.void is not None:
        return _quotient_refusal(lift_id, upstream=quotient.void)

    errors = validate_score_fiber_quotient(quotient)
    error_set = frozenset(errors)
    substantive_recovery_error = bool(error_set & (_MEMBERSHIP_ERRORS | {"SCORE_CLOSURE"}))
    if (
        error_set - _RECOVERABLE_QUOTIENT_ERRORS
        or ("QUOTIENT_DIGEST" in error_set and not substantive_recovery_error)
    ):
        return _quotient_refusal(lift_id, errors=errors)

    try:
        child_residual = float(quotient.score_closure_residual)
        if not math.isfinite(child_residual):
            raise ValueError("score_closure_residual is not finite")
        membership = deepcopy(quotient.exact_fiber_membership)
        fiber_keys = deepcopy(quotient.fiber_keys)
        membership_digest = manifest_digest({
            "fiber_keys": fiber_keys,
            "exact_fiber_membership": membership,
        })
        read_identity_digest = manifest_digest({
            "edge": _SCORE_QUOTIENT_EDGE,
            "state_digests": list(quotient.state_digests),
            "support_score_ordering_digest": quotient.support_score_ordering_digest,
            "identity_binding_digest": quotient.identity_binding_digest,
        })
        n_fibers = len(membership)
    except (TypeError, ValueError) as exc:
        return _quotient_refusal(
            lift_id,
            errors=tuple(dict.fromkeys([*errors, f"ARTIFACT_SERIALIZATION:{type(exc).__name__}"])),
        )

    parent_residual = 1.0 if error_set & _MEMBERSHIP_ERRORS else 0.0
    child_artifact = {
        "grain": "execution.complete_state+score.centered",
        "sources": ["execution.complete_state", "score.centered"],
        "read_identity_digest": read_identity_digest,
        "state_count": len(quotient.state_digests),
        "support_score_ordering_digest": quotient.support_score_ordering_digest,
        "identity_binding_digest": quotient.identity_binding_digest,
    }
    parent_artifact = {
        "grain": "fiber.score",
        "target": "fiber.score",
        "read_identity_digest": read_identity_digest,
        "quotient_digest": quotient.quotient_digest,
        "membership_digest": membership_digest,
        "n_fibers": n_fibers,
    }
    return LiftRecord(
        schema_version=SCHEMA_VERSION,
        lift_id=lift_id,
        edge_kind="quotients",
        child_artifact=child_artifact,
        parent_artifact=parent_artifact,
        coarsening_map={
            "name": _SCORE_QUOTIENT_EDGE,
            "kind": "exact_preimage_equivalence",
        },
        child_residual=child_residual,
        parent_residual=parent_residual,
        residual_floor=0.0,
        identity=deepcopy(dict(quotient.identity_binding)),
        identity_schema_version=quotient.identity_schema_version,
        scored=True,
        reference_consumer=False,
        maturity="DERIVED_CONTRACT",
        fm_refs=("FM.242-FM.243", "FM.245", "FM.767"),
        theory_refs=("C102", "C106"),
    )

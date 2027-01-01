"""lifts/ — the reusable CROSS-GRAIN LIFT RECORD (CERT-LIFT-SCHEMA, run-queue rank 3; the C102 successor).

The typed, serializable, gate-enforced record ANY reader attaches when it computes a cross-grain lift:
{parent artifact, child artifact, the declared coarsening/recovery map BY NAME, child-closure residual,
parent-recovery residual, the FM.766 signed-TV contraction + refinement-jump clause, and the FM.767
identity family} — with REFUSAL semantics (a lift missing either residual bar or any required identity
member is REFUSED, never defaulted).

This is the RUNTIME realization of the landed variable-map's `recovery.{map, child_residual,
parent_residual}` DOCUMENTATION contract (field names align 1:1). Governing laws: FM.245 (conservative
lift / parent recovery), FM.766 (signed-measure pushforward), FM.767 (grain×time + identity closure);
C102/C105/C106. Gate: `--lift-schema-check` (`atlas_tools/_check_lift_schema.py`).
"""
from .schema import (
    SCHEMA_VERSION, IDENTITY_SCHEMA_VERSION, IDENTITY_FAMILY, GRAIN_CHANGE_KINDS,
    LiftVoid, is_lift_void, LiftRecord, LIFT_RECORD_SCHEMA,
    required_identity, validate_lift, refused_record,
)
from .pushforward import (
    signed_pushforward, total_variation, net_mass, kappa, signed_tv_clause,
)
from .adapters import attach_fan_lift, attach_telescope_lift, attach_score_quotient_lift

__all__ = [
    "SCHEMA_VERSION", "IDENTITY_SCHEMA_VERSION", "IDENTITY_FAMILY", "GRAIN_CHANGE_KINDS",
    "LiftVoid", "is_lift_void", "LiftRecord", "LIFT_RECORD_SCHEMA",
    "required_identity", "validate_lift", "refused_record",
    "signed_pushforward", "total_variation", "net_mass", "kappa", "signed_tv_clause",
    "attach_fan_lift", "attach_telescope_lift", "attach_score_quotient_lift",
]

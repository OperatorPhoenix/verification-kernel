"""temporal_recurrent_atlas.py -- the assembled ``A(rung)`` for the temporal/recurrent rung
(s53; frozen contract TEMPORAL_RECURRENT_INSTANTIATION_S53.md; deliverable 7).

``A(rung)`` retains the accepted finite-C2 parent ONCE (by its banked certificate digest), adds the rung
delta ONCE (by digest), and compiles the complete structural certificate over the declared rung domain:
the typed residual family, the r_parent recovery pointer, cost NA, the representative constructed-net
floor ``r_native``, and the nine-member FM.767 identity.  The T1 ``grammar_t1_atlas`` certificate genre.

The public boundary accepts already-read/compiled records and pins only; no model / backend / forward /
callback / RNG / truth argument crosses it.
"""
from __future__ import annotations

from .adaptation_schema import ACCEPTED_C2_CERTIFICATE_DIGEST
from .temporal_recurrent_compiler import (
    TemporalRecurrentInputs,
    compile_temporal_recurrent_delta,
)
from .temporal_recurrent_schema import (
    TEMPORAL_RECURRENT_SCHEMA_VERSION,
    TemporalRecurrentCertificate,
    TemporalRecurrentDelta,
    TemporalRecurrentRefusal,
    thaw_json,
    validate_temporal_recurrent_certificate,
)
from ..identity.record import IDENTITY_SCHEMA_VERSION


__all__ = [
    "TR_CERTIFICATE_ID",
    "constructed_atlas_recurrent",
    "certificate_from_delta",
]


TR_CERTIFICATE_ID = "constructed_atlas.temporal_recurrent.declared_recurrent_event_composition"


def certificate_from_delta(delta: TemporalRecurrentDelta) -> TemporalRecurrentCertificate:
    """Assemble the structural certificate from a compiled rung delta: the finite-C2 parent ONCE (by
    digest), the delta ONCE (by digest), the residual family, cost NA, the recovery pointer, and the
    nine-member identity.  ``r_native`` is read from the delta's residuals."""
    if type(delta) is not TemporalRecurrentDelta:
        raise ValueError("certificate assembly requires a compiled TemporalRecurrentDelta")
    if delta.parent_certificate_digest != ACCEPTED_C2_CERTIFICATE_DIGEST:
        raise ValueError("certificate: parent pin is not the banked finite-C2 certificate digest")
    residuals = thaw_json(delta.residuals)
    return TemporalRecurrentCertificate(
        schema_version=TEMPORAL_RECURRENT_SCHEMA_VERSION,
        certificate_id=TR_CERTIFICATE_ID,
        delta_digest=delta.delta_digest,
        parent_certificate_digest=delta.parent_certificate_digest,
        residuals=residuals,
        cost_projection=thaw_json(delta.cost_projection),
        native_witness_digest=delta.native_witness_digest,
        recovery_digest=delta.recovery_digest,
        r_native=float(residuals["r_native"]),
        identity_payloads=thaw_json(delta.identity_payloads),
        identity_binding=thaw_json(delta.identity_binding),
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
    )


def constructed_atlas_recurrent(
    inputs: TemporalRecurrentInputs,
) -> TemporalRecurrentCertificate | TemporalRecurrentRefusal:
    """Compile the rung delta and assemble ``A(rung)``.  Returns a typed refusal on any failure."""
    try:
        if type(inputs) is not TemporalRecurrentInputs:
            raise ValueError("constructed_atlas_recurrent requires bound TemporalRecurrentInputs")
        delta = compile_temporal_recurrent_delta(inputs)
        if type(delta) is TemporalRecurrentRefusal:
            return delta
        if type(delta) is not TemporalRecurrentDelta:
            raise ValueError("constructed_atlas_recurrent: delta compile refused")
        certificate = certificate_from_delta(delta)
        if validate_temporal_recurrent_certificate(certificate):
            raise ValueError("constructed_atlas_recurrent: certificate self-validation failed")
        return certificate
    except (TypeError, ValueError, KeyError, AttributeError) as exc:
        return TemporalRecurrentRefusal("record_table_mismatch", {"error": type(exc).__name__})

"""temporal_recurrent_compiler.py -- the pure delta compiler for the temporal/recurrent rung
(s53; frozen contract TEMPORAL_RECURRENT_INSTANTIATION_S53.md).

Binds already-read records (the two axis plants, the gate-side native witness, the landed parent
reduction) and the finite-C2 parent pin, then compiles the ordered rung delta: the aggregate-Merkle
record table, the atlas sections, the typed residual family (with the r_parent recovery POINTER -- the
routine compiler is never the recovery's authority; the exact +0.0 lives only in the recovery's own
output), and cost NA (no invented cost law).  The T1 ``grammar_t1_atlas`` compiler genre.

The compiler accepts already-read records and pins ONLY; no model / backend / forward / callback / RNG /
truth argument crosses its boundary (the native witness owns the forward calls, gate-side).
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .adaptation_schema import ACCEPTED_C2_CERTIFICATE_DIGEST
try:
    from .temporal_recurrent_native import (
        TemporalRecurrentNativeWitness,
        validate_temporal_recurrent_native_witness,
    )
    _HAS_TEMPORAL_RECURRENT_FIXTURES = True
except ImportError:
    _HAS_TEMPORAL_RECURRENT_FIXTURES = False
    TemporalRecurrentNativeWitness = None  # type: ignore[assignment]
    validate_temporal_recurrent_native_witness = None  # type: ignore[assignment]
try:
    from .temporal_recurrent_plants import RecurrentTrajectoryPlant, recurrence_closure
    _HAS_TEMPORAL_RECURRENT_FIXTURES = True
except ImportError:
    _HAS_TEMPORAL_RECURRENT_FIXTURES = False
    RecurrentTrajectoryPlant = None  # type: ignore[assignment]
    recurrence_closure = None  # type: ignore[assignment]
try:
    from .temporal_recurrent_recovery import TR_ADDITIONS, validate_parent_reduction
    _HAS_TEMPORAL_RECURRENT_FIXTURES = True
except ImportError:
    _HAS_TEMPORAL_RECURRENT_FIXTURES = False
    TR_ADDITIONS = None  # type: ignore[assignment]
    validate_parent_reduction = None  # type: ignore[assignment]
from .temporal_recurrent_schema import (
    TEMPORAL_RECURRENT_SCHEMA_VERSION,
    TR_RESIDUAL_KEYS,
    ParentReductionRecord,
    RecordTableEntry,
    TemporalRecurrentDelta,
    TemporalRecurrentRefusal,
    saltation_transport,
    temporal_recurrent_identity_binding,
    temporal_recurrent_identity_payloads,
    thaw_json,
    tr_digest,
)
from ..identity.record import IDENTITY_SCHEMA_VERSION


__all__ = [
    "TR_DELTA_ORDER",
    "TR_RECORD_ID_ORDER",
    "TR_RECORD_TYPE_ORDER",
    "TR_ATLAS_SECTION_ORDER",
    "TemporalRecurrentInputs",
    "bind_temporal_recurrent_inputs",
    "compile_temporal_recurrent_delta",
    "atlas_sections_for_delta",
]


TR_DELTA_ORDER = TR_ADDITIONS  # ("semantic_layer", "forward_event_term", "genuine_recurrence", "training_axis")
_TR_EXTENSION_ID = "constructed.class_extension.finite_C2_to_temporal_recurrent.event_composition"
_TR_DELTA_ID = "constructed_atlas.temporal_recurrent.event_composition"

TR_RECORD_ID_ORDER = (
    "extension:finite_C2_to_temporal_recurrent",
    "delta:semantic_layer",
    "delta:forward_event_term",
    "delta:genuine_recurrence",
    "delta:training_axis",
    "plant:forward",
    "plant:training",
    "witness:native",
    "reduction:parent",
    "pin:accepted_finite_c2",
)
TR_RECORD_TYPE_ORDER = (
    "extension_spec",
    "delta_record", "delta_record", "delta_record", "delta_record",
    "recurrent_plant", "recurrent_plant",
    "native_witness",
    "parent_reduction",
    "accepted_parent_pin",
)
TR_ATLAS_SECTION_ORDER = (
    "event_typing",      # the two-field report + semantic layer
    "forward_calculus",  # the FM.765 forward event-term
    "training_calculus", # the training-identity event-term (double duty)
    "recurrence",        # the monodromy closure across cycles
    "saltation",         # the ATTAINED/transversal transport
)
_TR_COST_PROJECTION = {"status": "NA", "reason": "no_added_temporal_recurrent_cost_law"}


@dataclass(frozen=True)
class TemporalRecurrentInputs:
    """A bound bundle of already-read rung records + the finite-C2 parent pin.  The recovery is bound as
    the r_parent POINTER target (validated, never recomputed here)."""

    forward_plant: RecurrentTrajectoryPlant
    training_plant: RecurrentTrajectoryPlant
    native_witness: TemporalRecurrentNativeWitness
    reduction: ParentReductionRecord
    parent_certificate_digest: str


def bind_temporal_recurrent_inputs(
    *,
    forward_plant: RecurrentTrajectoryPlant,
    training_plant: RecurrentTrajectoryPlant,
    native_witness: TemporalRecurrentNativeWitness,
    reduction: ParentReductionRecord,
) -> TemporalRecurrentInputs:
    """Validate and bundle the already-read records.  Enforces D2 (the two axis materializations share
    ``event_functions`` + ``monodromy_digest`` byte-for-byte), the witness self-validation, and the
    landed recovery tying the finite-C2 banked parent digest."""
    if type(forward_plant) is not RecurrentTrajectoryPlant or forward_plant.axis != "forward":
        raise ValueError("bind: forward_plant must be a forward-axis RecurrentTrajectoryPlant")
    if type(training_plant) is not RecurrentTrajectoryPlant or training_plant.axis != "training":
        raise ValueError("bind: training_plant must be a training-axis RecurrentTrajectoryPlant")
    # D2: ONE declaration, two axis materializations.
    if forward_plant.monodromy_digest != training_plant.monodromy_digest or tuple(
        f.function_digest for f in forward_plant.event_functions
    ) != tuple(f.function_digest for f in training_plant.event_functions):
        raise ValueError("bind: axis materializations violate D2 (identical event_functions + monodromy)")
    if type(native_witness) is not TemporalRecurrentNativeWitness or validate_temporal_recurrent_native_witness(
        native_witness
    ):
        raise ValueError("bind: native witness failed validation")
    if type(reduction) is not ParentReductionRecord or validate_parent_reduction(reduction):
        raise ValueError("bind: parent reduction failed validation")
    return TemporalRecurrentInputs(
        forward_plant=forward_plant,
        training_plant=training_plant,
        native_witness=native_witness,
        reduction=reduction,
        parent_certificate_digest=reduction.parent_certificate_digest,
    )


def _record_digests(inputs: TemporalRecurrentInputs) -> dict[str, str]:
    fw = inputs.forward_plant
    tr = inputs.training_plant
    witness = inputs.native_witness
    # The four delta faces, each a content-addressed projection of the addition it represents.
    fwt = thaw_json(witness.forward_terms)
    trt = thaw_json(witness.training_terms)
    return {
        "extension:finite_C2_to_temporal_recurrent": tr_digest(
            "tr_extension_spec",
            {
                "extension_id": _TR_EXTENSION_ID,
                "parent_class_id": "finite_C2",
                "child_class_id": "temporal_recurrent",
                "delta_order": list(TR_DELTA_ORDER),
            },
        ),
        "delta:semantic_layer": tr_digest(
            "tr_delta_semantic_layer",
            {"event_function_digests": [f.function_digest for f in fw.event_functions],
             "layer": "FM.184.(1.7).semantic_attainment"},
        ),
        "delta:forward_event_term": tr_digest(
            "tr_delta_forward_event_term",
            {"q0": fwt["q0"], "drift_term": fwt["drift_term"],
             "event_jump_term": fwt["event_jump_term"], "endpoint": fwt["endpoint"]},
        ),
        "delta:genuine_recurrence": tr_digest(
            "tr_delta_genuine_recurrence", dict(recurrence_closure(fw))
        ),
        "delta:training_axis": tr_digest(
            "tr_delta_training_axis",
            {"class_event_value": trt["class_event_value"], "churn_write": trt["churn_write"],
             "endpoint": trt["endpoint"], "axis": tr.axis},
        ),
        "plant:forward": fw.plant_digest,
        "plant:training": tr.plant_digest,
        "witness:native": witness.witness_digest,
        "reduction:parent": inputs.reduction.recovery_digest,
        "pin:accepted_finite_c2": inputs.parent_certificate_digest,
    }


def atlas_sections_for_delta(inputs: TemporalRecurrentInputs, digests: dict[str, str]) -> dict[str, str]:
    """The five atlas sections, each a digest over its member records (the T1 section genre)."""
    sections = {
        "event_typing": (digests["delta:semantic_layer"], digests["plant:forward"]),
        "forward_calculus": (digests["delta:forward_event_term"], digests["witness:native"]),
        "training_calculus": (digests["delta:training_axis"], digests["plant:training"]),
        "recurrence": (digests["delta:genuine_recurrence"], inputs.forward_plant.monodromy_digest),
        "saltation": (digests["plant:forward"], digests["delta:forward_event_term"]),
    }
    return {
        section: tr_digest("tr_atlas_section", {"section": section, "members": list(members)})
        for section, members in sections.items()
    }


def _residuals(inputs: TemporalRecurrentInputs, digests: dict[str, str]) -> dict[str, Any]:
    fw = inputs.forward_plant
    witness = inputs.native_witness
    fwt = thaw_json(witness.forward_terms)
    trt = thaw_json(witness.training_terms)
    closure = dict(recurrence_closure(fw))
    xi = saltation_transport(fw, "fire")
    n_events = int(fwt["n_events"])
    return {
        # r_alg: the FM.765/FM.184 four-term closure + the monodromy closure -- the machine-grain floor.
        "r_alg": float(max(fwt["reconstruction_error"], trt["reconstruction_error"])),
        # r_event: the (1.7) SEMANTIC outcomes per event (ATTAINED), tied to the analytic oracle.
        "r_event": {"status": "DERIVED", "outcome": "ATTAINED", "n_events": n_events,
                    "authority": "analytic_truth_oracle"},
        # r_evidence: the (1.8) EVIDENCE status per event (ALWAYS present).
        "r_evidence": {"status": "PRESENT", "evidence": "REALIZED", "n_events": n_events},
        # r_train: class-event value and membership-churn write kept SEPARATE (double duty).
        "r_train": {"status": "SEPARATED", "class_event_value": trt["class_event_value"],
                    "churn_write": trt["churn_write"], "endpoint": trt["endpoint"]},
        # r_saltation: the ATTAINED/transversal transport Xi (a refusal elsewhere).
        "r_saltation": xi,
        # r_recur: the recurrence closure across cycles (FM.507 cycle residue).
        "r_recur": {"status": "CLOSED", "u_cycle_residue": closure["u_cycle_residue"],
                    "q_cycle_increment": closure["q_cycle_increment"], "n_cycles": closure["n_cycles"]},
        # r_zeno: NONE on the step clock (F3-R3 boundary is refused, never crossed).
        "r_zeno": {"status": "NONE", "reason": "finite step clock: N declared cycles"},
        # r_horizon: the F3-R4 typing (sampling => RIGHT_CENSORED; "evolve until H" => HORIZON).
        "r_horizon": {"status": "TYPED", "sampling_horizon": "RIGHT_CENSORED",
                      "evolve_until_H": "HORIZON"},
        # r_parent: the recovery POINTER (the compiler is never the recovery's authority).
        "r_parent": {"status": "COMPUTED_SEPARATELY",
                     "reason": "computed_recovery_not_routine_compiler_authority",
                     "authority": "temporal_recurrent_parent_reduction",
                     "recovery_digest": inputs.reduction.recovery_digest},
        # r_identity: all nine FM.767 coordinates BOUND (phase/index are STATE, not identity).
        "r_identity": 0.0,
        # r_time: event-step order + simultaneity ownership (single event, no tau* ties).
        "r_time": {"status": "ORDERED", "n_events": n_events, "simultaneity": "single_event_no_ties",
                   "fm184_status": "REALIZED"},
        # r_native: the representative constructed-net endpoint floor.
        "r_native": float(witness.floor),
        # r_endpoint: NA (no_intervention).
        "r_endpoint": {"status": "NA", "reason": "no_intervention"},
    }


def compile_temporal_recurrent_delta(
    inputs: TemporalRecurrentInputs,
) -> TemporalRecurrentDelta | TemporalRecurrentRefusal:
    """Compile the ordered rung delta from bound inputs: record table, atlas sections, the typed residual
    family (r_parent recovery pointer), cost NA, the nine-member identity."""
    try:
        if type(inputs) is not TemporalRecurrentInputs:
            raise ValueError("compile requires bound TemporalRecurrentInputs")
        if inputs.parent_certificate_digest != ACCEPTED_C2_CERTIFICATE_DIGEST:
            raise ValueError("compile: parent pin is not the banked finite-C2 certificate digest")
        digests = _record_digests(inputs)
        if tuple(digests) != TR_RECORD_ID_ORDER:
            raise ValueError("compile: record id roster mismatch")
        entries = tuple(
            RecordTableEntry(
                record_id=record_id,
                record_type=TR_RECORD_TYPE_ORDER[index],
                record_digest=digests[record_id],
                schema_version=TEMPORAL_RECURRENT_SCHEMA_VERSION,
            )
            for index, record_id in enumerate(TR_RECORD_ID_ORDER)
        )
        residuals = _residuals(inputs, digests)
        if tuple(residuals) != TR_RESIDUAL_KEYS:
            raise ValueError("compile: residual key roster mismatch")
        return TemporalRecurrentDelta(
            schema_version=TEMPORAL_RECURRENT_SCHEMA_VERSION,
            delta_id=_TR_DELTA_ID,
            record_table=entries,
            atlas_sections=atlas_sections_for_delta(inputs, digests),
            residuals=residuals,
            cost_projection=dict(_TR_COST_PROJECTION),
            parent_certificate_digest=inputs.parent_certificate_digest,
            extension_id=_TR_EXTENSION_ID,
            native_witness_digest=inputs.native_witness.witness_digest,
            recovery_digest=inputs.reduction.recovery_digest,
            identity_payloads=temporal_recurrent_identity_payloads(),
            identity_binding=temporal_recurrent_identity_binding(),
            identity_schema_version=IDENTITY_SCHEMA_VERSION,
        )
    except (TypeError, ValueError, KeyError, AttributeError) as exc:
        return TemporalRecurrentRefusal("record_table_mismatch", {"error": type(exc).__name__})

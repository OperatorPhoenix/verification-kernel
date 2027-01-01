"""Pure compiler for the finite constructed ``C1 -> C2`` temporal delta.

The compiler consumes only the already-read P8-A plant records and the two
accepted-C1 digest pins.  It never constructs or loads a C0/C1 certificate and
has no model, backend, forward, callback, RNG, or truth route.  Native network
acquisition is deliberately owned by :mod:`atlas_tools.atlas.temporal_native`.
"""
from __future__ import annotations

from collections.abc import Mapping
from typing import Any

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..policy.schema import type_exact_equal
from ..terminal.schema import canonical_identity_binding
from .temporal_c2_schema import (
    C2_BOUNDARY_PROJECTION_KEYS,
    C2_CHILD_TO_PARENT,
    C2_CONFIGURATION_PROJECTION_KEYS,
    C2_COST_PROJECTION_KEYS,
    C2_FIELD_PROJECTION_KEYS,
    C2_FUTURE_RECORD_ORDER,
    C2_MEMBER_ORDER,
    C2_PARENT_MEMBER_ORDER,
    C2_POLICY_PROJECTION_KEYS,
    C2_RECORD_ID_ORDER,
    C2_RECORD_TYPE_ORDER,
    C2_RESIDUAL_KEYS,
    C2_REVERSE_INDEX_KEYS,
    CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION,
    C2RecordTableEntry,
    ConstructedAtlasC2Delta,
    ConstructedAtlasC2Inputs,
    ConstructedAtlasC2Member,
    ConstructedAtlasC2Refusal,
    ConstructedC2ParentReductionRecord,
    ConstructedC2TrajectoryRecord,
    c2_projection_digest,
    c2_refusal,
    constructed_atlas_c2_delta_identity_projection as _schema_c2_delta_identity_projection,
    constructed_c2_neutral_program_digest,
    validate_constructed_atlas_c2_inputs,
)
try:
    from .temporal_plants import (
        F_PULSE_SCHEDULE_ORDER,
        H49_ENDPOINT_ORDER,
        H49TemporalProgramRecord,
        AffineMonodromyRecord,
        FPulseResetRecord,
        FPulseScheduleRecord,
        FutureFiberPlantRecord,
        TemporalScoreLiftMember,
        _FPulseConfigurationPlant,
        _H49TemporalPlant,
    )
    _HAS_TEMPORAL_PLANTS = True
except ImportError:
    _HAS_TEMPORAL_PLANTS = False
    F_PULSE_SCHEDULE_ORDER = None  # type: ignore[assignment]
    H49_ENDPOINT_ORDER = None  # type: ignore[assignment]
    H49TemporalProgramRecord = None  # type: ignore[assignment]
    AffineMonodromyRecord = None  # type: ignore[assignment]
    FPulseResetRecord = None  # type: ignore[assignment]
    FPulseScheduleRecord = None  # type: ignore[assignment]
    FutureFiberPlantRecord = None  # type: ignore[assignment]
    TemporalScoreLiftMember = None  # type: ignore[assignment]
    _FPulseConfigurationPlant = None  # type: ignore[assignment]
    _H49TemporalPlant = None  # type: ignore[assignment]
from .temporal_schema import (
    AcceptedC1MaterializationPin,
    AcceptedC1RootPin,
    ConstructedClassExtensionSpecV2,
)


__all__ = [
    "bind_constructed_atlas_c2_inputs",
    "compile_constructed_atlas_c2_delta",
    "constructed_atlas_c2_delta_identity_projection",
]


_PROGRAM_ORDER = ("h49.windup", "h49.antiwindup", "h49.open_tree")
_MONODROMY_ORDER = (
    "h49.windup.monodromy",
    "h49.antiwindup.monodromy",
)
_SCORE_LIFT_ORDER = ("F1.low", "F2.low")
_ZERO_DIGEST = "0" * 64
_MEMBER_INCIDENCE = {
    "F1.low@h49.windup": {
        "parent": "F1.low",
        "program": "h49.windup",
        "score_lift": "F1.low",
        "monodromy": "h49.windup",
        "future": "h49.score_to_next_memory.insufficient",
    },
    "F2.low@h49.windup": {
        "parent": "F2.low",
        "program": "h49.windup",
        "score_lift": "F2.low",
        "monodromy": "h49.windup",
        "future": "h49.score_to_next_memory.insufficient",
    },
    "F2.low@h49.antiwindup": {
        "parent": "F2.low",
        "program": "h49.antiwindup",
        "score_lift": "F2.low",
        "monodromy": "h49.antiwindup",
        "future": "h49.antiwindup.zero_variation",
    },
    "F2.low@h49.open_tree": {
        "parent": "F2.low",
        "program": "h49.open_tree",
        "score_lift": "F2.low",
        "monodromy": None,
        "future": None,
    },
}


def _plain_json(value: Any) -> Any:
    """Detach one JSON-like value while preserving exact key/list order."""
    if isinstance(value, Mapping):
        if any(type(key) is not str for key in value):
            raise ValueError("C2 JSON mappings require built-in string keys")
        return {key: _plain_json(item) for key, item in value.items()}
    if type(value) in (tuple, list):
        return [_plain_json(item) for item in value]
    if value is None or type(value) in (str, int, float, bool):
        return value
    raise ValueError(f"C2 JSON contains unsupported {type(value).__name__}")


def _frozen_fp64(value: Any, *, shape: tuple[int, ...] | None = None) -> np.ndarray:
    if type(value) is not np.ndarray:
        raise ValueError("C2 numerical projection requires an exact numpy.ndarray")
    if (
        value.dtype != np.dtype(np.float64)
        or not value.flags.c_contiguous
        or not bool(np.all(np.isfinite(value)))
        or (shape is not None and value.shape != shape)
    ):
        raise ValueError("C2 numerical projection dtype/shape/order mismatch")
    raw = value.tobytes(order="C")
    return np.frombuffer(raw, dtype=np.float64).reshape(value.shape, order="C")


def _same_array(left: Any, right: Any) -> bool:
    return bool(
        type(left) is np.ndarray
        and type(right) is np.ndarray
        and left.dtype == right.dtype == np.dtype(np.float64)
        and left.shape == right.shape
        and left.flags.c_contiguous
        and right.flags.c_contiguous
        and left.tobytes(order="C") == right.tobytes(order="C")
    )


def _identity_from_extension(
    extension: ConstructedClassExtensionSpecV2,
) -> tuple[dict[str, Any], dict[str, Any]]:
    payloads = _plain_json(extension.identity_payloads)
    if tuple(payloads) != IDENTITY_MEMBERS:
        raise ValueError("C2 extension identity member/order mismatch")
    binding = canonical_identity_binding(payloads)
    if not type_exact_equal(binding, _plain_json(extension.identity_binding)):
        raise ValueError("C2 extension identity binding mismatch")
    return payloads, binding


def _make_refusal(reason: str, stage: str, exc: BaseException) -> ConstructedAtlasC2Refusal:
    return c2_refusal(reason=reason, stage=stage, detail={"error": str(exc)})


def _input_refusal_reason(stage: str, exc: BaseException) -> str:
    text = str(exc).lower()
    if "identity" in text:
        return "identity_mismatch"
    if "pin" in text or "accepted c1" in text:
        return "parent_pin_mismatch"
    if "future" in text:
        return "future_mismatch"
    if "pulse" in text or "schedule" in text or "reset" in text:
        return "configuration_mismatch"
    if "order" in text or "roster" in text:
        return "record_order_mismatch"
    return "schema_mismatch"


def bind_constructed_atlas_c2_inputs(
    h49_plant: Any,
    future_records: Any,
    f_pulse_plant: Any,
    extension_spec: Any,
    materialization_pin: Any,
    root_pin: Any,
) -> ConstructedAtlasC2Inputs | ConstructedAtlasC2Refusal:
    """Bind the exact P8-A records into the transient C2 compiler bundle."""
    stage = "bind_inputs"
    try:
        if type(h49_plant) is not _H49TemporalPlant:
            raise ValueError("C2 binder requires the exact generated H49 plant")
        if type(future_records) is not tuple or any(
            type(record) is not FutureFiberPlantRecord for record in future_records
        ):
            raise ValueError("C2 future records require an exact typed tuple")
        if tuple(record.population_id for record in future_records) != C2_FUTURE_RECORD_ORDER:
            raise ValueError("C2 future record roster/order mismatch")
        if type(f_pulse_plant) is not _FPulseConfigurationPlant:
            raise ValueError("C2 binder requires the exact F-pulse plant")
        if type(extension_spec) is not ConstructedClassExtensionSpecV2:
            raise ValueError("C2 extension schema mismatch")
        if type(materialization_pin) is not AcceptedC1MaterializationPin:
            raise ValueError("C2 accepted C1 materialization pin type mismatch")
        if type(root_pin) is not AcceptedC1RootPin:
            raise ValueError("C2 accepted C1 root pin type mismatch")

        programs = tuple(h49_plant.programs)
        monodromies = tuple(h49_plant.monodromies)
        score_lifts = tuple(h49_plant.score_lift_members)
        schedules = tuple(f_pulse_plant.schedules)
        if (
            tuple(program.program_id for program in programs) != _PROGRAM_ORDER
            or tuple(record.monodromy_id for record in monodromies) != _MONODROMY_ORDER
            or tuple(record.member_id for record in score_lifts) != _SCORE_LIFT_ORDER
            or f_pulse_plant.schedule_order != F_PULSE_SCHEDULE_ORDER
            or tuple(record.schedule_id for record in schedules) != F_PULSE_SCHEDULE_ORDER
            or f_pulse_plant.reset.schedule_id != "split_short_d1"
        ):
            raise ValueError("C2 P8-A child roster/order mismatch")
        if extension_spec.extension_member_order != C2_MEMBER_ORDER:
            raise ValueError("C2 extension/member roster mismatch")
        if extension_spec.parent_member_order != C2_PARENT_MEMBER_ORDER:
            raise ValueError("C2 extension/parent roster mismatch")
        if not type_exact_equal(
            _plain_json(extension_spec.child_to_parent_mapping),
            _plain_json(C2_CHILD_TO_PARENT),
        ):
            raise ValueError("C2 child-to-parent mapping mismatch")
        if materialization_pin.pin_digest != root_pin.materialization_pin_digest:
            raise ValueError("C2 accepted C1 pin crosslink mismatch")
        if materialization_pin.c1_certificate_digest != root_pin.c1_certificate_digest:
            raise ValueError("C2 accepted C1 certificate pin mismatch")

        return ConstructedAtlasC2Inputs(
            extension_spec=extension_spec,
            accepted_c1_materialization_pin=materialization_pin,
            accepted_c1_root_pin=root_pin,
            h49_source_digest=h49_plant.source_h49_digest,
            programs=programs,
            monodromies=monodromies,
            score_lifts=score_lifts,
            future_records=future_records,
            f_pulse_schedules=schedules,
            f_pulse_reset=f_pulse_plant.reset,
        )
    except (AttributeError, TypeError, ValueError, KeyError, IndexError) as exc:
        return _make_refusal(_input_refusal_reason(stage, exc), stage, exc)


def constructed_atlas_c2_delta_identity_projection(
    members: Any,
) -> dict[str, Any]:
    """Project all nine FM.767 coordinates over the exact ordered C2 roster."""
    if (
        type(members) is not tuple
        or len(members) != len(C2_MEMBER_ORDER)
        or any(type(member) is not ConstructedAtlasC2Member for member in members)
        or tuple(member.member_id for member in members) != C2_MEMBER_ORDER
    ):
        raise ValueError("C2 delta identity projection member roster mismatch")
    return _schema_c2_delta_identity_projection(members)


def _lookup_inputs(inputs: ConstructedAtlasC2Inputs) -> tuple[
    dict[str, H49TemporalProgramRecord],
    dict[str, AffineMonodromyRecord],
    dict[str, TemporalScoreLiftMember],
    dict[str, FutureFiberPlantRecord],
    dict[str, FPulseScheduleRecord],
]:
    return (
        {record.program_id: record for record in inputs.programs},
        {
            record.monodromy_id.removesuffix(".monodromy"): record
            for record in inputs.monodromies
        },
        {record.member_id: record for record in inputs.score_lifts},
        {record.population_id: record for record in inputs.future_records},
        {record.schedule_id: record for record in inputs.f_pulse_schedules},
    )


def _selected_output_order(rows: np.ndarray) -> tuple[str, ...]:
    admitted = _frozen_fp64(rows)
    if admitted.ndim != 2 or admitted.shape[1] != 2:
        raise ValueError("C2 score rows require exact two-output rows")
    return tuple("A" if float(row[0]) >= float(row[1]) else "B" for row in admitted)


def _trajectory_projections(
    *,
    program: H49TemporalProgramRecord,
    selected_output_order: tuple[str, ...],
) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    segment_ids = tuple(
        event.event_id for event in program.events if event.event_type == "segment"
    )
    transition_ids = tuple(
        event.event_id for event in program.events if event.event_type == "transition"
    )
    selector_changes = tuple(
        event_id
        for event_id in ("c10_to_w0", "c11_return")
        if event_id in program.event_order
    )
    policy = {
        "processor_rule": "centered_score_exact_on_declared_support",
        "selector_rule": "greedy_first_declared_maximum",
        "selected_output_order": list(selected_output_order),
        "transition_rule": "phase_generated_h49",
        "guard_rule": (
            "cyclic_wrap_after_phase_8"
            if program.cyclic
            else "open_tree_halt_after_phase_7"
        ),
        "append_rule": "exact_ordered_event_append",
        "state_coordinate_order": list(program.state_coordinate_order),
        "tape_coordinate_order": list(program.tape_coordinate_order),
        "tape_digest": c2_projection_digest(
            "tape",
            {
                "event_order": list(program.event_order),
                "event_digests": [event.event_digest for event in program.events],
                "tape_coordinate_order": list(program.tape_coordinate_order),
            },
        ),
        "reset_disposition": (
            {"status": "NA", "reason": "no_temporal_reset"}
            if program.cyclic
            else {"status": "HALT", "reason": "open_tree_after_phase_7"}
        ),
    }
    if tuple(policy) != C2_POLICY_PROJECTION_KEYS:
        raise AssertionError("C2 policy projection key drift")
    boundary = {
        "event_type_order": [event.event_type for event in program.events],
        "segment_event_ids": list(segment_ids),
        "transition_event_ids": list(transition_ids),
        "level_only_event_id": "c00_windup",
        "selector_change_event_ids": list(selector_changes),
        "configuration_change_event_ids": list(transition_ids),
    }
    if tuple(boundary) != C2_BOUNDARY_PROJECTION_KEYS:
        raise AssertionError("C2 boundary projection key drift")
    cost = {"status": "NA", "reason": "no_added_temporal_cost_law"}
    if tuple(cost) != C2_COST_PROJECTION_KEYS:
        raise AssertionError("C2 cost projection key drift")
    return policy, boundary, cost


def _make_trajectory(
    *,
    member_id: str,
    extension: ConstructedClassExtensionSpecV2,
    program: H49TemporalProgramRecord,
    score_lift: TemporalScoreLiftMember,
    monodromy: AffineMonodromyRecord | None,
    future: FutureFiberPlantRecord | None,
) -> ConstructedC2TrajectoryRecord:
    parent_member_id = _MEMBER_INCIDENCE[member_id]["parent"]
    endpoint_count = len(program.states)
    score_rows = _frozen_fp64(score_lift.score_rows)
    if score_rows.shape != (len(H49_ENDPOINT_ORDER), 2):
        raise ValueError("C2 score-lift row shape mismatch")
    score_rows = score_rows[:endpoint_count]
    selected = _selected_output_order(score_rows)
    policy, boundary, cost = _trajectory_projections(
        program=program,
        selected_output_order=selected,
    )
    state_digests = tuple(state.state_digest for state in program.states)
    event_digests = tuple(event.event_digest for event in program.events)
    segment_ids = tuple(
        event.event_id for event in program.events if event.event_type == "segment"
    )
    transition_ids = tuple(
        event.event_id for event in program.events if event.event_type == "transition"
    )
    memory_values = _frozen_fp64(
        np.ascontiguousarray(
            np.array([float(state.state[2]) for state in program.states], dtype=np.float64)
        )
    )
    if monodromy is None:
        monodromy_reference: Any = {"status": "VOID", "reason": "no_cycles"}
        cycle: dict[str, Any] = {"kind": "VOID", "reason": "no_cycles"}
    else:
        monodromy_reference = monodromy.monodromy_digest
        residue = _frozen_fp64(program.cycle_residue, shape=(1,))
        cycle = {
            "kind": "CYCLE_RESIDUE",
            "value": [float(item) for item in residue],
            "rank": int(program.cycle_rank),
        }
    if future is None:
        future_reference: Any = {
            "status": "NA",
            "reason": "no_declared_successor_population",
        }
        future_disposition: dict[str, Any] = {
            "kind": "NA",
            "reason": "no_declared_successor_population",
        }
    elif future.population_id == "h49.antiwindup.zero_variation":
        future_reference = future.plant_digest
        future_disposition = {"kind": "VOID", "reason": "zero_total_variation"}
    else:
        future_reference = future.plant_digest
        future_disposition = {
            "kind": "FIBER_RESIDUAL",
            "record_id": future.population_id,
        }
    payloads, binding = _identity_from_extension(extension)
    return ConstructedC2TrajectoryRecord(
        schema_version=CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION,
        trajectory_id=f"trajectory:{member_id}",
        member_id=member_id,
        parent_member_id=parent_member_id,
        extension_spec_digest=extension.spec_digest,
        program_digest=program.program_digest,
        score_lift_member_digest=score_lift.member_digest,
        support_order=score_lift.support_order,
        support_bijection=score_lift.support_bijection,
        endpoint_order=tuple(score_lift.endpoint_order[:endpoint_count]),
        state_order=program.state_order,
        state_digests=state_digests,
        event_order=program.event_order,
        event_digests=event_digests,
        segment_event_ids=segment_ids,
        transition_event_ids=transition_ids,
        score_row_digests=tuple(
            c2_projection_digest("score_row", row) for row in score_rows
        ),
        selected_output_order=selected,
        memory_values_digest=c2_projection_digest("memory_values", memory_values),
        monodromy_record_digest=monodromy_reference,
        cycle_disposition=cycle,
        future_record_digest=future_reference,
        future_disposition=future_disposition,
        policy_projection=policy,
        boundary_projection=boundary,
        cost_projection=cost,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        identity_payloads=payloads,
        identity_binding=binding,
        identity_binding_digest=_ZERO_DIGEST,
    )


def _make_parent_reduction(
    *,
    member_id: str,
    inputs: ConstructedAtlasC2Inputs,
    score_lift: TemporalScoreLiftMember,
) -> ConstructedC2ParentReductionRecord:
    extension = inputs.extension_spec
    parent = _frozen_fp64(score_lift.parent_score, shape=(2,))
    child_t0 = _frozen_fp64(score_lift.score_rows[0], shape=(2,))
    mapping_equal = extension.child_to_parent_mapping[member_id] == _MEMBER_INCIDENCE[member_id]["parent"]
    score_equal = _same_array(child_t0, parent)
    child_selector = "A" if float(child_t0[0]) >= float(child_t0[1]) else "B"
    parent_selector = "A" if float(parent[0]) >= float(parent[1]) else "B"
    payloads, binding = _identity_from_extension(extension)
    return ConstructedC2ParentReductionRecord(
        schema_version=CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION,
        reduction_id=f"reduction:{member_id}",
        child_member_id=member_id,
        parent_member_id=_MEMBER_INCIDENCE[member_id]["parent"],
        extension_spec_digest=extension.spec_digest,
        accepted_c1_root_pin_digest=inputs.accepted_c1_root_pin.pin_digest,
        parent_c1_delta_digest=inputs.accepted_c1_materialization_pin.c1_delta_digest,
        neutral_program_digest=constructed_c2_neutral_program_digest(extension),
        support_order=score_lift.support_order,
        child_t0_score_digest=c2_projection_digest("score_row", child_t0),
        declared_parent_score_digest=c2_projection_digest("score_row", parent),
        selected_output=child_selector,
        mapping_equal=bool(mapping_equal),
        score_equal=bool(score_equal),
        selector_equal=bool(child_selector == parent_selector),
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        identity_payloads=payloads,
        identity_binding=binding,
        identity_binding_digest=_ZERO_DIGEST,
    )


def _forward_record_ids(member_id: str) -> tuple[str, ...]:
    row = _MEMBER_INCIDENCE[member_id]
    values = ["extension:C1_to_C2"]
    if row["monodromy"] is not None:
        values.append(f"monodromy:{row['monodromy']}")
    values.extend((
        f"program:{row['program']}",
        f"score_lift:{row['score_lift']}",
    ))
    if row["future"] is not None:
        values.append(f"future:{row['future']}")
    values.extend((f"trajectory:{member_id}", f"reduction:{member_id}"))
    return tuple(values)


def _make_member(
    *,
    member_id: str,
    inputs: ConstructedAtlasC2Inputs,
    program: H49TemporalProgramRecord,
    score_lift: TemporalScoreLiftMember,
    trajectory: ConstructedC2TrajectoryRecord,
    reduction: ConstructedC2ParentReductionRecord,
) -> ConstructedAtlasC2Member:
    segment_event_digests = tuple(
        event.event_digest for event in program.events if event.event_type == "segment"
    )
    transition_event_digests = tuple(
        event.event_digest for event in program.events if event.event_type == "transition"
    )
    field_projection = {
        "parent_c1_root_pin_digest": inputs.accepted_c1_root_pin.pin_digest,
        "parent_c1_delta_digest": inputs.accepted_c1_materialization_pin.c1_delta_digest,
        "extension_spec_digest": inputs.extension_spec.spec_digest,
        "score_lift_member_digest": score_lift.member_digest,
        "terminal_trajectory_digest": trajectory.trajectory_digest,
        "program_digest": program.program_digest,
        "state_digests": list(trajectory.state_digests),
        "event_digests": list(trajectory.event_digests),
        "segment_event_digests": list(segment_event_digests),
        "transition_event_digests": list(transition_event_digests),
        "memory_values_digest": trajectory.memory_values_digest,
        "monodromy_projection_digest": c2_projection_digest(
            "monodromy_projection", _plain_json(trajectory.monodromy_record_digest)
        ),
        "cycle_disposition_digest": c2_projection_digest(
            "cycle_disposition", _plain_json(trajectory.cycle_disposition)
        ),
        "future_projection_digest": c2_projection_digest(
            "future_projection",
            {
                "record": _plain_json(trajectory.future_record_digest),
                "disposition": _plain_json(trajectory.future_disposition),
            },
        ),
        "policy_projection_digest": c2_projection_digest(
            "policy_projection", _plain_json(trajectory.policy_projection)
        ),
        "boundary_projection_digest": c2_projection_digest(
            "boundary_projection", _plain_json(trajectory.boundary_projection)
        ),
        "cost_projection_digest": c2_projection_digest(
            "cost_projection", _plain_json(trajectory.cost_projection)
        ),
        "parent_reduction_digest": reduction.reduction_digest,
    }
    if tuple(field_projection) != C2_FIELD_PROJECTION_KEYS:
        raise AssertionError("C2 member field projection key drift")
    payloads, binding = _identity_from_extension(inputs.extension_spec)
    return ConstructedAtlasC2Member(
        schema_version=CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION,
        member_id=member_id,
        parent_member_id=_MEMBER_INCIDENCE[member_id]["parent"],
        extension_spec_digest=inputs.extension_spec.spec_digest,
        accepted_c1_root_pin_digest=inputs.accepted_c1_root_pin.pin_digest,
        parent_c1_delta_digest=inputs.accepted_c1_materialization_pin.c1_delta_digest,
        trajectory_record_digest=trajectory.trajectory_digest,
        parent_reduction_digest=reduction.reduction_digest,
        forward_incidence=_forward_record_ids(member_id),
        reverse_incidence=C2_REVERSE_INDEX_KEYS,
        field_projection=field_projection,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        identity_payloads=payloads,
        identity_binding=binding,
        identity_binding_digest=_ZERO_DIGEST,
    )


def _record_digest(record: Any) -> str:
    digest_field = {
        ConstructedClassExtensionSpecV2: "spec_digest",
        AffineMonodromyRecord: "monodromy_digest",
        H49TemporalProgramRecord: "program_digest",
        TemporalScoreLiftMember: "member_digest",
        FutureFiberPlantRecord: "plant_digest",
        FPulseScheduleRecord: "schedule_digest",
        FPulseResetRecord: "reset_digest",
        ConstructedC2TrajectoryRecord: "trajectory_digest",
        ConstructedC2ParentReductionRecord: "reduction_digest",
        ConstructedAtlasC2Member: "member_digest",
    }.get(type(record))
    value = None if digest_field is None else getattr(record, digest_field, None)
    if type(value) is not str or len(value) != 64:
        raise ValueError(
            f"C2 table record {type(record).__name__} lacks its canonical digest"
        )
    return value


def _table_entry(record_id: str, record: Any) -> C2RecordTableEntry:
    return C2RecordTableEntry(
        record_id=record_id,
        record_type=type(record).__name__,
        record_digest=_record_digest(record),
        schema_version=CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION,
        record=record.as_dict(),
    )


def _reverse_indexes(members: tuple[ConstructedAtlasC2Member, ...]) -> dict[str, Any]:
    record_to_members: dict[str, list[str]] = {}
    parent_to_members: dict[str, list[str]] = {}
    program_to_members: dict[str, list[str]] = {}
    score_to_members: dict[str, list[str]] = {}
    future_to_members: dict[str, list[str]] = {}
    for member in members:
        incidence = _MEMBER_INCIDENCE[member.member_id]
        for record_id in member.forward_incidence:
            record_to_members.setdefault(record_id, []).append(member.member_id)
        parent_to_members.setdefault(incidence["parent"], []).append(member.member_id)
        program_to_members.setdefault(incidence["program"], []).append(member.member_id)
        score_to_members.setdefault(incidence["score_lift"], []).append(member.member_id)
        if incidence["future"] is not None:
            future_to_members.setdefault(incidence["future"], []).append(member.member_id)
    result = {
        "record_to_members": [
            {"record_id": record_id, "member_ids": member_ids}
            for record_id, member_ids in record_to_members.items()
        ],
        "parent_to_members": [
            {"parent_member_id": parent, "member_ids": member_ids}
            for parent, member_ids in parent_to_members.items()
        ],
        "program_to_members": [
            {"program_id": program, "member_ids": member_ids}
            for program, member_ids in program_to_members.items()
        ],
        "score_lift_to_members": [
            {"score_lift_member_id": score, "member_ids": member_ids}
            for score, member_ids in score_to_members.items()
        ],
        "future_to_members": [
            {"future_record_id": future, "member_ids": member_ids}
            for future, member_ids in future_to_members.items()
        ],
    }
    if tuple(result) != C2_REVERSE_INDEX_KEYS:
        raise AssertionError("C2 reverse index key drift")
    return result


def _configuration_projection(inputs: ConstructedAtlasC2Inputs) -> dict[str, Any]:
    schedules = inputs.f_pulse_schedules
    labels = [[state.configuration_label for state in schedule.states] for schedule in schedules]
    installation = [
        schedule.schedule_id
        for schedule in schedules
        if any(step.installed for step in schedule.steps)
    ]
    level_only = [
        schedule.schedule_id
        for schedule in schedules
        if not any(step.installed for step in schedule.steps)
    ]
    result = {
        "pulse_type": "F",
        "schedule_order": [schedule.schedule_id for schedule in schedules],
        "schedule_digests": [schedule.schedule_digest for schedule in schedules],
        "matched_total_dose": 2.0,
        "configuration_label_orders": labels,
        "installation_schedule_ids": installation,
        "level_only_schedule_ids": level_only,
        "full_location_status_order": [
            schedule.full_location.status for schedule in schedules
        ],
        "omitted_location_status_order": [
            None
            if schedule.omitted_installation_location is None
            else schedule.omitted_installation_location.status
            for schedule in schedules
        ],
        "reset_digest": inputs.f_pulse_reset.reset_digest,
    }
    if tuple(result) != C2_CONFIGURATION_PROJECTION_KEYS:
        raise AssertionError("C2 configuration projection key drift")
    return result


def _residuals(
    trajectories: tuple[ConstructedC2TrajectoryRecord, ...],
    futures: Mapping[str, FutureFiberPlantRecord],
) -> dict[str, Any]:
    cycle_values: list[Any] = []
    future_values: list[Any] = []
    for trajectory in trajectories:
        cycle = trajectory.cycle_disposition
        if cycle["kind"] == "CYCLE_RESIDUE":
            cycle_values.append(float(cycle["value"][0]))
        else:
            cycle_values.append({"kind": "VOID", "reason": "no_cycles"})
        disposition = trajectory.future_disposition
        if disposition["kind"] == "FIBER_RESIDUAL":
            record = futures[disposition["record_id"]]
            r_alg = record.expected_r_alg
            if type(r_alg) is not float or not type_exact_equal(r_alg, 0.0):
                raise ValueError("C2 future FiberResidual algebra residual mismatch")
            future_values.append({
                "kind": "FIBER_RESIDUAL",
                "record_id": record.population_id,
                "r_alg": r_alg,
            })
        elif disposition["kind"] == "VOID":
            future_values.append({"kind": "VOID", "reason": "zero_total_variation"})
        else:
            future_values.append({
                "kind": "NA",
                "reason": "no_declared_successor_population",
            })
    result = {
        "r_alg": 0.0,
        "r_cycle": cycle_values,
        "r_monodromy": 0.0,
        "r_future": future_values,
        "r_parent": {
            "status": "PENDING_P8_C",
            "reason": "computed_recovery_not_routine_compiler_authority",
        },
        "r_identity": 0.0,
        "r_time": 0.0,
        "r_policy": 0.0,
        "r_native": {
            "status": "GATE_SIDE",
            "reason": "native_witness_not_compiler_authority",
        },
        "r_endpoint": {"status": "NA", "reason": "no_intervention"},
    }
    if tuple(result) != C2_RESIDUAL_KEYS:
        raise AssertionError("C2 residual key drift")
    return result


def compile_constructed_atlas_c2_delta(
    inputs: Any,
) -> ConstructedAtlasC2Delta | ConstructedAtlasC2Refusal:
    """Compile the exact 26-entry C2 delta from an already-read input bundle."""
    stage = "compile_delta"
    try:
        if type(inputs) is not ConstructedAtlasC2Inputs:
            raise ValueError("C2 compiler requires an exact transient input bundle")
        input_issues = validate_constructed_atlas_c2_inputs(inputs)
        if input_issues:
            raise ValueError(f"C2 input validation failed: {input_issues[0]}")
        programs, monodromies, score_lifts, futures, schedules = _lookup_inputs(inputs)

        trajectories: dict[str, ConstructedC2TrajectoryRecord] = {}
        reductions: dict[str, ConstructedC2ParentReductionRecord] = {}
        members: dict[str, ConstructedAtlasC2Member] = {}
        for member_id in C2_MEMBER_ORDER:
            incidence = _MEMBER_INCIDENCE[member_id]
            program = programs[incidence["program"]]
            score_lift = score_lifts[incidence["score_lift"]]
            monodromy = (
                None
                if incidence["monodromy"] is None
                else monodromies[incidence["monodromy"]]
            )
            future = (
                None if incidence["future"] is None else futures[incidence["future"]]
            )
            trajectory = _make_trajectory(
                member_id=member_id,
                extension=inputs.extension_spec,
                program=program,
                score_lift=score_lift,
                monodromy=monodromy,
                future=future,
            )
            reduction = _make_parent_reduction(
                member_id=member_id,
                inputs=inputs,
                score_lift=score_lift,
            )
            member = _make_member(
                member_id=member_id,
                inputs=inputs,
                program=program,
                score_lift=score_lift,
                trajectory=trajectory,
                reduction=reduction,
            )
            trajectories[member_id] = trajectory
            reductions[member_id] = reduction
            members[member_id] = member

        record_by_id: dict[str, Any] = {
            "extension:C1_to_C2": inputs.extension_spec,
            **{f"monodromy:{key}": value for key, value in monodromies.items()},
            **{f"program:{key}": value for key, value in programs.items()},
            **{f"score_lift:{key}": value for key, value in score_lifts.items()},
            **{f"future:{key}": value for key, value in futures.items()},
            **{f"pulse:{key}": value for key, value in schedules.items()},
            f"reset:{inputs.f_pulse_reset.schedule_id}": inputs.f_pulse_reset,
            **{f"trajectory:{key}": value for key, value in trajectories.items()},
            **{f"reduction:{key}": value for key, value in reductions.items()},
            **{f"member:{key}": value for key, value in members.items()},
        }
        if tuple(record_by_id) != C2_RECORD_ID_ORDER:
            raise ValueError("C2 compiler record table order mismatch")
        table = tuple(
            _table_entry(record_id, record_by_id[record_id])
            for record_id in C2_RECORD_ID_ORDER
        )
        if tuple(entry.record_type for entry in table) != C2_RECORD_TYPE_ORDER:
            raise ValueError("C2 compiler record table type order mismatch")

        member_tuple = tuple(members[member_id] for member_id in C2_MEMBER_ORDER)
        trajectory_tuple = tuple(
            trajectories[member_id] for member_id in C2_MEMBER_ORDER
        )
        forward = {
            "member_order": list(C2_MEMBER_ORDER),
            "rows": [
                {
                    "member_id": member.member_id,
                    "member_digest": member.member_digest,
                    "parent_pin_digest": inputs.accepted_c1_root_pin.pin_digest,
                    "record_ids": list(member.forward_incidence),
                }
                for member in member_tuple
            ],
        }
        fields = tuple(
            {"member_id": member.member_id, **_plain_json(member.field_projection)}
            for member in member_tuple
        )
        payloads = constructed_atlas_c2_delta_identity_projection(member_tuple)
        binding = canonical_identity_binding(payloads)
        return ConstructedAtlasC2Delta(
            delta_id="constructed_atlas.C2.delta.temporal_control_cycle",
            extension_spec_digest=inputs.extension_spec.spec_digest,
            member_order=C2_MEMBER_ORDER,
            accepted_c1_materialization_pin=inputs.accepted_c1_materialization_pin,
            accepted_c1_root_pin=inputs.accepted_c1_root_pin,
            record_table=table,
            forward_incidence=forward,
            reverse_indexes=_reverse_indexes(member_tuple),
            field_projections=fields,
            parent_reductions=tuple(
                reductions[member_id].reduction_digest for member_id in C2_MEMBER_ORDER
            ),
            configuration_projection=_configuration_projection(inputs),
            residuals=_residuals(trajectory_tuple, futures),
            identity_schema_version=IDENTITY_SCHEMA_VERSION,
            identity_payloads=payloads,
            identity_binding=binding,
            schema_version=CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION,
        )
    except (AttributeError, TypeError, ValueError, KeyError, IndexError, AssertionError) as exc:
        text = str(exc).lower()
        if "identity" in text:
            reason = "identity_mismatch"
        elif "pin" in text:
            reason = "parent_pin_mismatch"
        elif "future" in text:
            reason = "future_mismatch"
        elif "policy" in text:
            reason = "policy_mismatch"
        elif "configuration" in text or "pulse" in text or "schedule" in text:
            reason = "configuration_mismatch"
        elif "trajectory" in text:
            reason = "trajectory_mismatch"
        elif "incidence" in text:
            reason = "incidence_mismatch"
        elif "field projection" in text:
            reason = "field_projection_mismatch"
        elif "record" in text or "table" in text or "order" in text:
            reason = "record_table_mismatch"
        else:
            reason = "schema_mismatch"
        return _make_refusal(reason, stage, exc)

"""Pure compiler for the finite constructed ``C2 -> C3`` declared-update adaptation delta.

The compiler consumes only the already-read P9-A plant records and the two accepted-C2 digest pins.
It never constructs or loads a C0/C1/C2 certificate, materializes an owner graph, or relaunches a
lower proof, and it has no model, backend, forward, callback, RNG, or truth route.  The accepted-C2
pins are consumed ONLY through the detached round-trip forms (``from_mapping`` on ``as_dict``) -- a
live-graph shortcut is the class the s43 acquisition proved refuses at P9-C.  The direct-sum native
witness is owned by :mod:`atlas_tools.atlas.adaptation_native`; the compiler never touches a native
route.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from ..identity.record import IDENTITY_SCHEMA_VERSION
from .adaptation_schema import (
    ACCEPTED_C2_DELTA_DIGEST,
    AcceptedC2MaterializationPin,
    AcceptedC2RootPin,
    AdaptationResetRecord,
    AdaptationTrajectoryRecord,
    AllTermsFixtureRecord,
    ConstructedClassExtensionSpecV3,
    NoEventCertificateRecord,
    UpdateOrderOracleRecord,
    UpdateWriteScheduleRecord,
    accepted_c2_materialization_pin_from_mapping,
    accepted_c2_root_pin_from_mapping,
    adaptation_extension_identity_binding,
    adaptation_extension_identity_binding_digest,
    adaptation_reset_record_from_mapping,
    adaptation_trajectory_record_from_mapping,
    all_terms_fixture_record_from_mapping,
    constructed_class_extension_spec_v3_from_mapping,
    no_event_certificate_record_from_mapping,
    update_order_oracle_record_from_mapping,
    update_write_schedule_record_from_mapping,
)
from . import adaptation_c3_schema as c3
from .adaptation_c3_schema import (
    ConstructedAtlasC3Delta,
    ConstructedAtlasC3Member,
    ConstructedAtlasC3Refusal,
    ConstructedC3ParentReductionRecord,
    ConstructedC3TrajectoryRecord,
    C3RecordTableEntry,
    c3_projection_digest,
    c3_refusal,
    constructed_atlas_c3_delta_identity_projection as _schema_delta_identity_projection,
    expected_c3_forward_incidence,
    expected_c3_reverse_indexes,
)


__all__ = [
    "ConstructedAtlasC3Inputs",
    "bind_constructed_atlas_c3_inputs",
    "compile_constructed_atlas_c3_delta",
    "constructed_atlas_c3_delta_identity_projection",
]


_SCHEDULE_ORDER = ("single_2u", "split_a", "split_b")
_IDENTITY_BINDING = adaptation_extension_identity_binding()
_IDENTITY_DIGEST = adaptation_extension_identity_binding_digest()
_IDENTITY_PAYLOADS = c3._ADAPTATION_IDENTITY_PAYLOADS


def _identity_kwargs() -> dict[str, Any]:
    return {
        "identity_schema_version": IDENTITY_SCHEMA_VERSION,
        "identity_payloads": _IDENTITY_PAYLOADS,
        "identity_binding": _IDENTITY_BINDING,
        "identity_binding_digest": _IDENTITY_DIGEST,
    }


@dataclass(frozen=True)
class ConstructedAtlasC3Inputs:
    """The transient, already-read, detached C3 compiler input bundle (records + pins only)."""

    extension_spec: ConstructedClassExtensionSpecV3
    accepted_c2_materialization_pin: AcceptedC2MaterializationPin
    accepted_c2_root_pin: AcceptedC2RootPin
    trajectory: AdaptationTrajectoryRecord
    fixture: AllTermsFixtureRecord
    schedules: tuple[UpdateWriteScheduleRecord, ...]
    reset: AdaptationResetRecord
    oracle: UpdateOrderOracleRecord
    smooth: NoEventCertificateRecord


def _make_refusal(reason: str, stage: str, exc: BaseException) -> ConstructedAtlasC3Refusal:
    return c3_refusal(reason=reason, stage=stage, detail={"error": type(exc).__name__})


def _input_refusal_reason(exc: BaseException) -> str:
    text = str(exc).lower()
    if "identity" in text:
        return "identity_mismatch"
    if "pin" in text or "accepted c2" in text:
        return "parent_pin_mismatch"
    if "order" in text or "roster" in text:
        return "record_order_mismatch"
    if "oracle" in text:
        return "order_oracle_mismatch"
    if "schedule" in text or "update-write" in text:
        return "update_write_mismatch"
    return "schema_mismatch"


def bind_constructed_atlas_c3_inputs(
    trajectory: Any,
    fixture: Any,
    update_write: Any,
    oracle: Any,
    smooth: Any,
    extension_spec: Any,
    materialization_pin: Any,
    root_pin: Any,
) -> "ConstructedAtlasC3Inputs | ConstructedAtlasC3Refusal":
    """Detach and bind the exact P9-A records + accepted-C2 pins into the transient C3 bundle.

    Every record and pin is consumed by the DETACHED round-trip form (``from_mapping`` on its
    ``as_dict`` image); no live-graph object is retained (Run Queue section 27.5 consumption rule)."""
    stage = "bind_inputs"
    try:
        if type(extension_spec) is not ConstructedClassExtensionSpecV3:
            raise ValueError("C3 binder requires the exact extension-v3 spec")
        if type(materialization_pin) is not AcceptedC2MaterializationPin:
            raise ValueError("C3 binder requires the exact accepted-C2 materialization pin")
        if type(root_pin) is not AcceptedC2RootPin:
            raise ValueError("C3 binder requires the exact accepted-C2 root pin")
        if type(trajectory) is not AdaptationTrajectoryRecord:
            raise ValueError("C3 binder requires the exact generated adaptation trajectory")
        if type(fixture) is not AllTermsFixtureRecord:
            raise ValueError("C3 binder requires the exact all-terms fixture")
        if type(oracle) is not UpdateOrderOracleRecord:
            raise ValueError("C3 binder requires the exact update-order oracle")
        if type(smooth) is not NoEventCertificateRecord:
            raise ValueError("C3 binder requires the exact no-event certificate")
        schedules = tuple(getattr(update_write, "schedules", ()))
        reset = getattr(update_write, "reset", None)
        if (
            len(schedules) != 3
            or any(type(s) is not UpdateWriteScheduleRecord for s in schedules)
            or tuple(s.schedule_id for s in schedules) != _SCHEDULE_ORDER
            or type(reset) is not AdaptationResetRecord
            or reset.schedule_id != "split_a"
        ):
            raise ValueError("C3 binder update-write schedule/reset roster mismatch")
        if (
            trajectory.member_id != "F1.low@h49.windup#adapt.event"
            or trajectory.program_id != "adapt.event"
            or smooth.member_id != "F2.low@h49.open_tree#adapt.smooth"
            or oracle.oracle_id != "adaptation.update_order.noncommuting"
        ):
            raise ValueError("C3 binder plant roster mismatch")
        # DETACHED round-trip of the pins and every plant record.
        materialization = accepted_c2_materialization_pin_from_mapping(materialization_pin.as_dict())
        root = accepted_c2_root_pin_from_mapping(root_pin.as_dict())
        if root.materialization_pin_digest != materialization.pin_digest:
            raise ValueError("C3 binder accepted-C2 pin crosslink mismatch")
        if materialization.c2_delta_digest != ACCEPTED_C2_DELTA_DIGEST:
            raise ValueError("C3 binder accepted-C2 delta pin mismatch")
        return ConstructedAtlasC3Inputs(
            extension_spec=constructed_class_extension_spec_v3_from_mapping(extension_spec.as_dict()),
            accepted_c2_materialization_pin=materialization,
            accepted_c2_root_pin=root,
            trajectory=adaptation_trajectory_record_from_mapping(trajectory.as_dict()),
            fixture=all_terms_fixture_record_from_mapping(fixture.as_dict()),
            schedules=tuple(update_write_schedule_record_from_mapping(s.as_dict()) for s in schedules),
            reset=adaptation_reset_record_from_mapping(reset.as_dict()),
            oracle=update_order_oracle_record_from_mapping(oracle.as_dict()),
            smooth=no_event_certificate_record_from_mapping(smooth.as_dict()),
        )
    except (AttributeError, TypeError, ValueError, KeyError, IndexError) as exc:
        return _make_refusal(_input_refusal_reason(exc), stage, exc)


def constructed_atlas_c3_delta_identity_projection(members: Any) -> dict[str, Any]:
    """Project all nine FM.767 coordinates over the exact ordered C3 roster (committee BOUND)."""
    if (
        type(members) is not tuple
        or len(members) != len(c3.C3_MEMBER_ORDER)
        or any(type(member) is not ConstructedAtlasC3Member for member in members)
        or tuple(member.member_id for member in members) != c3.C3_MEMBER_ORDER
    ):
        raise ValueError("C3 delta identity projection member roster mismatch")
    return _schema_delta_identity_projection(members)


def _table_entry(record_id: str, record_type: str, record: Any) -> C3RecordTableEntry:
    digest_field = {
        "ConstructedClassExtensionSpecV3": "spec_digest",
        "AdaptationTrajectoryRecord": "trajectory_digest",
        "AllTermsFixtureRecord": "fixture_digest",
        "UpdateWriteScheduleRecord": "schedule_digest",
        "AdaptationResetRecord": "reset_digest",
        "UpdateOrderOracleRecord": "oracle_digest",
        "NoEventCertificateRecord": "certificate_digest",
        "ConstructedC3TrajectoryRecord": "trajectory_digest",
        "ConstructedC3ParentReductionRecord": "reduction_digest",
        "ConstructedAtlasC3Member": "member_digest",
    }[record_type]
    return C3RecordTableEntry(
        record_id=record_id,
        record_type=record_type,
        record_digest=getattr(record, digest_field),
        schema_version=c3.CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION,
        record=record.as_dict(),
    )


def _make_trajectory(member_id: str, event_calculus_source_digest: str) -> ConstructedC3TrajectoryRecord:
    truth = c3._member_truth(member_id)
    return ConstructedC3TrajectoryRecord(
        schema_version=c3.CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION,
        trajectory_id=f"trajectory_c3:{member_id}",
        member_id=member_id,
        parent_member_id=truth["parent_member_id"],
        program_id=truth["program"],
        extension_spec_digest=c3._EXTENSION_SPEC_DIGEST,
        event_calculus_source_digest=event_calculus_source_digest,
        parent_m11=truth["m11"],
        w_trajectory=truth["weights"],
        score_rows=truth["score_rows"],
        support_order=c3.C3_SUPPORT_ORDER,
        support_bijection=c3.C3_SUPPORT_BIJECTION,
        class_labels=truth["class_labels"],
        member_set_trace=truth["member_sets"],
        selected_output_order=truth["selected"],
        class_disposition=truth["class_disposition"],
        churn_disposition=truth["churn_disposition"],
        state_projection=truth["state_projection"],
        policy_projection=truth["policy_projection"],
        boundary_projection=truth["boundary_projection"],
        cost_projection=truth["cost_projection"],
        **_identity_kwargs(),
    )


def _make_reduction(trajectory: ConstructedC3TrajectoryRecord) -> ConstructedC3ParentReductionRecord:
    member_id = trajectory.member_id
    m11_digest = c3_projection_digest("score_lift", c3._new_array(trajectory.parent_m11[None, :]))
    child_t0_digest = c3_projection_digest("score_lift", c3._new_array(trajectory.score_rows[0][None, :]))
    return ConstructedC3ParentReductionRecord(
        schema_version=c3.CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION,
        reduction_id=f"reduction:{member_id}",
        child_member_id=member_id,
        parent_member_id=trajectory.parent_member_id,
        extension_spec_digest=c3._EXTENSION_SPEC_DIGEST,
        accepted_c2_root_pin_digest=c3.ACCEPTED_C2_ROOT_PIN_DIGEST,
        parent_c2_delta_digest=ACCEPTED_C2_DELTA_DIGEST,
        neutral_program_digest=c3._NEUTRAL_PROGRAM_DIGEST,
        support_order=c3.C3_SUPPORT_ORDER,
        child_t0_score_digest=child_t0_digest,
        declared_parent_score_digest=m11_digest,
        selected_output="A",
        mapping_equal=True,
        score_equal=True,
        selector_equal=True,
        **_identity_kwargs(),
    )


def _make_member(
    trajectory: ConstructedC3TrajectoryRecord,
    reduction: ConstructedC3ParentReductionRecord,
    root_pin_digest: str,
) -> ConstructedAtlasC3Member:
    member_id = trajectory.member_id
    field_projection = c3._expected_field_projection(trajectory, reduction, root_pin_digest=root_pin_digest)
    return ConstructedAtlasC3Member(
        schema_version=c3.CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION,
        member_id=member_id,
        parent_member_id=trajectory.parent_member_id,
        program_id=trajectory.program_id,
        extension_spec_digest=c3._EXTENSION_SPEC_DIGEST,
        accepted_c2_root_pin_digest=c3.ACCEPTED_C2_ROOT_PIN_DIGEST,
        parent_c2_delta_digest=ACCEPTED_C2_DELTA_DIGEST,
        c3_trajectory_digest=trajectory.trajectory_digest,
        parent_reduction_digest=reduction.reduction_digest,
        event_calculus_source_digest=trajectory.event_calculus_source_digest,
        forward_incidence=c3.c3_member_forward_record_ids(member_id),
        reverse_incidence=c3.C3_REVERSE_INDEX_KEYS,
        field_projection=field_projection,
        **_identity_kwargs(),
    )


def _residuals() -> dict[str, Any]:
    order = c3.C3_MEMBER_ORDER
    return {
        "r_alg": 0.0,
        "r_class": {
            "kind": "CLASS_CALCULUS",
            "realized_class_event_members": [order[0], order[1]],
            "right_censored_members": [order[2], order[3]],
        },
        "r_churn": {
            "kind": "CHURN_CALCULUS",
            "churn_members": [order[0], order[1], order[2]],
            "no_churn_members": [order[3]],
        },
        "r_order": {
            "kind": "NONCOMMUTING_ORACLE",
            "ordered_drive": [1.0, 2.0],
            "reversed_drive": [2.0, 1.0],
            "naive_drive": [1.0, 1.0],
        },
        "r_update": {
            "kind": "MATCHED_TOTAL_DOSE",
            "fired": ["split_a"],
            "right_censored": ["single_2u", "split_b"],
            "total_dose": 2.0,
        },
        "r_parent": {
            "status": "PENDING_P9_C",
            "reason": "computed_recovery_not_routine_compiler_authority",
        },
        "r_identity": 0.0,
        "r_time": 0.0,
        "r_native": {"status": "GATE_SIDE", "reason": "native_witness_not_compiler_authority"},
        "r_endpoint": {"status": "NA", "reason": "no_intervention"},
    }


def compile_constructed_atlas_c3_delta(inputs: Any) -> "ConstructedAtlasC3Delta | ConstructedAtlasC3Refusal":
    """Compile the exact 21-entry C3 delta from an already-read, detached input bundle (pins only)."""
    stage = "compile_delta"
    try:
        if type(inputs) is not ConstructedAtlasC3Inputs:
            raise ValueError("C3 compiler requires the exact transient input bundle")
        materialization = inputs.accepted_c2_materialization_pin
        root = inputs.accepted_c2_root_pin
        # The shared plant records (once each), in roster order.
        shared_records = [
            ("extension:C2_to_C3", "ConstructedClassExtensionSpecV3", inputs.extension_spec),
            ("trajectory:adapt.event", "AdaptationTrajectoryRecord", inputs.trajectory),
            ("fixture:all_terms", "AllTermsFixtureRecord", inputs.fixture),
            ("schedule:single_2u", "UpdateWriteScheduleRecord", inputs.schedules[0]),
            ("schedule:split_a", "UpdateWriteScheduleRecord", inputs.schedules[1]),
            ("schedule:split_b", "UpdateWriteScheduleRecord", inputs.schedules[2]),
            ("reset:split_a", "AdaptationResetRecord", inputs.reset),
            ("oracle:update_order", "UpdateOrderOracleRecord", inputs.oracle),
            ("no_event:adapt.smooth", "NoEventCertificateRecord", inputs.smooth),
        ]
        shared_entries = [_table_entry(rid, rtype, rec) for rid, rtype, rec in shared_records]
        shared_event_digest = inputs.trajectory.trajectory_digest
        no_event_digest = inputs.smooth.certificate_digest

        trajectories: list[ConstructedC3TrajectoryRecord] = []
        reductions: list[ConstructedC3ParentReductionRecord] = []
        members: list[ConstructedAtlasC3Member] = []
        for member_id in c3.C3_MEMBER_ORDER:
            program = c3.C3_PROGRAM_BY_MEMBER[member_id]
            source_digest = no_event_digest if program == "adapt.smooth" else shared_event_digest
            trajectory = _make_trajectory(member_id, source_digest)
            reduction = _make_reduction(trajectory)
            member = _make_member(trajectory, reduction, root.pin_digest)
            trajectories.append(trajectory)
            reductions.append(reduction)
            members.append(member)

        member_entries = (
            [_table_entry(f"trajectory_c3:{t.member_id}", "ConstructedC3TrajectoryRecord", t) for t in trajectories]
            + [_table_entry(f"reduction:{r.child_member_id}", "ConstructedC3ParentReductionRecord", r) for r in reductions]
            + [_table_entry(f"member:{m.member_id}", "ConstructedAtlasC3Member", m) for m in members]
        )
        table = tuple(shared_entries + member_entries)
        member_tuple = tuple(members)

        forward = expected_c3_forward_incidence(member_tuple, parent_pin_digest=root.pin_digest)
        reverse = expected_c3_reverse_indexes(member_tuple)
        fields = tuple(
            {"member_id": member.member_id, **{k: v for k, v in member.field_projection.items()}}
            for member in member_tuple
        )
        payloads = constructed_atlas_c3_delta_identity_projection(member_tuple)
        from ..terminal.schema import canonical_identity_binding

        binding = canonical_identity_binding(payloads)
        return ConstructedAtlasC3Delta(
            delta_id="constructed_atlas.C3.delta.declared_update_adaptation",
            extension_spec_digest=c3._EXTENSION_SPEC_DIGEST,
            member_order=c3.C3_MEMBER_ORDER,
            accepted_c2_materialization_pin=materialization,
            accepted_c2_root_pin=root,
            record_table=table,
            forward_incidence=forward,
            reverse_indexes=reverse,
            field_projections=fields,
            parent_reductions=tuple(r.reduction_digest for r in reductions),
            residuals=_residuals(),
            identity_schema_version=IDENTITY_SCHEMA_VERSION,
            identity_payloads=payloads,
            identity_binding=binding,
            schema_version=c3.CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION,
        )
    except (AttributeError, TypeError, ValueError, KeyError, IndexError) as exc:
        text = str(exc).lower()
        if "identity" in text:
            reason = "identity_mismatch"
        elif "pin" in text:
            reason = "parent_pin_mismatch"
        elif "incidence" in text:
            reason = "incidence_mismatch"
        elif "field projection" in text:
            reason = "field_projection_mismatch"
        elif "trajectory" in text:
            reason = "trajectory_mismatch"
        elif "reduction" in text:
            reason = "reduction_mismatch"
        elif "record" in text or "table" in text or "order" in text:
            reason = "record_table_mismatch"
        else:
            reason = "schema_mismatch"
        return _make_refusal(reason, stage, exc)

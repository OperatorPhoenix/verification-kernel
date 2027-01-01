"""Strict schema for the finite ``C2 -> C3`` declared-update adaptation delta/certificate.

This module owns only the P9-B wire surface built ON the frozen P9-A record types
(``adaptation_schema``): the per-member C3 trajectory / parent-reduction / member records, the
record-table entry, the complete ``A(C3)`` delta, the frozen P9-C reduction/certificate wires, and
the P9-C proof-aware refusal stubs.  Parent consumption is by pins ONLY (Run Queue section 27.5); no
complete C0/C1/C2 object enters here.  The accepted-C2 pins and any wire image are consumed only via
the detached round-trip forms (``from_mapping`` / ``as_dict``); a live-graph shortcut is the exact
class the s43 acquisition proved refuses at P9-C.

Every public wire is exact in scalar type, container type, field order, array descriptor, canonical
positive-zero bytes, and canonical digest, and identity-bound in the nine-member FM.767 order with the
committee member BOUND (the churn roster) and the committee MEMBERSHIP a writable state coordinate.
"""
from __future__ import annotations

import math

from dataclasses import dataclass, field, fields
from typing import Any, Mapping

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..policy.schema import (
    _freeze_json,
    _thaw_json,
    strict_json_snapshot,
    type_exact_equal,
)
from ..protocol.manifest import HASH_RE, manifest_digest
from ..terminal.schema import (
    array_descriptor,
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)
from .adaptation_schema import (
    ACCEPTED_C2_CERTIFICATE_DIGEST,
    ACCEPTED_C2_DELTA_DIGEST,
    ACCEPTED_C2_MATERIALIZATION_PIN_DIGEST,
    ACCEPTED_C2_ROOT_PIN_DIGEST,
    ADAPTATION_CHILD_TO_PARENT,
    ADAPTATION_CLASS_LABELS,
    ADAPTATION_EXTENSION_ID,
    ADAPTATION_EXTENSION_IDENTITY_PAYLOADS,
    ADAPTATION_EXTENSION_MEMBER_ORDER,
    ADAPTATION_REDUCTION,
    ADAPTATION_STATE_COORDINATE_ORDER,
    C2_MEMBER_ORDER,
    CONSTRUCTED_ATLAS_C3_CERTIFICATE_ID,
    CONSTRUCTED_ATLAS_C3_REDUCTION_ID,
    CONSTRUCTED_CLASS_EXTENSION_V3_SCHEMA_VERSION,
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
    constructed_class_extension_spec_v3,
    constructed_class_extension_spec_v3_from_mapping,
    no_event_certificate_record_from_mapping,
    update_order_oracle_record_from_mapping,
    update_write_schedule_record_from_mapping,
)


# --------------------------------------------------------------------------- schema constants
CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION = 1
_ZERO_DIGEST = "0" * 64

C3_MEMBER_ORDER = tuple(ADAPTATION_EXTENSION_MEMBER_ORDER)
C3_PARENT_MEMBER_ORDER = tuple(C2_MEMBER_ORDER)
C3_CHILD_TO_PARENT = dict(_thaw_json(ADAPTATION_CHILD_TO_PARENT))

C3_PROGRAM_BY_MEMBER = {
    "F1.low@h49.windup#adapt.event": "adapt.event",
    "F2.low@h49.windup#adapt.event": "adapt.event",
    "F2.low@h49.antiwindup#adapt.churn": "adapt.churn",
    "F2.low@h49.open_tree#adapt.smooth": "adapt.smooth",
}
# The dyadic parent M11 carriers retained through C2 (Run Queue section 27.2, appendix section G).
C3_M11_BY_MEMBER = {
    "F1.low@h49.windup#adapt.event": (5.0, 0.0),
    "F2.low@h49.windup#adapt.event": (6.0, 1.0),
    "F2.low@h49.antiwindup#adapt.churn": (6.0, 1.0),
    "F2.low@h49.open_tree#adapt.smooth": (6.0, 1.0),
}
C3_DECISION_DIRECTION = (1.0, -1.0)
C3_SUPPORT_ORDER = ("A", "B")
C3_SUPPORT_BIJECTION = (("A", "logit_0"), ("B", "logit_1"))

# The declared per-program state trajectories (appendix sections A / E / G).  These are the retained
# byte-compare truth; the compiler regenerates and compares against them, never accepts a caller tape.
C3_WEIGHT_BY_PROGRAM = {
    "adapt.event": (0.0, 2.5, 2.5, 2.5, 2.5, 2.5),
    "adapt.churn": (0.0, 1.0, 1.0, 1.0, 1.0, 1.0),
    "adapt.smooth": (0.0, 0.5, 0.75, 0.875),
}
_CHURN_COMMITTEE = (
    (1.0, 0.0, 0.0),
    (1.0, 0.0, 0.0),
    (1.0, 0.0, 0.0),
    (0.5, 0.5, 0.0),
    (0.0, 0.5, 0.5),
    (0.0, 0.0, 1.0),
)
_CHURN_MEMBER_SETS = ((0,), (0,), (0,), (0, 1), (1, 2), (2,))
_SMOOTH_COMMITTEE = ((1.0, 0.0, 0.0),) * 4
_SMOOTH_MEMBER_SETS = ((0,),) * 4
C3_COMMITTEE_BY_PROGRAM = {
    "adapt.event": _CHURN_COMMITTEE,
    "adapt.churn": _CHURN_COMMITTEE,
    "adapt.smooth": _SMOOTH_COMMITTEE,
}
C3_MEMBER_SETS_BY_PROGRAM = {
    "adapt.event": _CHURN_MEMBER_SETS,
    "adapt.churn": _CHURN_MEMBER_SETS,
    "adapt.smooth": _SMOOTH_MEMBER_SETS,
}
C3_CLASS_BY_PROGRAM = {
    "adapt.event": ("HELD", "HELD", "FLIPPED", "FLIPPED", "FLIPPED", "FLIPPED"),
    "adapt.churn": ("HELD",) * 6,
    "adapt.smooth": ("HELD",) * 4,
}

C3_CLASS_DISPOSITION_KINDS = ("REALIZED_CLASS_EVENT", "RIGHT_CENSORED")
C3_CHURN_DISPOSITION_KINDS = ("MEMBERSHIP_CHURN", "NO_CHURN")

# The projection key rosters (complete A(C3) field projections: roster/incidence/policy/state/class/
# churn).  Cell 8's "26-entry-analogue" record-table discipline runs over C3_RECORD_ID_ORDER.
C3_STATE_PROJECTION_KEYS = (
    "writable_coordinate_order",
    "w_trajectory_digest",
    "committee_digest",
    "class_label_order",
    "member_set_trace",
)
C3_CLASS_PROJECTION_KEYS = ("kind", "class_before", "class_after", "realized_event_index")
C3_CHURN_PROJECTION_KEYS = ("kind", "churn_event_indices", "member_set_trace")
C3_POLICY_PROJECTION_KEYS = (
    "processor_rule",
    "selector_rule",
    "selected_output_order",
    "program_rule",
    "class_rule",
    "churn_rule",
    "state_coordinate_order",
    "score_lift_rule",
)
C3_BOUNDARY_PROJECTION_KEYS = (
    "program_id",
    "class_event_indices",
    "churn_event_indices",
    "segment_event_indices",
    "class_theta",
)
C3_COST_PROJECTION_KEYS = ("status", "reason")
C3_FIELD_PROJECTION_KEYS = (
    "parent_c2_root_pin_digest",
    "parent_c2_delta_digest",
    "extension_spec_digest",
    "program_id",
    "c3_trajectory_digest",
    "parent_m11_digest",
    "score_lift_digest",
    "state_projection_digest",
    "class_projection_digest",
    "churn_projection_digest",
    "policy_projection_digest",
    "boundary_projection_digest",
    "cost_projection_digest",
    "parent_reduction_digest",
)
C3_REVERSE_INDEX_KEYS = (
    "record_to_members",
    "parent_to_members",
    "program_to_members",
    "score_lift_to_members",
)
C3_SECTION_KEYS = (
    "parent_pins",
    "records",
    "incidence",
    "fields",
    "adaptation_programs",
    "update_write",
    "order_oracle",
    "reductions",
    "identity",
)
C3_RESIDUAL_KEYS = (
    "r_alg",
    "r_class",
    "r_churn",
    "r_order",
    "r_update",
    "r_parent",
    "r_identity",
    "r_time",
    "r_native",
    "r_endpoint",
)

# The shared plant records live once each; the per-member C3 records follow (roster order).
C3_RECORD_ID_ORDER = (
    "extension:C2_to_C3",
    "trajectory:adapt.event",
    "fixture:all_terms",
    "schedule:single_2u",
    "schedule:split_a",
    "schedule:split_b",
    "reset:split_a",
    "oracle:update_order",
    "no_event:adapt.smooth",
    *(f"trajectory_c3:{member_id}" for member_id in C3_MEMBER_ORDER),
    *(f"reduction:{member_id}" for member_id in C3_MEMBER_ORDER),
    *(f"member:{member_id}" for member_id in C3_MEMBER_ORDER),
)
C3_RECORD_TYPE_ORDER = (
    "ConstructedClassExtensionSpecV3",
    "AdaptationTrajectoryRecord",
    "AllTermsFixtureRecord",
    "UpdateWriteScheduleRecord",
    "UpdateWriteScheduleRecord",
    "UpdateWriteScheduleRecord",
    "AdaptationResetRecord",
    "UpdateOrderOracleRecord",
    "NoEventCertificateRecord",
    *("ConstructedC3TrajectoryRecord" for _ in C3_MEMBER_ORDER),
    *("ConstructedC3ParentReductionRecord" for _ in C3_MEMBER_ORDER),
    *("ConstructedAtlasC3Member" for _ in C3_MEMBER_ORDER),
)
_TABLE_RECORD_TYPES = frozenset(C3_RECORD_TYPE_ORDER)

C3_SHARED_SEMANTIC_IDS = {
    "extension:C2_to_C3": ("extension_id", ADAPTATION_EXTENSION_ID),
    "trajectory:adapt.event": ("member_id", "F1.low@h49.windup#adapt.event"),
    "fixture:all_terms": ("fixture_id", "adaptation.all_terms.pre_to_post"),
    "schedule:single_2u": ("schedule_id", "single_2u"),
    "schedule:split_a": ("schedule_id", "split_a"),
    "schedule:split_b": ("schedule_id", "split_b"),
    "reset:split_a": ("reset_id", "split_a.reset"),
    "oracle:update_order": ("oracle_id", "adaptation.update_order.noncommuting"),
    "no_event:adapt.smooth": ("member_id", "F2.low@h49.open_tree#adapt.smooth"),
}

_PROJECTION_TAGS = (
    "parent_m11",
    "score_lift",
    "w_trajectory",
    "committee",
    "state_projection",
    "class_projection",
    "churn_projection",
    "policy_projection",
    "boundary_projection",
    "cost_projection",
)

_REFUSAL_REASONS = frozenset({
    "schema_mismatch",
    "identity_mismatch",
    "parent_pin_mismatch",
    "record_table_mismatch",
    "record_digest_mismatch",
    "record_type_mismatch",
    "record_order_mismatch",
    "missing_record",
    "duplicate_record",
    "unreferenced_record",
    "trajectory_mismatch",
    "incidence_mismatch",
    "field_projection_mismatch",
    "adaptation_law_mismatch",
    "class_churn_conflation",
    "order_oracle_mismatch",
    "update_write_mismatch",
    "reduction_mismatch",
    "parent_recovery_mismatch",
    "detachment_mismatch",
    "native_mismatch",
})

_ARRAY_WIRE_KEYS = ("descriptor", "values")
_ARRAY_DESCRIPTOR_KEYS = ("dtype", "shape", "order", "bytes_hex")

_ADAPTATION_IDENTITY_BINDING = adaptation_extension_identity_binding()
_ADAPTATION_IDENTITY_DIGEST = adaptation_extension_identity_binding_digest()
_ADAPTATION_IDENTITY_PAYLOADS = strict_json_snapshot(
    _thaw_json(ADAPTATION_EXTENSION_IDENTITY_PAYLOADS), path="c3.identity_payloads"
)


__all__ = [
    "CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION",
    "C3_MEMBER_ORDER",
    "C3_PARENT_MEMBER_ORDER",
    "C3_CHILD_TO_PARENT",
    "C3_PROGRAM_BY_MEMBER",
    "C3_M11_BY_MEMBER",
    "C3_RECORD_ID_ORDER",
    "C3_RECORD_TYPE_ORDER",
    "C3_REVERSE_INDEX_KEYS",
    "C3_SECTION_KEYS",
    "C3_RESIDUAL_KEYS",
    "C3_FIELD_PROJECTION_KEYS",
    "C3_POLICY_PROJECTION_KEYS",
    "C3_BOUNDARY_PROJECTION_KEYS",
    "C3_STATE_PROJECTION_KEYS",
    "C3_CLASS_PROJECTION_KEYS",
    "C3_CHURN_PROJECTION_KEYS",
    "ConstructedC3TrajectoryRecord",
    "ConstructedC3ParentReductionRecord",
    "ConstructedAtlasC3Member",
    "ConstructedAtlasC3Refusal",
    "C3RecordTableEntry",
    "ConstructedAtlasC3Delta",
    "C3ToC2ReductionRecord",
    "ConstructedAtlasC3Certificate",
    "c3_projection_digest",
    "c3_section_digest",
    "c3_refusal",
    "constructed_c3_trajectory_record_from_mapping",
    "seal_constructed_c3_trajectory_record",
    "validate_constructed_c3_trajectory_record",
    "constructed_c3_parent_reduction_record_from_mapping",
    "seal_constructed_c3_parent_reduction_record",
    "validate_constructed_c3_parent_reduction_record",
    "constructed_atlas_c3_member_from_mapping",
    "seal_constructed_atlas_c3_member",
    "validate_constructed_atlas_c3_member",
    "c3_record_table_entry_from_mapping",
    "seal_c3_record_table_entry",
    "constructed_atlas_c3_delta_identity_projection",
    "expected_c3_forward_incidence",
    "expected_c3_reverse_indexes",
    "c3_member_forward_record_ids",
    "constructed_atlas_c3_delta_from_mapping",
    "seal_constructed_atlas_c3_delta",
    "load_constructed_atlas_c3_delta",
    "validate_constructed_atlas_c3_delta",
    "constructed_atlas_c3_refusal_from_mapping",
    "c2_to_c3_member_score_rows",
    "constructed_atlas_c3_certificate",
    "constructed_atlas_c3_certificate_from_mapping",
    "seal_constructed_atlas_c3_certificate",
    "c3_to_c2_reduction_record_from_mapping",
    "seal_c3_to_c2_reduction_record",
    "attach_constructed_atlas_c3_parent",
    "load_constructed_atlas_c3_certificate",
    "validate_constructed_atlas_c3_certificate",
    "constructed_atlas_c3_identity_projection",
]


# =========================================================================== leaf validators
def _identifier(name: str, value: Any) -> str:
    if type(value) is not str or not value or value.strip() != value:
        raise ValueError(f"{name} requires a nonempty canonical built-in string")
    return value


def _hex(name: str, value: Any) -> str:
    if type(value) is not str or HASH_RE.fullmatch(value) is None:
        raise ValueError(f"{name} requires a lowercase SHA-256 digest")
    return value


def _schema(value: Any) -> int:
    if type(value) is not int or value != CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION:
        raise ValueError("C3 schema version mismatch")
    return value


def _strings(name: str, value: Any, *, nonempty: bool = True, unique: bool = True) -> tuple[str, ...]:
    if (
        type(value) is not tuple
        or (nonempty and not value)
        or any(type(item) is not str or not item or item.strip() != item for item in value)
        or (unique and len(set(value)) != len(value))
    ):
        raise ValueError(f"{name} requires an exact canonical string tuple")
    return tuple(value)


def _digests(name: str, value: Any, *, unique: bool = False) -> tuple[str, ...]:
    result = _strings(name, value, unique=unique)
    for index, digest in enumerate(result):
        _hex(f"{name}[{index}]", digest)
    return result


def _positive_zero(name: str, value: Any) -> float:
    if not type_exact_equal(value, 0.0):
        raise ValueError(f"{name} requires exact positive-zero float")
    return value


def _member_set_wire(name: str, value: Any) -> tuple[tuple[int, ...], ...]:
    if type(value) not in (tuple, list):
        raise ValueError(f"{name} requires a membership sequence")
    result = []
    for index, item in enumerate(value):
        if type(item) not in (tuple, list) or any(type(x) is not int for x in item):
            raise ValueError(f"{name}[{index}] requires a built-in integer tuple")
        result.append(tuple(item))
    return tuple(result)


# =========================================================================== json / array wire
def _manifest_value(value: Any, *, path: str = "$") -> Any:
    if type(value) is np.ndarray:
        if value.dtype != np.dtype(np.float64) or not value.flags.c_contiguous:
            raise ValueError(f"{path} requires exact C-contiguous float64")
        if not np.all(np.isfinite(value)):
            raise ValueError(f"{path} requires finite array data")
        return {"descriptor": array_descriptor(value), "values": value.tolist()}
    if isinstance(value, Mapping):
        if any(type(key) is not str for key in value):
            raise ValueError(f"{path} requires built-in string keys")
        return {key: _manifest_value(item, path=f"{path}.{key}") for key, item in value.items()}
    if type(value) in (tuple, list):
        return [_manifest_value(item, path=f"{path}[{index}]") for index, item in enumerate(value)]
    if value is None or type(value) in (str, int, bool):
        return value
    if type(value) is float:
        if not math.isfinite(value):
            raise ValueError(f"{path} requires a finite float")
        return value
    raise ValueError(f"{path} unsupported exact value type {type(value).__name__}")


def _record_digest(tag: str, semantic: Mapping[str, Any]) -> str:
    return manifest_digest(
        {
            tag: _manifest_value(_thaw_json(semantic), path=tag),
            "schema_version": CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION,
        }
    )


def c3_projection_digest(tag: str, value: Any) -> str:
    if type(tag) is not str or tag not in _PROJECTION_TAGS:
        raise ValueError("unknown C3 projection digest tag")
    return manifest_digest(
        {
            f"constructed_c3_{tag}": _manifest_value(value, path=tag),
            "schema_version": CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION,
        }
    )


def c3_section_digest(key: str, value: Any) -> str:
    if type(key) is not str or key not in C3_SECTION_KEYS:
        raise ValueError("unknown C3 section digest key")
    return manifest_digest(
        {
            "constructed_c3_section": {"key": key, "value": _manifest_value(value, path=f"section.{key}")},
            "schema_version": CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION,
        }
    )


def _array_wire(value: np.ndarray) -> dict[str, Any]:
    return {"descriptor": array_descriptor(value), "values": value.tolist()}


def _new_array(value: Any, *, shape: tuple[int, ...] | None = None) -> np.ndarray:
    array = np.ascontiguousarray(value, dtype=np.float64) + 0.0
    if shape is not None and array.shape != shape:
        raise ValueError(f"array shape mismatch: {array.shape} != {shape}")
    if not np.all(np.isfinite(array)):
        raise ValueError("array must be finite")
    frozen = np.frombuffer(np.ascontiguousarray(array, dtype=np.float64).tobytes(order="C"), dtype=np.float64)
    frozen = frozen.reshape(array.shape)
    frozen.setflags(write=False)
    return frozen


def _decode_array(value: Any, *, name: str, shape: tuple[int, ...] | None = None) -> np.ndarray:
    if type(value) is not dict or tuple(value) != _ARRAY_WIRE_KEYS:
        raise ValueError(f"{name} must be the strict descriptor/values array wire")
    descriptor = value["descriptor"]
    values = value["values"]
    if type(descriptor) is not dict or tuple(descriptor) != _ARRAY_DESCRIPTOR_KEYS:
        raise ValueError(f"{name}.descriptor has wrong field order")
    if descriptor["dtype"] != np.dtype(np.float64).str or descriptor["order"] != "C":
        raise ValueError(f"{name} must be native C-order float64")
    shape_wire = descriptor["shape"]
    if type(shape_wire) is not list or any(type(item) is not int or item < 0 for item in shape_wire):
        raise ValueError(f"{name}.shape must be a nonnegative integer list")
    admitted_shape = tuple(shape_wire)
    if shape is not None and admitted_shape != shape:
        raise ValueError(f"{name} shape mismatch: {admitted_shape} != {shape}")
    bytes_hex = descriptor["bytes_hex"]
    if type(bytes_hex) is not str:
        raise ValueError(f"{name}.bytes_hex must be a string")
    raw = bytes.fromhex(bytes_hex)
    expected_size = int(np.prod(admitted_shape, dtype=np.int64)) * 8
    if len(raw) != expected_size:
        raise ValueError(f"{name}.bytes_hex length does not match shape")
    array = np.frombuffer(raw, dtype=np.float64).reshape(admitted_shape)
    if type(values) is not list or np.ascontiguousarray(values, dtype=np.float64).tobytes(order="C") != raw:
        raise ValueError(f"{name}.values do not byte-match its descriptor")
    return _new_array(array, shape=shape)


def _strict_mapping(value: Any, keys: tuple[str, ...], *, name: str) -> dict[str, Any]:
    if type(value) is not dict or tuple(value) != keys:
        raise ValueError(f"{name} exact field/order mismatch")
    return strict_json_snapshot(value, path=name)


def _exact_wire(value: Any, keys: tuple[str, ...], *, name: str) -> dict[str, Any]:
    if type(value) is not dict or tuple(value) != keys:
        raise ValueError(f"{name} exact field/order mismatch")
    return dict(value)


# =========================================================================== identity
def _identity(payloads_value: Any, binding_value: Any, *, identity_schema_version: Any, path: str):
    if type(identity_schema_version) is not str or identity_schema_version != IDENTITY_SCHEMA_VERSION:
        raise ValueError(f"{path} identity schema mismatch")
    payloads = strict_json_snapshot(payloads_value, path=f"{path}.identity_payloads")
    binding = strict_json_snapshot(binding_value, path=f"{path}.identity_binding")
    if type(payloads) is not dict or type(binding) is not dict:
        raise ValueError(f"{path} identity requires built-in dicts")
    if tuple(payloads) != IDENTITY_MEMBERS or tuple(binding) != IDENTITY_MEMBERS:
        raise ValueError(f"{path} identity member/order mismatch")
    if not type_exact_equal(payloads, _ADAPTATION_IDENTITY_PAYLOADS):
        raise ValueError(f"{path} identity payload mismatch")
    expected = canonical_identity_binding(payloads)
    if identity_binding_issues(binding, expected=expected) or not type_exact_equal(binding, expected):
        raise ValueError(f"{path} identity binding mismatch")
    return _freeze_json(payloads), _freeze_json(binding), identity_binding_digest(binding)


_EXTENSION_SPEC_DIGEST = constructed_class_extension_spec_v3().spec_digest


# =========================================================================== per-member frozen truth
def c2_to_c3_member_score_rows(member_id: str) -> np.ndarray:
    """The exact score-lift z3 = M11 + w[k]*(1,-1) rows for a C3 member (appendix section G)."""
    if member_id not in C3_MEMBER_ORDER:
        raise ValueError(f"unknown C3 member {member_id!r}")
    program = C3_PROGRAM_BY_MEMBER[member_id]
    m11 = np.array(C3_M11_BY_MEMBER[member_id], dtype=np.float64)
    weights = np.array(C3_WEIGHT_BY_PROGRAM[program], dtype=np.float64)
    direction = np.array(C3_DECISION_DIRECTION, dtype=np.float64)
    return _new_array(m11[None, :] + weights[:, None] * direction[None, :])


def _member_truth(member_id: str) -> dict[str, Any]:
    program = C3_PROGRAM_BY_MEMBER[member_id]
    m11 = _new_array(C3_M11_BY_MEMBER[member_id], shape=(2,))
    weights = _new_array(C3_WEIGHT_BY_PROGRAM[program])
    committee = _new_array(C3_COMMITTEE_BY_PROGRAM[program])
    class_labels = C3_CLASS_BY_PROGRAM[program]
    member_sets = C3_MEMBER_SETS_BY_PROGRAM[program]
    score_rows = c2_to_c3_member_score_rows(member_id)
    horizon = len(weights)
    if program == "adapt.event":
        class_disposition = {
            "kind": "REALIZED_CLASS_EVENT",
            "class_before": "HELD",
            "class_after": "FLIPPED",
            "realized_event_index": 1,
        }
        churn_disposition = {
            "kind": "MEMBERSHIP_CHURN",
            "churn_event_indices": [2, 3, 4],
            "member_set_trace": [list(item) for item in member_sets],
        }
        class_rule = "latched_relabel_w_ge_theta"
        churn_rule = "mass_conserving_committee_write"
        class_event_indices = [1]
        churn_event_indices = [2, 3, 4]
        segment_event_indices = [0]
    elif program == "adapt.churn":
        class_disposition = {
            "kind": "RIGHT_CENSORED",
            "class_before": "HELD",
            "class_after": "HELD",
            "realized_event_index": -1,
        }
        churn_disposition = {
            "kind": "MEMBERSHIP_CHURN",
            "churn_event_indices": [2, 3, 4],
            "member_set_trace": [list(item) for item in member_sets],
        }
        class_rule = "right_censored_class_constant"
        churn_rule = "mass_conserving_committee_write"
        class_event_indices = []
        churn_event_indices = [2, 3, 4]
        segment_event_indices = [0, 1]
    else:  # adapt.smooth
        class_disposition = {
            "kind": "RIGHT_CENSORED",
            "class_before": "HELD",
            "class_after": "HELD",
            "realized_event_index": -1,
        }
        churn_disposition = {
            "kind": "NO_CHURN",
            "churn_event_indices": [],
            "member_set_trace": [list(item) for item in member_sets],
        }
        class_rule = "right_censored_no_event_segment"
        churn_rule = "committee_constant_no_churn"
        class_event_indices = []
        churn_event_indices = []
        segment_event_indices = [0, 1, 2]
    selected = tuple("A" for _ in range(horizon))
    state_projection = {
        "writable_coordinate_order": list(ADAPTATION_STATE_COORDINATE_ORDER),
        "w_trajectory_digest": c3_projection_digest("w_trajectory", weights),
        "committee_digest": c3_projection_digest("committee", committee),
        "class_label_order": list(class_labels),
        "member_set_trace": [list(item) for item in member_sets],
    }
    policy_projection = {
        "processor_rule": "centered_score_exact_on_declared_support",
        "selector_rule": "greedy_first_declared_maximum",
        "selected_output_order": list(selected),
        "program_rule": program,
        "class_rule": class_rule,
        "churn_rule": churn_rule,
        "state_coordinate_order": list(ADAPTATION_STATE_COORDINATE_ORDER),
        "score_lift_rule": "m11_plus_w_decision_direction",
    }
    boundary_projection = {
        "program_id": program,
        "class_event_indices": class_event_indices,
        "churn_event_indices": churn_event_indices,
        "segment_event_indices": segment_event_indices,
        "class_theta": 2.0,
    }
    cost_projection = {"status": "NA", "reason": "no_added_adaptation_cost_law"}
    return {
        "program": program,
        "parent_member_id": C3_CHILD_TO_PARENT[member_id],
        "m11": m11,
        "weights": weights,
        "committee": committee,
        "class_labels": tuple(class_labels),
        "member_sets": tuple(member_sets),
        "score_rows": score_rows,
        "selected": selected,
        "class_disposition": class_disposition,
        "churn_disposition": churn_disposition,
        "state_projection": state_projection,
        "policy_projection": policy_projection,
        "boundary_projection": boundary_projection,
        "cost_projection": cost_projection,
    }


# =========================================================================== C3 trajectory record
@dataclass(frozen=True)
class ConstructedC3TrajectoryRecord:
    schema_version: int
    trajectory_id: str
    member_id: str
    parent_member_id: str
    program_id: str
    extension_spec_digest: str
    event_calculus_source_digest: str
    parent_m11: np.ndarray
    w_trajectory: np.ndarray
    score_rows: np.ndarray
    support_order: tuple[str, ...]
    support_bijection: tuple[tuple[str, str], ...]
    class_labels: tuple[str, ...]
    member_set_trace: tuple[tuple[int, ...], ...]
    selected_output_order: tuple[str, ...]
    class_disposition: Mapping[str, Any]
    churn_disposition: Mapping[str, Any]
    state_projection: Mapping[str, Any]
    policy_projection: Mapping[str, Any]
    boundary_projection: Mapping[str, Any]
    cost_projection: Mapping[str, Any]
    identity_schema_version: str
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_binding_digest: str
    trajectory_digest: str = _ZERO_DIGEST

    def __post_init__(self) -> None:
        _schema(self.schema_version)
        member_id = _identifier("c3_trajectory.member_id", self.member_id)
        if member_id not in C3_MEMBER_ORDER:
            raise ValueError("C3 trajectory member is outside the frozen roster")
        if self.trajectory_id != f"trajectory_c3:{member_id}":
            raise ValueError("C3 trajectory id mismatch")
        truth = _member_truth(member_id)
        if self.parent_member_id != truth["parent_member_id"]:
            raise ValueError("C3 trajectory parent mismatch")
        if self.program_id != truth["program"]:
            raise ValueError("C3 trajectory program mismatch")
        if self.extension_spec_digest != _EXTENSION_SPEC_DIGEST:
            raise ValueError("C3 trajectory extension mismatch")
        _hex("event_calculus_source_digest", self.event_calculus_source_digest)
        m11 = _new_array(self.parent_m11, shape=(2,))
        weights = _new_array(self.w_trajectory, shape=truth["weights"].shape)
        score_rows = _new_array(self.score_rows, shape=truth["score_rows"].shape)
        if (
            m11.tobytes() != truth["m11"].tobytes()
            or weights.tobytes() != truth["weights"].tobytes()
            or score_rows.tobytes() != truth["score_rows"].tobytes()
        ):
            raise ValueError("C3 trajectory score-lift arithmetic drifted from the retained truth")
        support = _strings("c3_trajectory.support_order", self.support_order)
        if support != C3_SUPPORT_ORDER:
            raise ValueError("C3 trajectory support order mismatch")
        if type(self.support_bijection) is not tuple or self.support_bijection != C3_SUPPORT_BIJECTION or any(
            type(pair) is not tuple for pair in self.support_bijection
        ):
            raise ValueError("C3 trajectory support bijection mismatch")
        class_labels = _strings("c3_trajectory.class_labels", self.class_labels, unique=False)
        if class_labels != truth["class_labels"] or any(
            label not in ADAPTATION_CLASS_LABELS for label in class_labels
        ):
            raise ValueError("C3 trajectory class-label order mismatch")
        member_set_trace = _member_set_wire("c3_trajectory.member_set_trace", self.member_set_trace)
        if member_set_trace != truth["member_sets"]:
            raise ValueError("C3 trajectory member-set trace mismatch")
        selected = _strings("c3_trajectory.selected_output_order", self.selected_output_order, unique=False)
        if selected != truth["selected"]:
            raise ValueError("C3 trajectory selector projection mismatch")
        class_disposition = _strict_mapping(
            self.class_disposition, C3_CLASS_PROJECTION_KEYS, name="c3_trajectory.class_disposition"
        )
        churn_disposition = _strict_mapping(
            self.churn_disposition, C3_CHURN_PROJECTION_KEYS, name="c3_trajectory.churn_disposition"
        )
        state_projection = _strict_mapping(
            self.state_projection, C3_STATE_PROJECTION_KEYS, name="c3_trajectory.state_projection"
        )
        policy = _strict_mapping(
            self.policy_projection, C3_POLICY_PROJECTION_KEYS, name="c3_trajectory.policy_projection"
        )
        boundary = _strict_mapping(
            self.boundary_projection, C3_BOUNDARY_PROJECTION_KEYS, name="c3_trajectory.boundary_projection"
        )
        cost = _strict_mapping(
            self.cost_projection, C3_COST_PROJECTION_KEYS, name="c3_trajectory.cost_projection"
        )
        if class_disposition["kind"] not in C3_CLASS_DISPOSITION_KINDS:
            raise ValueError("C3 trajectory class disposition kind mismatch")
        if churn_disposition["kind"] not in C3_CHURN_DISPOSITION_KINDS:
            raise ValueError("C3 trajectory churn disposition kind mismatch")
        if (
            not type_exact_equal(class_disposition, truth["class_disposition"])
            or not type_exact_equal(churn_disposition, truth["churn_disposition"])
            or not type_exact_equal(state_projection, truth["state_projection"])
            or not type_exact_equal(policy, truth["policy_projection"])
            or not type_exact_equal(boundary, truth["boundary_projection"])
            or not type_exact_equal(cost, truth["cost_projection"])
        ):
            raise ValueError("C3 trajectory projection drifted from the retained truth")
        payloads, binding, binding_digest = _identity(
            self.identity_payloads,
            self.identity_binding,
            identity_schema_version=self.identity_schema_version,
            path="c3_trajectory",
        )
        if self.identity_binding_digest not in (_ZERO_DIGEST, binding_digest):
            raise ValueError("C3 trajectory identity digest mismatch")
        object.__setattr__(self, "parent_m11", m11)
        object.__setattr__(self, "w_trajectory", weights)
        object.__setattr__(self, "score_rows", score_rows)
        object.__setattr__(self, "support_order", support)
        object.__setattr__(self, "class_labels", class_labels)
        object.__setattr__(self, "member_set_trace", member_set_trace)
        object.__setattr__(self, "selected_output_order", selected)
        object.__setattr__(self, "class_disposition", _freeze_json(class_disposition))
        object.__setattr__(self, "churn_disposition", _freeze_json(churn_disposition))
        object.__setattr__(self, "state_projection", _freeze_json(state_projection))
        object.__setattr__(self, "policy_projection", _freeze_json(policy))
        object.__setattr__(self, "boundary_projection", _freeze_json(boundary))
        object.__setattr__(self, "cost_projection", _freeze_json(cost))
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        digest = _record_digest("constructed_c3_trajectory_record", ConstructedC3TrajectoryRecord.semantic_dict(self))
        if self.trajectory_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("C3 trajectory digest mismatch")
        object.__setattr__(self, "trajectory_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "trajectory_id": self.trajectory_id,
            "member_id": self.member_id,
            "parent_member_id": self.parent_member_id,
            "program_id": self.program_id,
            "extension_spec_digest": self.extension_spec_digest,
            "event_calculus_source_digest": self.event_calculus_source_digest,
            "parent_m11": _array_wire(self.parent_m11),
            "w_trajectory": _array_wire(self.w_trajectory),
            "score_rows": _array_wire(self.score_rows),
            "support_order": list(self.support_order),
            "support_bijection": [list(pair) for pair in self.support_bijection],
            "class_labels": list(self.class_labels),
            "member_set_trace": [list(item) for item in self.member_set_trace],
            "selected_output_order": list(self.selected_output_order),
            "class_disposition": _thaw_json(self.class_disposition),
            "churn_disposition": _thaw_json(self.churn_disposition),
            "state_projection": _thaw_json(self.state_projection),
            "policy_projection": _thaw_json(self.policy_projection),
            "boundary_projection": _thaw_json(self.boundary_projection),
            "cost_projection": _thaw_json(self.cost_projection),
            "identity_schema_version": self.identity_schema_version,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**ConstructedC3TrajectoryRecord.semantic_dict(self), "trajectory_digest": self.trajectory_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedC3TrajectoryRecord":
        return constructed_c3_trajectory_record_from_mapping(value)


def _construct_c3_trajectory_from_wire(wire: dict[str, Any]) -> ConstructedC3TrajectoryRecord:
    for name in ("support_order", "support_bijection", "class_labels", "member_set_trace", "selected_output_order"):
        if type(wire[name]) is not list:
            raise ValueError(f"ConstructedC3TrajectoryRecord {name} wire mismatch")
    return ConstructedC3TrajectoryRecord(
        schema_version=wire["schema_version"],
        trajectory_id=wire["trajectory_id"],
        member_id=wire["member_id"],
        parent_member_id=wire["parent_member_id"],
        program_id=wire["program_id"],
        extension_spec_digest=wire["extension_spec_digest"],
        event_calculus_source_digest=wire["event_calculus_source_digest"],
        parent_m11=_decode_array(wire["parent_m11"], name="parent_m11", shape=(2,)),
        w_trajectory=_decode_array(wire["w_trajectory"], name="w_trajectory"),
        score_rows=_decode_array(wire["score_rows"], name="score_rows"),
        support_order=tuple(wire["support_order"]),
        support_bijection=tuple(tuple(pair) for pair in wire["support_bijection"]),
        class_labels=tuple(wire["class_labels"]),
        member_set_trace=tuple(tuple(item) for item in wire["member_set_trace"]),
        selected_output_order=tuple(wire["selected_output_order"]),
        class_disposition=wire["class_disposition"],
        churn_disposition=wire["churn_disposition"],
        state_projection=wire["state_projection"],
        policy_projection=wire["policy_projection"],
        boundary_projection=wire["boundary_projection"],
        cost_projection=wire["cost_projection"],
        identity_schema_version=wire["identity_schema_version"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_binding_digest=wire["identity_binding_digest"],
        trajectory_digest=wire["trajectory_digest"],
    )


def constructed_c3_trajectory_record_from_mapping(value: Any) -> ConstructedC3TrajectoryRecord:
    keys = tuple(f.name for f in fields(ConstructedC3TrajectoryRecord))
    wire = _exact_wire(value, keys, name="ConstructedC3TrajectoryRecord")
    result = _construct_c3_trajectory_from_wire(wire)
    if not type_exact_equal(ConstructedC3TrajectoryRecord.as_dict(result), wire):
        raise ValueError("ConstructedC3TrajectoryRecord digest/wire mismatch")
    return result


def seal_constructed_c3_trajectory_record(value: Any) -> ConstructedC3TrajectoryRecord:
    keys = tuple(f.name for f in fields(ConstructedC3TrajectoryRecord))
    wire = _exact_wire(value, keys, name="ConstructedC3TrajectoryRecord draft")
    if wire["trajectory_digest"] != _ZERO_DIGEST:
        raise ValueError("C3 trajectory sealer refuses a caller-authored nonzero digest")
    return _construct_c3_trajectory_from_wire(wire)


def validate_constructed_c3_trajectory_record(value: Any) -> tuple[str, ...]:
    if type(value) is not ConstructedC3TrajectoryRecord:
        return ("TYPE",)
    try:
        rebuilt = constructed_c3_trajectory_record_from_mapping(value.as_dict())
    except (TypeError, ValueError, KeyError, IndexError):
        return ("WIRE",)
    if rebuilt is value or not type_exact_equal(rebuilt.as_dict(), value.as_dict()):
        return ("WIRE",)
    return ()


def constructed_c3_neutral_program_digest(extension_spec: ConstructedClassExtensionSpecV3) -> str:
    if type(extension_spec) is not ConstructedClassExtensionSpecV3:
        raise ValueError("neutral program digest requires the exact extension-v3 type")
    if extension_spec.spec_digest != _EXTENSION_SPEC_DIGEST:
        raise ValueError("neutral program digest extension mismatch")
    return manifest_digest(
        {
            "constructed_c3_neutral_program": _thaw_json(extension_spec.neutral_program),
            "schema_version": CONSTRUCTED_CLASS_EXTENSION_V3_SCHEMA_VERSION,
        }
    )


_NEUTRAL_PROGRAM_DIGEST = constructed_c3_neutral_program_digest(constructed_class_extension_spec_v3())


# =========================================================================== C3 parent-reduction record
@dataclass(frozen=True)
class ConstructedC3ParentReductionRecord:
    schema_version: int
    reduction_id: str
    child_member_id: str
    parent_member_id: str
    extension_spec_digest: str
    accepted_c2_root_pin_digest: str
    parent_c2_delta_digest: str
    neutral_program_digest: str
    support_order: tuple[str, ...]
    child_t0_score_digest: str
    declared_parent_score_digest: str
    selected_output: str
    mapping_equal: bool
    score_equal: bool
    selector_equal: bool
    identity_schema_version: str
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_binding_digest: str
    reduction_digest: str = _ZERO_DIGEST

    def __post_init__(self) -> None:
        _schema(self.schema_version)
        member_id = _identifier("c3_parent_reduction.child_member_id", self.child_member_id)
        if member_id not in C3_MEMBER_ORDER:
            raise ValueError("C3 parent reduction child is outside the frozen roster")
        if self.reduction_id != f"reduction:{member_id}":
            raise ValueError("C3 parent reduction id mismatch")
        if self.parent_member_id != C3_CHILD_TO_PARENT[member_id]:
            raise ValueError("C3 parent reduction parent mismatch")
        if self.extension_spec_digest != _EXTENSION_SPEC_DIGEST:
            raise ValueError("C3 parent reduction extension mismatch")
        if self.accepted_c2_root_pin_digest != ACCEPTED_C2_ROOT_PIN_DIGEST:
            raise ValueError("C3 parent reduction accepted-C2 root pin mismatch")
        if self.parent_c2_delta_digest != ACCEPTED_C2_DELTA_DIGEST:
            raise ValueError("C3 parent reduction accepted-C2 delta pin mismatch")
        if self.neutral_program_digest != _NEUTRAL_PROGRAM_DIGEST:
            raise ValueError("C3 parent reduction neutral-program pin mismatch")
        support = _strings("c3_parent_reduction.support_order", self.support_order)
        if support != C3_SUPPORT_ORDER:
            raise ValueError("C3 parent reduction support order mismatch")
        _hex("child_t0_score_digest", self.child_t0_score_digest)
        _hex("declared_parent_score_digest", self.declared_parent_score_digest)
        if self.child_t0_score_digest != self.declared_parent_score_digest:
            raise ValueError("C3 parent reduction exact score closure mismatch")
        if self.selected_output != "A" or type(self.selected_output) is not str:
            raise ValueError("C3 parent reduction selector mismatch")
        if any(
            type(value) is not bool or value is not True
            for value in (self.mapping_equal, self.score_equal, self.selector_equal)
        ):
            raise ValueError("C3 parent reduction equality evidence mismatch")
        payloads, binding, binding_digest = _identity(
            self.identity_payloads,
            self.identity_binding,
            identity_schema_version=self.identity_schema_version,
            path="c3_parent_reduction",
        )
        if self.identity_binding_digest not in (_ZERO_DIGEST, binding_digest):
            raise ValueError("C3 parent reduction identity digest mismatch")
        object.__setattr__(self, "support_order", support)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        digest = _record_digest(
            "constructed_c3_parent_reduction_record", ConstructedC3ParentReductionRecord.semantic_dict(self)
        )
        if self.reduction_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("C3 parent reduction digest mismatch")
        object.__setattr__(self, "reduction_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "reduction_id": self.reduction_id,
            "child_member_id": self.child_member_id,
            "parent_member_id": self.parent_member_id,
            "extension_spec_digest": self.extension_spec_digest,
            "accepted_c2_root_pin_digest": self.accepted_c2_root_pin_digest,
            "parent_c2_delta_digest": self.parent_c2_delta_digest,
            "neutral_program_digest": self.neutral_program_digest,
            "support_order": list(self.support_order),
            "child_t0_score_digest": self.child_t0_score_digest,
            "declared_parent_score_digest": self.declared_parent_score_digest,
            "selected_output": self.selected_output,
            "mapping_equal": self.mapping_equal,
            "score_equal": self.score_equal,
            "selector_equal": self.selector_equal,
            "identity_schema_version": self.identity_schema_version,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**ConstructedC3ParentReductionRecord.semantic_dict(self), "reduction_digest": self.reduction_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedC3ParentReductionRecord":
        return constructed_c3_parent_reduction_record_from_mapping(value)


def _construct_c3_reduction_from_wire(wire: dict[str, Any]) -> ConstructedC3ParentReductionRecord:
    if type(wire["support_order"]) is not list:
        raise ValueError("ConstructedC3ParentReductionRecord support wire mismatch")
    return ConstructedC3ParentReductionRecord(
        schema_version=wire["schema_version"],
        reduction_id=wire["reduction_id"],
        child_member_id=wire["child_member_id"],
        parent_member_id=wire["parent_member_id"],
        extension_spec_digest=wire["extension_spec_digest"],
        accepted_c2_root_pin_digest=wire["accepted_c2_root_pin_digest"],
        parent_c2_delta_digest=wire["parent_c2_delta_digest"],
        neutral_program_digest=wire["neutral_program_digest"],
        support_order=tuple(wire["support_order"]),
        child_t0_score_digest=wire["child_t0_score_digest"],
        declared_parent_score_digest=wire["declared_parent_score_digest"],
        selected_output=wire["selected_output"],
        mapping_equal=wire["mapping_equal"],
        score_equal=wire["score_equal"],
        selector_equal=wire["selector_equal"],
        identity_schema_version=wire["identity_schema_version"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_binding_digest=wire["identity_binding_digest"],
        reduction_digest=wire["reduction_digest"],
    )


def constructed_c3_parent_reduction_record_from_mapping(value: Any) -> ConstructedC3ParentReductionRecord:
    keys = tuple(f.name for f in fields(ConstructedC3ParentReductionRecord))
    wire = _exact_wire(value, keys, name="ConstructedC3ParentReductionRecord")
    result = _construct_c3_reduction_from_wire(wire)
    if not type_exact_equal(ConstructedC3ParentReductionRecord.as_dict(result), wire):
        raise ValueError("ConstructedC3ParentReductionRecord digest/wire mismatch")
    return result


def seal_constructed_c3_parent_reduction_record(value: Any) -> ConstructedC3ParentReductionRecord:
    keys = tuple(f.name for f in fields(ConstructedC3ParentReductionRecord))
    wire = _exact_wire(value, keys, name="ConstructedC3ParentReductionRecord draft")
    if wire["reduction_digest"] != _ZERO_DIGEST:
        raise ValueError("C3 parent-reduction sealer refuses a caller-authored nonzero digest")
    return _construct_c3_reduction_from_wire(wire)


def validate_constructed_c3_parent_reduction_record(value: Any) -> tuple[str, ...]:
    if type(value) is not ConstructedC3ParentReductionRecord:
        return ("TYPE",)
    try:
        rebuilt = constructed_c3_parent_reduction_record_from_mapping(value.as_dict())
    except (TypeError, ValueError, KeyError, IndexError):
        return ("WIRE",)
    if rebuilt is value or not type_exact_equal(rebuilt.as_dict(), value.as_dict()):
        return ("WIRE",)
    return ()


# =========================================================================== C3 member record
def c3_member_forward_record_ids(member_id: str) -> tuple[str, ...]:
    if type(member_id) is not str or member_id not in C3_MEMBER_ORDER:
        raise ValueError("unknown C3 member")
    program = C3_PROGRAM_BY_MEMBER[member_id]
    result = ["extension:C2_to_C3"]
    if program in ("adapt.event", "adapt.churn"):
        result.append("trajectory:adapt.event")
    else:
        result.append("no_event:adapt.smooth")
    result.extend((f"trajectory_c3:{member_id}", f"reduction:{member_id}"))
    return tuple(result)


@dataclass(frozen=True)
class ConstructedAtlasC3Member:
    schema_version: int
    member_id: str
    parent_member_id: str
    program_id: str
    extension_spec_digest: str
    accepted_c2_root_pin_digest: str
    parent_c2_delta_digest: str
    c3_trajectory_digest: str
    parent_reduction_digest: str
    event_calculus_source_digest: str
    forward_incidence: tuple[str, ...]
    reverse_incidence: tuple[str, ...]
    field_projection: Mapping[str, Any]
    identity_schema_version: str
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_binding_digest: str
    member_digest: str = _ZERO_DIGEST

    def __post_init__(self) -> None:
        _schema(self.schema_version)
        member_id = _identifier("c3_member.member_id", self.member_id)
        if member_id not in C3_MEMBER_ORDER or self.parent_member_id != C3_CHILD_TO_PARENT[member_id]:
            raise ValueError("C3 member roster/parent mismatch")
        if self.program_id != C3_PROGRAM_BY_MEMBER[member_id]:
            raise ValueError("C3 member program mismatch")
        if self.extension_spec_digest != _EXTENSION_SPEC_DIGEST:
            raise ValueError("C3 member extension mismatch")
        if self.accepted_c2_root_pin_digest != ACCEPTED_C2_ROOT_PIN_DIGEST:
            raise ValueError("C3 member accepted-C2 root pin mismatch")
        if self.parent_c2_delta_digest != ACCEPTED_C2_DELTA_DIGEST:
            raise ValueError("C3 member accepted-C2 delta pin mismatch")
        _hex("c3_trajectory_digest", self.c3_trajectory_digest)
        _hex("parent_reduction_digest", self.parent_reduction_digest)
        _hex("event_calculus_source_digest", self.event_calculus_source_digest)
        forward = _strings("c3_member.forward_incidence", self.forward_incidence)
        reverse = _strings("c3_member.reverse_incidence", self.reverse_incidence)
        if forward != c3_member_forward_record_ids(member_id):
            raise ValueError("C3 member forward incidence mismatch")
        if reverse != C3_REVERSE_INDEX_KEYS:
            raise ValueError("C3 member reverse incidence mismatch")
        projection = _strict_mapping(
            self.field_projection, C3_FIELD_PROJECTION_KEYS, name="c3_member.field_projection"
        )
        digest_keys = tuple(key for key in C3_FIELD_PROJECTION_KEYS if key.endswith("_digest"))
        if any(type(projection[key]) is not str or HASH_RE.fullmatch(projection[key]) is None for key in digest_keys):
            raise ValueError("C3 member field projection digest mismatch")
        if (
            projection["parent_c2_root_pin_digest"] != self.accepted_c2_root_pin_digest
            or projection["parent_c2_delta_digest"] != self.parent_c2_delta_digest
            or projection["extension_spec_digest"] != self.extension_spec_digest
            or projection["program_id"] != self.program_id
            or projection["c3_trajectory_digest"] != self.c3_trajectory_digest
            or projection["parent_reduction_digest"] != self.parent_reduction_digest
        ):
            raise ValueError("C3 member field projection pin mismatch")
        payloads, binding, binding_digest = _identity(
            self.identity_payloads,
            self.identity_binding,
            identity_schema_version=self.identity_schema_version,
            path="c3_member",
        )
        if self.identity_binding_digest not in (_ZERO_DIGEST, binding_digest):
            raise ValueError("C3 member identity digest mismatch")
        object.__setattr__(self, "forward_incidence", forward)
        object.__setattr__(self, "reverse_incidence", reverse)
        object.__setattr__(self, "field_projection", _freeze_json(projection))
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        digest = _record_digest("constructed_atlas_c3_member", ConstructedAtlasC3Member.semantic_dict(self))
        if self.member_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("C3 member digest mismatch")
        object.__setattr__(self, "member_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "member_id": self.member_id,
            "parent_member_id": self.parent_member_id,
            "program_id": self.program_id,
            "extension_spec_digest": self.extension_spec_digest,
            "accepted_c2_root_pin_digest": self.accepted_c2_root_pin_digest,
            "parent_c2_delta_digest": self.parent_c2_delta_digest,
            "c3_trajectory_digest": self.c3_trajectory_digest,
            "parent_reduction_digest": self.parent_reduction_digest,
            "event_calculus_source_digest": self.event_calculus_source_digest,
            "forward_incidence": list(self.forward_incidence),
            "reverse_incidence": list(self.reverse_incidence),
            "field_projection": _thaw_json(self.field_projection),
            "identity_schema_version": self.identity_schema_version,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**ConstructedAtlasC3Member.semantic_dict(self), "member_digest": self.member_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasC3Member":
        return constructed_atlas_c3_member_from_mapping(value)


def _construct_c3_member_from_wire(wire: dict[str, Any]) -> ConstructedAtlasC3Member:
    for name in ("forward_incidence", "reverse_incidence"):
        if type(wire[name]) is not list:
            raise ValueError(f"ConstructedAtlasC3Member {name} wire mismatch")
    if type(wire["field_projection"]) is not dict:
        raise ValueError("ConstructedAtlasC3Member field projection wire mismatch")
    return ConstructedAtlasC3Member(
        schema_version=wire["schema_version"],
        member_id=wire["member_id"],
        parent_member_id=wire["parent_member_id"],
        program_id=wire["program_id"],
        extension_spec_digest=wire["extension_spec_digest"],
        accepted_c2_root_pin_digest=wire["accepted_c2_root_pin_digest"],
        parent_c2_delta_digest=wire["parent_c2_delta_digest"],
        c3_trajectory_digest=wire["c3_trajectory_digest"],
        parent_reduction_digest=wire["parent_reduction_digest"],
        event_calculus_source_digest=wire["event_calculus_source_digest"],
        forward_incidence=tuple(wire["forward_incidence"]),
        reverse_incidence=tuple(wire["reverse_incidence"]),
        field_projection=wire["field_projection"],
        identity_schema_version=wire["identity_schema_version"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_binding_digest=wire["identity_binding_digest"],
        member_digest=wire["member_digest"],
    )


def constructed_atlas_c3_member_from_mapping(value: Any) -> ConstructedAtlasC3Member:
    keys = tuple(f.name for f in fields(ConstructedAtlasC3Member))
    wire = _exact_wire(value, keys, name="ConstructedAtlasC3Member")
    result = _construct_c3_member_from_wire(wire)
    if not type_exact_equal(ConstructedAtlasC3Member.as_dict(result), wire):
        raise ValueError("ConstructedAtlasC3Member digest/wire mismatch")
    return result


def seal_constructed_atlas_c3_member(value: Any) -> ConstructedAtlasC3Member:
    keys = tuple(f.name for f in fields(ConstructedAtlasC3Member))
    wire = _exact_wire(value, keys, name="ConstructedAtlasC3Member draft")
    if wire["member_digest"] != _ZERO_DIGEST:
        raise ValueError("C3 member sealer refuses a caller-authored nonzero digest")
    return _construct_c3_member_from_wire(wire)


def validate_constructed_atlas_c3_member(value: Any) -> tuple[str, ...]:
    if type(value) is not ConstructedAtlasC3Member:
        return ("TYPE",)
    try:
        rebuilt = constructed_atlas_c3_member_from_mapping(value.as_dict())
    except (TypeError, ValueError, KeyError, IndexError):
        return ("WIRE",)
    if rebuilt is value or not type_exact_equal(rebuilt.as_dict(), value.as_dict()):
        return ("WIRE",)
    return ()


# =========================================================================== C3 refusal
def _contains_numerical_leaf(value: Any) -> bool:
    if type(value) in (int, float):
        return True
    if isinstance(value, Mapping):
        return any(_contains_numerical_leaf(item) for item in value.values())
    if type(value) in (list, tuple):
        return any(_contains_numerical_leaf(item) for item in value)
    return False


@dataclass(frozen=True)
class ConstructedAtlasC3Refusal:
    reason: str
    stage: str
    detail: Mapping[str, Any]
    identity_status: str = "UNBOUND"
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION
    refusal_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.reason) is not str or self.reason not in _REFUSAL_REASONS:
            raise ValueError("C3 refusal reason mismatch")
        _identifier("c3_refusal.stage", self.stage)
        detail = _strict_mapping(self.detail, tuple(self.detail), name="c3_refusal.detail")
        if _contains_numerical_leaf(detail):
            raise ValueError("C3 refusal cannot carry a live numerical finding")
        if type(self.identity_status) is not str or self.identity_status not in {"UNBOUND", "BOUND"}:
            raise ValueError("C3 refusal identity status mismatch")
        if self.identity_schema_version != IDENTITY_SCHEMA_VERSION:
            raise ValueError("C3 refusal identity schema mismatch")
        if type(self.schema_version) is not int or self.schema_version != CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION:
            raise ValueError("C3 refusal schema mismatch")
        object.__setattr__(self, "detail", _freeze_json(detail))
        object.__setattr__(
            self,
            "refusal_digest",
            _record_digest("constructed_atlas_c3_refusal", ConstructedAtlasC3Refusal.semantic_dict(self)),
        )

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "reason": self.reason,
            "stage": self.stage,
            "detail": _thaw_json(self.detail),
            "identity_status": self.identity_status,
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**ConstructedAtlasC3Refusal.semantic_dict(self), "refusal_digest": self.refusal_digest}

    def __bool__(self) -> bool:
        return False

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasC3Refusal":
        return constructed_atlas_c3_refusal_from_mapping(value)


def constructed_atlas_c3_refusal_from_mapping(value: Any) -> ConstructedAtlasC3Refusal:
    keys = ("reason", "stage", "detail", "identity_status", "identity_schema_version", "schema_version", "refusal_digest")
    wire = _exact_wire(value, keys, name="ConstructedAtlasC3Refusal")
    record = ConstructedAtlasC3Refusal(
        reason=wire["reason"],
        stage=wire["stage"],
        detail=wire["detail"],
        identity_status=wire["identity_status"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedAtlasC3Refusal digest/wire mismatch")
    return record


def c3_refusal(reason: str, stage: str, detail: Mapping[str, Any]) -> ConstructedAtlasC3Refusal:
    return ConstructedAtlasC3Refusal(reason=reason, stage=stage, detail=detail)


# =========================================================================== C3 record-table entry
def _load_table_record(record_type: str, value: Any) -> tuple[dict[str, Any], str]:
    if type(record_type) is not str or record_type not in _TABLE_RECORD_TYPES:
        raise ValueError("C3 table record type mismatch")
    if type(value) is not dict:
        raise ValueError("C3 table record requires an exact built-in dict wire")
    loaders: dict[str, tuple[Any, str, type]] = {
        "ConstructedClassExtensionSpecV3": (
            constructed_class_extension_spec_v3_from_mapping, "spec_digest", ConstructedClassExtensionSpecV3
        ),
        "AdaptationTrajectoryRecord": (
            adaptation_trajectory_record_from_mapping, "trajectory_digest", AdaptationTrajectoryRecord
        ),
        "AllTermsFixtureRecord": (all_terms_fixture_record_from_mapping, "fixture_digest", AllTermsFixtureRecord),
        "UpdateWriteScheduleRecord": (
            update_write_schedule_record_from_mapping, "schedule_digest", UpdateWriteScheduleRecord
        ),
        "AdaptationResetRecord": (adaptation_reset_record_from_mapping, "reset_digest", AdaptationResetRecord),
        "UpdateOrderOracleRecord": (
            update_order_oracle_record_from_mapping, "oracle_digest", UpdateOrderOracleRecord
        ),
        "NoEventCertificateRecord": (
            no_event_certificate_record_from_mapping, "certificate_digest", NoEventCertificateRecord
        ),
        "ConstructedC3TrajectoryRecord": (
            constructed_c3_trajectory_record_from_mapping, "trajectory_digest", ConstructedC3TrajectoryRecord
        ),
        "ConstructedC3ParentReductionRecord": (
            constructed_c3_parent_reduction_record_from_mapping, "reduction_digest", ConstructedC3ParentReductionRecord
        ),
        "ConstructedAtlasC3Member": (
            constructed_atlas_c3_member_from_mapping, "member_digest", ConstructedAtlasC3Member
        ),
    }
    loader, digest_name, record_class = loaders[record_type]
    record = loader(value)
    wire = record_class.as_dict(record)
    return wire, getattr(record, digest_name)


@dataclass(frozen=True)
class C3RecordTableEntry:
    record_id: str
    record_type: str
    record_digest: str
    schema_version: int
    record: Mapping[str, Any]
    entry_digest: str = _ZERO_DIGEST

    def __post_init__(self) -> None:
        _identifier("c3_table.record_id", self.record_id)
        if type(self.record_type) is not str or self.record_type not in _TABLE_RECORD_TYPES:
            raise ValueError("C3 table record type mismatch")
        _hex("c3_table.record_digest", self.record_digest)
        _schema(self.schema_version)
        wire, canonical_digest = _load_table_record(self.record_type, self.record)
        if canonical_digest != self.record_digest:
            raise ValueError("C3 table canonical record digest mismatch")
        object.__setattr__(self, "record", _freeze_json(wire))
        semantic = {
            "record_id": self.record_id,
            "record_type": self.record_type,
            "record_digest": self.record_digest,
            "schema_version": self.schema_version,
        }
        digest = _record_digest("c3_record_table_entry", semantic)
        if self.entry_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("C3 table entry digest mismatch")
        object.__setattr__(self, "entry_digest", digest)

    def as_dict(self) -> dict[str, Any]:
        return {
            "record_id": self.record_id,
            "record_type": self.record_type,
            "record_digest": self.record_digest,
            "schema_version": self.schema_version,
            "record": _thaw_json(self.record),
            "entry_digest": self.entry_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "C3RecordTableEntry":
        return c3_record_table_entry_from_mapping(value)


def _construct_c3_table_entry_from_wire(wire: dict[str, Any]) -> C3RecordTableEntry:
    return C3RecordTableEntry(
        record_id=wire["record_id"],
        record_type=wire["record_type"],
        record_digest=wire["record_digest"],
        schema_version=wire["schema_version"],
        record=wire["record"],
        entry_digest=wire["entry_digest"],
    )


def c3_record_table_entry_from_mapping(value: Any) -> C3RecordTableEntry:
    keys = tuple(f.name for f in fields(C3RecordTableEntry))
    wire = _exact_wire(value, keys, name="C3RecordTableEntry")
    result = _construct_c3_table_entry_from_wire(wire)
    if not type_exact_equal(C3RecordTableEntry.as_dict(result), wire):
        raise ValueError("C3RecordTableEntry digest/wire mismatch")
    return result


def seal_c3_record_table_entry(value: Any) -> C3RecordTableEntry:
    keys = tuple(f.name for f in fields(C3RecordTableEntry))
    wire = _exact_wire(value, keys, name="C3RecordTableEntry draft")
    if wire["entry_digest"] != _ZERO_DIGEST:
        raise ValueError("C3 table-entry sealer refuses a caller-authored nonzero digest")
    return _construct_c3_table_entry_from_wire(wire)


# =========================================================================== delta projections
def constructed_atlas_c3_delta_identity_projection(
    members: tuple[ConstructedAtlasC3Member, ...],
) -> dict[str, Any]:
    if (
        type(members) is not tuple
        or tuple(member.member_id for member in members) != C3_MEMBER_ORDER
        or any(type(member) is not ConstructedAtlasC3Member for member in members)
    ):
        raise ValueError("C3 delta identity projection member roster mismatch")
    result: dict[str, Any] = {}
    for coordinate in IDENTITY_MEMBERS:
        result[coordinate] = {
            "scope": "constructed_atlas.C3.delta.declared_update_adaptation",
            "member_order": list(C3_MEMBER_ORDER),
            "members": [
                {
                    "member_id": member.member_id,
                    "payload": _thaw_json(member.identity_payloads[coordinate]),
                    "binding": _thaw_json(member.identity_binding[coordinate]),
                }
                for member in members
            ],
        }
    return strict_json_snapshot(result, path="c3_delta.identity_projection")


def expected_c3_forward_incidence(
    members: tuple[ConstructedAtlasC3Member, ...], *, parent_pin_digest: str
) -> dict[str, Any]:
    _hex("parent_pin_digest", parent_pin_digest)
    if type(members) is not tuple or tuple(member.member_id for member in members) != C3_MEMBER_ORDER:
        raise ValueError("C3 forward incidence member roster mismatch")
    return {
        "member_order": list(C3_MEMBER_ORDER),
        "rows": [
            {
                "member_id": member.member_id,
                "member_digest": member.member_digest,
                "parent_pin_digest": parent_pin_digest,
                "record_ids": list(member.forward_incidence),
            }
            for member in members
        ],
    }


def expected_c3_reverse_indexes(members: tuple[ConstructedAtlasC3Member, ...]) -> dict[str, Any]:
    if type(members) is not tuple or tuple(member.member_id for member in members) != C3_MEMBER_ORDER:
        raise ValueError("C3 reverse-index member roster mismatch")
    record: dict[str, list[str]] = {}
    parent: dict[str, list[str]] = {}
    program: dict[str, list[str]] = {}
    score: dict[str, list[str]] = {}
    for member in members:
        member_id = member.member_id
        for record_id in member.forward_incidence:
            record.setdefault(record_id, []).append(member_id)
        parent.setdefault(C3_CHILD_TO_PARENT[member_id], []).append(member_id)
        program.setdefault(C3_PROGRAM_BY_MEMBER[member_id], []).append(member_id)
        score.setdefault(member_id.split("#")[0], []).append(member_id)
    return {
        "record_to_members": [{"record_id": k, "member_ids": v} for k, v in record.items()],
        "parent_to_members": [{"parent_member_id": k, "member_ids": v} for k, v in parent.items()],
        "program_to_members": [{"program_id": k, "member_ids": v} for k, v in program.items()],
        "score_lift_to_members": [{"score_lift_member_id": k, "member_ids": v} for k, v in score.items()],
    }


def _expected_field_projection(
    trajectory: ConstructedC3TrajectoryRecord,
    reduction: ConstructedC3ParentReductionRecord,
    *,
    root_pin_digest: str,
) -> dict[str, Any]:
    return {
        "parent_c2_root_pin_digest": root_pin_digest,
        "parent_c2_delta_digest": ACCEPTED_C2_DELTA_DIGEST,
        "extension_spec_digest": _EXTENSION_SPEC_DIGEST,
        "program_id": trajectory.program_id,
        "c3_trajectory_digest": trajectory.trajectory_digest,
        "parent_m11_digest": c3_projection_digest("parent_m11", trajectory.parent_m11),
        "score_lift_digest": c3_projection_digest("score_lift", trajectory.score_rows),
        "state_projection_digest": c3_projection_digest(
            "state_projection", _thaw_json(trajectory.state_projection)
        ),
        "class_projection_digest": c3_projection_digest(
            "class_projection", _thaw_json(trajectory.class_disposition)
        ),
        "churn_projection_digest": c3_projection_digest(
            "churn_projection", _thaw_json(trajectory.churn_disposition)
        ),
        "policy_projection_digest": c3_projection_digest(
            "policy_projection", _thaw_json(trajectory.policy_projection)
        ),
        "boundary_projection_digest": c3_projection_digest(
            "boundary_projection", _thaw_json(trajectory.boundary_projection)
        ),
        "cost_projection_digest": c3_projection_digest(
            "cost_projection", _thaw_json(trajectory.cost_projection)
        ),
        "parent_reduction_digest": reduction.reduction_digest,
    }


def _residuals(value: Any) -> Mapping[str, Any]:
    residuals = _strict_mapping(value, C3_RESIDUAL_KEYS, name="c3_delta.residuals")
    for key in ("r_alg", "r_identity", "r_time"):
        _positive_zero(key, residuals[key])
    expected_class = {
        "kind": "CLASS_CALCULUS",
        "realized_class_event_members": [C3_MEMBER_ORDER[0], C3_MEMBER_ORDER[1]],
        "right_censored_members": [C3_MEMBER_ORDER[2], C3_MEMBER_ORDER[3]],
    }
    expected_churn = {
        "kind": "CHURN_CALCULUS",
        "churn_members": [C3_MEMBER_ORDER[0], C3_MEMBER_ORDER[1], C3_MEMBER_ORDER[2]],
        "no_churn_members": [C3_MEMBER_ORDER[3]],
    }
    expected_order = {
        "kind": "NONCOMMUTING_ORACLE",
        "ordered_drive": [1.0, 2.0],
        "reversed_drive": [2.0, 1.0],
        "naive_drive": [1.0, 1.0],
    }
    expected_update = {
        "kind": "MATCHED_TOTAL_DOSE",
        "fired": ["split_a"],
        "right_censored": ["single_2u", "split_b"],
        "total_dose": 2.0,
    }
    if (
        not type_exact_equal(_thaw_json(residuals["r_class"]), expected_class)
        or not type_exact_equal(_thaw_json(residuals["r_churn"]), expected_churn)
        or not type_exact_equal(_thaw_json(residuals["r_order"]), expected_order)
        or not type_exact_equal(_thaw_json(residuals["r_update"]), expected_update)
    ):
        raise ValueError("C3 event-calculus residual roster mismatch")
    if not type_exact_equal(
        _thaw_json(residuals["r_parent"]),
        {"status": "PENDING_P9_C", "reason": "computed_recovery_not_routine_compiler_authority"},
    ):
        raise ValueError("C3 parent residual disposition mismatch")
    if not type_exact_equal(
        _thaw_json(residuals["r_native"]),
        {"status": "GATE_SIDE", "reason": "native_witness_not_compiler_authority"},
    ) or not type_exact_equal(
        _thaw_json(residuals["r_endpoint"]),
        {"status": "NA", "reason": "no_intervention"},
    ):
        raise ValueError("C3 administrative residual disposition mismatch")
    return residuals


def expected_c3_section_digests(
    *,
    materialization_pin_digest: str,
    root_pin_digest: str,
    entries: tuple[C3RecordTableEntry, ...],
    forward_incidence: Mapping[str, Any],
    reverse_indexes: Mapping[str, Any],
    field_projections: tuple[Mapping[str, Any], ...],
    parent_reductions: tuple[str, ...],
    identity_binding_digest_value: str,
) -> dict[str, str]:
    _hex("materialization_pin_digest", materialization_pin_digest)
    _hex("root_pin_digest", root_pin_digest)
    _hex("identity_binding_digest", identity_binding_digest_value)
    by_id = {entry.record_id: entry for entry in entries}
    values = {
        "parent_pins": [materialization_pin_digest, root_pin_digest],
        "records": [entry.entry_digest for entry in entries],
        "incidence": {"forward": _thaw_json(forward_incidence), "reverse": _thaw_json(reverse_indexes)},
        "fields": [_thaw_json(row) for row in field_projections],
        "adaptation_programs": {
            "shared_event_trajectory": by_id["trajectory:adapt.event"].record_digest,
            "no_event_certificate": by_id["no_event:adapt.smooth"].record_digest,
            "member_trajectories": [by_id[f"trajectory_c3:{m}"].record_digest for m in C3_MEMBER_ORDER],
        },
        "update_write": {
            "schedules": [by_id[f"schedule:{s}"].record_digest for s in ("single_2u", "split_a", "split_b")],
            "reset": by_id["reset:split_a"].record_digest,
            "all_terms_fixture": by_id["fixture:all_terms"].record_digest,
        },
        "order_oracle": by_id["oracle:update_order"].record_digest,
        "reductions": list(parent_reductions),
        "identity": identity_binding_digest_value,
    }
    return {key: c3_section_digest(key, values[key]) for key in C3_SECTION_KEYS}


def _validate_c3_delta_crosslinks(
    *,
    materialization_pin: AcceptedC2MaterializationPin,
    root_pin: AcceptedC2RootPin,
    entries: tuple[C3RecordTableEntry, ...],
) -> tuple[
    tuple[ConstructedAtlasC3Member, ...],
    tuple[ConstructedC3TrajectoryRecord, ...],
    tuple[ConstructedC3ParentReductionRecord, ...],
]:
    if (
        tuple(entry.record_id for entry in entries) != C3_RECORD_ID_ORDER
        or tuple(entry.record_type for entry in entries) != C3_RECORD_TYPE_ORDER
        or len({entry.record_id for entry in entries}) != len(entries)
        or len({entry.record_digest for entry in entries}) != len(entries)
        or len({entry.entry_digest for entry in entries}) != len(entries)
    ):
        raise ValueError("C3 record table exact order/type/uniqueness mismatch")
    by_id = {entry.record_id: entry for entry in entries}
    for record_id, (field_name, expected_value) in C3_SHARED_SEMANTIC_IDS.items():
        if by_id[record_id].record[field_name] != expected_value:
            raise ValueError("C3 table record-id/semantic-id mismatch")
    if by_id["extension:C2_to_C3"].record["spec_digest"] != _EXTENSION_SPEC_DIGEST:
        raise ValueError("C3 extension table/delta mismatch")
    shared_event_digest = by_id["trajectory:adapt.event"].record_digest
    no_event_digest = by_id["no_event:adapt.smooth"].record_digest

    members = tuple(
        constructed_atlas_c3_member_from_mapping(_thaw_json(by_id[f"member:{m}"].record))
        for m in C3_MEMBER_ORDER
    )
    trajectories = tuple(
        constructed_c3_trajectory_record_from_mapping(_thaw_json(by_id[f"trajectory_c3:{m}"].record))
        for m in C3_MEMBER_ORDER
    )
    reductions = tuple(
        constructed_c3_parent_reduction_record_from_mapping(_thaw_json(by_id[f"reduction:{m}"].record))
        for m in C3_MEMBER_ORDER
    )
    for member, trajectory, reduction in zip(members, trajectories, reductions):
        member_id = member.member_id
        program = C3_PROGRAM_BY_MEMBER[member_id]
        expected_source = no_event_digest if program == "adapt.smooth" else shared_event_digest
        if (
            member.parent_member_id != C3_CHILD_TO_PARENT[member_id]
            or trajectory.member_id != member_id
            or reduction.child_member_id != member_id
            or member.program_id != program
            or trajectory.program_id != program
            or member.c3_trajectory_digest != trajectory.trajectory_digest
            or member.parent_reduction_digest != reduction.reduction_digest
            or member.event_calculus_source_digest != trajectory.event_calculus_source_digest
            or trajectory.event_calculus_source_digest != expected_source
        ):
            raise ValueError("C3 member/trajectory/reduction crosslink mismatch")
        # The score closure: disabling adaptation (w increment -> 0) recovers the exact parent M11.
        m11_digest = c3_projection_digest("score_lift", _new_array(trajectory.parent_m11[None, :]))
        child_t0_digest = c3_projection_digest("score_lift", _new_array(trajectory.score_rows[0][None, :]))
        if reduction.child_t0_score_digest != child_t0_digest or reduction.declared_parent_score_digest != m11_digest:
            raise ValueError("C3 parent reduction score pin mismatch")
        expected_projection = _expected_field_projection(trajectory, reduction, root_pin_digest=root_pin.pin_digest)
        if not type_exact_equal(_thaw_json(member.field_projection), expected_projection):
            raise ValueError("C3 member complete field projection replay mismatch")
        if (
            member.accepted_c2_root_pin_digest != root_pin.pin_digest
            or reduction.accepted_c2_root_pin_digest != root_pin.pin_digest
            or member.parent_c2_delta_digest != ACCEPTED_C2_DELTA_DIGEST
            or reduction.parent_c2_delta_digest != ACCEPTED_C2_DELTA_DIGEST
        ):
            raise ValueError("C3 member parent pin crosslink mismatch")

    referenced = {record_id for member in members for record_id in member.forward_incidence}
    referenced.update(f"member:{m}" for m in C3_MEMBER_ORDER)
    referenced.add("fixture:all_terms")
    referenced.update(f"schedule:{s}" for s in ("single_2u", "split_a", "split_b"))
    referenced.add("reset:split_a")
    referenced.add("oracle:update_order")
    if referenced != set(C3_RECORD_ID_ORDER):
        raise ValueError("unreferenced C3 record table entry")
    return members, trajectories, reductions


# =========================================================================== C3 delta
_C3_DELTA_ID = "constructed_atlas.C3.delta.declared_update_adaptation"


def _canonical_dataclass_pin(pin: Any) -> dict[str, Any]:
    return {key: value for key, value in pin.as_dict().items()}


@dataclass(frozen=True)
class ConstructedAtlasC3Delta:
    delta_id: str
    extension_spec_digest: str
    member_order: tuple[str, ...]
    accepted_c2_materialization_pin: AcceptedC2MaterializationPin
    accepted_c2_root_pin: AcceptedC2RootPin
    record_table: tuple[C3RecordTableEntry, ...]
    forward_incidence: Mapping[str, Any]
    reverse_indexes: Mapping[str, Any]
    field_projections: tuple[Mapping[str, Any], ...]
    parent_reductions: tuple[str, ...]
    section_digests: Mapping[str, Any] = field(init=False)
    residuals: Mapping[str, Any]
    identity_schema_version: str
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_binding_digest: str = field(init=False)
    schema_version: int
    delta_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if self.delta_id != _C3_DELTA_ID:
            raise ValueError("C3 delta id mismatch")
        if self.extension_spec_digest != _EXTENSION_SPEC_DIGEST:
            raise ValueError("C3 delta extension mismatch")
        member_order = _strings("c3_delta.member_order", self.member_order)
        if member_order != C3_MEMBER_ORDER:
            raise ValueError("C3 delta member order mismatch")
        if type(self.accepted_c2_materialization_pin) is not AcceptedC2MaterializationPin:
            raise ValueError("C3 delta materialization pin type mismatch")
        if type(self.accepted_c2_root_pin) is not AcceptedC2RootPin:
            raise ValueError("C3 delta root pin type mismatch")
        materialization = self.accepted_c2_materialization_pin
        root = self.accepted_c2_root_pin
        if (
            root.materialization_pin_digest != materialization.pin_digest
            or materialization.c2_certificate_digest != ACCEPTED_C2_CERTIFICATE_DIGEST
            or materialization.pin_digest != ACCEPTED_C2_MATERIALIZATION_PIN_DIGEST
            or root.pin_digest != ACCEPTED_C2_ROOT_PIN_DIGEST
        ):
            raise ValueError("C3 delta accepted-C2 pin mismatch")
        if type(self.record_table) is not tuple or len(self.record_table) != len(C3_RECORD_ID_ORDER) or any(
            type(entry) is not C3RecordTableEntry for entry in self.record_table
        ):
            raise ValueError("C3 delta record table type/cardinality mismatch")
        members, _trajectories, reductions = _validate_c3_delta_crosslinks(
            materialization_pin=materialization,
            root_pin=root,
            entries=self.record_table,
        )
        expected_forward = expected_c3_forward_incidence(members, parent_pin_digest=root.pin_digest)
        forward = _strict_mapping(self.forward_incidence, ("member_order", "rows"), name="c3_delta.forward_incidence")
        if not type_exact_equal(_thaw_json(forward), expected_forward):
            raise ValueError("C3 delta forward incidence mismatch")
        reverse = _strict_mapping(self.reverse_indexes, C3_REVERSE_INDEX_KEYS, name="c3_delta.reverse_indexes")
        if not type_exact_equal(_thaw_json(reverse), expected_c3_reverse_indexes(members)):
            raise ValueError("C3 delta reverse indexes mismatch")
        if type(self.field_projections) is not tuple or len(self.field_projections) != len(C3_MEMBER_ORDER):
            raise ValueError("C3 delta field projection cardinality mismatch")
        frozen_fields: list[Mapping[str, Any]] = []
        for member, row in zip(members, self.field_projections):
            keys = ("member_id", *C3_FIELD_PROJECTION_KEYS)
            frozen = _strict_mapping(row, keys, name=f"c3_delta.field_projections.{member.member_id}")
            expected = {"member_id": member.member_id, **_thaw_json(member.field_projection)}
            if not type_exact_equal(_thaw_json(frozen), expected):
                raise ValueError("C3 delta member field projection mismatch")
            frozen_fields.append(_freeze_json(frozen))
        parent_reductions = _digests("c3_delta.parent_reductions", self.parent_reductions)
        if parent_reductions != tuple(record.reduction_digest for record in reductions):
            raise ValueError("C3 delta parent reduction roster mismatch")
        residuals = _residuals(self.residuals)
        if type(self.identity_schema_version) is not str or self.identity_schema_version != IDENTITY_SCHEMA_VERSION:
            raise ValueError("C3 delta identity schema mismatch")
        payloads = strict_json_snapshot(self.identity_payloads, path="c3_delta.identity_payloads")
        binding = strict_json_snapshot(self.identity_binding, path="c3_delta.identity_binding")
        if type(payloads) is not dict or type(binding) is not dict or tuple(payloads) != IDENTITY_MEMBERS or tuple(binding) != IDENTITY_MEMBERS:
            raise ValueError("C3 delta identity member/order mismatch")
        expected_payloads = constructed_atlas_c3_delta_identity_projection(members)
        expected_binding = canonical_identity_binding(expected_payloads)
        if not type_exact_equal(payloads, expected_payloads) or identity_binding_issues(
            binding, expected=expected_binding, identity_schema_version=self.identity_schema_version
        ) or not type_exact_equal(binding, expected_binding):
            raise ValueError("C3 delta aggregate identity mismatch")
        binding_digest = identity_binding_digest(binding)
        sections = expected_c3_section_digests(
            materialization_pin_digest=materialization.pin_digest,
            root_pin_digest=root.pin_digest,
            entries=self.record_table,
            forward_incidence=forward,
            reverse_indexes=reverse,
            field_projections=tuple(frozen_fields),
            parent_reductions=parent_reductions,
            identity_binding_digest_value=binding_digest,
        )
        _schema(self.schema_version)
        object.__setattr__(self, "member_order", member_order)
        object.__setattr__(self, "forward_incidence", _freeze_json(forward))
        object.__setattr__(self, "reverse_indexes", _freeze_json(reverse))
        object.__setattr__(self, "field_projections", tuple(frozen_fields))
        object.__setattr__(self, "parent_reductions", parent_reductions)
        object.__setattr__(self, "section_digests", _freeze_json(sections))
        object.__setattr__(self, "residuals", _freeze_json(residuals))
        object.__setattr__(self, "identity_payloads", _freeze_json(payloads))
        object.__setattr__(self, "identity_binding", _freeze_json(binding))
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        object.__setattr__(
            self, "delta_digest", _record_digest("constructed_atlas_c3_delta", ConstructedAtlasC3Delta.digest_dict(self))
        )

    def digest_dict(self) -> dict[str, Any]:
        return {
            "delta_id": self.delta_id,
            "extension_spec_digest": self.extension_spec_digest,
            "member_order": list(self.member_order),
            "accepted_c2_materialization_pin_digest": self.accepted_c2_materialization_pin.pin_digest,
            "accepted_c2_root_pin_digest": self.accepted_c2_root_pin.pin_digest,
            "record_entry_digests": [entry.entry_digest for entry in self.record_table],
            "forward_incidence": _thaw_json(self.forward_incidence),
            "reverse_indexes": _thaw_json(self.reverse_indexes),
            "field_projections": [_thaw_json(row) for row in self.field_projections],
            "parent_reductions": list(self.parent_reductions),
            "section_digests": _thaw_json(self.section_digests),
            "residuals": _thaw_json(self.residuals),
            "identity_schema_version": self.identity_schema_version,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {
            "delta_id": self.delta_id,
            "extension_spec_digest": self.extension_spec_digest,
            "member_order": list(self.member_order),
            "accepted_c2_materialization_pin": self.accepted_c2_materialization_pin.as_dict(),
            "accepted_c2_root_pin": self.accepted_c2_root_pin.as_dict(),
            "record_table": [C3RecordTableEntry.as_dict(entry) for entry in self.record_table],
            "forward_incidence": _thaw_json(self.forward_incidence),
            "reverse_indexes": _thaw_json(self.reverse_indexes),
            "field_projections": [_thaw_json(row) for row in self.field_projections],
            "parent_reductions": list(self.parent_reductions),
            "section_digests": _thaw_json(self.section_digests),
            "residuals": _thaw_json(self.residuals),
            "identity_schema_version": self.identity_schema_version,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
            "schema_version": self.schema_version,
            "delta_digest": self.delta_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasC3Delta":
        return constructed_atlas_c3_delta_from_mapping(value)


def _construct_c3_delta_from_wire(wire: dict[str, Any]) -> ConstructedAtlasC3Delta:
    for name in ("member_order", "record_table", "field_projections", "parent_reductions"):
        if type(wire[name]) is not list:
            raise ValueError("ConstructedAtlasC3Delta list wire mismatch")
    return ConstructedAtlasC3Delta(
        delta_id=wire["delta_id"],
        extension_spec_digest=wire["extension_spec_digest"],
        member_order=tuple(wire["member_order"]),
        accepted_c2_materialization_pin=accepted_c2_materialization_pin_from_mapping(
            wire["accepted_c2_materialization_pin"]
        ),
        accepted_c2_root_pin=accepted_c2_root_pin_from_mapping(wire["accepted_c2_root_pin"]),
        record_table=tuple(c3_record_table_entry_from_mapping(item) for item in wire["record_table"]),
        forward_incidence=wire["forward_incidence"],
        reverse_indexes=wire["reverse_indexes"],
        field_projections=tuple(wire["field_projections"]),
        parent_reductions=tuple(wire["parent_reductions"]),
        residuals=wire["residuals"],
        identity_schema_version=wire["identity_schema_version"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        schema_version=wire["schema_version"],
    )


def constructed_atlas_c3_delta_from_mapping(value: Any) -> ConstructedAtlasC3Delta:
    keys = (
        "delta_id",
        "extension_spec_digest",
        "member_order",
        "accepted_c2_materialization_pin",
        "accepted_c2_root_pin",
        "record_table",
        "forward_incidence",
        "reverse_indexes",
        "field_projections",
        "parent_reductions",
        "section_digests",
        "residuals",
        "identity_schema_version",
        "identity_payloads",
        "identity_binding",
        "identity_binding_digest",
        "schema_version",
        "delta_digest",
    )
    wire = _exact_wire(value, keys, name="ConstructedAtlasC3Delta")
    result = _construct_c3_delta_from_wire(wire)
    if not type_exact_equal(ConstructedAtlasC3Delta.as_dict(result), wire):
        raise ValueError("ConstructedAtlasC3Delta digest/wire mismatch")
    return result


def seal_constructed_atlas_c3_delta(value: Any) -> ConstructedAtlasC3Delta:
    wire = value
    if type(wire) is not dict:
        raise ValueError("C3 delta sealer requires a built-in dict draft")
    if wire.get("delta_digest") != _ZERO_DIGEST or wire.get("identity_binding_digest") != _ZERO_DIGEST:
        raise ValueError("C3 delta sealer refuses caller-authored nonzero root digests")
    sections = wire.get("section_digests")
    if (
        type(sections) is not dict
        or tuple(sections) != C3_SECTION_KEYS
        or any(item != _ZERO_DIGEST for item in sections.values())
    ):
        raise ValueError("C3 delta sealer requires zero section-digest placeholders")
    return _construct_c3_delta_from_wire(wire)


def load_constructed_atlas_c3_delta(value: Any) -> "ConstructedAtlasC3Delta | ConstructedAtlasC3Refusal":
    try:
        if type(value) is ConstructedAtlasC3Delta:
            return constructed_atlas_c3_delta_from_mapping(ConstructedAtlasC3Delta.as_dict(value))
        return constructed_atlas_c3_delta_from_mapping(value)
    except (TypeError, ValueError, KeyError, IndexError, AttributeError, OverflowError) as exc:
        text = str(exc).lower()
        if "identity" in text:
            reason = "identity_mismatch"
        elif "pin" in text:
            reason = "parent_pin_mismatch"
        elif "incidence" in text or "reverse" in text:
            reason = "incidence_mismatch"
        elif "field projection" in text:
            reason = "field_projection_mismatch"
        elif "trajectory" in text:
            reason = "trajectory_mismatch"
        elif "reduction" in text:
            reason = "reduction_mismatch"
        elif "order" in text:
            reason = "record_order_mismatch"
        elif "digest" in text:
            reason = "record_digest_mismatch"
        elif "unreferenced" in text:
            reason = "unreferenced_record"
        elif "record" in text or "table" in text:
            reason = "record_table_mismatch"
        else:
            reason = "schema_mismatch"
        return c3_refusal(reason, "load_delta", {"error": type(exc).__name__})


def validate_constructed_atlas_c3_delta(delta: Any, *, expected_delta_digest: str | None = None) -> tuple[str, ...]:
    issues: list[str] = []
    if type(delta) is not ConstructedAtlasC3Delta:
        return ("CONSTRUCTED_ATLAS_C3_DELTA_TYPE",)
    try:
        canonical = constructed_atlas_c3_delta_from_mapping(ConstructedAtlasC3Delta.as_dict(delta))
    except (TypeError, ValueError, KeyError, IndexError, AttributeError, OverflowError):
        return ("CONSTRUCTED_ATLAS_C3_DELTA_REPLAY",)
    if expected_delta_digest is not None:
        if type(expected_delta_digest) is not str or HASH_RE.fullmatch(expected_delta_digest) is None:
            issues.append("EXPECTED_DELTA_DIGEST")
        elif delta.delta_digest != expected_delta_digest:
            issues.append("DELTA_DIGEST")
    if canonical.delta_digest != delta.delta_digest:
        issues.append("DELTA_REPLAY")
    if tuple(delta.member_order) != C3_MEMBER_ORDER:
        issues.append("MEMBER_ORDER")
    if tuple(entry.record_id for entry in delta.record_table) != C3_RECORD_ID_ORDER:
        issues.append("RECORD_ORDER")
    if tuple(entry.record_type for entry in delta.record_table) != C3_RECORD_TYPE_ORDER:
        issues.append("RECORD_TYPE_ORDER")
    if tuple(delta.section_digests) != C3_SECTION_KEYS:
        issues.append("SECTION_ORDER")
    if tuple(delta.residuals) != C3_RESIDUAL_KEYS:
        issues.append("RESIDUAL_ORDER")
    if delta.identity_schema_version != IDENTITY_SCHEMA_VERSION:
        issues.append("IDENTITY_SCHEMA_VERSION")
    if delta.identity_binding_digest != identity_binding_digest(_thaw_json(delta.identity_binding)):
        issues.append("IDENTITY_BINDING_DIGEST")
    return tuple(dict.fromkeys(issues))


# =========================================================================== C3-to-C2 reduction wire
@dataclass(frozen=True)
class C3ToC2ReductionRecord:
    """Frozen P9-C reduction wire; acceptance remains proof-aware and external (never from_mapping)."""

    reduction_id: str
    reduction_name: str
    c3_delta_digest: str
    parent_c2_delta_digest: str
    accepted_c2_root_pin_digest: str
    child_member_order: tuple[str, ...]
    parent_member_order: tuple[str, ...]
    child_to_parent_mapping: Mapping[str, Any]
    member_reduction_digests: tuple[str, ...]
    removed_record_ids: tuple[str, ...]
    retained_parent_delta_digest: str
    identity_schema_version: str
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_binding_digest: str = field(init=False)
    schema_version: int = CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION
    reduction_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if self.reduction_id != CONSTRUCTED_ATLAS_C3_REDUCTION_ID:
            raise ValueError("C3-to-C2 reduction identifier mismatch")
        if self.reduction_name != ADAPTATION_REDUCTION:
            raise ValueError("C3-to-C2 reduction name mismatch")
        _hex("c3_to_c2.c3_delta_digest", self.c3_delta_digest)
        if self.parent_c2_delta_digest != ACCEPTED_C2_DELTA_DIGEST or self.retained_parent_delta_digest != ACCEPTED_C2_DELTA_DIGEST:
            raise ValueError("C3-to-C2 retained parent delta mismatch")
        if self.accepted_c2_root_pin_digest != ACCEPTED_C2_ROOT_PIN_DIGEST:
            raise ValueError("C3-to-C2 accepted root pin mismatch")
        children = _strings("c3_to_c2.child_member_order", self.child_member_order)
        parents = _strings("c3_to_c2.parent_member_order", self.parent_member_order)
        if children != C3_MEMBER_ORDER or parents != C3_PARENT_MEMBER_ORDER:
            raise ValueError("C3-to-C2 member roster mismatch")
        mapping = _strict_mapping(self.child_to_parent_mapping, C3_MEMBER_ORDER, name="c3_to_c2.child_to_parent_mapping")
        if not type_exact_equal(mapping, C3_CHILD_TO_PARENT):
            raise ValueError("C3-to-C2 child mapping mismatch")
        member_reductions = _digests("c3_to_c2.member_reduction_digests", self.member_reduction_digests, unique=True)
        if len(member_reductions) != len(C3_MEMBER_ORDER):
            raise ValueError("C3-to-C2 member reduction roster mismatch")
        removed = _strings("c3_to_c2.removed_record_ids", self.removed_record_ids)
        if removed != C3_RECORD_ID_ORDER:
            raise ValueError("C3-to-C2 removed record roster mismatch")
        payloads, binding, binding_digest = _identity(
            self.identity_payloads,
            self.identity_binding,
            identity_schema_version=self.identity_schema_version,
            path="c3_to_c2",
        )
        _schema(self.schema_version)
        object.__setattr__(self, "child_member_order", children)
        object.__setattr__(self, "parent_member_order", parents)
        object.__setattr__(self, "child_to_parent_mapping", _freeze_json(mapping))
        object.__setattr__(self, "member_reduction_digests", member_reductions)
        object.__setattr__(self, "removed_record_ids", removed)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        object.__setattr__(
            self, "reduction_digest", _record_digest("c3_to_c2_reduction_record", C3ToC2ReductionRecord.semantic_dict(self))
        )

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "reduction_id": self.reduction_id,
            "reduction_name": self.reduction_name,
            "c3_delta_digest": self.c3_delta_digest,
            "parent_c2_delta_digest": self.parent_c2_delta_digest,
            "accepted_c2_root_pin_digest": self.accepted_c2_root_pin_digest,
            "child_member_order": list(self.child_member_order),
            "parent_member_order": list(self.parent_member_order),
            "child_to_parent_mapping": _thaw_json(self.child_to_parent_mapping),
            "member_reduction_digests": list(self.member_reduction_digests),
            "removed_record_ids": list(self.removed_record_ids),
            "retained_parent_delta_digest": self.retained_parent_delta_digest,
            "identity_schema_version": self.identity_schema_version,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**C3ToC2ReductionRecord.semantic_dict(self), "reduction_digest": self.reduction_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "C3ToC2ReductionRecord":
        return c3_to_c2_reduction_record_from_mapping(value)


def _construct_c3_to_c2_from_wire(wire: dict[str, Any]) -> C3ToC2ReductionRecord:
    for name in ("child_member_order", "parent_member_order", "member_reduction_digests", "removed_record_ids"):
        if type(wire[name]) is not list:
            raise ValueError(f"C3ToC2ReductionRecord {name} wire mismatch")
    return C3ToC2ReductionRecord(
        reduction_id=wire["reduction_id"],
        reduction_name=wire["reduction_name"],
        c3_delta_digest=wire["c3_delta_digest"],
        parent_c2_delta_digest=wire["parent_c2_delta_digest"],
        accepted_c2_root_pin_digest=wire["accepted_c2_root_pin_digest"],
        child_member_order=tuple(wire["child_member_order"]),
        parent_member_order=tuple(wire["parent_member_order"]),
        child_to_parent_mapping=wire["child_to_parent_mapping"],
        member_reduction_digests=tuple(wire["member_reduction_digests"]),
        removed_record_ids=tuple(wire["removed_record_ids"]),
        retained_parent_delta_digest=wire["retained_parent_delta_digest"],
        identity_schema_version=wire["identity_schema_version"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        schema_version=wire["schema_version"],
    )


def c3_to_c2_reduction_record_from_mapping(value: Any) -> C3ToC2ReductionRecord:
    keys = tuple(f.name for f in fields(C3ToC2ReductionRecord))
    wire = _exact_wire(value, keys, name="C3ToC2ReductionRecord")
    record = _construct_c3_to_c2_from_wire(wire)
    if not type_exact_equal(C3ToC2ReductionRecord.as_dict(record), wire):
        raise ValueError("C3ToC2ReductionRecord digest/wire mismatch")
    return record


def seal_c3_to_c2_reduction_record(value: Any) -> C3ToC2ReductionRecord:
    keys = tuple(f.name for f in fields(C3ToC2ReductionRecord))
    wire = _exact_wire(value, keys, name="C3ToC2ReductionRecord draft")
    if wire["identity_binding_digest"] != _ZERO_DIGEST or wire["reduction_digest"] != _ZERO_DIGEST:
        raise ValueError("C3-to-C2 sealer refuses caller-authored nonzero root digests")
    return _construct_c3_to_c2_from_wire(wire)


# =========================================================================== C3 certificate (structural)
_C3_COMPARISON_PENDING = {
    "status": "PENDING_P9_C",
    "reason": "two_path_recovery_is_p9c_authority",
    "reduction_name": ADAPTATION_REDUCTION,
}
_C3_CERT_IDENTITY_PAYLOADS = _ADAPTATION_IDENTITY_PAYLOADS
_C3_CERT_IDENTITY_BINDING = adaptation_extension_identity_binding()
_C3_CERT_IDENTITY_DIGEST = adaptation_extension_identity_binding_digest()


@dataclass(frozen=True)
class ConstructedAtlasC3Certificate:
    """Frozen structural C3 certificate wire (r_parent PENDING at P9-B); P9-C owns proof-aware admission."""

    certificate_id: str
    accepted_c2_materialization_pin_digest: str
    accepted_c2_root_pin_digest: str
    accepted_c2_certificate_digest: str
    delta: ConstructedAtlasC3Delta
    delta_digest: str = field(init=False)
    comparison: Mapping[str, Any] = field(default=None)  # type: ignore[assignment]
    residuals: Mapping[str, Any] = field(default=None)  # type: ignore[assignment]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    identity_payloads: Mapping[str, Any] = field(default=None)  # type: ignore[assignment]
    identity_binding: Mapping[str, Any] = field(default=None)  # type: ignore[assignment]
    identity_binding_digest: str = field(init=False)
    schema_version: int = CONSTRUCTED_ATLAS_C3_SCHEMA_VERSION
    certificate_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if self.certificate_id != CONSTRUCTED_ATLAS_C3_CERTIFICATE_ID:
            raise ValueError("C3 certificate identifier mismatch")
        if self.accepted_c2_materialization_pin_digest != ACCEPTED_C2_MATERIALIZATION_PIN_DIGEST:
            raise ValueError("C3 certificate accepted-C2 materialization pin mismatch")
        if self.accepted_c2_root_pin_digest != ACCEPTED_C2_ROOT_PIN_DIGEST:
            raise ValueError("C3 certificate accepted-C2 root pin mismatch")
        if self.accepted_c2_certificate_digest != ACCEPTED_C2_CERTIFICATE_DIGEST:
            raise ValueError("C3 certificate accepted-C2 certificate digest mismatch")
        if type(self.delta) is not ConstructedAtlasC3Delta:
            raise ValueError("C3 certificate delta type mismatch")
        if self.delta.accepted_c2_root_pin.pin_digest != ACCEPTED_C2_ROOT_PIN_DIGEST:
            raise ValueError("C3 certificate delta parent pin mismatch")
        comparison = _strict_mapping(
            self.comparison, ("status", "reason", "reduction_name"), name="c3_certificate.comparison"
        )
        if not type_exact_equal(comparison, _C3_COMPARISON_PENDING):
            raise ValueError("C3 certificate comparison must be PENDING_P9_C at P9-B")
        residuals = _residuals(self.residuals)
        if any(
            not type_exact_equal(_thaw_json(residuals[key]), _thaw_json(self.delta.residuals[key]))
            for key in C3_RESIDUAL_KEYS
        ):
            raise ValueError("C3 certificate final/delta residual mismatch")
        payloads, binding, binding_digest = _identity(
            self.identity_payloads,
            self.identity_binding,
            identity_schema_version=self.identity_schema_version,
            path="c3_certificate",
        )
        _schema(self.schema_version)
        object.__setattr__(self, "delta_digest", self.delta.delta_digest)
        object.__setattr__(self, "comparison", _freeze_json(comparison))
        object.__setattr__(self, "residuals", _freeze_json(residuals))
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        object.__setattr__(
            self,
            "certificate_digest",
            _record_digest("constructed_atlas_c3_certificate", ConstructedAtlasC3Certificate.digest_dict(self)),
        )

    def digest_dict(self) -> dict[str, Any]:
        return {
            "certificate_id": self.certificate_id,
            "accepted_c2_materialization_pin_digest": self.accepted_c2_materialization_pin_digest,
            "accepted_c2_root_pin_digest": self.accepted_c2_root_pin_digest,
            "accepted_c2_certificate_digest": self.accepted_c2_certificate_digest,
            "delta_digest": self.delta_digest,
            "comparison": _thaw_json(self.comparison),
            "residuals": _thaw_json(self.residuals),
            "identity_schema_version": self.identity_schema_version,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {
            "certificate_id": self.certificate_id,
            "accepted_c2_materialization_pin_digest": self.accepted_c2_materialization_pin_digest,
            "accepted_c2_root_pin_digest": self.accepted_c2_root_pin_digest,
            "accepted_c2_certificate_digest": self.accepted_c2_certificate_digest,
            "delta": ConstructedAtlasC3Delta.as_dict(self.delta),
            "delta_digest": self.delta_digest,
            "comparison": _thaw_json(self.comparison),
            "residuals": _thaw_json(self.residuals),
            "identity_schema_version": self.identity_schema_version,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
            "schema_version": self.schema_version,
            "certificate_digest": self.certificate_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasC3Certificate":
        return constructed_atlas_c3_certificate_from_mapping(value)


def constructed_atlas_c3_certificate(
    delta: ConstructedAtlasC3Delta,
    materialization_pin: AcceptedC2MaterializationPin,
    root_pin: AcceptedC2RootPin,
) -> ConstructedAtlasC3Certificate:
    """Build the structural C3 certificate (comparison + r_parent PENDING_P9_C).  NOT proof-aware acceptance."""
    if type(delta) is not ConstructedAtlasC3Delta:
        raise ValueError("C3 certificate builder requires the exact C3 delta")
    if type(materialization_pin) is not AcceptedC2MaterializationPin or type(root_pin) is not AcceptedC2RootPin:
        raise ValueError("C3 certificate builder requires the accepted-C2 pins")
    return ConstructedAtlasC3Certificate(
        certificate_id=CONSTRUCTED_ATLAS_C3_CERTIFICATE_ID,
        accepted_c2_materialization_pin_digest=materialization_pin.pin_digest,
        accepted_c2_root_pin_digest=root_pin.pin_digest,
        accepted_c2_certificate_digest=materialization_pin.c2_certificate_digest,
        delta=delta,
        comparison=dict(_C3_COMPARISON_PENDING),
        residuals=_thaw_json(delta.residuals),
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        identity_payloads=_C3_CERT_IDENTITY_PAYLOADS,
        identity_binding=_C3_CERT_IDENTITY_BINDING,
    )


def _construct_c3_certificate_from_wire(wire: dict[str, Any]) -> ConstructedAtlasC3Certificate:
    return ConstructedAtlasC3Certificate(
        certificate_id=wire["certificate_id"],
        accepted_c2_materialization_pin_digest=wire["accepted_c2_materialization_pin_digest"],
        accepted_c2_root_pin_digest=wire["accepted_c2_root_pin_digest"],
        accepted_c2_certificate_digest=wire["accepted_c2_certificate_digest"],
        delta=constructed_atlas_c3_delta_from_mapping(wire["delta"]),
        comparison=wire["comparison"],
        residuals=wire["residuals"],
        identity_schema_version=wire["identity_schema_version"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        schema_version=wire["schema_version"],
    )


def constructed_atlas_c3_certificate_from_mapping(value: Any) -> ConstructedAtlasC3Certificate:
    keys = (
        "certificate_id",
        "accepted_c2_materialization_pin_digest",
        "accepted_c2_root_pin_digest",
        "accepted_c2_certificate_digest",
        "delta",
        "delta_digest",
        "comparison",
        "residuals",
        "identity_schema_version",
        "identity_payloads",
        "identity_binding",
        "identity_binding_digest",
        "schema_version",
        "certificate_digest",
    )
    wire = _exact_wire(value, keys, name="ConstructedAtlasC3Certificate")
    record = _construct_c3_certificate_from_wire(wire)
    if not type_exact_equal(ConstructedAtlasC3Certificate.as_dict(record), wire):
        raise ValueError("ConstructedAtlasC3Certificate digest/wire mismatch")
    return record


def seal_constructed_atlas_c3_certificate(value: Any) -> ConstructedAtlasC3Certificate:
    if type(value) is not dict:
        raise ValueError("C3 certificate sealer requires a built-in dict draft")
    if any(
        value.get(key) != _ZERO_DIGEST
        for key in ("delta_digest", "identity_binding_digest", "certificate_digest")
    ):
        raise ValueError("C3 certificate sealer refuses caller-authored nonzero root digests")
    return _construct_c3_certificate_from_wire(value)


# =========================================================================== P9-C proof-aware stubs
def _p9c_refusal(stage: str) -> ConstructedAtlasC3Refusal:
    return c3_refusal(
        reason="parent_recovery_mismatch",
        stage=stage,
        detail={
            "owner": "p9_c",
            "requires": "external_accepted_c2_authority_and_computed_recovery",
            "structural_from_mapping": "never_acceptance_authority",
        },
    )


def attach_constructed_atlas_c3_parent(*_args: Any, **_kwargs: Any) -> ConstructedAtlasC3Refusal:
    """P9-C proof-aware parent reattachment.  At P9-B no recovery exists, so this always refuses."""
    return _p9c_refusal("attach_parent")


def load_constructed_atlas_c3_certificate(*_args: Any, **_kwargs: Any) -> ConstructedAtlasC3Refusal:
    """P9-C proof-aware certificate load (external accepted-C2 authority + recovery).  Refuses at P9-B."""
    return _p9c_refusal("load_certificate")


def validate_constructed_atlas_c3_certificate(*_args: Any, **_kwargs: Any) -> tuple[str, ...]:
    """P9-C proof-aware certificate validation.  Structural from_mapping is never acceptance authority."""
    return ("P9C_PROOF_AWARE_ACCEPTANCE_REQUIRED",)


def constructed_atlas_c3_identity_projection(*_args: Any, **_kwargs: Any) -> ConstructedAtlasC3Refusal:
    """P9-C proof-aware parent/delta identity projection (needs accepted-C2 authority + recovery)."""
    return _p9c_refusal("identity_projection")

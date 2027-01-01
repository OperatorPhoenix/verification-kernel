"""Strict schema for the finite ``C2 -> C3`` deterministic declared-update adaptation lift.

This module owns only the frozen P9-A wire surface: the additive extension-v3 record, the C3
Section-A trajectory / Section-B update-write / update-order-oracle record types, the accepted-C2
pin authority, the all-nine FM.767 identity (committee BOUND, membership STATE), and typed schema
refusals.  Routine P9-A paths never construct, compile, load, or validate a live C0/C1/C2 owner:
the accepted C2 parent is consumed by pins only (Run Queue section 27.5).

All digests use :func:`protocol.manifest.manifest_digest`.  Record dataclasses are frozen,
field- and order-strict, strict-JSON round-trippable, C-order float64 with canonical positive-zero
bytes, and identity-bound in the canonical nine-member order.  The plant GENERATORS live in
``adaptation_plants``; this module is types + pins + identity only.
"""
from __future__ import annotations

import math

from dataclasses import dataclass, field, fields, replace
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
from .temporal_schema import (
    ACCEPTED_C1_CERTIFICATE_DIGEST,
    TEMPORAL_EXTENSION_MEMBER_ORDER,
    TEMPORAL_EXTENSION_SPEC_DIGEST,
)
from .temporal_c2_schema import CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION


# --------------------------------------------------------------------------- schema versions
CONSTRUCTED_CLASS_EXTENSION_V3_SCHEMA_VERSION = 3
ADAPTATION_SCHEMA_VERSION = 1
ACCEPTED_C2_PIN_SCHEMA_VERSION = 1

ADAPTATION_AXIS = "declared_update_adaptation"
ADAPTATION_REDUCTION = "disable_adaptation_to_c2"
ADAPTATION_EXTENSION_ID = "constructed.class_extension.C2_to_C3.declared_update_adaptation"

CONSTRUCTED_ATLAS_C3_REDUCTION_ID = "constructed_atlas.C3.reduction.disable_adaptation_to_c2"
CONSTRUCTED_ATLAS_C3_CERTIFICATE_ID = "constructed_atlas.C3.declared_update_adaptation"

# --------------------------------------------------------------------------- rosters and orders
C2_MEMBER_ORDER = TEMPORAL_EXTENSION_MEMBER_ORDER
ADAPTATION_EXTENSION_MEMBER_ORDER = (
    "F1.low@h49.windup#adapt.event",
    "F2.low@h49.windup#adapt.event",
    "F2.low@h49.antiwindup#adapt.churn",
    "F2.low@h49.open_tree#adapt.smooth",
)
ADAPTATION_CHILD_TO_PARENT = _freeze_json({
    "F1.low@h49.windup#adapt.event": "F1.low@h49.windup",
    "F2.low@h49.windup#adapt.event": "F2.low@h49.windup",
    "F2.low@h49.antiwindup#adapt.churn": "F2.low@h49.antiwindup",
    "F2.low@h49.open_tree#adapt.smooth": "F2.low@h49.open_tree",
})
ADAPTATION_PROGRAM_ORDER = ("adapt.event", "adapt.churn", "adapt.smooth")

# The writable state and update-tape coordinate orders (mirror the C2 orders one rung up).
ADAPTATION_STATE_COORDINATE_ORDER = (
    "w",
    "c0",
    "c1",
    "c2",
    "class_label",
    "adapt_phase",
)
ADAPTATION_TAPE_COORDINATE_ORDER = (
    "event_id",
    "event_type",
    "adapt_phase",
    "delta_w",
    "delta_c0",
    "delta_c1",
    "delta_c2",
    "class_before",
    "class_after",
)
ADAPTATION_COMMITTEE_COORDINATE_ORDER = ("c0", "c1", "c2")

# The (E,T,D) readout declaration (Run Queue section 27.3).
ADAPTATION_READOUT_ORDER = ("E", "T", "D")
ADAPTATION_TRUTH_TAU = (0.0, 1.0, 2.0)
ADAPTATION_DECISION_DELTA = (0.5, 0.0, -0.5)
ADAPTATION_CLASS_LABELS = ("HELD", "FLIPPED")
ADAPTATION_CLASS_ROUTE = {"HELD": 0.0, "FLIPPED": 2.0}
ADAPTATION_CLASS_THETA = 2.0

# Section B labels.
UPDATE_WRITE_LABELS = ("PRE_ADAPT", "ADAPTED")
UPDATE_WRITE_THETA = 2.5
UPDATE_WRITE_SCHEDULE_ORDER = ("single_2u", "split_a", "split_b")

ADAPTATION_EVENT_TYPE_ORDER = ("SEGMENT", "CLASS_EVENT", "CHURN")
ADAPTATION_PHASE_TYPE_ORDER = ("SEGMENT", "CLASS_EVENT", "CHURN", "CHURN", "CHURN")
FM184_STATUS_ORDER = ("REALIZED", "BRACKETED", "RIGHT_CENSORED")

ADAPTATION_NEUTRAL_PROGRAM = _freeze_json({
    "program_id": "adaptation.neutral",
    "enabled": False,
    "increment_coordinate_order": ["w", "c0", "c1", "c2"],
    "zero_increment": [0.0, 0.0, 0.0, 0.0],
    "event_order": [],
})

# --------------------------------------------------------------------------- identity payloads
ADAPTATION_EXTENSION_IDENTITY_PAYLOADS = _freeze_json({
    "source": {"source_id": "constructed.adaptation.C3"},
    "frame": {"frame_id": "C3.adaptation.state[w, committee_membership, class_label, adapt_phase]"},
    "consumer": {"consumer_id": "constructed_atlas.C3"},
    "committee": {
        "committee_id": "adaptation.churn_roster[mu0,mu1,mu2]",
        "truth": [0.0, 1.0, 2.0],
        "decision": [0.5, 0.0, -0.5],
    },
    "branch": {"branch_id": ADAPTATION_AXIS},
    "metric": {"metric_id": "exact.dtype_shape_order_bytes"},
    "artifact": {"artifact_id": ADAPTATION_EXTENSION_ID},
    "reference": {"reference_id": "FORWARD_MECHANICS_RUN_QUEUE.FP20"},
    "policy": {"policy_id": ADAPTATION_REDUCTION},
})

# The declared STATE coordinates forbidden as identity keys (Run Queue section 27.5c).
ADAPTATION_STATE_COORDINATES_FORBIDDEN_AS_IDENTITY = (
    "w",
    "committee_membership",
    "class_label",
    "update_rule_parameters",
    "adapt_phase",
)


# --------------------------------------------------------------------------- accepted-C2 pins
# The accepted C2 parent digests, consumed by pins only (Run Queue section 27.5, ``TO_PIN_AT_P9A``).
# Banked from the P9-A rev-2 acquisition run, which replays the accepted authority's sole structural
# loader (bind inputs -> compile C2 delta -> verify banked P7 attestation -> materialize accepted C1
# -> compute two-path recovery -> attach accepted C2) through the CHECKER-FAITHFUL detached
# round-trip forms (inputs ``from_mapping`` + ``load_constructed_atlas_c2_delta`` on ``as_dict``).
# Every stage passed at current HEAD (recovery = ConstructedAtlasC2RecoveryComputation, attach =
# ConstructedAtlasC2Certificate); there is no schema drift and no P9-C blocker.  The earlier
# ``schema_mismatch@c2_parent_recovery_path_a`` refusal was the recovery's detachment discipline
# refusing a LIVE-graph delta -- the machinery working as designed, proven from the outside by the
# s43 acquisition.  Consumption of these pins (and of the accepted-C2 wire generally) is therefore
# ONLY via the detached round-trip forms; a live-graph object draws that typed refusal by design.
# No P8-C proof relaunch and no fabricated recovery type were used.  Every value below is
# JSON-confirmed, so the pins now mirror the accepted-C1 pin field set field-for-field one rung up.
ACCEPTED_C2_PARENT_C1_DIGEST = ACCEPTED_C1_CERTIFICATE_DIGEST
ACCEPTED_C2_EXTENSION_SPEC_DIGEST = TEMPORAL_EXTENSION_SPEC_DIGEST
ACCEPTED_C2_INPUT_DIGEST = (
    "ce21ba3e285058a1bfaae8460675df93a86fb34fef16fa3c35bf0ed529adc5dc"
)
ACCEPTED_C2_DELTA_DIGEST = (
    "ef7494308edddba4958e4f659072a32eecd04d19cce211177ffb0b26daf6a1d9"
)
ACCEPTED_C2_RECOVERY_COMPARISON_DIGEST = (
    "eed8bab1f7670a65532c8a250e1755e5c4ae84b8e03a5f029af5c0f74323f59e"
)
ACCEPTED_C2_IDENTITY_BINDING_DIGEST = (
    "91c9768d6ff7c2e823eca232679928a5ed0310caa9b2a9162e2019adb2053ae7"
)
ACCEPTED_C2_CERTIFICATE_DIGEST = (
    "b29a575f3edf572ce1698e4b73c56e1b8c02e4168d6f3df49839a64681adef02"
)
# The two accepted-C2 pin self-digests (manifest_digest over the pin semantic dict, computed once at
# P9-A when the component digests above are first bound).
ACCEPTED_C2_MATERIALIZATION_PIN_DIGEST = (
    "9fad08a8b53e0d154631cbbf26ba36c84b79aa6bebb4b28096173c765d064d4c"
)
ACCEPTED_C2_ROOT_PIN_DIGEST = (
    "1e2a24a285503e9627998bbabf9de6243745e3bdad23583da45365b7584d265c"
)


__all__ = [
    "CONSTRUCTED_CLASS_EXTENSION_V3_SCHEMA_VERSION",
    "ADAPTATION_SCHEMA_VERSION",
    "ACCEPTED_C2_PIN_SCHEMA_VERSION",
    "ADAPTATION_AXIS",
    "ADAPTATION_REDUCTION",
    "ADAPTATION_EXTENSION_ID",
    "CONSTRUCTED_ATLAS_C3_REDUCTION_ID",
    "CONSTRUCTED_ATLAS_C3_CERTIFICATE_ID",
    "C2_MEMBER_ORDER",
    "ADAPTATION_EXTENSION_MEMBER_ORDER",
    "ADAPTATION_CHILD_TO_PARENT",
    "ADAPTATION_PROGRAM_ORDER",
    "ADAPTATION_STATE_COORDINATE_ORDER",
    "ADAPTATION_TAPE_COORDINATE_ORDER",
    "ADAPTATION_COMMITTEE_COORDINATE_ORDER",
    "ADAPTATION_READOUT_ORDER",
    "ADAPTATION_TRUTH_TAU",
    "ADAPTATION_DECISION_DELTA",
    "ADAPTATION_CLASS_LABELS",
    "ADAPTATION_CLASS_ROUTE",
    "ADAPTATION_CLASS_THETA",
    "UPDATE_WRITE_LABELS",
    "UPDATE_WRITE_THETA",
    "UPDATE_WRITE_SCHEDULE_ORDER",
    "ADAPTATION_EVENT_TYPE_ORDER",
    "ADAPTATION_PHASE_TYPE_ORDER",
    "FM184_STATUS_ORDER",
    "ADAPTATION_NEUTRAL_PROGRAM",
    "ADAPTATION_EXTENSION_IDENTITY_PAYLOADS",
    "ADAPTATION_STATE_COORDINATES_FORBIDDEN_AS_IDENTITY",
    "ACCEPTED_C2_PARENT_C1_DIGEST",
    "ACCEPTED_C2_EXTENSION_SPEC_DIGEST",
    "ACCEPTED_C2_INPUT_DIGEST",
    "ACCEPTED_C2_DELTA_DIGEST",
    "ACCEPTED_C2_RECOVERY_COMPARISON_DIGEST",
    "ACCEPTED_C2_IDENTITY_BINDING_DIGEST",
    "ACCEPTED_C2_CERTIFICATE_DIGEST",
    "ACCEPTED_C2_MATERIALIZATION_PIN_DIGEST",
    "ACCEPTED_C2_ROOT_PIN_DIGEST",
    "AdaptationStateRecord",
    "AdaptationEventRecord",
    "AdaptationTrajectoryRecord",
    "UpdateWriteStateRecord",
    "UpdateWriteStepRecord",
    "AdaptationEventLocationRecord",
    "UpdateWriteScheduleRecord",
    "AdaptationResetRecord",
    "UpdateOrderOracleRecord",
    "AllTermsFixtureRecord",
    "NoEventCertificateRecord",
    "ConstructedClassExtensionSpecV3",
    "AcceptedC2MaterializationPin",
    "AcceptedC2RootPin",
    "AdaptationSchemaRefusal",
    "adaptation_extension_identity_binding",
    "adaptation_extension_identity_binding_digest",
    "constructed_class_extension_spec_v3",
    "accepted_c2_materialization_pin",
    "accepted_c2_root_pin",
    "embed_c2_member",
    "recover_c2_member",
    "seal_adaptation_record",
    "adaptation_state_record_from_mapping",
    "adaptation_event_record_from_mapping",
    "adaptation_trajectory_record_from_mapping",
    "update_write_state_record_from_mapping",
    "update_write_step_record_from_mapping",
    "adaptation_event_location_record_from_mapping",
    "update_write_schedule_record_from_mapping",
    "adaptation_reset_record_from_mapping",
    "update_order_oracle_record_from_mapping",
    "all_terms_fixture_record_from_mapping",
    "no_event_certificate_record_from_mapping",
    "constructed_class_extension_spec_v3_from_mapping",
    "accepted_c2_materialization_pin_from_mapping",
    "accepted_c2_root_pin_from_mapping",
    "adaptation_schema_refusal_from_mapping",
    "validate_adaptation_state_record",
    "validate_adaptation_event_record",
    "validate_adaptation_trajectory_record",
    "validate_update_write_state_record",
    "validate_update_write_step_record",
    "validate_adaptation_event_location_record",
    "validate_update_write_schedule_record",
    "validate_adaptation_reset_record",
    "validate_update_order_oracle_record",
    "validate_all_terms_fixture_record",
    "validate_no_event_certificate_record",
    "validate_constructed_class_extension_spec_v3",
    "validate_accepted_c2_materialization_pin",
    "validate_accepted_c2_root_pin",
    "validate_adaptation_schema_refusal",
]


# =========================================================================== JSON / array wire
_ARRAY_WIRE_KEYS = ("descriptor", "values")
_ARRAY_DESCRIPTOR_KEYS = ("dtype", "shape", "order", "bytes_hex")
_ZERO_DIGEST = "0" * 64


def _identity_payloads_plain() -> dict[str, Any]:
    return strict_json_snapshot(
        _thaw_json(ADAPTATION_EXTENSION_IDENTITY_PAYLOADS),
        path="adaptation.identity_payloads",
    )


def adaptation_extension_identity_binding() -> dict[str, Any]:
    return canonical_identity_binding(_identity_payloads_plain())


def adaptation_extension_identity_binding_digest() -> str:
    return identity_binding_digest(adaptation_extension_identity_binding())


_ADAPTATION_IDENTITY_BINDING_PLAIN = adaptation_extension_identity_binding()
_ADAPTATION_IDENTITY_BINDING = _freeze_json(_ADAPTATION_IDENTITY_BINDING_PLAIN)
_ADAPTATION_IDENTITY_DIGEST = adaptation_extension_identity_binding_digest()


def _array_wire(value: np.ndarray) -> dict[str, Any]:
    return {"descriptor": array_descriptor(value), "values": value.tolist()}


def _strict_numeric_json(value: Any, *, name: str) -> None:
    if type(value) is list:
        for index, item in enumerate(value):
            _strict_numeric_json(item, name=f"{name}[{index}]")
        return
    if type(value) is not float or not math.isfinite(value):
        raise ValueError(f"{name} must contain only finite built-in JSON floats")


def _encode(value: Any) -> Any:
    if isinstance(value, _WireRecord):
        return value.as_dict()
    if isinstance(value, np.ndarray):
        return _array_wire(value)
    if isinstance(value, np.generic):
        return value.item()
    if isinstance(value, Mapping):
        if any(type(key) is not str for key in value):
            raise ValueError("adaptation JSON mappings require built-in string keys")
        return {key: _encode(item) for key, item in value.items()}
    if type(value) in (tuple, list):
        return [_encode(item) for item in value]
    if value is None or type(value) in (str, int, float, bool):
        if type(value) is float and not math.isfinite(value):
            raise ValueError("adaptation JSON contains a non-finite float")
        return value
    raise ValueError(f"adaptation JSON contains unsupported type {type(value).__name__}")


def _decode_array(value: Any, *, name: str, shape: tuple[int, ...] | None = None) -> np.ndarray:
    if type(value) is not dict or tuple(value) != _ARRAY_WIRE_KEYS:
        raise ValueError(f"{name} must be the strict descriptor/values array wire")
    descriptor = value["descriptor"]
    values = value["values"]
    if type(descriptor) is not dict or tuple(descriptor) != _ARRAY_DESCRIPTOR_KEYS:
        raise ValueError(f"{name}.descriptor has wrong field order")
    if descriptor["dtype"] != np.dtype(np.float64).str:
        raise ValueError(f"{name} must have native float64 dtype")
    if descriptor["order"] != "C":
        raise ValueError(f"{name} must have C order")
    shape_wire = descriptor["shape"]
    if type(shape_wire) is not list or any(
        type(item) is not int or item < 0 for item in shape_wire
    ):
        raise ValueError(f"{name}.shape must be a built-in nonnegative integer list")
    admitted_shape = tuple(shape_wire)
    if shape is not None and admitted_shape != shape:
        raise ValueError(f"{name} shape mismatch: {admitted_shape} != {shape}")
    bytes_hex = descriptor["bytes_hex"]
    if type(bytes_hex) is not str:
        raise ValueError(f"{name}.bytes_hex must be a string")
    try:
        raw = bytes.fromhex(bytes_hex)
    except ValueError as exc:
        raise ValueError(f"{name}.bytes_hex is invalid") from exc
    expected_size = int(np.prod(admitted_shape, dtype=np.int64)) * 8
    if len(raw) != expected_size:
        raise ValueError(f"{name}.bytes_hex length does not match shape")
    array = np.frombuffer(raw, dtype=np.float64).reshape(admitted_shape)
    if not np.all(np.isfinite(array)):
        raise ValueError(f"{name} must be finite")
    _strict_numeric_json(values, name=f"{name}.values")
    values_array = np.ascontiguousarray(values, dtype=np.float64).reshape(admitted_shape)
    if values_array.tobytes(order="C") != raw:
        raise ValueError(f"{name}.values do not byte-match its descriptor")
    return _new_array(array)


def _new_array(value: Any, *, shape: tuple[int, ...] | None = None) -> np.ndarray:
    array = np.ascontiguousarray(value, dtype=np.float64)
    if shape is not None and array.shape != shape:
        raise ValueError(f"array shape mismatch: {array.shape} != {shape}")
    if not np.all(np.isfinite(array)):
        raise ValueError("array must be finite")
    frozen = np.frombuffer(array.tobytes(order="C"), dtype=np.float64).reshape(array.shape)
    frozen.setflags(write=False)
    return frozen


def _fp64_array(name: str, value: Any, *, shape: tuple[int, ...] | None = None) -> np.ndarray:
    if type(value) is not np.ndarray:
        raise ValueError(f"{name} must be an exact numpy.ndarray")
    if value.dtype != np.dtype(np.float64):
        raise ValueError(f"{name} must have native float64 dtype")
    if shape is not None and value.shape != shape:
        raise ValueError(f"{name} shape mismatch: {value.shape} != {shape}")
    if not value.flags.c_contiguous:
        raise ValueError(f"{name} must be C-contiguous")
    if not np.all(np.isfinite(value)):
        raise ValueError(f"{name} must be finite")
    return _new_array(value)


def _same_array(left: Any, right: Any) -> bool:
    return (
        type(left) is np.ndarray
        and type(right) is np.ndarray
        and left.dtype.str == right.dtype.str
        and left.shape == right.shape
        and left.flags.c_contiguous
        and right.flags.c_contiguous
        and left.tobytes(order="C") == right.tobytes(order="C")
    )


# =========================================================================== leaf validators
def _identifier(name: str, value: Any) -> str:
    if type(value) is not str or not value or value.strip() != value:
        raise ValueError(f"{name} must be a nonempty canonical built-in string")
    return value


def _built_in_int(name: str, value: Any, *, minimum: int | None = None) -> int:
    if type(value) is not int or (minimum is not None and value < minimum):
        raise ValueError(f"{name} must be a built-in integer")
    return value


def _built_in_float(name: str, value: Any) -> float:
    if type(value) is not float or not math.isfinite(value):
        raise ValueError(f"{name} must be a finite built-in float")
    return value


def _bool(name: str, value: Any) -> bool:
    if type(value) is not bool:
        raise ValueError(f"{name} must be a built-in bool")
    return value


def _enum(name: str, value: Any, allowed: tuple[str, ...]) -> str:
    if type(value) is not str or value not in allowed:
        raise ValueError(f"{name} must be one of {allowed}")
    return value


def _string_tuple(name: str, value: Any, *, allow_empty: bool = False) -> tuple[str, ...]:
    if type(value) not in (tuple, list):
        raise ValueError(f"{name} must be a built-in string sequence")
    admitted = tuple(value)
    if (not allow_empty and not admitted) or any(type(item) is not str or not item for item in admitted):
        raise ValueError(f"{name} must contain nonempty built-in strings")
    return admitted


def _int_tuple(name: str, value: Any) -> tuple[int, ...]:
    if type(value) not in (tuple, list) or any(type(item) is not int for item in value):
        raise ValueError(f"{name} must be a built-in integer sequence")
    return tuple(value)


def _member_set_tuple(name: str, value: Any) -> tuple[tuple[int, ...], ...]:
    if type(value) not in (tuple, list):
        raise ValueError(f"{name} must be a membership list")
    return tuple(_int_tuple(f"{name}[{index}]", item) for index, item in enumerate(value))


def _hex(value: Any) -> bool:
    return type(value) is str and HASH_RE.fullmatch(value) is not None


def _nullable_hex(name: str, value: Any) -> str | None:
    if value is None:
        return None
    if not _hex(value):
        raise ValueError(f"{name} must be a 64-hex digest or None")
    return value


def _strict_dict(name: str, value: Any) -> dict[str, Any]:
    if type(value) is not dict:
        raise ValueError(f"{name} requires an exact built-in dict")
    return strict_json_snapshot(value, path=name)


def _identity_from_wire(value: Any, *, name: str) -> Mapping[str, Any]:
    if type(value) is not dict or tuple(value) != IDENTITY_MEMBERS:
        raise ValueError(f"{name} must carry all nine identity members in FM.767 order")
    if not type_exact_equal(value, _ADAPTATION_IDENTITY_BINDING_PLAIN):
        raise ValueError(f"{name} must be the exact frozen adaptation identity wire")
    if identity_binding_issues(value, expected=_ADAPTATION_IDENTITY_BINDING_PLAIN):
        raise ValueError(f"{name} identity binding issues")
    return _freeze_json(value)


# =========================================================================== record base
class _WireRecord:
    def as_dict(self) -> dict[str, Any]:
        return {f.name: _encode(getattr(self, f.name)) for f in fields(self)}


@dataclass(frozen=True, eq=False)
class AdaptationStateRecord(_WireRecord):
    schema_version: int
    state_id: str
    state_index: int
    adapt_phase: int
    w: float
    committee: np.ndarray
    class_label: str
    member_set: tuple[int, ...]
    committee_coordinate_order: tuple[str, ...]
    readout_order: tuple[str, ...]
    q: np.ndarray
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    identity_binding_digest: str
    state_digest: str


@dataclass(frozen=True, eq=False)
class AdaptationEventRecord(_WireRecord):
    schema_version: int
    event_id: str
    event_index: int
    event_type: str
    adapt_phase: int
    delta_w: float
    delta_committee: np.ndarray
    class_before: str
    class_after: str
    term2_class_event: np.ndarray
    term3_propagation: np.ndarray
    churn_write: np.ndarray
    delta_q: np.ndarray
    start_state_digest: str
    end_state_digest: str
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    identity_binding_digest: str
    event_digest: str


@dataclass(frozen=True, eq=False)
class AdaptationTrajectoryRecord(_WireRecord):
    schema_version: int
    member_id: str
    program_id: str
    state_coordinate_order: tuple[str, ...]
    tape_coordinate_order: tuple[str, ...]
    state_order: tuple[str, ...]
    event_order: tuple[str, ...]
    states: tuple[AdaptationStateRecord, ...]
    events: tuple[AdaptationEventRecord, ...]
    q_table: np.ndarray
    term2_sum: np.ndarray
    term3_sum: np.ndarray
    churn_sum: np.ndarray
    total: np.ndarray
    r_alg: float
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    identity_binding_digest: str
    trajectory_digest: str


@dataclass(frozen=True, eq=False)
class UpdateWriteStateRecord(_WireRecord):
    schema_version: int
    state_id: str
    time_index: int
    w: float
    class_label: str
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    identity_binding_digest: str
    state_digest: str


@dataclass(frozen=True, eq=False)
class UpdateWriteStepRecord(_WireRecord):
    schema_version: int
    step_id: str
    time_index: int
    dose: float
    half_carry: float
    direct_write: float
    state_carried_write: float
    w_before: float
    w_after: float
    class_before: str
    class_after: str
    latched: bool
    pre_state_digest: str
    post_state_digest: str
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    identity_binding_digest: str
    step_digest: str


@dataclass(frozen=True, eq=False)
class AdaptationEventLocationRecord(_WireRecord):
    schema_version: int
    location_id: str
    schedule_id: str
    event_id: str
    status: str
    checkpoint_order: tuple[str, ...]
    realized_state_digest: str | None
    bracket_state_digests: tuple[str, ...]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    identity_binding_digest: str
    location_digest: str


@dataclass(frozen=True, eq=False)
class UpdateWriteScheduleRecord(_WireRecord):
    schema_version: int
    schedule_id: str
    threshold: float
    dose_order: tuple[str, ...]
    doses: np.ndarray
    total_dose: float
    state_order: tuple[str, ...]
    step_order: tuple[str, ...]
    states: tuple[UpdateWriteStateRecord, ...]
    steps: tuple[UpdateWriteStepRecord, ...]
    fm184_status: str
    full_location: AdaptationEventLocationRecord
    omitted_installation_location: AdaptationEventLocationRecord | None
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    identity_binding_digest: str
    schedule_digest: str


@dataclass(frozen=True, eq=False)
class AdaptationResetRecord(_WireRecord):
    schema_version: int
    reset_id: str
    schedule_id: str
    reset_law: str
    pre_reset_state: UpdateWriteStateRecord
    post_reset_state: UpdateWriteStateRecord
    pre_reset_state_digest: str
    post_reset_state_digest: str
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    identity_binding_digest: str
    reset_digest: str


@dataclass(frozen=True, eq=False)
class UpdateOrderOracleRecord(_WireRecord):
    schema_version: int
    oracle_id: str
    operator_order: tuple[str, ...]
    operator_matrices: tuple[np.ndarray, ...]
    operator_offsets: tuple[np.ndarray, ...]
    ordered_matrix: np.ndarray
    ordered_drive: np.ndarray
    reversed_matrix: np.ndarray
    reversed_drive: np.ndarray
    naive_matrix: np.ndarray
    naive_drive: np.ndarray
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    identity_binding_digest: str
    oracle_digest: str


@dataclass(frozen=True, eq=False)
class AllTermsFixtureRecord(_WireRecord):
    schema_version: int
    fixture_id: str
    base_branch: str
    edited_branch: str
    z: np.ndarray
    z_prime: np.ndarray
    base_matrix: np.ndarray
    edited_config_matrix: np.ndarray
    edited_rule_matrix: np.ndarray
    term1_update_rule: np.ndarray
    term2_class_event: np.ndarray
    term3_propagation: np.ndarray
    total: np.ndarray
    r_alg: float
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    identity_binding_digest: str
    fixture_digest: str


@dataclass(frozen=True, eq=False)
class NoEventCertificateRecord(_WireRecord):
    schema_version: int
    member_id: str
    status: str
    w: np.ndarray
    class_labels: tuple[str, ...]
    committee: np.ndarray
    per_step_term3: np.ndarray
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    identity_binding_digest: str
    certificate_digest: str


_DIGEST_SPECS: dict[type, tuple[str, str]] = {
    AdaptationStateRecord: ("adaptation_state_record", "state_digest"),
    AdaptationEventRecord: ("adaptation_event_record", "event_digest"),
    AdaptationTrajectoryRecord: ("adaptation_trajectory_record", "trajectory_digest"),
    UpdateWriteStateRecord: ("update_write_state_record", "state_digest"),
    UpdateWriteStepRecord: ("update_write_step_record", "step_digest"),
    AdaptationEventLocationRecord: ("adaptation_event_location_record", "location_digest"),
    UpdateWriteScheduleRecord: ("update_write_schedule_record", "schedule_digest"),
    AdaptationResetRecord: ("adaptation_reset_record", "reset_digest"),
    UpdateOrderOracleRecord: ("update_order_oracle_record", "oracle_digest"),
    AllTermsFixtureRecord: ("all_terms_fixture_record", "fixture_digest"),
    NoEventCertificateRecord: ("no_event_certificate_record", "certificate_digest"),
}


def _record_digest_payload(record: _WireRecord) -> dict[str, Any]:
    record_type = type(record)
    if record_type not in _DIGEST_SPECS:
        raise TypeError(f"unsupported adaptation record {record_type.__name__}")
    _, digest_field = _DIGEST_SPECS[record_type]
    payload = record.as_dict()
    if tuple(payload)[-1] != digest_field:
        raise AssertionError(f"{record_type.__name__} digest is not the final field")
    payload.pop(digest_field)
    # Aggregate Merkle rule: descendant wires are public serialization, never digest preimages.
    if isinstance(record, AdaptationTrajectoryRecord):
        payload["states"] = [state.state_digest for state in record.states]
        payload["events"] = [event.event_digest for event in record.events]
    elif isinstance(record, UpdateWriteScheduleRecord):
        payload["states"] = [state.state_digest for state in record.states]
        payload["steps"] = [step.step_digest for step in record.steps]
        payload["full_location"] = record.full_location.location_digest
        payload["omitted_installation_location"] = (
            None
            if record.omitted_installation_location is None
            else record.omitted_installation_location.location_digest
        )
    elif isinstance(record, AdaptationResetRecord):
        payload["pre_reset_state"] = record.pre_reset_state.state_digest
        payload["post_reset_state"] = record.post_reset_state.state_digest
    return payload


def _expected_record_digest(record: _WireRecord) -> str:
    tag, _ = _DIGEST_SPECS[type(record)]
    return manifest_digest(
        {tag: _record_digest_payload(record), "schema_version": ADAPTATION_SCHEMA_VERSION}
    )


def seal_adaptation_record(record: _WireRecord) -> _WireRecord:
    _, digest_field = _DIGEST_SPECS[type(record)]
    sealed = replace(record, **{digest_field: _expected_record_digest(record)})
    _assert_record(sealed)
    return sealed


# =========================================================================== record asserts
def _assert_identity(record: _WireRecord) -> None:
    if tuple(record.identity_binding) != IDENTITY_MEMBERS:
        raise ValueError("adaptation record identity member/order mismatch")
    if not type_exact_equal(_thaw_json(record.identity_binding), _ADAPTATION_IDENTITY_BINDING_PLAIN):
        raise ValueError("adaptation record identity binding mismatch")
    if record.identity_schema_version != IDENTITY_SCHEMA_VERSION:
        raise ValueError("adaptation record identity schema mismatch")
    if record.identity_binding_digest != _ADAPTATION_IDENTITY_DIGEST:
        raise ValueError("adaptation record identity digest mismatch")


def _assert_record(record: _WireRecord) -> None:
    _, digest_field = _DIGEST_SPECS[type(record)]
    if record.schema_version != ADAPTATION_SCHEMA_VERSION or type(record.schema_version) is not int:
        raise ValueError("adaptation record schema version mismatch")
    _assert_identity(record)
    if getattr(record, digest_field) != _expected_record_digest(record):
        raise ValueError(f"{type(record).__name__} digest mismatch")


# =========================================================================== loaders
def _record_identity_wire(mapping: Mapping[str, Any], *, digest_field: str) -> dict[str, Any]:
    return {
        "identity_binding": _identity_from_wire(
            mapping["identity_binding"], name="identity_binding"
        ),
        "identity_schema_version": _identifier(
            "identity_schema_version", mapping["identity_schema_version"]
        ),
        "identity_binding_digest": _identifier(
            "identity_binding_digest", mapping["identity_binding_digest"]
        ),
        digest_field: _identifier(digest_field, mapping[digest_field]),
    }


def _exact_wire(value: Any, keys: tuple[str, ...], *, name: str) -> dict[str, Any]:
    if type(value) is not dict or tuple(value) != keys:
        raise ValueError(f"{name} exact field/order mismatch")
    return dict(value)


def _finish(record: _WireRecord, wire: dict[str, Any], *, name: str) -> _WireRecord:
    _assert_record(record)
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError(f"{name} wire changed scalar or container types/bytes")
    return record


def _keys(record_type: type) -> tuple[str, ...]:
    return tuple(f.name for f in fields(record_type))


def adaptation_state_record_from_mapping(value: Any) -> AdaptationStateRecord:
    wire = _exact_wire(value, _keys(AdaptationStateRecord), name="AdaptationStateRecord")
    record = AdaptationStateRecord(
        schema_version=_built_in_int("schema_version", wire["schema_version"]),
        state_id=_identifier("state_id", wire["state_id"]),
        state_index=_built_in_int("state_index", wire["state_index"], minimum=0),
        adapt_phase=_built_in_int("adapt_phase", wire["adapt_phase"], minimum=0),
        w=_built_in_float("w", wire["w"]),
        committee=_decode_array(wire["committee"], name="committee", shape=(3,)),
        class_label=_enum("class_label", wire["class_label"], ADAPTATION_CLASS_LABELS),
        member_set=_int_tuple("member_set", wire["member_set"]),
        committee_coordinate_order=_string_tuple(
            "committee_coordinate_order", wire["committee_coordinate_order"]
        ),
        readout_order=_string_tuple("readout_order", wire["readout_order"]),
        q=_decode_array(wire["q"], name="q", shape=(3,)),
        **_record_identity_wire(wire, digest_field="state_digest"),
    )
    return _finish(record, wire, name="AdaptationStateRecord")


def adaptation_event_record_from_mapping(value: Any) -> AdaptationEventRecord:
    wire = _exact_wire(value, _keys(AdaptationEventRecord), name="AdaptationEventRecord")
    record = AdaptationEventRecord(
        schema_version=_built_in_int("schema_version", wire["schema_version"]),
        event_id=_identifier("event_id", wire["event_id"]),
        event_index=_built_in_int("event_index", wire["event_index"], minimum=0),
        event_type=_enum("event_type", wire["event_type"], ADAPTATION_EVENT_TYPE_ORDER),
        adapt_phase=_built_in_int("adapt_phase", wire["adapt_phase"], minimum=0),
        delta_w=_built_in_float("delta_w", wire["delta_w"]),
        delta_committee=_decode_array(wire["delta_committee"], name="delta_committee", shape=(3,)),
        class_before=_enum("class_before", wire["class_before"], ADAPTATION_CLASS_LABELS),
        class_after=_enum("class_after", wire["class_after"], ADAPTATION_CLASS_LABELS),
        term2_class_event=_decode_array(wire["term2_class_event"], name="term2_class_event", shape=(3,)),
        term3_propagation=_decode_array(wire["term3_propagation"], name="term3_propagation", shape=(3,)),
        churn_write=_decode_array(wire["churn_write"], name="churn_write", shape=(3,)),
        delta_q=_decode_array(wire["delta_q"], name="delta_q", shape=(3,)),
        start_state_digest=_identifier("start_state_digest", wire["start_state_digest"]),
        end_state_digest=_identifier("end_state_digest", wire["end_state_digest"]),
        **_record_identity_wire(wire, digest_field="event_digest"),
    )
    return _finish(record, wire, name="AdaptationEventRecord")


def adaptation_trajectory_record_from_mapping(value: Any) -> AdaptationTrajectoryRecord:
    wire = _exact_wire(value, _keys(AdaptationTrajectoryRecord), name="AdaptationTrajectoryRecord")
    for name in ("states", "events"):
        if type(wire[name]) is not list:
            raise ValueError(f"AdaptationTrajectoryRecord {name} wire mismatch")
    record = AdaptationTrajectoryRecord(
        schema_version=_built_in_int("schema_version", wire["schema_version"]),
        member_id=_identifier("member_id", wire["member_id"]),
        program_id=_identifier("program_id", wire["program_id"]),
        state_coordinate_order=_string_tuple("state_coordinate_order", wire["state_coordinate_order"]),
        tape_coordinate_order=_string_tuple("tape_coordinate_order", wire["tape_coordinate_order"]),
        state_order=_string_tuple("state_order", wire["state_order"]),
        event_order=_string_tuple("event_order", wire["event_order"]),
        states=tuple(adaptation_state_record_from_mapping(item) for item in wire["states"]),
        events=tuple(adaptation_event_record_from_mapping(item) for item in wire["events"]),
        q_table=_decode_array(wire["q_table"], name="q_table", shape=(6, 3)),
        term2_sum=_decode_array(wire["term2_sum"], name="term2_sum", shape=(3,)),
        term3_sum=_decode_array(wire["term3_sum"], name="term3_sum", shape=(3,)),
        churn_sum=_decode_array(wire["churn_sum"], name="churn_sum", shape=(3,)),
        total=_decode_array(wire["total"], name="total", shape=(3,)),
        r_alg=_built_in_float("r_alg", wire["r_alg"]),
        **_record_identity_wire(wire, digest_field="trajectory_digest"),
    )
    return _finish(record, wire, name="AdaptationTrajectoryRecord")


def update_write_state_record_from_mapping(value: Any) -> UpdateWriteStateRecord:
    wire = _exact_wire(value, _keys(UpdateWriteStateRecord), name="UpdateWriteStateRecord")
    record = UpdateWriteStateRecord(
        schema_version=_built_in_int("schema_version", wire["schema_version"]),
        state_id=_identifier("state_id", wire["state_id"]),
        time_index=_built_in_int("time_index", wire["time_index"], minimum=0),
        w=_built_in_float("w", wire["w"]),
        class_label=_enum("class_label", wire["class_label"], UPDATE_WRITE_LABELS),
        **_record_identity_wire(wire, digest_field="state_digest"),
    )
    return _finish(record, wire, name="UpdateWriteStateRecord")


def update_write_step_record_from_mapping(value: Any) -> UpdateWriteStepRecord:
    wire = _exact_wire(value, _keys(UpdateWriteStepRecord), name="UpdateWriteStepRecord")
    record = UpdateWriteStepRecord(
        schema_version=_built_in_int("schema_version", wire["schema_version"]),
        step_id=_identifier("step_id", wire["step_id"]),
        time_index=_built_in_int("time_index", wire["time_index"], minimum=0),
        dose=_built_in_float("dose", wire["dose"]),
        half_carry=_built_in_float("half_carry", wire["half_carry"]),
        direct_write=_built_in_float("direct_write", wire["direct_write"]),
        state_carried_write=_built_in_float("state_carried_write", wire["state_carried_write"]),
        w_before=_built_in_float("w_before", wire["w_before"]),
        w_after=_built_in_float("w_after", wire["w_after"]),
        class_before=_enum("class_before", wire["class_before"], UPDATE_WRITE_LABELS),
        class_after=_enum("class_after", wire["class_after"], UPDATE_WRITE_LABELS),
        latched=_bool("latched", wire["latched"]),
        pre_state_digest=_identifier("pre_state_digest", wire["pre_state_digest"]),
        post_state_digest=_identifier("post_state_digest", wire["post_state_digest"]),
        **_record_identity_wire(wire, digest_field="step_digest"),
    )
    return _finish(record, wire, name="UpdateWriteStepRecord")


def adaptation_event_location_record_from_mapping(value: Any) -> AdaptationEventLocationRecord:
    wire = _exact_wire(
        value, _keys(AdaptationEventLocationRecord), name="AdaptationEventLocationRecord"
    )
    record = AdaptationEventLocationRecord(
        schema_version=_built_in_int("schema_version", wire["schema_version"]),
        location_id=_identifier("location_id", wire["location_id"]),
        schedule_id=_identifier("schedule_id", wire["schedule_id"]),
        event_id=_identifier("event_id", wire["event_id"]),
        status=_enum("status", wire["status"], FM184_STATUS_ORDER),
        checkpoint_order=_string_tuple("checkpoint_order", wire["checkpoint_order"]),
        realized_state_digest=_nullable_hex("realized_state_digest", wire["realized_state_digest"]),
        bracket_state_digests=_string_tuple(
            "bracket_state_digests", wire["bracket_state_digests"], allow_empty=True
        ),
        **_record_identity_wire(wire, digest_field="location_digest"),
    )
    return _finish(record, wire, name="AdaptationEventLocationRecord")


def update_write_schedule_record_from_mapping(value: Any) -> UpdateWriteScheduleRecord:
    wire = _exact_wire(value, _keys(UpdateWriteScheduleRecord), name="UpdateWriteScheduleRecord")
    for name in ("states", "steps"):
        if type(wire[name]) is not list:
            raise ValueError(f"UpdateWriteScheduleRecord {name} wire mismatch")
    omitted = wire["omitted_installation_location"]
    record = UpdateWriteScheduleRecord(
        schema_version=_built_in_int("schema_version", wire["schema_version"]),
        schedule_id=_identifier("schedule_id", wire["schedule_id"]),
        threshold=_built_in_float("threshold", wire["threshold"]),
        dose_order=_string_tuple("dose_order", wire["dose_order"]),
        doses=_decode_array(wire["doses"], name="doses", shape=(3,)),
        total_dose=_built_in_float("total_dose", wire["total_dose"]),
        state_order=_string_tuple("state_order", wire["state_order"]),
        step_order=_string_tuple("step_order", wire["step_order"]),
        states=tuple(update_write_state_record_from_mapping(item) for item in wire["states"]),
        steps=tuple(update_write_step_record_from_mapping(item) for item in wire["steps"]),
        fm184_status=_enum("fm184_status", wire["fm184_status"], FM184_STATUS_ORDER),
        full_location=adaptation_event_location_record_from_mapping(wire["full_location"]),
        omitted_installation_location=(
            None if omitted is None else adaptation_event_location_record_from_mapping(omitted)
        ),
        **_record_identity_wire(wire, digest_field="schedule_digest"),
    )
    return _finish(record, wire, name="UpdateWriteScheduleRecord")


def adaptation_reset_record_from_mapping(value: Any) -> AdaptationResetRecord:
    wire = _exact_wire(value, _keys(AdaptationResetRecord), name="AdaptationResetRecord")
    record = AdaptationResetRecord(
        schema_version=_built_in_int("schema_version", wire["schema_version"]),
        reset_id=_identifier("reset_id", wire["reset_id"]),
        schedule_id=_identifier("schedule_id", wire["schedule_id"]),
        reset_law=_identifier("reset_law", wire["reset_law"]),
        pre_reset_state=update_write_state_record_from_mapping(wire["pre_reset_state"]),
        post_reset_state=update_write_state_record_from_mapping(wire["post_reset_state"]),
        pre_reset_state_digest=_identifier("pre_reset_state_digest", wire["pre_reset_state_digest"]),
        post_reset_state_digest=_identifier("post_reset_state_digest", wire["post_reset_state_digest"]),
        **_record_identity_wire(wire, digest_field="reset_digest"),
    )
    return _finish(record, wire, name="AdaptationResetRecord")


def update_order_oracle_record_from_mapping(value: Any) -> UpdateOrderOracleRecord:
    wire = _exact_wire(value, _keys(UpdateOrderOracleRecord), name="UpdateOrderOracleRecord")
    for name in ("operator_matrices", "operator_offsets"):
        if type(wire[name]) is not list:
            raise ValueError(f"UpdateOrderOracleRecord {name} wire mismatch")
    record = UpdateOrderOracleRecord(
        schema_version=_built_in_int("schema_version", wire["schema_version"]),
        oracle_id=_identifier("oracle_id", wire["oracle_id"]),
        operator_order=_string_tuple("operator_order", wire["operator_order"]),
        operator_matrices=tuple(
            _decode_array(item, name=f"operator_matrices[{index}]", shape=(2, 2))
            for index, item in enumerate(wire["operator_matrices"])
        ),
        operator_offsets=tuple(
            _decode_array(item, name=f"operator_offsets[{index}]", shape=(2,))
            for index, item in enumerate(wire["operator_offsets"])
        ),
        ordered_matrix=_decode_array(wire["ordered_matrix"], name="ordered_matrix", shape=(2, 2)),
        ordered_drive=_decode_array(wire["ordered_drive"], name="ordered_drive", shape=(2,)),
        reversed_matrix=_decode_array(wire["reversed_matrix"], name="reversed_matrix", shape=(2, 2)),
        reversed_drive=_decode_array(wire["reversed_drive"], name="reversed_drive", shape=(2,)),
        naive_matrix=_decode_array(wire["naive_matrix"], name="naive_matrix", shape=(2, 2)),
        naive_drive=_decode_array(wire["naive_drive"], name="naive_drive", shape=(2,)),
        **_record_identity_wire(wire, digest_field="oracle_digest"),
    )
    return _finish(record, wire, name="UpdateOrderOracleRecord")


def all_terms_fixture_record_from_mapping(value: Any) -> AllTermsFixtureRecord:
    wire = _exact_wire(value, _keys(AllTermsFixtureRecord), name="AllTermsFixtureRecord")
    record = AllTermsFixtureRecord(
        schema_version=_built_in_int("schema_version", wire["schema_version"]),
        fixture_id=_identifier("fixture_id", wire["fixture_id"]),
        base_branch=_identifier("base_branch", wire["base_branch"]),
        edited_branch=_identifier("edited_branch", wire["edited_branch"]),
        z=_decode_array(wire["z"], name="z", shape=(2,)),
        z_prime=_decode_array(wire["z_prime"], name="z_prime", shape=(2,)),
        base_matrix=_decode_array(wire["base_matrix"], name="base_matrix", shape=(2, 2)),
        edited_config_matrix=_decode_array(
            wire["edited_config_matrix"], name="edited_config_matrix", shape=(2, 2)
        ),
        edited_rule_matrix=_decode_array(
            wire["edited_rule_matrix"], name="edited_rule_matrix", shape=(2, 2)
        ),
        term1_update_rule=_decode_array(wire["term1_update_rule"], name="term1_update_rule", shape=(2,)),
        term2_class_event=_decode_array(wire["term2_class_event"], name="term2_class_event", shape=(2,)),
        term3_propagation=_decode_array(wire["term3_propagation"], name="term3_propagation", shape=(2,)),
        total=_decode_array(wire["total"], name="total", shape=(2,)),
        r_alg=_built_in_float("r_alg", wire["r_alg"]),
        **_record_identity_wire(wire, digest_field="fixture_digest"),
    )
    return _finish(record, wire, name="AllTermsFixtureRecord")


def no_event_certificate_record_from_mapping(value: Any) -> NoEventCertificateRecord:
    wire = _exact_wire(value, _keys(NoEventCertificateRecord), name="NoEventCertificateRecord")
    record = NoEventCertificateRecord(
        schema_version=_built_in_int("schema_version", wire["schema_version"]),
        member_id=_identifier("member_id", wire["member_id"]),
        status=_enum("status", wire["status"], FM184_STATUS_ORDER),
        w=_decode_array(wire["w"], name="w", shape=(4,)),
        class_labels=_string_tuple("class_labels", wire["class_labels"]),
        committee=_decode_array(wire["committee"], name="committee", shape=(3,)),
        per_step_term3=_decode_array(wire["per_step_term3"], name="per_step_term3", shape=(3, 3)),
        **_record_identity_wire(wire, digest_field="certificate_digest"),
    )
    return _finish(record, wire, name="NoEventCertificateRecord")


# =========================================================================== validators
def _validate(value: Any, expected_type: type, loader: Any) -> tuple[str, ...]:
    if type(value) is not expected_type:
        return ("TYPE",)
    try:
        wire = value.as_dict()
        rebuilt = loader(wire)
    except (TypeError, ValueError):
        return ("WIRE",)
    if rebuilt is value or not type_exact_equal(rebuilt.as_dict(), wire):
        return ("WIRE",)
    return ()


def validate_adaptation_state_record(value: Any) -> tuple[str, ...]:
    return _validate(value, AdaptationStateRecord, adaptation_state_record_from_mapping)


def validate_adaptation_event_record(value: Any) -> tuple[str, ...]:
    return _validate(value, AdaptationEventRecord, adaptation_event_record_from_mapping)


def validate_adaptation_trajectory_record(value: Any) -> tuple[str, ...]:
    return _validate(value, AdaptationTrajectoryRecord, adaptation_trajectory_record_from_mapping)


def validate_update_write_state_record(value: Any) -> tuple[str, ...]:
    return _validate(value, UpdateWriteStateRecord, update_write_state_record_from_mapping)


def validate_update_write_step_record(value: Any) -> tuple[str, ...]:
    return _validate(value, UpdateWriteStepRecord, update_write_step_record_from_mapping)


def validate_adaptation_event_location_record(value: Any) -> tuple[str, ...]:
    return _validate(
        value, AdaptationEventLocationRecord, adaptation_event_location_record_from_mapping
    )


def validate_update_write_schedule_record(value: Any) -> tuple[str, ...]:
    return _validate(value, UpdateWriteScheduleRecord, update_write_schedule_record_from_mapping)


def validate_adaptation_reset_record(value: Any) -> tuple[str, ...]:
    return _validate(value, AdaptationResetRecord, adaptation_reset_record_from_mapping)


def validate_update_order_oracle_record(value: Any) -> tuple[str, ...]:
    return _validate(value, UpdateOrderOracleRecord, update_order_oracle_record_from_mapping)


def validate_all_terms_fixture_record(value: Any) -> tuple[str, ...]:
    return _validate(value, AllTermsFixtureRecord, all_terms_fixture_record_from_mapping)


def validate_no_event_certificate_record(value: Any) -> tuple[str, ...]:
    return _validate(value, NoEventCertificateRecord, no_event_certificate_record_from_mapping)


# =========================================================================== extension-v3 spec
_ADAPTATION_EXTENSION_SPEC_DIGEST = ""  # bound below after the first canonical construction


@dataclass(frozen=True)
class ConstructedClassExtensionSpecV3:
    extension_id: str
    parent_class_id: str
    child_class_id: str
    axis: str
    parent_member_order: tuple[str, ...]
    extension_member_order: tuple[str, ...]
    child_to_parent_mapping: Mapping[str, Any]
    state_coordinate_order: tuple[str, ...]
    tape_coordinate_order: tuple[str, ...]
    neutral_program: Mapping[str, Any]
    reduction_name: str
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    schema_version: int
    identity_binding_digest: str = field(init=False)
    spec_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if (
            self.extension_id != ADAPTATION_EXTENSION_ID
            or self.parent_class_id != "C2"
            or self.child_class_id != "C3"
            or self.axis != ADAPTATION_AXIS
            or self.reduction_name != ADAPTATION_REDUCTION
            or type(self.schema_version) is not int
            or self.schema_version != CONSTRUCTED_CLASS_EXTENSION_V3_SCHEMA_VERSION
        ):
            raise ValueError("extension-v3 scalar mismatch")
        parent_order = _string_tuple("extension_v3.parent_member_order", self.parent_member_order)
        extension_order = _string_tuple("extension_v3.extension_member_order", self.extension_member_order)
        state_order = _string_tuple("extension_v3.state_coordinate_order", self.state_coordinate_order)
        tape_order = _string_tuple("extension_v3.tape_coordinate_order", self.tape_coordinate_order)
        if (
            parent_order != C2_MEMBER_ORDER
            or extension_order != ADAPTATION_EXTENSION_MEMBER_ORDER
            or state_order != ADAPTATION_STATE_COORDINATE_ORDER
            or tape_order != ADAPTATION_TAPE_COORDINATE_ORDER
        ):
            raise ValueError("extension-v3 order mismatch")
        mapping = _strict_dict("extension_v3.child_to_parent_mapping", self.child_to_parent_mapping)
        neutral = _strict_dict("extension_v3.neutral_program", self.neutral_program)
        if (
            tuple(mapping) != ADAPTATION_EXTENSION_MEMBER_ORDER
            or not type_exact_equal(mapping, _thaw_json(ADAPTATION_CHILD_TO_PARENT))
            or tuple(neutral) != tuple(ADAPTATION_NEUTRAL_PROGRAM)
            or not type_exact_equal(neutral, _thaw_json(ADAPTATION_NEUTRAL_PROGRAM))
        ):
            raise ValueError("extension-v3 mapping/neutral-program mismatch")
        if self.identity_schema_version != IDENTITY_SCHEMA_VERSION or type(self.identity_schema_version) is not str:
            raise ValueError("extension-v3 identity schema mismatch")
        payloads = _strict_dict("extension_v3.identity_payloads", self.identity_payloads)
        binding = _strict_dict("extension_v3.identity_binding", self.identity_binding)
        if tuple(payloads) != IDENTITY_MEMBERS or tuple(binding) != IDENTITY_MEMBERS:
            raise ValueError("extension-v3 identity member/order mismatch")
        if not type_exact_equal(payloads, _identity_payloads_plain()):
            raise ValueError("extension-v3 frozen identity payload mismatch")
        canonical = canonical_identity_binding(payloads)
        if identity_binding_issues(binding, expected=canonical) or not type_exact_equal(binding, canonical):
            raise ValueError("extension-v3 identity binding mismatch")
        binding_digest = identity_binding_digest(binding)
        if binding_digest != _ADAPTATION_IDENTITY_DIGEST:
            raise ValueError("extension-v3 frozen identity digest mismatch")
        object.__setattr__(self, "parent_member_order", parent_order)
        object.__setattr__(self, "extension_member_order", extension_order)
        object.__setattr__(self, "child_to_parent_mapping", _freeze_json(mapping))
        object.__setattr__(self, "state_coordinate_order", state_order)
        object.__setattr__(self, "tape_coordinate_order", tape_order)
        object.__setattr__(self, "neutral_program", _freeze_json(neutral))
        object.__setattr__(self, "identity_payloads", _freeze_json(payloads))
        object.__setattr__(self, "identity_binding", _freeze_json(binding))
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        digest = manifest_digest({
            "constructed_class_extension_spec_v3": self.digest_dict(),
            "schema_version": CONSTRUCTED_CLASS_EXTENSION_V3_SCHEMA_VERSION,
        })
        if _ADAPTATION_EXTENSION_SPEC_DIGEST and digest != _ADAPTATION_EXTENSION_SPEC_DIGEST:
            raise ValueError("extension-v3 frozen spec digest mismatch")
        object.__setattr__(self, "spec_digest", digest)

    def digest_dict(self) -> dict[str, Any]:
        return {
            "extension_id": self.extension_id,
            "parent_class_id": self.parent_class_id,
            "child_class_id": self.child_class_id,
            "axis": self.axis,
            "parent_member_order": list(self.parent_member_order),
            "extension_member_order": list(self.extension_member_order),
            "child_to_parent_mapping": _thaw_json(self.child_to_parent_mapping),
            "state_coordinate_order": list(self.state_coordinate_order),
            "tape_coordinate_order": list(self.tape_coordinate_order),
            "neutral_program": _thaw_json(self.neutral_program),
            "reduction_name": self.reduction_name,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
            "identity_binding_digest": self.identity_binding_digest,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.digest_dict(), "spec_digest": self.spec_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedClassExtensionSpecV3":
        return constructed_class_extension_spec_v3_from_mapping(value)


def constructed_class_extension_spec_v3() -> ConstructedClassExtensionSpecV3:
    payloads = _identity_payloads_plain()
    binding = canonical_identity_binding(payloads)
    return ConstructedClassExtensionSpecV3(
        extension_id=ADAPTATION_EXTENSION_ID,
        parent_class_id="C2",
        child_class_id="C3",
        axis=ADAPTATION_AXIS,
        parent_member_order=tuple(C2_MEMBER_ORDER),
        extension_member_order=ADAPTATION_EXTENSION_MEMBER_ORDER,
        child_to_parent_mapping=_thaw_json(ADAPTATION_CHILD_TO_PARENT),
        state_coordinate_order=ADAPTATION_STATE_COORDINATE_ORDER,
        tape_coordinate_order=ADAPTATION_TAPE_COORDINATE_ORDER,
        neutral_program=_thaw_json(ADAPTATION_NEUTRAL_PROGRAM),
        reduction_name=ADAPTATION_REDUCTION,
        identity_payloads=payloads,
        identity_binding=binding,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        schema_version=CONSTRUCTED_CLASS_EXTENSION_V3_SCHEMA_VERSION,
    )


_ADAPTATION_EXTENSION_SPEC_DIGEST = constructed_class_extension_spec_v3().spec_digest


def constructed_class_extension_spec_v3_from_mapping(value: Any) -> ConstructedClassExtensionSpecV3:
    keys = (
        "extension_id",
        "parent_class_id",
        "child_class_id",
        "axis",
        "parent_member_order",
        "extension_member_order",
        "child_to_parent_mapping",
        "state_coordinate_order",
        "tape_coordinate_order",
        "neutral_program",
        "reduction_name",
        "identity_payloads",
        "identity_binding",
        "identity_schema_version",
        "schema_version",
        "identity_binding_digest",
        "spec_digest",
    )
    wire = _exact_wire(value, keys, name="ConstructedClassExtensionSpecV3")
    for name in (
        "parent_member_order",
        "extension_member_order",
        "state_coordinate_order",
        "tape_coordinate_order",
    ):
        if type(wire[name]) is not list:
            raise ValueError(f"ConstructedClassExtensionSpecV3 {name} wire mismatch")
    record = ConstructedClassExtensionSpecV3(
        extension_id=wire["extension_id"],
        parent_class_id=wire["parent_class_id"],
        child_class_id=wire["child_class_id"],
        axis=wire["axis"],
        parent_member_order=tuple(wire["parent_member_order"]),
        extension_member_order=tuple(wire["extension_member_order"]),
        child_to_parent_mapping=wire["child_to_parent_mapping"],
        state_coordinate_order=tuple(wire["state_coordinate_order"]),
        tape_coordinate_order=tuple(wire["tape_coordinate_order"]),
        neutral_program=wire["neutral_program"],
        reduction_name=wire["reduction_name"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedClassExtensionSpecV3 digest/wire mismatch")
    return record


def validate_constructed_class_extension_spec_v3(value: Any) -> tuple[str, ...]:
    issues = _validate(value, ConstructedClassExtensionSpecV3, constructed_class_extension_spec_v3_from_mapping)
    if issues:
        return issues
    if value.spec_digest != _ADAPTATION_EXTENSION_SPEC_DIGEST:
        return ("EXPECTED_DIGEST",)
    return ()


# The declared class law.  embed_C2(m) attaches the neutral (disabled) program; recover_C2 drops it.
def embed_c2_member(member_id: str) -> tuple[str, Mapping[str, Any]]:
    parent_to_child = {parent: child_id for child_id, parent in _thaw_json(ADAPTATION_CHILD_TO_PARENT).items()}
    if member_id not in parent_to_child:
        raise ValueError(f"embed_C2: {member_id!r} is not an accepted C2 member")
    return parent_to_child[member_id], _thaw_json(ADAPTATION_NEUTRAL_PROGRAM)


def recover_c2_member(child_id: str, program: Mapping[str, Any] | None = None) -> str:
    mapping = _thaw_json(ADAPTATION_CHILD_TO_PARENT)
    if child_id not in mapping:
        raise ValueError(f"recover_C2: {child_id!r} is not a C3 member")
    return mapping[child_id]


# =========================================================================== accepted-C2 pins
# The accepted-C2 pins mirror ``temporal_schema``'s accepted-C1 pins field-for-field one rung up
# (C0 -> C1, C1 -> C2).  The one honest rename is the C1 ``attestation_digest`` slot -> C2
# ``input_digest``: P9's parent consumption is strictly cleaner (the freeze's own words), binding the
# live C2 compiler-inputs authority -- which itself binds the accepted-C1 pins -- rather than a
# fabricated proof-attestation summary.  Every other slot is the literal C2 analogue of its C1 field
# (``parent_c0_digest`` -> ``parent_c1_digest``, ``c1_delta`` -> ``c2_delta``, ``c1_certificate`` ->
# ``c2_certificate``, ``c1_schema_version`` -> ``c2_schema_version``); ``recovery_comparison_digest``
# and ``identity_binding_digest`` (the C2 CERTIFICATE's identity, not the delta's) are now real,
# JSON-confirmed values from the rev-2 acquisition.
#
# CONSUMPTION DISCIPLINE: these pins, and the accepted-C2 wire generally, are consumed ONLY via the
# detached round-trip forms (``from_mapping`` / ``load_*`` on an ``as_dict`` image).  Feeding a
# LIVE-graph delta/certificate to the recovery draws the typed
# ``schema_mismatch@c2_parent_recovery_path_a`` refusal by design -- the recovery's detachment
# discipline, proven from the outside by the s43 rev-1 acquisition, not a defect.
@dataclass(frozen=True)
class AcceptedC2MaterializationPin:
    schema_version: int
    input_digest: str
    parent_c1_digest: str
    c2_delta_digest: str
    extension_spec_digest: str
    recovery_comparison_digest: str
    identity_binding_digest: str
    c2_certificate_digest: str
    member_order: tuple[str, ...]
    pin_digest: str = field(init=False)

    def __post_init__(self) -> None:
        expected = (
            self.schema_version == ACCEPTED_C2_PIN_SCHEMA_VERSION
            and type(self.schema_version) is int
            and self.input_digest == ACCEPTED_C2_INPUT_DIGEST
            and self.parent_c1_digest == ACCEPTED_C2_PARENT_C1_DIGEST
            and self.c2_delta_digest == ACCEPTED_C2_DELTA_DIGEST
            and self.extension_spec_digest == ACCEPTED_C2_EXTENSION_SPEC_DIGEST
            and self.recovery_comparison_digest == ACCEPTED_C2_RECOVERY_COMPARISON_DIGEST
            and self.identity_binding_digest == ACCEPTED_C2_IDENTITY_BINDING_DIGEST
            and self.c2_certificate_digest == ACCEPTED_C2_CERTIFICATE_DIGEST
        )
        if not expected or any(
            not _hex(value)
            for value in (
                self.input_digest,
                self.parent_c1_digest,
                self.c2_delta_digest,
                self.extension_spec_digest,
                self.recovery_comparison_digest,
                self.identity_binding_digest,
                self.c2_certificate_digest,
            )
        ):
            raise ValueError("accepted C2 materialization pin mismatch")
        members = _string_tuple("accepted_c2_materialization.member_order", self.member_order)
        if members != C2_MEMBER_ORDER:
            raise ValueError("accepted C2 materialization member order mismatch")
        object.__setattr__(self, "member_order", members)
        digest = manifest_digest({
            "accepted_c2_materialization_pin": self.semantic_dict(),
            "schema_version": ACCEPTED_C2_PIN_SCHEMA_VERSION,
        })
        if _hex(ACCEPTED_C2_MATERIALIZATION_PIN_DIGEST) and digest != ACCEPTED_C2_MATERIALIZATION_PIN_DIGEST:
            raise ValueError("accepted C2 materialization frozen digest mismatch")
        object.__setattr__(self, "pin_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "input_digest": self.input_digest,
            "parent_c1_digest": self.parent_c1_digest,
            "c2_delta_digest": self.c2_delta_digest,
            "extension_spec_digest": self.extension_spec_digest,
            "recovery_comparison_digest": self.recovery_comparison_digest,
            "identity_binding_digest": self.identity_binding_digest,
            "c2_certificate_digest": self.c2_certificate_digest,
            "member_order": list(self.member_order),
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "pin_digest": self.pin_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "AcceptedC2MaterializationPin":
        return accepted_c2_materialization_pin_from_mapping(value)


def accepted_c2_materialization_pin() -> AcceptedC2MaterializationPin:
    return AcceptedC2MaterializationPin(
        schema_version=ACCEPTED_C2_PIN_SCHEMA_VERSION,
        input_digest=ACCEPTED_C2_INPUT_DIGEST,
        parent_c1_digest=ACCEPTED_C2_PARENT_C1_DIGEST,
        c2_delta_digest=ACCEPTED_C2_DELTA_DIGEST,
        extension_spec_digest=ACCEPTED_C2_EXTENSION_SPEC_DIGEST,
        recovery_comparison_digest=ACCEPTED_C2_RECOVERY_COMPARISON_DIGEST,
        identity_binding_digest=ACCEPTED_C2_IDENTITY_BINDING_DIGEST,
        c2_certificate_digest=ACCEPTED_C2_CERTIFICATE_DIGEST,
        member_order=tuple(C2_MEMBER_ORDER),
    )


def accepted_c2_materialization_pin_from_mapping(value: Any) -> AcceptedC2MaterializationPin:
    keys = (
        "schema_version",
        "input_digest",
        "parent_c1_digest",
        "c2_delta_digest",
        "extension_spec_digest",
        "recovery_comparison_digest",
        "identity_binding_digest",
        "c2_certificate_digest",
        "member_order",
        "pin_digest",
    )
    wire = _exact_wire(value, keys, name="AcceptedC2MaterializationPin")
    if type(wire["member_order"]) is not list:
        raise ValueError("AcceptedC2MaterializationPin member-order wire mismatch")
    record = AcceptedC2MaterializationPin(
        schema_version=wire["schema_version"],
        input_digest=wire["input_digest"],
        parent_c1_digest=wire["parent_c1_digest"],
        c2_delta_digest=wire["c2_delta_digest"],
        extension_spec_digest=wire["extension_spec_digest"],
        recovery_comparison_digest=wire["recovery_comparison_digest"],
        identity_binding_digest=wire["identity_binding_digest"],
        c2_certificate_digest=wire["c2_certificate_digest"],
        member_order=tuple(wire["member_order"]),
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("AcceptedC2MaterializationPin digest/wire mismatch")
    return record


@dataclass(frozen=True)
class AcceptedC2RootPin:
    schema_version: int
    parent_class_id: str
    input_digest: str
    materialization_pin_digest: str
    c2_certificate_digest: str
    identity_binding_digest: str
    member_order: tuple[str, ...]
    c2_schema_version: int
    pin_digest: str = field(init=False)

    def __post_init__(self) -> None:
        expected = (
            self.schema_version == ACCEPTED_C2_PIN_SCHEMA_VERSION
            and type(self.schema_version) is int
            and self.parent_class_id == "C2"
            and self.input_digest == ACCEPTED_C2_INPUT_DIGEST
            and self.materialization_pin_digest == ACCEPTED_C2_MATERIALIZATION_PIN_DIGEST
            and self.c2_certificate_digest == ACCEPTED_C2_CERTIFICATE_DIGEST
            and self.identity_binding_digest == ACCEPTED_C2_IDENTITY_BINDING_DIGEST
            and self.c2_schema_version == CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION
            and type(self.c2_schema_version) is int
        )
        if not expected or any(
            not _hex(value)
            for value in (
                self.input_digest,
                self.materialization_pin_digest,
                self.c2_certificate_digest,
                self.identity_binding_digest,
            )
        ):
            raise ValueError("accepted C2 root pin mismatch")
        members = _string_tuple("accepted_c2_root.member_order", self.member_order)
        if members != C2_MEMBER_ORDER:
            raise ValueError("accepted C2 root member order mismatch")
        object.__setattr__(self, "member_order", members)
        digest = manifest_digest({
            "accepted_c2_root_pin": self.semantic_dict(),
            "schema_version": ACCEPTED_C2_PIN_SCHEMA_VERSION,
        })
        if _hex(ACCEPTED_C2_ROOT_PIN_DIGEST) and digest != ACCEPTED_C2_ROOT_PIN_DIGEST:
            raise ValueError("accepted C2 root frozen digest mismatch")
        object.__setattr__(self, "pin_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "parent_class_id": self.parent_class_id,
            "input_digest": self.input_digest,
            "materialization_pin_digest": self.materialization_pin_digest,
            "c2_certificate_digest": self.c2_certificate_digest,
            "identity_binding_digest": self.identity_binding_digest,
            "member_order": list(self.member_order),
            "c2_schema_version": self.c2_schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "pin_digest": self.pin_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "AcceptedC2RootPin":
        return accepted_c2_root_pin_from_mapping(value)


def accepted_c2_root_pin() -> AcceptedC2RootPin:
    return AcceptedC2RootPin(
        schema_version=ACCEPTED_C2_PIN_SCHEMA_VERSION,
        parent_class_id="C2",
        input_digest=ACCEPTED_C2_INPUT_DIGEST,
        materialization_pin_digest=ACCEPTED_C2_MATERIALIZATION_PIN_DIGEST,
        c2_certificate_digest=ACCEPTED_C2_CERTIFICATE_DIGEST,
        identity_binding_digest=ACCEPTED_C2_IDENTITY_BINDING_DIGEST,
        member_order=tuple(C2_MEMBER_ORDER),
        c2_schema_version=CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION,
    )


def accepted_c2_root_pin_from_mapping(value: Any) -> AcceptedC2RootPin:
    keys = (
        "schema_version",
        "parent_class_id",
        "input_digest",
        "materialization_pin_digest",
        "c2_certificate_digest",
        "identity_binding_digest",
        "member_order",
        "c2_schema_version",
        "pin_digest",
    )
    wire = _exact_wire(value, keys, name="AcceptedC2RootPin")
    if type(wire["member_order"]) is not list:
        raise ValueError("AcceptedC2RootPin member-order wire mismatch")
    record = AcceptedC2RootPin(
        schema_version=wire["schema_version"],
        parent_class_id=wire["parent_class_id"],
        input_digest=wire["input_digest"],
        materialization_pin_digest=wire["materialization_pin_digest"],
        c2_certificate_digest=wire["c2_certificate_digest"],
        identity_binding_digest=wire["identity_binding_digest"],
        member_order=tuple(wire["member_order"]),
        c2_schema_version=wire["c2_schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("AcceptedC2RootPin digest/wire mismatch")
    return record


def validate_accepted_c2_materialization_pin(value: Any) -> tuple[str, ...]:
    issues = _validate(value, AcceptedC2MaterializationPin, accepted_c2_materialization_pin_from_mapping)
    if issues:
        return issues
    if value.pin_digest != ACCEPTED_C2_MATERIALIZATION_PIN_DIGEST:
        return ("EXPECTED_DIGEST",)
    return ()


def validate_accepted_c2_root_pin(value: Any) -> tuple[str, ...]:
    issues = _validate(value, AcceptedC2RootPin, accepted_c2_root_pin_from_mapping)
    if issues:
        return issues
    if value.pin_digest != ACCEPTED_C2_ROOT_PIN_DIGEST:
        return ("EXPECTED_DIGEST",)
    return ()


# =========================================================================== schema refusal
_ADAPTATION_REFUSAL_REASONS = frozenset({
    "schema_mismatch",
    "identity_mismatch",
    "digest_mismatch",
    "record_order_mismatch",
    "parent_pin_mismatch",
    "adaptation_law_mismatch",
    "event_type_mismatch",
    "class_churn_conflation",
    "order_oracle_mismatch",
})


def _contains_numerical_leaf(value: Any) -> bool:
    if type(value) in (int, float):
        return True
    if isinstance(value, Mapping):
        return any(_contains_numerical_leaf(item) for item in value.values())
    if type(value) in (list, tuple):
        return any(_contains_numerical_leaf(item) for item in value)
    return False


@dataclass(frozen=True)
class AdaptationSchemaRefusal:
    reason: str
    stage: str
    detail: Mapping[str, Any]
    identity_status: str = "UNBOUND"
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = ADAPTATION_SCHEMA_VERSION
    refusal_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.reason) is not str or self.reason not in _ADAPTATION_REFUSAL_REASONS:
            raise ValueError("adaptation schema refusal reason mismatch")
        _identifier("adaptation_refusal.stage", self.stage)
        detail = _strict_dict("adaptation_refusal.detail", self.detail)
        if _contains_numerical_leaf(detail):
            raise ValueError("adaptation schema refusal cannot carry a numerical finding")
        if type(self.identity_status) is not str or self.identity_status not in {"UNBOUND", "BOUND"}:
            raise ValueError("adaptation schema refusal identity status mismatch")
        if self.identity_schema_version != IDENTITY_SCHEMA_VERSION:
            raise ValueError("adaptation schema refusal identity schema mismatch")
        if type(self.schema_version) is not int or self.schema_version != ADAPTATION_SCHEMA_VERSION:
            raise ValueError("adaptation schema refusal schema mismatch")
        object.__setattr__(self, "detail", _freeze_json(detail))
        object.__setattr__(
            self,
            "refusal_digest",
            manifest_digest({
                "adaptation_schema_refusal": self.semantic_dict(),
                "schema_version": ADAPTATION_SCHEMA_VERSION,
            }),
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
        return {**self.semantic_dict(), "refusal_digest": self.refusal_digest}

    def __bool__(self) -> bool:
        return False

    @classmethod
    def from_mapping(cls, value: Any) -> "AdaptationSchemaRefusal":
        return adaptation_schema_refusal_from_mapping(value)


def adaptation_schema_refusal_from_mapping(value: Any) -> AdaptationSchemaRefusal:
    keys = (
        "reason",
        "stage",
        "detail",
        "identity_status",
        "identity_schema_version",
        "schema_version",
        "refusal_digest",
    )
    wire = _exact_wire(value, keys, name="AdaptationSchemaRefusal")
    record = AdaptationSchemaRefusal(
        reason=wire["reason"],
        stage=wire["stage"],
        detail=wire["detail"],
        identity_status=wire["identity_status"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("AdaptationSchemaRefusal digest/wire mismatch")
    return record


def validate_adaptation_schema_refusal(value: Any) -> tuple[str, ...]:
    return _validate(value, AdaptationSchemaRefusal, adaptation_schema_refusal_from_mapping)

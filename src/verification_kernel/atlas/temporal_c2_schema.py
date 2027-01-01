"""Strict schema for the finite temporal/control-cycle ``C2`` atlas lift.

This module is deliberately tape-only.  It admits the already-read P8-A plant
records and the two frozen accepted-C1 pins; it has no model, backend, forward,
callback, RNG, or truth route and never materializes C0 or C1.  Every public
wire is exact in scalar type, container type, field order, array descriptor,
and canonical digest.
"""

from __future__ import annotations

from dataclasses import dataclass, field, fields, is_dataclass
import math
from typing import Any, Mapping

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..policy.schema import strict_json_snapshot, type_exact_equal
from ..protocol.manifest import HASH_RE, manifest_digest
from ..sufficiency.void import Void
from ..terminal.schema import (
    array_descriptor,
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)
from .interaction_schema import (
    C1_MEMBER_ORDER,
    ConstructedAtlasC1Certificate,
    constructed_atlas_c1_certificate_from_mapping,
)
from .temporal_schema import (
    ACCEPTED_C1_CERTIFICATE_DIGEST,
    ACCEPTED_C1_DELTA_DIGEST,
    ACCEPTED_C1_ROOT_PIN_DIGEST,
    CONSTRUCTED_CLASS_EXTENSION_V2_SCHEMA_VERSION,
    TEMPORAL_EXTENSION_IDENTITY_PAYLOADS,
    TEMPORAL_EXTENSION_MEMBER_ORDER,
    TEMPORAL_EXTENSION_SPEC_DIGEST,
    TEMPORAL_CONTROL_REDUCTION,
    AcceptedC1MaterializationPin,
    AcceptedC1RootPin,
    ConstructedClassExtensionSpecV2,
    accepted_c1_materialization_pin_from_mapping,
    accepted_c1_root_pin_from_mapping,
    constructed_class_extension_spec_v2,
    constructed_class_extension_spec_v2_from_mapping,
)
try:
    from .temporal_plants import (
        C1_SUPPORT_ORDER,
        F_PULSE_SCHEDULE_ORDER,
        H49_ENDPOINT_ORDER,
        H49_EVENT_ORDER,
        H49_EVENT_TYPE_ORDER,
        TEMPORAL_STATE_COORDINATE_ORDER,
        TEMPORAL_TAPE_COORDINATE_ORDER,
        AffineMonodromyRecord,
        FPulseResetRecord,
        FPulseScheduleRecord,
        FPulseStateRecord,
        FutureFiberPlantRecord,
        H49TemporalProgramRecord,
        TemporalScoreLiftMember,
        affine_monodromy_record_from_mapping,
        f_pulse_reset_record_from_mapping,
        f_pulse_schedule_record_from_mapping,
        future_fiber_plant_record_from_mapping,
        h49_temporal_program_record_from_mapping,
        temporal_score_lift_member_from_mapping,
    )
    _HAS_TEMPORAL_PLANTS = True
except ImportError:
    _HAS_TEMPORAL_PLANTS = False
    C1_SUPPORT_ORDER = None  # type: ignore[assignment]
    F_PULSE_SCHEDULE_ORDER = None  # type: ignore[assignment]
    H49_ENDPOINT_ORDER = None  # type: ignore[assignment]
    H49_EVENT_ORDER = None  # type: ignore[assignment]
    H49_EVENT_TYPE_ORDER = None  # type: ignore[assignment]
    TEMPORAL_STATE_COORDINATE_ORDER = None  # type: ignore[assignment]
    TEMPORAL_TAPE_COORDINATE_ORDER = None  # type: ignore[assignment]
    AffineMonodromyRecord = None  # type: ignore[assignment]
    FPulseResetRecord = None  # type: ignore[assignment]
    FPulseScheduleRecord = None  # type: ignore[assignment]
    FPulseStateRecord = None  # type: ignore[assignment]
    FutureFiberPlantRecord = None  # type: ignore[assignment]
    H49TemporalProgramRecord = None  # type: ignore[assignment]
    TemporalScoreLiftMember = None  # type: ignore[assignment]
    affine_monodromy_record_from_mapping = None  # type: ignore[assignment]
    f_pulse_reset_record_from_mapping = None  # type: ignore[assignment]
    f_pulse_schedule_record_from_mapping = None  # type: ignore[assignment]
    future_fiber_plant_record_from_mapping = None  # type: ignore[assignment]
    h49_temporal_program_record_from_mapping = None  # type: ignore[assignment]
    temporal_score_lift_member_from_mapping = None  # type: ignore[assignment]


CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION = 1
C2_TO_C1_REDUCTION_ID = (
    "constructed_atlas.C2.reduction.disable_temporal_control_to_c1"
)
CONSTRUCTED_ATLAS_C2_CERTIFICATE_ID = "constructed_atlas.C2.temporal_control_cycle"
_ZERO_DIGEST = "0" * 64

C2_MEMBER_ORDER = tuple(TEMPORAL_EXTENSION_MEMBER_ORDER)
C2_PARENT_MEMBER_ORDER = tuple(C1_MEMBER_ORDER)
C2_CHILD_TO_PARENT = {
    "F1.low@h49.windup": "F1.low",
    "F2.low@h49.windup": "F2.low",
    "F2.low@h49.antiwindup": "F2.low",
    "F2.low@h49.open_tree": "F2.low",
}
C2_PROGRAM_BY_MEMBER = {
    "F1.low@h49.windup": "h49.windup",
    "F2.low@h49.windup": "h49.windup",
    "F2.low@h49.antiwindup": "h49.antiwindup",
    "F2.low@h49.open_tree": "h49.open_tree",
}
C2_SCORE_LIFT_BY_MEMBER = {
    "F1.low@h49.windup": "F1.low",
    "F2.low@h49.windup": "F2.low",
    "F2.low@h49.antiwindup": "F2.low",
    "F2.low@h49.open_tree": "F2.low",
}
C2_FUTURE_BY_MEMBER = {
    "F1.low@h49.windup": "h49.score_to_next_memory.insufficient",
    "F2.low@h49.windup": "h49.score_to_next_memory.insufficient",
    "F2.low@h49.antiwindup": "h49.antiwindup.zero_variation",
    "F2.low@h49.open_tree": None,
}
C2_FUTURE_RECORD_ORDER = (
    "h49.score_to_next_memory.insufficient",
    "h49.antiwindup.zero_variation",
)

C2_REVERSE_INDEX_KEYS = (
    "record_to_members",
    "parent_to_members",
    "program_to_members",
    "score_lift_to_members",
    "future_to_members",
)
C2_SECTION_KEYS = (
    "parent_pins",
    "records",
    "incidence",
    "fields",
    "temporal_programs",
    "future_fibers",
    "configuration_pulses",
    "reductions",
    "identity",
)
C2_RESIDUAL_KEYS = (
    "r_alg",
    "r_cycle",
    "r_monodromy",
    "r_future",
    "r_parent",
    "r_identity",
    "r_time",
    "r_policy",
    "r_native",
    "r_endpoint",
)
C2_POLICY_PROJECTION_KEYS = (
    "processor_rule",
    "selector_rule",
    "selected_output_order",
    "transition_rule",
    "guard_rule",
    "append_rule",
    "state_coordinate_order",
    "tape_coordinate_order",
    "tape_digest",
    "reset_disposition",
)
C2_BOUNDARY_PROJECTION_KEYS = (
    "event_type_order",
    "segment_event_ids",
    "transition_event_ids",
    "level_only_event_id",
    "selector_change_event_ids",
    "configuration_change_event_ids",
)
C2_COST_PROJECTION_KEYS = ("status", "reason")
C2_FIELD_PROJECTION_KEYS = (
    "parent_c1_root_pin_digest",
    "parent_c1_delta_digest",
    "extension_spec_digest",
    "score_lift_member_digest",
    "terminal_trajectory_digest",
    "program_digest",
    "state_digests",
    "event_digests",
    "segment_event_digests",
    "transition_event_digests",
    "memory_values_digest",
    "monodromy_projection_digest",
    "cycle_disposition_digest",
    "future_projection_digest",
    "policy_projection_digest",
    "boundary_projection_digest",
    "cost_projection_digest",
    "parent_reduction_digest",
)
C2_CONFIGURATION_PROJECTION_KEYS = (
    "pulse_type",
    "schedule_order",
    "schedule_digests",
    "matched_total_dose",
    "configuration_label_orders",
    "installation_schedule_ids",
    "level_only_schedule_ids",
    "full_location_status_order",
    "omitted_location_status_order",
    "reset_digest",
)

C2_RECORD_ID_ORDER = (
    "extension:C1_to_C2",
    "monodromy:h49.windup",
    "monodromy:h49.antiwindup",
    "program:h49.windup",
    "program:h49.antiwindup",
    "program:h49.open_tree",
    "score_lift:F1.low",
    "score_lift:F2.low",
    "future:h49.score_to_next_memory.insufficient",
    "future:h49.antiwindup.zero_variation",
    "pulse:single_2u",
    "pulse:split_short_d1",
    "pulse:split_long_d2",
    "reset:split_short_d1",
    *(f"trajectory:{member_id}" for member_id in C2_MEMBER_ORDER),
    *(f"reduction:{member_id}" for member_id in C2_MEMBER_ORDER),
    *(f"member:{member_id}" for member_id in C2_MEMBER_ORDER),
)
C2_RECORD_TYPE_ORDER = (
    "ConstructedClassExtensionSpecV2",
    "AffineMonodromyRecord",
    "AffineMonodromyRecord",
    "H49TemporalProgramRecord",
    "H49TemporalProgramRecord",
    "H49TemporalProgramRecord",
    "TemporalScoreLiftMember",
    "TemporalScoreLiftMember",
    "FutureFiberPlantRecord",
    "FutureFiberPlantRecord",
    "FPulseScheduleRecord",
    "FPulseScheduleRecord",
    "FPulseScheduleRecord",
    "FPulseResetRecord",
    *("ConstructedC2TrajectoryRecord" for _ in C2_MEMBER_ORDER),
    *("ConstructedC2ParentReductionRecord" for _ in C2_MEMBER_ORDER),
    *("ConstructedAtlasC2Member" for _ in C2_MEMBER_ORDER),
)

_TABLE_RECORD_TYPES = frozenset(C2_RECORD_TYPE_ORDER)
_REFUSAL_REASONS = frozenset(
    {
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
        "cyclic_record",
        "trajectory_mismatch",
        "incidence_mismatch",
        "field_projection_mismatch",
        "temporal_law_mismatch",
        "future_mismatch",
        "policy_mismatch",
        "configuration_mismatch",
        "native_mismatch",
        "reduction_mismatch",
        "parent_recovery_mismatch",
        "detachment_mismatch",
    }
)
_PROJECTION_TAGS = (
    "score_row",
    "memory_values",
    "tape",
    "monodromy_projection",
    "cycle_disposition",
    "future_projection",
    "policy_projection",
    "boundary_projection",
    "cost_projection",
)


class _FrozenDict(dict):
    def _immutable(self, *_args: Any, **_kwargs: Any) -> None:
        raise TypeError("frozen JSON mapping")

    __setitem__ = _immutable
    __delitem__ = _immutable
    clear = _immutable
    pop = _immutable
    popitem = _immutable
    setdefault = _immutable
    update = _immutable

    def __copy__(self) -> "_FrozenDict":
        return self

    def __deepcopy__(self, _memo: dict[int, Any]) -> "_FrozenDict":
        return self


def _freeze_json(value: Any) -> Any:
    if type(value) is dict:
        result = _FrozenDict()
        for key, item in value.items():
            dict.__setitem__(result, key, _freeze_json(item))
        return result
    if type(value) is list:
        return tuple(_freeze_json(item) for item in value)
    return value


def _thaw_json(value: Any) -> Any:
    if isinstance(value, Mapping):
        return {key: _thaw_json(item) for key, item in value.items()}
    if type(value) is tuple:
        return [_thaw_json(item) for item in value]
    return value


def _exact_mapping(value: Any, keys: tuple[str, ...], *, name: str) -> dict[str, Any]:
    if type(value) is not dict or tuple(value) != keys:
        raise ValueError(f"{name} exact field/order mismatch")
    return value


def _strict_mapping(value: Any, keys: tuple[str, ...], *, name: str) -> Mapping[str, Any]:
    return _freeze_json(strict_json_snapshot(_exact_mapping(value, keys, name=name), path=name))


def _nullable_json_snapshot(value: Any, *, path: str) -> Any:
    """Strict built-in JSON snapshot for the one frozen C2 nullable status roster."""

    if value is None:
        return None
    if type(value) is dict:
        if any(type(key) is not str for key in value):
            raise ValueError(f"{path} requires built-in string keys")
        return {
            key: _nullable_json_snapshot(item, path=f"{path}.{key}")
            for key, item in value.items()
        }
    if type(value) is list:
        return [
            _nullable_json_snapshot(item, path=f"{path}[{index}]")
            for index, item in enumerate(value)
        ]
    return strict_json_snapshot(value, path=path)


def _nullable_strict_mapping(
    value: Any, keys: tuple[str, ...], *, name: str
) -> Mapping[str, Any]:
    return _freeze_json(
        _nullable_json_snapshot(_exact_mapping(value, keys, name=name), path=name)
    )


def _identifier(name: str, value: Any) -> str:
    if type(value) is not str or not value or value.strip() != value:
        raise ValueError(f"{name} requires a nonempty canonical built-in string")
    return value


def _hex(name: str, value: Any) -> str:
    if type(value) is not str or HASH_RE.fullmatch(value) is None:
        raise ValueError(f"{name} requires a lowercase SHA-256 digest")
    return value


def _schema(value: Any) -> int:
    if type(value) is not int or value != CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION:
        raise ValueError("C2 schema version mismatch")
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


def _digests(name: str, value: Any, *, nonempty: bool = True, unique: bool = False) -> tuple[str, ...]:
    result = _strings(name, value, nonempty=nonempty, unique=unique)
    for index, digest in enumerate(result):
        _hex(f"{name}[{index}]", digest)
    return result


def _positive_zero(name: str, value: Any) -> float:
    if not type_exact_equal(value, 0.0):
        raise ValueError(f"{name} requires exact positive-zero float")
    return value


def _manifest_value(value: Any, *, path: str = "$", require_readonly: bool = False) -> Any:
    if type(value) is np.ndarray:
        if value.dtype != np.dtype(np.float64) or not value.flags.c_contiguous:
            raise ValueError(f"{path} requires exact C-contiguous float64")
        if require_readonly and value.flags.writeable:
            raise ValueError(f"{path} requires a read-only array")
        if not np.all(np.isfinite(value)):
            raise ValueError(f"{path} requires finite array data")
        return {"descriptor": array_descriptor(value), "values": value.tolist()}
    if type(value) is dict:
        if any(type(key) is not str for key in value):
            raise ValueError(f"{path} requires built-in string keys")
        return {key: _manifest_value(item, path=f"{path}.{key}") for key, item in value.items()}
    if type(value) is list:
        return [_manifest_value(item, path=f"{path}[{index}]") for index, item in enumerate(value)]
    if value is None or type(value) in (str, int, bool):
        return value
    if type(value) is float:
        if not math.isfinite(value):
            raise ValueError(f"{path} requires a finite float")
        return value
    raise ValueError(f"{path} unsupported exact value type {type(value).__name__}")


def _canonical_dataclass_value(value: Any, *, path: str) -> Any:
    """Serialize actual dataclass fields without invoking instance-owned methods."""

    if type(value) is Void:
        return {
            "__void__": value.reason,
            "detail": _canonical_dataclass_value(value.detail, path=f"{path}.detail"),
        }
    if is_dataclass(value) and not isinstance(value, type):
        return {
            item.name: _canonical_dataclass_value(
                getattr(value, item.name), path=f"{path}.{item.name}"
            )
            for item in fields(value)
        }
    if type(value) is np.ndarray:
        if not value.flags.c_contiguous or not np.all(np.isfinite(value)):
            raise ValueError(f"{path} requires finite C-contiguous array storage")
        return {"descriptor": array_descriptor(value), "values": value.tolist()}
    if isinstance(value, Mapping):
        if any(type(key) is not str for key in value):
            raise ValueError(f"{path} requires built-in string keys")
        return {
            key: _canonical_dataclass_value(item, path=f"{path}.{key}")
            for key, item in value.items()
        }
    if type(value) in (tuple, list):
        return [
            _canonical_dataclass_value(item, path=f"{path}[{index}]")
            for index, item in enumerate(value)
        ]
    if value is None or type(value) in (str, int, bool):
        return value
    if type(value) is float and math.isfinite(value):
        return value
    raise ValueError(f"{path} unsupported exact dataclass field {type(value).__name__}")


def _canonical_dataclass_wire(value: Any, expected_type: type[Any], *, path: str) -> dict[str, Any]:
    if type(value) is not expected_type:
        raise ValueError(f"{path} exact runtime type mismatch")
    wire = _canonical_dataclass_value(value, path=path)
    if type(wire) is not dict:
        raise ValueError(f"{path} dataclass wire mismatch")
    return wire


def c2_projection_digest(tag: str, value: Any) -> str:
    """Digest one compiler-created projection through the closed P8-B tag set."""

    if type(tag) is not str or tag not in _PROJECTION_TAGS:
        raise ValueError("unknown C2 projection digest tag")
    return manifest_digest(
        {
            f"constructed_c2_{tag}": _manifest_value(value, path=tag),
            "schema_version": CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION,
        }
    )


def constructed_c2_neutral_program_digest(extension_spec: ConstructedClassExtensionSpecV2) -> str:
    if type(extension_spec) is not ConstructedClassExtensionSpecV2:
        raise ValueError("neutral program digest requires the exact extension-v2 type")
    if extension_spec.spec_digest != TEMPORAL_EXTENSION_SPEC_DIGEST:
        raise ValueError("neutral program digest extension mismatch")
    return manifest_digest(
        {
            "constructed_c2_neutral_program": _thaw_json(extension_spec.neutral_program),
            "schema_version": CONSTRUCTED_CLASS_EXTENSION_V2_SCHEMA_VERSION,
        }
    )


def c2_section_digest(key: str, value: Any) -> str:
    if type(key) is not str or key not in C2_SECTION_KEYS:
        raise ValueError("unknown C2 section digest key")
    return manifest_digest(
        {
            "constructed_c2_section": {
                "key": key,
                "value": _manifest_value(value, path=f"section.{key}"),
            },
            "schema_version": CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION,
        }
    )


def _canonical_identity(
    payloads_value: Any,
    binding_value: Any,
    *,
    identity_schema_version: Any,
    path: str,
) -> tuple[Mapping[str, Any], Mapping[str, Any], str]:
    if type(identity_schema_version) is not str or identity_schema_version != IDENTITY_SCHEMA_VERSION:
        raise ValueError(f"{path} identity schema mismatch")
    payloads = strict_json_snapshot(payloads_value, path=f"{path}.identity_payloads")
    binding = strict_json_snapshot(binding_value, path=f"{path}.identity_binding")
    if type(payloads) is not dict or type(binding) is not dict:
        raise ValueError(f"{path} identity requires built-in dicts")
    if tuple(payloads) != IDENTITY_MEMBERS or tuple(binding) != IDENTITY_MEMBERS:
        raise ValueError(f"{path} identity member/order mismatch")
    expected = canonical_identity_binding(payloads)
    if identity_binding_issues(
        binding, expected=expected, identity_schema_version=identity_schema_version
    ) or not type_exact_equal(binding, expected):
        raise ValueError(f"{path} identity binding mismatch")
    return _freeze_json(payloads), _freeze_json(binding), identity_binding_digest(binding)


def _identity(
    payloads_value: Any,
    binding_value: Any,
    *,
    identity_schema_version: Any,
    path: str,
) -> tuple[Mapping[str, Any], Mapping[str, Any], str]:
    payloads, binding, digest = _canonical_identity(
        payloads_value,
        binding_value,
        identity_schema_version=identity_schema_version,
        path=path,
    )
    if not type_exact_equal(
        _thaw_json(payloads), _thaw_json(TEMPORAL_EXTENSION_IDENTITY_PAYLOADS)
    ):
        raise ValueError(f"{path} identity payload mismatch")
    return payloads, binding, digest


def constructed_atlas_c2_identity_payloads() -> dict[str, Any]:
    return strict_json_snapshot(
        _thaw_json(TEMPORAL_EXTENSION_IDENTITY_PAYLOADS), path="c2.identity_payloads"
    )


def constructed_atlas_c2_identity_binding() -> dict[str, Any]:
    return canonical_identity_binding(constructed_atlas_c2_identity_payloads())


def _record_digest(tag: str, semantic: Mapping[str, Any]) -> str:
    return manifest_digest(
        {
            tag: _manifest_value(_thaw_json(semantic), path=tag),
            "schema_version": CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION,
        }
    )


def _array_wire_row(value: Any, index: int) -> np.ndarray:
    if type(value) is not dict or tuple(value) != ("descriptor", "values"):
        raise ValueError("array wire exact field/order mismatch")
    descriptor = value["descriptor"]
    values = value["values"]
    if type(descriptor) is not dict or tuple(descriptor) != ("dtype", "shape", "order", "bytes_hex"):
        raise ValueError("array descriptor exact field/order mismatch")
    if descriptor["dtype"] != np.dtype(np.float64).str or descriptor["order"] != "C":
        raise ValueError("array descriptor dtype/order mismatch")
    shape = descriptor["shape"]
    if type(shape) is not list or len(shape) != 2 or any(type(item) is not int for item in shape):
        raise ValueError("row source requires a rank-two array wire")
    raw = bytes.fromhex(descriptor["bytes_hex"])
    array = np.frombuffer(raw, dtype=np.float64).reshape(tuple(shape))
    if type(values) is not list or np.ascontiguousarray(values, dtype=np.float64).tobytes() != raw:
        raise ValueError("array values do not byte-match descriptor")
    return array[index]


@dataclass(frozen=True)
class ConstructedAtlasC2Inputs:
    extension_spec: ConstructedClassExtensionSpecV2
    accepted_c1_materialization_pin: AcceptedC1MaterializationPin
    accepted_c1_root_pin: AcceptedC1RootPin
    h49_source_digest: str
    programs: tuple[H49TemporalProgramRecord, ...]
    monodromies: tuple[AffineMonodromyRecord, ...]
    score_lifts: tuple[TemporalScoreLiftMember, ...]
    future_records: tuple[FutureFiberPlantRecord, ...]
    f_pulse_schedules: tuple[FPulseScheduleRecord, ...]
    f_pulse_reset: FPulseResetRecord
    input_digest: str = _ZERO_DIGEST

    def __post_init__(self) -> None:
        if type(self.extension_spec) is not ConstructedClassExtensionSpecV2:
            raise ValueError("C2 inputs extension type mismatch")
        if self.extension_spec.spec_digest != TEMPORAL_EXTENSION_SPEC_DIGEST:
            raise ValueError("C2 inputs extension digest mismatch")
        if type(self.accepted_c1_materialization_pin) is not AcceptedC1MaterializationPin:
            raise ValueError("C2 inputs materialization-pin type mismatch")
        if type(self.accepted_c1_root_pin) is not AcceptedC1RootPin:
            raise ValueError("C2 inputs root-pin type mismatch")
        materialization = self.accepted_c1_materialization_pin
        root = self.accepted_c1_root_pin
        if (
            root.materialization_pin_digest != materialization.pin_digest
            or root.c1_certificate_digest != materialization.c1_certificate_digest
            or root.identity_binding_digest != materialization.identity_binding_digest
            or materialization.c1_delta_digest != ACCEPTED_C1_DELTA_DIGEST
        ):
            raise ValueError("C2 inputs accepted-C1 pin mismatch")
        source = _hex("h49_source_digest", self.h49_source_digest)
        if type(self.programs) is not tuple or tuple(p.program_id for p in self.programs) != (
            "h49.windup", "h49.antiwindup", "h49.open_tree"
        ) or any(type(p) is not H49TemporalProgramRecord for p in self.programs):
            raise ValueError("C2 inputs exact program roster mismatch")
        if type(self.monodromies) is not tuple or tuple(m.monodromy_id for m in self.monodromies) != (
            "h49.windup.monodromy", "h49.antiwindup.monodromy"
        ) or any(type(m) is not AffineMonodromyRecord for m in self.monodromies):
            raise ValueError("C2 inputs exact monodromy roster mismatch")
        if type(self.score_lifts) is not tuple or tuple(s.member_id for s in self.score_lifts) != (
            "F1.low", "F2.low"
        ) or any(type(s) is not TemporalScoreLiftMember for s in self.score_lifts):
            raise ValueError("C2 inputs exact score-lift roster mismatch")
        if type(self.future_records) is not tuple or tuple(f.population_id for f in self.future_records) != C2_FUTURE_RECORD_ORDER or any(
            type(f) is not FutureFiberPlantRecord for f in self.future_records
        ):
            raise ValueError("C2 inputs exact two-record future roster mismatch")
        if type(self.f_pulse_schedules) is not tuple or tuple(s.schedule_id for s in self.f_pulse_schedules) != F_PULSE_SCHEDULE_ORDER or any(
            type(s) is not FPulseScheduleRecord for s in self.f_pulse_schedules
        ):
            raise ValueError("C2 inputs exact F-pulse schedule roster mismatch")
        if type(self.f_pulse_reset) is not FPulseResetRecord:
            raise ValueError("C2 inputs reset type mismatch")
        endpoint_rows = np.ascontiguousarray(
            self.score_lifts[0].temporal_increments
            + np.asarray((1.25, -1.25), dtype=np.float64)[None, :],
            dtype=np.float64,
        )
        expected_source = manifest_digest(
            {
                "generated_h49_temporal_plant_source": {
                    "schema_version": 1,
                    "windup_path_digest": self.programs[0].source_h49_digest,
                    "antiwindup_path_digest": self.programs[1].source_h49_digest,
                    "tree_prefix_digest": self.programs[2].source_h49_digest,
                    "endpoint_order": list(H49_ENDPOINT_ORDER),
                    "endpoint_rows": _manifest_value(endpoint_rows, path="h49.endpoint_rows"),
                },
                "schema_version": 1,
            }
        )
        if source != expected_source:
            raise ValueError("C2 inputs generated H49 aggregate source mismatch")
        monodromy_by_id = {record.monodromy_id: record for record in self.monodromies}
        if (
            self.programs[0].monodromy_digest != monodromy_by_id["h49.windup.monodromy"].monodromy_digest
            or self.programs[1].monodromy_digest != monodromy_by_id["h49.antiwindup.monodromy"].monodromy_digest
        ):
            raise ValueError("C2 inputs program/monodromy mismatch")
        short = self.f_pulse_schedules[1]
        if (
            self.f_pulse_reset.schedule_id != "split_short_d1"
            or self.f_pulse_reset.pre_reset_state_digest != short.states[3].state_digest
            or not type_exact_equal(
                _canonical_dataclass_wire(
                    self.f_pulse_reset.pre_reset_state,
                    FPulseStateRecord,
                    path="c2_inputs.reset.pre_state",
                ),
                _canonical_dataclass_wire(
                    short.states[3],
                    FPulseStateRecord,
                    path="c2_inputs.schedule.pre_state",
                ),
            )
        ):
            raise ValueError("C2 inputs reset/schedule crosslink mismatch")
        semantic = {
            "extension_spec_digest": self.extension_spec.spec_digest,
            "accepted_c1_materialization_pin_digest": materialization.pin_digest,
            "accepted_c1_root_pin_digest": root.pin_digest,
            "h49_source_digest": source,
            "program_digests": [record.program_digest for record in self.programs],
            "monodromy_digests": [record.monodromy_digest for record in self.monodromies],
            "score_lift_digests": [record.member_digest for record in self.score_lifts],
            "future_record_digests": [record.plant_digest for record in self.future_records],
            "f_pulse_schedule_digests": [record.schedule_digest for record in self.f_pulse_schedules],
            "f_pulse_reset_digest": self.f_pulse_reset.reset_digest,
        }
        digest = _record_digest("constructed_atlas_c2_inputs", semantic)
        if self.input_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("C2 inputs digest mismatch")
        object.__setattr__(self, "h49_source_digest", source)
        object.__setattr__(self, "input_digest", digest)

    def as_dict(self) -> dict[str, Any]:
        return {
            "extension_spec": _canonical_dataclass_wire(
                self.extension_spec,
                ConstructedClassExtensionSpecV2,
                path="c2_inputs.extension_spec",
            ),
            "accepted_c1_materialization_pin": _canonical_dataclass_wire(
                self.accepted_c1_materialization_pin,
                AcceptedC1MaterializationPin,
                path="c2_inputs.materialization_pin",
            ),
            "accepted_c1_root_pin": _canonical_dataclass_wire(
                self.accepted_c1_root_pin,
                AcceptedC1RootPin,
                path="c2_inputs.root_pin",
            ),
            "h49_source_digest": self.h49_source_digest,
            "programs": [
                _canonical_dataclass_wire(
                    record, H49TemporalProgramRecord, path=f"c2_inputs.programs[{index}]"
                )
                for index, record in enumerate(self.programs)
            ],
            "monodromies": [
                _canonical_dataclass_wire(
                    record, AffineMonodromyRecord, path=f"c2_inputs.monodromies[{index}]"
                )
                for index, record in enumerate(self.monodromies)
            ],
            "score_lifts": [
                _canonical_dataclass_wire(
                    record, TemporalScoreLiftMember, path=f"c2_inputs.score_lifts[{index}]"
                )
                for index, record in enumerate(self.score_lifts)
            ],
            "future_records": [
                _canonical_dataclass_wire(
                    record, FutureFiberPlantRecord, path=f"c2_inputs.future_records[{index}]"
                )
                for index, record in enumerate(self.future_records)
            ],
            "f_pulse_schedules": [
                _canonical_dataclass_wire(
                    record, FPulseScheduleRecord, path=f"c2_inputs.f_pulse_schedules[{index}]"
                )
                for index, record in enumerate(self.f_pulse_schedules)
            ],
            "f_pulse_reset": _canonical_dataclass_wire(
                self.f_pulse_reset, FPulseResetRecord, path="c2_inputs.f_pulse_reset"
            ),
            "input_digest": self.input_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasC2Inputs":
        return constructed_atlas_c2_inputs_from_mapping(value)


def constructed_atlas_c2_inputs_from_mapping(value: Any) -> ConstructedAtlasC2Inputs:
    keys = tuple(field.name for field in fields(ConstructedAtlasC2Inputs))
    wire = _exact_mapping(value, keys, name="ConstructedAtlasC2Inputs")
    for name in ("programs", "monodromies", "score_lifts", "future_records", "f_pulse_schedules"):
        if type(wire[name]) is not list:
            raise ValueError(f"ConstructedAtlasC2Inputs {name} wire mismatch")
    result = ConstructedAtlasC2Inputs(
        extension_spec=constructed_class_extension_spec_v2_from_mapping(wire["extension_spec"]),
        accepted_c1_materialization_pin=accepted_c1_materialization_pin_from_mapping(
            wire["accepted_c1_materialization_pin"]
        ),
        accepted_c1_root_pin=accepted_c1_root_pin_from_mapping(wire["accepted_c1_root_pin"]),
        h49_source_digest=wire["h49_source_digest"],
        programs=tuple(h49_temporal_program_record_from_mapping(item) for item in wire["programs"]),
        monodromies=tuple(affine_monodromy_record_from_mapping(item) for item in wire["monodromies"]),
        score_lifts=tuple(temporal_score_lift_member_from_mapping(item) for item in wire["score_lifts"]),
        future_records=tuple(future_fiber_plant_record_from_mapping(item) for item in wire["future_records"]),
        f_pulse_schedules=tuple(f_pulse_schedule_record_from_mapping(item) for item in wire["f_pulse_schedules"]),
        f_pulse_reset=f_pulse_reset_record_from_mapping(wire["f_pulse_reset"]),
        input_digest=wire["input_digest"],
    )
    if not type_exact_equal(ConstructedAtlasC2Inputs.as_dict(result), wire):
        raise ValueError("ConstructedAtlasC2Inputs digest/wire mismatch")
    return result


def validate_constructed_atlas_c2_inputs(value: Any) -> tuple[str, ...]:
    try:
        if type(value) is not ConstructedAtlasC2Inputs:
            raise ValueError("C2 inputs exact runtime type mismatch")
        wire = ConstructedAtlasC2Inputs.as_dict(value)
        replay = constructed_atlas_c2_inputs_from_mapping(wire)
        if replay.input_digest != value.input_digest:
            raise ValueError("C2 inputs replay mismatch")
    except (TypeError, ValueError, KeyError, AttributeError, OverflowError):
        return ("CONSTRUCTED_ATLAS_C2_INPUTS",)
    return ()


def c2_member_forward_record_ids(member_id: str) -> tuple[str, ...]:
    if member_id not in C2_MEMBER_ORDER or type(member_id) is not str:
        raise ValueError("unknown C2 member")
    program_id = C2_PROGRAM_BY_MEMBER[member_id]
    score_id = C2_SCORE_LIFT_BY_MEMBER[member_id]
    future_id = C2_FUTURE_BY_MEMBER[member_id]
    result = ["extension:C1_to_C2"]
    if program_id != "h49.open_tree":
        result.append(f"monodromy:{program_id}")
    result.extend((f"program:{program_id}", f"score_lift:{score_id}"))
    if future_id is not None:
        result.append(f"future:{future_id}")
    result.extend((f"trajectory:{member_id}", f"reduction:{member_id}"))
    return tuple(result)


def _projection_mapping(value: Any, keys: tuple[str, ...], *, name: str) -> Mapping[str, Any]:
    return _strict_mapping(value, keys, name=name)


def _typed_reference(value: Any, *, status: str, reason: str, name: str) -> Mapping[str, Any]:
    mapping = _strict_mapping(value, ("status", "reason"), name=name)
    if mapping["status"] != status or mapping["reason"] != reason:
        raise ValueError(f"{name} typed reference mismatch")
    return mapping


@dataclass(frozen=True)
class ConstructedC2TrajectoryRecord:
    schema_version: int
    trajectory_id: str
    member_id: str
    parent_member_id: str
    extension_spec_digest: str
    program_digest: str
    score_lift_member_digest: str
    support_order: tuple[str, ...]
    support_bijection: tuple[tuple[str, str], ...]
    endpoint_order: tuple[str, ...]
    state_order: tuple[str, ...]
    state_digests: tuple[str, ...]
    event_order: tuple[str, ...]
    event_digests: tuple[str, ...]
    segment_event_ids: tuple[str, ...]
    transition_event_ids: tuple[str, ...]
    score_row_digests: tuple[str, ...]
    selected_output_order: tuple[str, ...]
    memory_values_digest: str
    monodromy_record_digest: Any
    cycle_disposition: Mapping[str, Any]
    future_record_digest: Any
    future_disposition: Mapping[str, Any]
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
        member_id = _identifier("c2_trajectory.member_id", self.member_id)
        if member_id not in C2_MEMBER_ORDER:
            raise ValueError("C2 trajectory member is outside the frozen roster")
        if self.trajectory_id != f"trajectory:{member_id}":
            raise ValueError("C2 trajectory id mismatch")
        if self.parent_member_id != C2_CHILD_TO_PARENT[member_id]:
            raise ValueError("C2 trajectory parent mismatch")
        if self.extension_spec_digest != TEMPORAL_EXTENSION_SPEC_DIGEST:
            raise ValueError("C2 trajectory extension mismatch")
        _hex("program_digest", self.program_digest)
        _hex("score_lift_member_digest", self.score_lift_member_digest)
        support = _strings("c2_trajectory.support_order", self.support_order)
        if support != C1_SUPPORT_ORDER:
            raise ValueError("C2 trajectory support order mismatch")
        if type(self.support_bijection) is not tuple or self.support_bijection != (
            ("A", "logit_0"), ("B", "logit_1")
        ) or any(type(pair) is not tuple for pair in self.support_bijection):
            raise ValueError("C2 trajectory support bijection mismatch")
        endpoint_order = _strings("c2_trajectory.endpoint_order", self.endpoint_order)
        is_tree = member_id.endswith("@h49.open_tree")
        expected_endpoint_order = H49_ENDPOINT_ORDER[:9] if is_tree else H49_ENDPOINT_ORDER
        if endpoint_order != expected_endpoint_order:
            raise ValueError("C2 trajectory endpoint horizon mismatch")
        state_order = _strings("c2_trajectory.state_order", self.state_order)
        event_order = _strings("c2_trajectory.event_order", self.event_order)
        expected_event_order = H49_EVENT_ORDER[:8] if is_tree else H49_EVENT_ORDER
        if event_order != expected_event_order or len(state_order) != len(event_order) + 1:
            raise ValueError("C2 trajectory state/event horizon mismatch")
        state_digests = _digests("c2_trajectory.state_digests", self.state_digests)
        event_digests = _digests("c2_trajectory.event_digests", self.event_digests)
        if len(state_digests) != len(state_order) or len(event_digests) != len(event_order):
            raise ValueError("C2 trajectory child digest cardinality mismatch")
        expected_types = H49_EVENT_TYPE_ORDER[: len(event_order)]
        segments = tuple(
            event_id for event_id, event_type in zip(event_order, expected_types)
            if event_type == "segment"
        )
        transitions = tuple(
            event_id for event_id, event_type in zip(event_order, expected_types)
            if event_type == "transition"
        )
        if self.segment_event_ids != segments or self.transition_event_ids != transitions:
            raise ValueError("C2 trajectory segment/transition partition mismatch")
        score_digests = _digests("c2_trajectory.score_row_digests", self.score_row_digests)
        selected = _strings(
            "c2_trajectory.selected_output_order", self.selected_output_order,
            unique=False,
        )
        expected_selected = ("A", "A", "A", "B", "B", "B", "B", "B", "B", "A")
        if len(score_digests) != len(endpoint_order) or selected != expected_selected[: len(endpoint_order)]:
            raise ValueError("C2 trajectory score/selector projection mismatch")
        _hex("memory_values_digest", self.memory_values_digest)
        if is_tree:
            monodromy_ref = _typed_reference(
                self.monodromy_record_digest,
                status="VOID",
                reason="no_cycles",
                name="c2_trajectory.monodromy_record_digest",
            )
            future_ref = _typed_reference(
                self.future_record_digest,
                status="NA",
                reason="no_declared_successor_population",
                name="c2_trajectory.future_record_digest",
            )
            cycle = _strict_mapping(
                self.cycle_disposition, ("kind", "reason"), name="c2_trajectory.cycle_disposition"
            )
            future = _strict_mapping(
                self.future_disposition, ("kind", "reason"), name="c2_trajectory.future_disposition"
            )
            if cycle != {"kind": "VOID", "reason": "no_cycles"} or future != {
                "kind": "NA", "reason": "no_declared_successor_population"
            }:
                raise ValueError("C2 tree disposition mismatch")
        else:
            monodromy_ref = _hex("monodromy_record_digest", self.monodromy_record_digest)
            future_ref = _hex("future_record_digest", self.future_record_digest)
            cycle = _strict_mapping(
                self.cycle_disposition,
                ("kind", "value", "rank"),
                name="c2_trajectory.cycle_disposition",
            )
            if type(cycle["value"]) is not tuple:
                # Direct constructors carry a tuple; mapping loaders convert the exact JSON list.
                raise ValueError("C2 cycle value requires an exact tuple")
            expected_cycle = (
                {"kind": "CYCLE_RESIDUE", "value": [0.0], "rank": 0}
                if member_id.endswith("@h49.antiwindup")
                else {"kind": "CYCLE_RESIDUE", "value": [3.0], "rank": 1}
            )
            if not type_exact_equal(_thaw_json(cycle), expected_cycle):
                raise ValueError("C2 cyclic disposition mismatch")
            if member_id.endswith("@h49.antiwindup"):
                future = _strict_mapping(
                    self.future_disposition, ("kind", "reason"), name="c2_trajectory.future_disposition"
                )
                if future != {"kind": "VOID", "reason": "zero_total_variation"}:
                    raise ValueError("C2 antiwindup future disposition mismatch")
            else:
                future = _strict_mapping(
                    self.future_disposition, ("kind", "record_id"), name="c2_trajectory.future_disposition"
                )
                if future != {
                    "kind": "FIBER_RESIDUAL",
                    "record_id": "h49.score_to_next_memory.insufficient",
                }:
                    raise ValueError("C2 windup future disposition mismatch")
        policy = _projection_mapping(
            self.policy_projection, C2_POLICY_PROJECTION_KEYS, name="c2_trajectory.policy_projection"
        )
        expected_guard = (
            "open_tree_halt_after_phase_7" if is_tree else "cyclic_wrap_after_phase_8"
        )
        expected_reset = (
            {"status": "HALT", "reason": "open_tree_after_phase_7"}
            if is_tree
            else {"status": "NA", "reason": "no_temporal_reset"}
        )
        expected_tape_digest = c2_projection_digest(
            "tape",
            {
                "event_order": list(event_order),
                "event_digests": list(event_digests),
                "tape_coordinate_order": list(TEMPORAL_TAPE_COORDINATE_ORDER),
            },
        )
        if (
            policy["processor_rule"] != "centered_score_exact_on_declared_support"
            or policy["selector_rule"] != "greedy_first_declared_maximum"
            or policy["selected_output_order"] != selected
            or policy["transition_rule"] != "phase_generated_h49"
            or policy["guard_rule"] != expected_guard
            or policy["append_rule"] != "exact_ordered_event_append"
            or policy["state_coordinate_order"] != TEMPORAL_STATE_COORDINATE_ORDER
            or policy["tape_coordinate_order"] != TEMPORAL_TAPE_COORDINATE_ORDER
            or policy["tape_digest"] != expected_tape_digest
            or not type_exact_equal(_thaw_json(policy["reset_disposition"]), expected_reset)
        ):
            raise ValueError("C2 trajectory policy projection mismatch")
        boundary = _projection_mapping(
            self.boundary_projection,
            C2_BOUNDARY_PROJECTION_KEYS,
            name="c2_trajectory.boundary_projection",
        )
        if (
            boundary["event_type_order"] != tuple(expected_types)
            or boundary["segment_event_ids"] != segments
            or boundary["transition_event_ids"] != transitions
            or boundary["level_only_event_id"] != "c00_windup"
            or boundary["selector_change_event_ids"]
            != (("c10_to_w0",) if is_tree else ("c10_to_w0", "c11_return"))
            or boundary["configuration_change_event_ids"] != transitions
        ):
            raise ValueError("C2 trajectory boundary projection mismatch")
        cost = _projection_mapping(
            self.cost_projection, C2_COST_PROJECTION_KEYS, name="c2_trajectory.cost_projection"
        )
        if cost != {"status": "NA", "reason": "no_added_temporal_cost_law"}:
            raise ValueError("C2 trajectory cost projection mismatch")
        payloads, binding, binding_digest = _identity(
            self.identity_payloads,
            self.identity_binding,
            identity_schema_version=self.identity_schema_version,
            path="c2_trajectory",
        )
        if self.identity_binding_digest not in (_ZERO_DIGEST, binding_digest):
            raise ValueError("C2 trajectory identity digest mismatch")
        object.__setattr__(self, "support_order", support)
        object.__setattr__(self, "endpoint_order", endpoint_order)
        object.__setattr__(self, "state_order", state_order)
        object.__setattr__(self, "state_digests", state_digests)
        object.__setattr__(self, "event_order", event_order)
        object.__setattr__(self, "event_digests", event_digests)
        object.__setattr__(self, "score_row_digests", score_digests)
        object.__setattr__(self, "selected_output_order", selected)
        object.__setattr__(self, "monodromy_record_digest", monodromy_ref)
        object.__setattr__(self, "cycle_disposition", cycle)
        object.__setattr__(self, "future_record_digest", future_ref)
        object.__setattr__(self, "future_disposition", future)
        object.__setattr__(self, "policy_projection", policy)
        object.__setattr__(self, "boundary_projection", boundary)
        object.__setattr__(self, "cost_projection", cost)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        digest = _record_digest(
            "constructed_c2_trajectory_record",
            ConstructedC2TrajectoryRecord.semantic_dict(self),
        )
        if self.trajectory_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("C2 trajectory digest mismatch")
        object.__setattr__(self, "trajectory_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "trajectory_id": self.trajectory_id,
            "member_id": self.member_id,
            "parent_member_id": self.parent_member_id,
            "extension_spec_digest": self.extension_spec_digest,
            "program_digest": self.program_digest,
            "score_lift_member_digest": self.score_lift_member_digest,
            "support_order": list(self.support_order),
            "support_bijection": [list(pair) for pair in self.support_bijection],
            "endpoint_order": list(self.endpoint_order),
            "state_order": list(self.state_order),
            "state_digests": list(self.state_digests),
            "event_order": list(self.event_order),
            "event_digests": list(self.event_digests),
            "segment_event_ids": list(self.segment_event_ids),
            "transition_event_ids": list(self.transition_event_ids),
            "score_row_digests": list(self.score_row_digests),
            "selected_output_order": list(self.selected_output_order),
            "memory_values_digest": self.memory_values_digest,
            "monodromy_record_digest": _thaw_json(self.monodromy_record_digest),
            "cycle_disposition": _thaw_json(self.cycle_disposition),
            "future_record_digest": _thaw_json(self.future_record_digest),
            "future_disposition": _thaw_json(self.future_disposition),
            "policy_projection": _thaw_json(self.policy_projection),
            "boundary_projection": _thaw_json(self.boundary_projection),
            "cost_projection": _thaw_json(self.cost_projection),
            "identity_schema_version": self.identity_schema_version,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
        }

    def as_dict(self) -> dict[str, Any]:
        return {
            **ConstructedC2TrajectoryRecord.semantic_dict(self),
            "trajectory_digest": self.trajectory_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedC2TrajectoryRecord":
        return constructed_c2_trajectory_record_from_mapping(value)


def _construct_c2_trajectory_record_from_wire(
    wire: dict[str, Any],
) -> ConstructedC2TrajectoryRecord:
    list_fields = (
        "support_order", "support_bijection", "endpoint_order", "state_order", "state_digests",
        "event_order", "event_digests", "segment_event_ids", "transition_event_ids",
        "score_row_digests", "selected_output_order",
    )
    if any(type(wire[name]) is not list for name in list_fields):
        raise ValueError("ConstructedC2TrajectoryRecord list wire mismatch")
    if any(type(pair) is not list or len(pair) != 2 for pair in wire["support_bijection"]):
        raise ValueError("ConstructedC2TrajectoryRecord support bijection wire mismatch")
    cycle = wire["cycle_disposition"]
    if type(cycle) is dict and "value" in cycle and type(cycle["value"]) is not list:
        raise ValueError("ConstructedC2TrajectoryRecord cycle value wire mismatch")
    result = ConstructedC2TrajectoryRecord(
        schema_version=wire["schema_version"], trajectory_id=wire["trajectory_id"],
        member_id=wire["member_id"], parent_member_id=wire["parent_member_id"],
        extension_spec_digest=wire["extension_spec_digest"], program_digest=wire["program_digest"],
        score_lift_member_digest=wire["score_lift_member_digest"],
        support_order=tuple(wire["support_order"]),
        support_bijection=tuple(tuple(pair) for pair in wire["support_bijection"]),
        endpoint_order=tuple(wire["endpoint_order"]), state_order=tuple(wire["state_order"]),
        state_digests=tuple(wire["state_digests"]), event_order=tuple(wire["event_order"]),
        event_digests=tuple(wire["event_digests"]), segment_event_ids=tuple(wire["segment_event_ids"]),
        transition_event_ids=tuple(wire["transition_event_ids"]),
        score_row_digests=tuple(wire["score_row_digests"]),
        selected_output_order=tuple(wire["selected_output_order"]),
        memory_values_digest=wire["memory_values_digest"],
        monodromy_record_digest=wire["monodromy_record_digest"], cycle_disposition=cycle,
        future_record_digest=wire["future_record_digest"], future_disposition=wire["future_disposition"],
        policy_projection=wire["policy_projection"], boundary_projection=wire["boundary_projection"],
        cost_projection=wire["cost_projection"], identity_schema_version=wire["identity_schema_version"],
        identity_payloads=wire["identity_payloads"], identity_binding=wire["identity_binding"],
        identity_binding_digest=wire["identity_binding_digest"], trajectory_digest=wire["trajectory_digest"],
    )
    return result


def constructed_c2_trajectory_record_from_mapping(value: Any) -> ConstructedC2TrajectoryRecord:
    keys = tuple(field.name for field in fields(ConstructedC2TrajectoryRecord))
    wire = _exact_mapping(value, keys, name="ConstructedC2TrajectoryRecord")
    result = _construct_c2_trajectory_record_from_wire(wire)
    if not type_exact_equal(ConstructedC2TrajectoryRecord.as_dict(result), wire):
        raise ValueError("ConstructedC2TrajectoryRecord digest/wire mismatch")
    return result


def seal_constructed_c2_trajectory_record(value: Any) -> ConstructedC2TrajectoryRecord:
    keys = tuple(field.name for field in fields(ConstructedC2TrajectoryRecord))
    wire = _exact_mapping(value, keys, name="ConstructedC2TrajectoryRecord draft")
    if wire["trajectory_digest"] != _ZERO_DIGEST:
        raise ValueError("trajectory sealer refuses a caller-authored nonzero digest")
    return _construct_c2_trajectory_record_from_wire(wire)


@dataclass(frozen=True)
class ConstructedC2ParentReductionRecord:
    schema_version: int
    reduction_id: str
    child_member_id: str
    parent_member_id: str
    extension_spec_digest: str
    accepted_c1_root_pin_digest: str
    parent_c1_delta_digest: str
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
        member_id = _identifier("c2_parent_reduction.child_member_id", self.child_member_id)
        if member_id not in C2_MEMBER_ORDER:
            raise ValueError("C2 parent reduction child is outside the frozen roster")
        if self.reduction_id != f"reduction:{member_id}":
            raise ValueError("C2 parent reduction id mismatch")
        if self.parent_member_id != C2_CHILD_TO_PARENT[member_id]:
            raise ValueError("C2 parent reduction parent mismatch")
        if self.extension_spec_digest != TEMPORAL_EXTENSION_SPEC_DIGEST:
            raise ValueError("C2 parent reduction extension mismatch")
        _hex("accepted_c1_root_pin_digest", self.accepted_c1_root_pin_digest)
        if self.parent_c1_delta_digest != ACCEPTED_C1_DELTA_DIGEST:
            raise ValueError("C2 parent reduction delta pin mismatch")
        expected_neutral = constructed_c2_neutral_program_digest(
            constructed_class_extension_spec_v2()
        )
        if self.neutral_program_digest != expected_neutral:
            raise ValueError("C2 parent reduction neutral-program pin mismatch")
        support = _strings("c2_parent_reduction.support_order", self.support_order)
        if support != C1_SUPPORT_ORDER:
            raise ValueError("C2 parent reduction support order mismatch")
        _hex("child_t0_score_digest", self.child_t0_score_digest)
        _hex("declared_parent_score_digest", self.declared_parent_score_digest)
        if self.child_t0_score_digest != self.declared_parent_score_digest:
            raise ValueError("C2 parent reduction exact score closure mismatch")
        if self.selected_output != "A" or type(self.selected_output) is not str:
            raise ValueError("C2 parent reduction selector mismatch")
        if any(
            type(value) is not bool or value is not True
            for value in (self.mapping_equal, self.score_equal, self.selector_equal)
        ):
            raise ValueError("C2 parent reduction equality evidence mismatch")
        payloads, binding, binding_digest = _identity(
            self.identity_payloads,
            self.identity_binding,
            identity_schema_version=self.identity_schema_version,
            path="c2_parent_reduction",
        )
        if self.identity_binding_digest not in (_ZERO_DIGEST, binding_digest):
            raise ValueError("C2 parent reduction identity digest mismatch")
        object.__setattr__(self, "support_order", support)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        digest = _record_digest(
            "constructed_c2_parent_reduction_record",
            ConstructedC2ParentReductionRecord.semantic_dict(self),
        )
        if self.reduction_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("C2 parent reduction digest mismatch")
        object.__setattr__(self, "reduction_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "reduction_id": self.reduction_id,
            "child_member_id": self.child_member_id,
            "parent_member_id": self.parent_member_id,
            "extension_spec_digest": self.extension_spec_digest,
            "accepted_c1_root_pin_digest": self.accepted_c1_root_pin_digest,
            "parent_c1_delta_digest": self.parent_c1_delta_digest,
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
        return {
            **ConstructedC2ParentReductionRecord.semantic_dict(self),
            "reduction_digest": self.reduction_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedC2ParentReductionRecord":
        return constructed_c2_parent_reduction_record_from_mapping(value)


def _construct_c2_parent_reduction_record_from_wire(
    wire: dict[str, Any],
) -> ConstructedC2ParentReductionRecord:
    if type(wire["support_order"]) is not list:
        raise ValueError("ConstructedC2ParentReductionRecord support wire mismatch")
    result = ConstructedC2ParentReductionRecord(
        schema_version=wire["schema_version"], reduction_id=wire["reduction_id"],
        child_member_id=wire["child_member_id"], parent_member_id=wire["parent_member_id"],
        extension_spec_digest=wire["extension_spec_digest"],
        accepted_c1_root_pin_digest=wire["accepted_c1_root_pin_digest"],
        parent_c1_delta_digest=wire["parent_c1_delta_digest"],
        neutral_program_digest=wire["neutral_program_digest"], support_order=tuple(wire["support_order"]),
        child_t0_score_digest=wire["child_t0_score_digest"],
        declared_parent_score_digest=wire["declared_parent_score_digest"],
        selected_output=wire["selected_output"], mapping_equal=wire["mapping_equal"],
        score_equal=wire["score_equal"], selector_equal=wire["selector_equal"],
        identity_schema_version=wire["identity_schema_version"],
        identity_payloads=wire["identity_payloads"], identity_binding=wire["identity_binding"],
        identity_binding_digest=wire["identity_binding_digest"], reduction_digest=wire["reduction_digest"],
    )
    return result


def constructed_c2_parent_reduction_record_from_mapping(
    value: Any,
) -> ConstructedC2ParentReductionRecord:
    keys = tuple(field.name for field in fields(ConstructedC2ParentReductionRecord))
    wire = _exact_mapping(value, keys, name="ConstructedC2ParentReductionRecord")
    result = _construct_c2_parent_reduction_record_from_wire(wire)
    if not type_exact_equal(ConstructedC2ParentReductionRecord.as_dict(result), wire):
        raise ValueError("ConstructedC2ParentReductionRecord digest/wire mismatch")
    return result


def seal_constructed_c2_parent_reduction_record(
    value: Any,
) -> ConstructedC2ParentReductionRecord:
    keys = tuple(field.name for field in fields(ConstructedC2ParentReductionRecord))
    wire = _exact_mapping(value, keys, name="ConstructedC2ParentReductionRecord draft")
    if wire["reduction_digest"] != _ZERO_DIGEST:
        raise ValueError("parent-reduction sealer refuses a caller-authored nonzero digest")
    return _construct_c2_parent_reduction_record_from_wire(wire)


@dataclass(frozen=True)
class ConstructedAtlasC2Member:
    schema_version: int
    member_id: str
    parent_member_id: str
    extension_spec_digest: str
    accepted_c1_root_pin_digest: str
    parent_c1_delta_digest: str
    trajectory_record_digest: str
    parent_reduction_digest: str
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
        member_id = _identifier("c2_member.member_id", self.member_id)
        if member_id not in C2_MEMBER_ORDER or self.parent_member_id != C2_CHILD_TO_PARENT[member_id]:
            raise ValueError("C2 member roster/parent mismatch")
        if self.extension_spec_digest != TEMPORAL_EXTENSION_SPEC_DIGEST:
            raise ValueError("C2 member extension mismatch")
        _hex("accepted_c1_root_pin_digest", self.accepted_c1_root_pin_digest)
        if self.parent_c1_delta_digest != ACCEPTED_C1_DELTA_DIGEST:
            raise ValueError("C2 member C1 delta pin mismatch")
        _hex("trajectory_record_digest", self.trajectory_record_digest)
        _hex("parent_reduction_digest", self.parent_reduction_digest)
        forward = _strings("c2_member.forward_incidence", self.forward_incidence)
        reverse = _strings("c2_member.reverse_incidence", self.reverse_incidence)
        if forward != c2_member_forward_record_ids(member_id):
            raise ValueError("C2 member forward incidence mismatch")
        if reverse != C2_REVERSE_INDEX_KEYS:
            raise ValueError("C2 member reverse incidence mismatch")
        projection = _projection_mapping(
            self.field_projection, C2_FIELD_PROJECTION_KEYS, name="c2_member.field_projection"
        )
        digest_keys = tuple(key for key in C2_FIELD_PROJECTION_KEYS if key.endswith("_digest"))
        if any(type(projection[key]) is not str or HASH_RE.fullmatch(projection[key]) is None for key in digest_keys):
            raise ValueError("C2 member field projection digest mismatch")
        if (
            projection["parent_c1_root_pin_digest"] != self.accepted_c1_root_pin_digest
            or projection["parent_c1_delta_digest"] != self.parent_c1_delta_digest
            or projection["extension_spec_digest"] != self.extension_spec_digest
            or projection["terminal_trajectory_digest"] != self.trajectory_record_digest
            or projection["parent_reduction_digest"] != self.parent_reduction_digest
        ):
            raise ValueError("C2 member field projection pin mismatch")
        for key in ("state_digests", "event_digests", "segment_event_digests", "transition_event_digests"):
            values = projection[key]
            if type(values) is not tuple or any(type(item) is not str or HASH_RE.fullmatch(item) is None for item in values):
                raise ValueError(f"C2 member {key} projection mismatch")
        payloads, binding, binding_digest = _identity(
            self.identity_payloads,
            self.identity_binding,
            identity_schema_version=self.identity_schema_version,
            path="c2_member",
        )
        if self.identity_binding_digest not in (_ZERO_DIGEST, binding_digest):
            raise ValueError("C2 member identity digest mismatch")
        object.__setattr__(self, "forward_incidence", forward)
        object.__setattr__(self, "reverse_incidence", reverse)
        object.__setattr__(self, "field_projection", projection)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        digest = _record_digest(
            "constructed_atlas_c2_member",
            ConstructedAtlasC2Member.semantic_dict(self),
        )
        if self.member_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("C2 member digest mismatch")
        object.__setattr__(self, "member_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "member_id": self.member_id,
            "parent_member_id": self.parent_member_id,
            "extension_spec_digest": self.extension_spec_digest,
            "accepted_c1_root_pin_digest": self.accepted_c1_root_pin_digest,
            "parent_c1_delta_digest": self.parent_c1_delta_digest,
            "trajectory_record_digest": self.trajectory_record_digest,
            "parent_reduction_digest": self.parent_reduction_digest,
            "forward_incidence": list(self.forward_incidence),
            "reverse_incidence": list(self.reverse_incidence),
            "field_projection": _thaw_json(self.field_projection),
            "identity_schema_version": self.identity_schema_version,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
        }

    def as_dict(self) -> dict[str, Any]:
        return {
            **ConstructedAtlasC2Member.semantic_dict(self),
            "member_digest": self.member_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasC2Member":
        return constructed_atlas_c2_member_from_mapping(value)


def _construct_atlas_c2_member_from_wire(
    wire: dict[str, Any],
) -> ConstructedAtlasC2Member:
    for name in ("forward_incidence", "reverse_incidence"):
        if type(wire[name]) is not list:
            raise ValueError(f"ConstructedAtlasC2Member {name} wire mismatch")
    projection = wire["field_projection"]
    if type(projection) is not dict:
        raise ValueError("ConstructedAtlasC2Member field projection wire mismatch")
    for name in ("state_digests", "event_digests", "segment_event_digests", "transition_event_digests"):
        if type(projection.get(name)) is not list:
            raise ValueError(f"ConstructedAtlasC2Member field projection {name} wire mismatch")
    result = ConstructedAtlasC2Member(
        schema_version=wire["schema_version"], member_id=wire["member_id"],
        parent_member_id=wire["parent_member_id"], extension_spec_digest=wire["extension_spec_digest"],
        accepted_c1_root_pin_digest=wire["accepted_c1_root_pin_digest"],
        parent_c1_delta_digest=wire["parent_c1_delta_digest"],
        trajectory_record_digest=wire["trajectory_record_digest"],
        parent_reduction_digest=wire["parent_reduction_digest"],
        forward_incidence=tuple(wire["forward_incidence"]), reverse_incidence=tuple(wire["reverse_incidence"]),
        field_projection=projection, identity_schema_version=wire["identity_schema_version"],
        identity_payloads=wire["identity_payloads"], identity_binding=wire["identity_binding"],
        identity_binding_digest=wire["identity_binding_digest"], member_digest=wire["member_digest"],
    )
    return result


def constructed_atlas_c2_member_from_mapping(value: Any) -> ConstructedAtlasC2Member:
    keys = tuple(field.name for field in fields(ConstructedAtlasC2Member))
    wire = _exact_mapping(value, keys, name="ConstructedAtlasC2Member")
    result = _construct_atlas_c2_member_from_wire(wire)
    if not type_exact_equal(ConstructedAtlasC2Member.as_dict(result), wire):
        raise ValueError("ConstructedAtlasC2Member digest/wire mismatch")
    return result


def seal_constructed_atlas_c2_member(value: Any) -> ConstructedAtlasC2Member:
    keys = tuple(field.name for field in fields(ConstructedAtlasC2Member))
    wire = _exact_mapping(value, keys, name="ConstructedAtlasC2Member draft")
    if wire["member_digest"] != _ZERO_DIGEST:
        raise ValueError("C2 member sealer refuses a caller-authored nonzero digest")
    return _construct_atlas_c2_member_from_wire(wire)


def _contains_numerical_leaf(value: Any) -> bool:
    if type(value) in (int, float):
        return True
    if isinstance(value, Mapping):
        return any(_contains_numerical_leaf(item) for item in value.values())
    if type(value) in (list, tuple):
        return any(_contains_numerical_leaf(item) for item in value)
    return False


@dataclass(frozen=True)
class ConstructedAtlasC2Refusal:
    reason: str
    stage: str
    detail: Mapping[str, Any]
    identity_status: str = "UNBOUND"
    attempted_identity_binding: Mapping[str, Any] | None = None
    validated_identity_binding: Mapping[str, Any] | None = None
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_C2_SCHEMA_VERSION
    refusal_digest: str = _ZERO_DIGEST

    def __post_init__(self) -> None:
        if type(self.reason) is not str or self.reason not in _REFUSAL_REASONS:
            raise ValueError("C2 refusal reason mismatch")
        _identifier("c2_refusal.stage", self.stage)
        detail = _strict_mapping(self.detail, tuple(self.detail), name="c2_refusal.detail")
        if _contains_numerical_leaf(detail):
            raise ValueError("C2 refusal cannot carry a live numerical finding")
        if self.identity_status not in ("UNBOUND", "BOUND") or type(self.identity_status) is not str:
            raise ValueError("C2 refusal identity status mismatch")
        attempted = None
        validated = None
        if self.identity_status == "UNBOUND":
            if self.validated_identity_binding is not None:
                raise ValueError("unbound C2 refusal cannot carry validated identity")
            if self.attempted_identity_binding is not None:
                wire = strict_json_snapshot(
                    self.attempted_identity_binding, path="c2_refusal.attempted_identity_binding"
                )
                if type(wire) is not dict or tuple(wire) != IDENTITY_MEMBERS or identity_binding_issues(wire):
                    raise ValueError("C2 refusal attempted identity mismatch")
                attempted = _freeze_json(wire)
        else:
            if self.attempted_identity_binding is not None or self.validated_identity_binding is None:
                raise ValueError("bound C2 refusal requires only validated identity")
            wire = strict_json_snapshot(
                self.validated_identity_binding, path="c2_refusal.validated_identity_binding"
            )
            if type(wire) is not dict or tuple(wire) != IDENTITY_MEMBERS or identity_binding_issues(wire):
                raise ValueError("C2 refusal validated identity mismatch")
            validated = _freeze_json(wire)
        _schema(self.schema_version)
        if self.identity_schema_version != IDENTITY_SCHEMA_VERSION or type(self.identity_schema_version) is not str:
            raise ValueError("C2 refusal identity schema mismatch")
        object.__setattr__(self, "detail", detail)
        object.__setattr__(self, "attempted_identity_binding", attempted)
        object.__setattr__(self, "validated_identity_binding", validated)
        digest = _record_digest(
            "constructed_atlas_c2_refusal",
            ConstructedAtlasC2Refusal.semantic_dict(self),
        )
        if self.refusal_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("C2 refusal digest mismatch")
        object.__setattr__(self, "refusal_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "reason": self.reason,
            "stage": self.stage,
            "detail": _thaw_json(self.detail),
            "identity_status": self.identity_status,
            "attempted_identity_binding": (
                None if self.attempted_identity_binding is None else _thaw_json(self.attempted_identity_binding)
            ),
            "validated_identity_binding": (
                None if self.validated_identity_binding is None else _thaw_json(self.validated_identity_binding)
            ),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {
            **ConstructedAtlasC2Refusal.semantic_dict(self),
            "refusal_digest": self.refusal_digest,
        }

    def __bool__(self) -> bool:
        return False

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasC2Refusal":
        return constructed_atlas_c2_refusal_from_mapping(value)


def constructed_atlas_c2_refusal_from_mapping(value: Any) -> ConstructedAtlasC2Refusal:
    keys = tuple(field.name for field in fields(ConstructedAtlasC2Refusal))
    wire = _exact_mapping(value, keys, name="ConstructedAtlasC2Refusal")
    result = ConstructedAtlasC2Refusal(
        reason=wire["reason"], stage=wire["stage"], detail=wire["detail"],
        identity_status=wire["identity_status"], attempted_identity_binding=wire["attempted_identity_binding"],
        validated_identity_binding=wire["validated_identity_binding"],
        identity_schema_version=wire["identity_schema_version"], schema_version=wire["schema_version"],
        refusal_digest=wire["refusal_digest"],
    )
    if not type_exact_equal(ConstructedAtlasC2Refusal.as_dict(result), wire):
        raise ValueError("ConstructedAtlasC2Refusal digest/wire mismatch")
    return result


def c2_refusal(
    reason: str,
    stage: str,
    detail: Mapping[str, Any],
    *,
    attempted_identity_binding: Mapping[str, Any] | None = None,
    validated_identity_binding: Mapping[str, Any] | None = None,
) -> ConstructedAtlasC2Refusal:
    if attempted_identity_binding is not None and validated_identity_binding is not None:
        raise ValueError("C2 refusal cannot carry attempted and validated identity together")
    return ConstructedAtlasC2Refusal(
        reason=reason,
        stage=stage,
        detail=detail,
        identity_status="BOUND" if validated_identity_binding is not None else "UNBOUND",
        attempted_identity_binding=attempted_identity_binding,
        validated_identity_binding=validated_identity_binding,
    )


def _load_table_record(record_type: str, value: Any) -> tuple[dict[str, Any], str]:
    if type(record_type) is not str or record_type not in _TABLE_RECORD_TYPES:
        raise ValueError("C2 table record type mismatch")
    if type(value) is not dict:
        raise ValueError("C2 table record requires an exact built-in dict wire")
    loaders: dict[str, tuple[Any, str]] = {
        "ConstructedClassExtensionSpecV2": (
            constructed_class_extension_spec_v2_from_mapping, "spec_digest"
        ),
        "AffineMonodromyRecord": (affine_monodromy_record_from_mapping, "monodromy_digest"),
        "H49TemporalProgramRecord": (h49_temporal_program_record_from_mapping, "program_digest"),
        "TemporalScoreLiftMember": (temporal_score_lift_member_from_mapping, "member_digest"),
        "FutureFiberPlantRecord": (future_fiber_plant_record_from_mapping, "plant_digest"),
        "FPulseScheduleRecord": (f_pulse_schedule_record_from_mapping, "schedule_digest"),
        "FPulseResetRecord": (f_pulse_reset_record_from_mapping, "reset_digest"),
        "ConstructedC2TrajectoryRecord": (
            constructed_c2_trajectory_record_from_mapping, "trajectory_digest"
        ),
        "ConstructedC2ParentReductionRecord": (
            constructed_c2_parent_reduction_record_from_mapping, "reduction_digest"
        ),
        "ConstructedAtlasC2Member": (constructed_atlas_c2_member_from_mapping, "member_digest"),
    }
    record_classes: dict[str, type[Any]] = {
        "ConstructedClassExtensionSpecV2": ConstructedClassExtensionSpecV2,
        "AffineMonodromyRecord": AffineMonodromyRecord,
        "H49TemporalProgramRecord": H49TemporalProgramRecord,
        "TemporalScoreLiftMember": TemporalScoreLiftMember,
        "FutureFiberPlantRecord": FutureFiberPlantRecord,
        "FPulseScheduleRecord": FPulseScheduleRecord,
        "FPulseResetRecord": FPulseResetRecord,
        "ConstructedC2TrajectoryRecord": ConstructedC2TrajectoryRecord,
        "ConstructedC2ParentReductionRecord": ConstructedC2ParentReductionRecord,
        "ConstructedAtlasC2Member": ConstructedAtlasC2Member,
    }
    loader, digest_name = loaders[record_type]
    record = loader(value)
    wire = record_classes[record_type].as_dict(record)
    return wire, getattr(record, digest_name)


@dataclass(frozen=True)
class C2RecordTableEntry:
    record_id: str
    record_type: str
    record_digest: str
    schema_version: int
    record: Mapping[str, Any]
    entry_digest: str = _ZERO_DIGEST

    def __post_init__(self) -> None:
        _identifier("c2_table.record_id", self.record_id)
        if type(self.record_type) is not str or self.record_type not in _TABLE_RECORD_TYPES:
            raise ValueError("C2 table record type mismatch")
        _hex("c2_table.record_digest", self.record_digest)
        _schema(self.schema_version)
        wire, canonical_digest = _load_table_record(self.record_type, self.record)
        if canonical_digest != self.record_digest:
            raise ValueError("C2 table canonical record digest mismatch")
        object.__setattr__(self, "record", _freeze_json(wire))
        semantic = {
            "record_id": self.record_id,
            "record_type": self.record_type,
            "record_digest": self.record_digest,
            "schema_version": self.schema_version,
        }
        digest = _record_digest("c2_record_table_entry", semantic)
        if self.entry_digest not in (_ZERO_DIGEST, digest):
            raise ValueError("C2 table entry digest mismatch")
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
    def from_mapping(cls, value: Any) -> "C2RecordTableEntry":
        return c2_record_table_entry_from_mapping(value)


def _construct_c2_record_table_entry_from_wire(
    wire: dict[str, Any],
) -> C2RecordTableEntry:
    result = C2RecordTableEntry(
        record_id=wire["record_id"], record_type=wire["record_type"],
        record_digest=wire["record_digest"], schema_version=wire["schema_version"],
        record=wire["record"], entry_digest=wire["entry_digest"],
    )
    return result


def c2_record_table_entry_from_mapping(value: Any) -> C2RecordTableEntry:
    keys = tuple(field.name for field in fields(C2RecordTableEntry))
    wire = _exact_mapping(value, keys, name="C2RecordTableEntry")
    result = _construct_c2_record_table_entry_from_wire(wire)
    if not type_exact_equal(C2RecordTableEntry.as_dict(result), wire):
        raise ValueError("C2RecordTableEntry digest/wire mismatch")
    return result


def seal_c2_record_table_entry(value: Any) -> C2RecordTableEntry:
    keys = tuple(field.name for field in fields(C2RecordTableEntry))
    wire = _exact_mapping(value, keys, name="C2RecordTableEntry draft")
    if wire["entry_digest"] != _ZERO_DIGEST:
        raise ValueError("table-entry sealer refuses a caller-authored nonzero digest")
    return _construct_c2_record_table_entry_from_wire(wire)


def constructed_atlas_c2_delta_identity_projection(
    members: tuple[ConstructedAtlasC2Member, ...],
) -> dict[str, Any]:
    if (
        type(members) is not tuple
        or tuple(member.member_id for member in members) != C2_MEMBER_ORDER
        or any(type(member) is not ConstructedAtlasC2Member for member in members)
    ):
        raise ValueError("C2 delta identity projection member roster mismatch")
    result: dict[str, Any] = {}
    for coordinate in IDENTITY_MEMBERS:
        result[coordinate] = {
            "scope": "constructed_atlas.C2.delta.temporal_control_cycle",
            "member_order": list(C2_MEMBER_ORDER),
            "members": [
                {
                    "member_id": member.member_id,
                    "payload": _thaw_json(member.identity_payloads[coordinate]),
                    "binding": _thaw_json(member.identity_binding[coordinate]),
                }
                for member in members
            ],
        }
    return strict_json_snapshot(result, path="c2_delta.identity_projection")


def expected_c2_forward_incidence(
    members: tuple[ConstructedAtlasC2Member, ...],
    *,
    parent_pin_digest: str,
) -> dict[str, Any]:
    _hex("parent_pin_digest", parent_pin_digest)
    if type(members) is not tuple or tuple(member.member_id for member in members) != C2_MEMBER_ORDER:
        raise ValueError("C2 forward incidence member roster mismatch")
    return {
        "member_order": list(C2_MEMBER_ORDER),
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


def expected_c2_reverse_indexes(
    members: tuple[ConstructedAtlasC2Member, ...],
) -> dict[str, Any]:
    if type(members) is not tuple or tuple(member.member_id for member in members) != C2_MEMBER_ORDER:
        raise ValueError("C2 reverse-index member roster mismatch")
    buckets: dict[str, dict[str, list[str]]] = {
        "record": {}, "parent": {}, "program": {}, "score": {}, "future": {}
    }
    for member in members:
        member_id = member.member_id
        for record_id in member.forward_incidence:
            buckets["record"].setdefault(record_id, []).append(member_id)
        buckets["parent"].setdefault(C2_CHILD_TO_PARENT[member_id], []).append(member_id)
        program = C2_PROGRAM_BY_MEMBER[member_id]
        buckets["program"].setdefault(program, []).append(member_id)
        score = C2_SCORE_LIFT_BY_MEMBER[member_id]
        buckets["score"].setdefault(score, []).append(member_id)
        future = C2_FUTURE_BY_MEMBER[member_id]
        if future is not None:
            buckets["future"].setdefault(future, []).append(member_id)
    return {
        "record_to_members": [
            {"record_id": key, "member_ids": value} for key, value in buckets["record"].items()
        ],
        "parent_to_members": [
            {"parent_member_id": key, "member_ids": value} for key, value in buckets["parent"].items()
        ],
        "program_to_members": [
            {"program_id": key, "member_ids": value} for key, value in buckets["program"].items()
        ],
        "score_lift_to_members": [
            {"score_lift_member_id": key, "member_ids": value} for key, value in buckets["score"].items()
        ],
        "future_to_members": [
            {"future_record_id": key, "member_ids": value} for key, value in buckets["future"].items()
        ],
    }


def _configuration_projection(value: Any) -> Mapping[str, Any]:
    projection = _nullable_strict_mapping(
        value, C2_CONFIGURATION_PROJECTION_KEYS, name="c2_delta.configuration_projection"
    )
    expected_scalars = (
        projection["pulse_type"] == "F"
        and projection["schedule_order"] == F_PULSE_SCHEDULE_ORDER
        and type_exact_equal(projection["matched_total_dose"], 2.0)
        and projection["installation_schedule_ids"] == ("split_short_d1",)
        and projection["level_only_schedule_ids"] == ("single_2u", "split_long_d2")
        and projection["full_location_status_order"]
        == ("RIGHT_CENSORED", "REALIZED", "RIGHT_CENSORED")
        and projection["omitted_location_status_order"] == (None, "BRACKETED", None)
    )
    if not expected_scalars:
        raise ValueError("C2 configuration projection frozen value mismatch")
    digests = projection["schedule_digests"]
    if type(digests) is not tuple or len(digests) != 3 or any(
        type(item) is not str or HASH_RE.fullmatch(item) is None for item in digests
    ) or type(projection["reset_digest"]) is not str or HASH_RE.fullmatch(projection["reset_digest"]) is None:
        raise ValueError("C2 configuration projection digest mismatch")
    labels = projection["configuration_label_orders"]
    if type(labels) is not tuple or labels != (
        ("PRE", "PRE", "PRE", "PRE"),
        ("PRE", "PRE", "POST", "POST"),
        ("PRE", "PRE", "PRE", "PRE"),
    ):
        raise ValueError("C2 configuration label projection mismatch")
    return projection


def _residuals(value: Any, *, final: bool = False) -> Mapping[str, Any]:
    residuals = _strict_mapping(value, C2_RESIDUAL_KEYS, name="c2_delta.residuals")
    for key in ("r_alg", "r_monodromy", "r_identity", "r_time", "r_policy"):
        _positive_zero(key, residuals[key])
    expected_cycle = (
        3.0,
        3.0,
        0.0,
        _freeze_json({"kind": "VOID", "reason": "no_cycles"}),
    )
    if not type_exact_equal(residuals["r_cycle"], expected_cycle):
        raise ValueError("C2 cycle residual roster mismatch")
    fiber = _freeze_json(
        {
            "kind": "FIBER_RESIDUAL",
            "record_id": "h49.score_to_next_memory.insufficient",
            "r_alg": 0.0,
        }
    )
    expected_future = (
        fiber,
        fiber,
        _freeze_json({"kind": "VOID", "reason": "zero_total_variation"}),
        _freeze_json({"kind": "NA", "reason": "no_declared_successor_population"}),
    )
    if not type_exact_equal(residuals["r_future"], expected_future):
        raise ValueError("C2 future residual roster mismatch")
    expected_parent: Any = (
        0.0
        if final
        else {
            "status": "PENDING_P8_C",
            "reason": "computed_recovery_not_routine_compiler_authority",
        }
    )
    if not type_exact_equal(_thaw_json(residuals["r_parent"]), expected_parent):
        raise ValueError("C2 parent residual disposition mismatch")
    if not type_exact_equal(
        _thaw_json(residuals["r_native"]),
        {"status": "GATE_SIDE", "reason": "native_witness_not_compiler_authority"},
    ) or not type_exact_equal(
        _thaw_json(residuals["r_endpoint"]),
        {"status": "NA", "reason": "no_intervention"},
    ):
        raise ValueError("C2 administrative residual disposition mismatch")
    return residuals


def expected_c2_section_digests(
    *,
    materialization_pin_digest: str,
    root_pin_digest: str,
    entries: tuple[C2RecordTableEntry, ...],
    forward_incidence: Mapping[str, Any],
    reverse_indexes: Mapping[str, Any],
    field_projections: tuple[Mapping[str, Any], ...],
    configuration_projection: Mapping[str, Any],
    parent_reductions: tuple[str, ...],
    identity_binding_digest_value: str,
) -> dict[str, str]:
    _hex("materialization_pin_digest", materialization_pin_digest)
    _hex("root_pin_digest", root_pin_digest)
    _hex("identity_binding_digest", identity_binding_digest_value)
    entries_by_type: dict[str, list[str]] = {}
    for entry in entries:
        entries_by_type.setdefault(entry.record_type, []).append(entry.record_digest)
    values = {
        "parent_pins": [materialization_pin_digest, root_pin_digest],
        "records": [entry.entry_digest for entry in entries],
        "incidence": {
            "forward": _thaw_json(forward_incidence),
            "reverse": _thaw_json(reverse_indexes),
        },
        "fields": [_thaw_json(row) for row in field_projections],
        "temporal_programs": {
            "monodromies": entries_by_type.get("AffineMonodromyRecord", []),
            "programs": entries_by_type.get("H49TemporalProgramRecord", []),
            "trajectories": entries_by_type.get("ConstructedC2TrajectoryRecord", []),
        },
        "future_fibers": entries_by_type.get("FutureFiberPlantRecord", []),
        "configuration_pulses": {
            "schedules": entries_by_type.get("FPulseScheduleRecord", []),
            "resets": entries_by_type.get("FPulseResetRecord", []),
            "projection": _thaw_json(configuration_projection),
        },
        "reductions": list(parent_reductions),
        "identity": identity_binding_digest_value,
    }
    return {key: c2_section_digest(key, values[key]) for key in C2_SECTION_KEYS}


def _array_from_wire(value: Any, *, name: str) -> np.ndarray:
    if type(value) is not dict or tuple(value) != ("descriptor", "values"):
        raise ValueError(f"{name} exact array wire mismatch")
    descriptor = value["descriptor"]
    values = value["values"]
    if type(descriptor) is not dict or tuple(descriptor) != (
        "dtype", "shape", "order", "bytes_hex"
    ):
        raise ValueError(f"{name} exact array descriptor mismatch")
    if descriptor["dtype"] != np.dtype(np.float64).str or descriptor["order"] != "C":
        raise ValueError(f"{name} dtype/order mismatch")
    shape = descriptor["shape"]
    if type(shape) is not list or any(type(size) is not int or size < 0 for size in shape):
        raise ValueError(f"{name} shape mismatch")
    raw = bytes.fromhex(descriptor["bytes_hex"])
    if len(raw) != int(np.prod(shape, dtype=np.int64)) * 8:
        raise ValueError(f"{name} byte length mismatch")
    result = np.frombuffer(raw, dtype=np.float64).reshape(tuple(shape))
    if type(values) is not list:
        raise ValueError(f"{name} values wire mismatch")
    values_array = np.ascontiguousarray(values, dtype=np.float64)
    if values_array.shape != result.shape or values_array.tobytes(order="C") != raw:
        raise ValueError(f"{name} values/bytes mismatch")
    if not np.all(np.isfinite(result)):
        raise ValueError(f"{name} nonfinite data")
    return result


def _validate_delta_crosslinks(
    *,
    extension_spec_digest: str,
    materialization_pin: AcceptedC1MaterializationPin,
    root_pin: AcceptedC1RootPin,
    entries: tuple[C2RecordTableEntry, ...],
) -> tuple[
    tuple[ConstructedAtlasC2Member, ...],
    tuple[ConstructedC2TrajectoryRecord, ...],
    tuple[ConstructedC2ParentReductionRecord, ...],
]:
    if (
        tuple(entry.record_id for entry in entries) != C2_RECORD_ID_ORDER
        or tuple(entry.record_type for entry in entries) != C2_RECORD_TYPE_ORDER
        or len({entry.record_id for entry in entries}) != len(entries)
        or len({entry.record_digest for entry in entries}) != len(entries)
        or len({entry.entry_digest for entry in entries}) != len(entries)
    ):
        raise ValueError("C2 record table exact order/type/uniqueness mismatch")
    by_id = {entry.record_id: entry for entry in entries}
    extension = by_id["extension:C1_to_C2"]
    if extension.record_digest != extension_spec_digest:
        raise ValueError("C2 extension table/delta mismatch")
    extension_wire = _thaw_json(extension.record)
    if (
        extension_wire["spec_digest"] != TEMPORAL_EXTENSION_SPEC_DIGEST
        or extension_wire["extension_member_order"] != list(C2_MEMBER_ORDER)
        or extension_wire["parent_member_order"] != list(C2_PARENT_MEMBER_ORDER)
        or extension_wire["child_to_parent_mapping"] != C2_CHILD_TO_PARENT
    ):
        raise ValueError("C2 extension roster/mapping mismatch")

    semantic_ids = {
        "monodromy:h49.windup": ("monodromy_id", "h49.windup.monodromy"),
        "monodromy:h49.antiwindup": ("monodromy_id", "h49.antiwindup.monodromy"),
        "program:h49.windup": ("program_id", "h49.windup"),
        "program:h49.antiwindup": ("program_id", "h49.antiwindup"),
        "program:h49.open_tree": ("program_id", "h49.open_tree"),
        "score_lift:F1.low": ("member_id", "F1.low"),
        "score_lift:F2.low": ("member_id", "F2.low"),
        "future:h49.score_to_next_memory.insufficient": (
            "population_id",
            "h49.score_to_next_memory.insufficient",
        ),
        "future:h49.antiwindup.zero_variation": (
            "population_id",
            "h49.antiwindup.zero_variation",
        ),
        "pulse:single_2u": ("schedule_id", "single_2u"),
        "pulse:split_short_d1": ("schedule_id", "split_short_d1"),
        "pulse:split_long_d2": ("schedule_id", "split_long_d2"),
        "reset:split_short_d1": ("schedule_id", "split_short_d1"),
    }
    for record_id, (field_name, expected_value) in semantic_ids.items():
        if by_id[record_id].record[field_name] != expected_value:
            raise ValueError("C2 table record-id/semantic-id mismatch")
    if by_id["reset:split_short_d1"].record["reset_id"] != "split_short_d1.reset_after_t3":
        raise ValueError("C2 reset record-id/semantic-id mismatch")

    members = tuple(
        constructed_atlas_c2_member_from_mapping(
            _thaw_json(by_id[f"member:{member_id}"].record)
        )
        for member_id in C2_MEMBER_ORDER
    )
    trajectories = tuple(
        constructed_c2_trajectory_record_from_mapping(
            _thaw_json(by_id[f"trajectory:{member_id}"].record)
        )
        for member_id in C2_MEMBER_ORDER
    )
    reductions = tuple(
        constructed_c2_parent_reduction_record_from_mapping(
            _thaw_json(by_id[f"reduction:{member_id}"].record)
        )
        for member_id in C2_MEMBER_ORDER
    )
    for member, trajectory, reduction in zip(members, trajectories, reductions):
        member_id = member.member_id
        program_id = C2_PROGRAM_BY_MEMBER[member_id]
        score_id = C2_SCORE_LIFT_BY_MEMBER[member_id]
        future_id = C2_FUTURE_BY_MEMBER[member_id]
        program_entry = by_id[f"program:{program_id}"]
        score_entry = by_id[f"score_lift:{score_id}"]
        program = _thaw_json(program_entry.record)
        score = _thaw_json(score_entry.record)
        if (
            member.parent_member_id != C2_CHILD_TO_PARENT[member_id]
            or trajectory.member_id != member_id
            or reduction.child_member_id != member_id
            or member.trajectory_record_digest != trajectory.trajectory_digest
            or member.parent_reduction_digest != reduction.reduction_digest
            or trajectory.program_digest != program_entry.record_digest
            or trajectory.score_lift_member_digest != score_entry.record_digest
        ):
            raise ValueError("C2 member/trajectory/reduction crosslink mismatch")
        expected_state_digests = tuple(state["state_digest"] for state in program["states"])
        expected_event_digests = tuple(event["event_digest"] for event in program["events"])
        if (
            trajectory.state_order != tuple(program["state_order"])
            or trajectory.event_order != tuple(program["event_order"])
            or trajectory.state_digests != expected_state_digests
            or trajectory.event_digests != expected_event_digests
        ):
            raise ValueError("C2 trajectory/program child crosslink mismatch")
        rows = _array_from_wire(score["score_rows"], name=f"{member_id}.score_rows")
        rows = rows[: len(trajectory.endpoint_order)]
        expected_score_digests = tuple(c2_projection_digest("score_row", row) for row in rows)
        if trajectory.score_row_digests != expected_score_digests:
            raise ValueError("C2 trajectory score-row pin mismatch")
        parent_score = _array_from_wire(score["parent_score"], name=f"{member_id}.parent_score")
        if (
            reduction.child_t0_score_digest != c2_projection_digest("score_row", rows[0])
            or reduction.declared_parent_score_digest
            != c2_projection_digest("score_row", parent_score)
        ):
            raise ValueError("C2 parent reduction score pin mismatch")
        memory = np.ascontiguousarray(
            [
                float(_array_from_wire(state["state"], name=f"{member_id}.state")[2])
                for state in program["states"]
            ],
            dtype=np.float64,
        )
        if trajectory.memory_values_digest != c2_projection_digest("memory_values", memory):
            raise ValueError("C2 trajectory memory pin mismatch")
        tape_payload = {
            "event_order": list(trajectory.event_order),
            "event_digests": list(trajectory.event_digests),
            "tape_coordinate_order": list(program["tape_coordinate_order"]),
        }
        if trajectory.policy_projection["tape_digest"] != c2_projection_digest("tape", tape_payload):
            raise ValueError("C2 trajectory tape pin mismatch")
        if program_id == "h49.open_tree":
            if future_id is not None:
                raise ValueError("C2 open tree cannot own a future record")
        else:
            monodromy_entry = by_id[f"monodromy:{program_id}"]
            if trajectory.monodromy_record_digest != monodromy_entry.record_digest:
                raise ValueError("C2 trajectory monodromy crosslink mismatch")
            if future_id is None:
                raise ValueError("C2 cyclic trajectory future is absent")
            future_entry = by_id[f"future:{future_id}"]
            if trajectory.future_record_digest != future_entry.record_digest:
                raise ValueError("C2 trajectory future crosslink mismatch")
        segment_digests = tuple(
            event["event_digest"] for event in program["events"] if event["event_type"] == "segment"
        )
        transition_digests = tuple(
            event["event_digest"] for event in program["events"] if event["event_type"] == "transition"
        )
        projection = member.field_projection
        expected_projection_values = {
            "score_lift_member_digest": score_entry.record_digest,
            "terminal_trajectory_digest": trajectory.trajectory_digest,
            "program_digest": program_entry.record_digest,
            "state_digests": trajectory.state_digests,
            "event_digests": trajectory.event_digests,
            "segment_event_digests": segment_digests,
            "transition_event_digests": transition_digests,
            "memory_values_digest": trajectory.memory_values_digest,
            "monodromy_projection_digest": c2_projection_digest(
                "monodromy_projection", _thaw_json(trajectory.monodromy_record_digest)
            ),
            "cycle_disposition_digest": c2_projection_digest(
                "cycle_disposition", _thaw_json(trajectory.cycle_disposition)
            ),
            "future_projection_digest": c2_projection_digest(
                "future_projection",
                {
                    "record": _thaw_json(trajectory.future_record_digest),
                    "disposition": _thaw_json(trajectory.future_disposition),
                },
            ),
            "policy_projection_digest": c2_projection_digest(
                "policy_projection", _thaw_json(trajectory.policy_projection)
            ),
            "boundary_projection_digest": c2_projection_digest(
                "boundary_projection", _thaw_json(trajectory.boundary_projection)
            ),
            "cost_projection_digest": c2_projection_digest(
                "cost_projection", _thaw_json(trajectory.cost_projection)
            ),
            "parent_reduction_digest": reduction.reduction_digest,
        }
        if any(
            not type_exact_equal(projection[key], expected)
            for key, expected in expected_projection_values.items()
        ):
            raise ValueError("C2 member complete field projection replay mismatch")
        if (
            member.accepted_c1_root_pin_digest != root_pin.pin_digest
            or reduction.accepted_c1_root_pin_digest != root_pin.pin_digest
            or member.parent_c1_delta_digest != materialization_pin.c1_delta_digest
            or reduction.parent_c1_delta_digest != materialization_pin.c1_delta_digest
        ):
            raise ValueError("C2 member parent pin crosslink mismatch")

    referenced = {
        record_id for member in members for record_id in member.forward_incidence
    }
    referenced.update(f"pulse:{schedule_id}" for schedule_id in F_PULSE_SCHEDULE_ORDER)
    referenced.add("reset:split_short_d1")
    referenced.update(f"member:{member_id}" for member_id in C2_MEMBER_ORDER)
    if referenced != set(C2_RECORD_ID_ORDER):
        raise ValueError("unreferenced C2 record table entry")
    return members, trajectories, reductions


@dataclass(frozen=True)
class ConstructedAtlasC2Delta:
    delta_id: str
    extension_spec_digest: str
    member_order: tuple[str, ...]
    accepted_c1_materialization_pin: AcceptedC1MaterializationPin
    accepted_c1_root_pin: AcceptedC1RootPin
    record_table: tuple[C2RecordTableEntry, ...]
    forward_incidence: Mapping[str, Any]
    reverse_indexes: Mapping[str, Any]
    field_projections: tuple[Mapping[str, Any], ...]
    parent_reductions: tuple[str, ...]
    configuration_projection: Mapping[str, Any]
    section_digests: Mapping[str, Any] = field(init=False)
    residuals: Mapping[str, Any]
    identity_schema_version: str
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_binding_digest: str = field(init=False)
    schema_version: int
    delta_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if self.delta_id != "constructed_atlas.C2.delta.temporal_control_cycle":
            raise ValueError("C2 delta id mismatch")
        if self.extension_spec_digest != TEMPORAL_EXTENSION_SPEC_DIGEST:
            raise ValueError("C2 delta extension mismatch")
        member_order = _strings("c2_delta.member_order", self.member_order)
        if member_order != C2_MEMBER_ORDER:
            raise ValueError("C2 delta member order mismatch")
        if type(self.accepted_c1_materialization_pin) is not AcceptedC1MaterializationPin:
            raise ValueError("C2 delta materialization pin type mismatch")
        if type(self.accepted_c1_root_pin) is not AcceptedC1RootPin:
            raise ValueError("C2 delta root pin type mismatch")
        materialization = self.accepted_c1_materialization_pin
        root = self.accepted_c1_root_pin
        if (
            root.materialization_pin_digest != materialization.pin_digest
            or materialization.c1_delta_digest != ACCEPTED_C1_DELTA_DIGEST
        ):
            raise ValueError("C2 delta accepted-C1 pin mismatch")
        if type(self.record_table) is not tuple or len(self.record_table) != len(C2_RECORD_ID_ORDER) or any(
            type(entry) is not C2RecordTableEntry for entry in self.record_table
        ):
            raise ValueError("C2 delta record table type/cardinality mismatch")
        members, _trajectories, reductions = _validate_delta_crosslinks(
            extension_spec_digest=self.extension_spec_digest,
            materialization_pin=materialization,
            root_pin=root,
            entries=self.record_table,
        )
        expected_forward = expected_c2_forward_incidence(
            members, parent_pin_digest=root.pin_digest
        )
        forward = _strict_mapping(
            self.forward_incidence, ("member_order", "rows"), name="c2_delta.forward_incidence"
        )
        if not type_exact_equal(_thaw_json(forward), expected_forward):
            raise ValueError("C2 delta forward incidence mismatch")
        reverse = _strict_mapping(
            self.reverse_indexes, C2_REVERSE_INDEX_KEYS, name="c2_delta.reverse_indexes"
        )
        expected_reverse = expected_c2_reverse_indexes(members)
        if not type_exact_equal(_thaw_json(reverse), expected_reverse):
            raise ValueError("C2 delta reverse indexes mismatch")
        if type(self.field_projections) is not tuple or len(self.field_projections) != len(C2_MEMBER_ORDER):
            raise ValueError("C2 delta field projection cardinality mismatch")
        frozen_fields: list[Mapping[str, Any]] = []
        for member, row in zip(members, self.field_projections):
            keys = ("member_id", *C2_FIELD_PROJECTION_KEYS)
            frozen = _strict_mapping(row, keys, name=f"c2_delta.field_projections.{member.member_id}")
            expected = {"member_id": member.member_id, **_thaw_json(member.field_projection)}
            if not type_exact_equal(_thaw_json(frozen), expected):
                raise ValueError("C2 delta member field projection mismatch")
            frozen_fields.append(frozen)
        parent_reductions = _digests("c2_delta.parent_reductions", self.parent_reductions)
        expected_reductions = tuple(record.reduction_digest for record in reductions)
        if parent_reductions != expected_reductions:
            raise ValueError("C2 delta parent reduction roster mismatch")
        configuration = _configuration_projection(self.configuration_projection)
        schedule_entries = [
            self.record_table[C2_RECORD_ID_ORDER.index(f"pulse:{schedule_id}")]
            for schedule_id in F_PULSE_SCHEDULE_ORDER
        ]
        reset_entry = self.record_table[C2_RECORD_ID_ORDER.index("reset:split_short_d1")]
        if (
            configuration["schedule_digests"]
            != tuple(entry.record_digest for entry in schedule_entries)
            or configuration["reset_digest"] != reset_entry.record_digest
        ):
            raise ValueError("C2 configuration/table digest crosslink mismatch")
        residuals = _residuals(self.residuals, final=False)
        if type(self.identity_schema_version) is not str or self.identity_schema_version != IDENTITY_SCHEMA_VERSION:
            raise ValueError("C2 delta identity schema mismatch")
        payloads = strict_json_snapshot(self.identity_payloads, path="c2_delta.identity_payloads")
        binding = strict_json_snapshot(self.identity_binding, path="c2_delta.identity_binding")
        if type(payloads) is not dict or type(binding) is not dict or tuple(payloads) != IDENTITY_MEMBERS or tuple(binding) != IDENTITY_MEMBERS:
            raise ValueError("C2 delta identity member/order mismatch")
        expected_payloads = constructed_atlas_c2_delta_identity_projection(members)
        expected_binding = canonical_identity_binding(expected_payloads)
        if not type_exact_equal(payloads, expected_payloads) or identity_binding_issues(
            binding, expected=expected_binding, identity_schema_version=self.identity_schema_version
        ) or not type_exact_equal(binding, expected_binding):
            raise ValueError("C2 delta aggregate identity mismatch")
        binding_digest = identity_binding_digest(binding)
        sections = expected_c2_section_digests(
            materialization_pin_digest=materialization.pin_digest,
            root_pin_digest=root.pin_digest,
            entries=self.record_table,
            forward_incidence=forward,
            reverse_indexes=reverse,
            field_projections=tuple(frozen_fields),
            configuration_projection=configuration,
            parent_reductions=parent_reductions,
            identity_binding_digest_value=binding_digest,
        )
        _schema(self.schema_version)
        object.__setattr__(self, "member_order", member_order)
        object.__setattr__(self, "forward_incidence", forward)
        object.__setattr__(self, "reverse_indexes", reverse)
        object.__setattr__(self, "field_projections", tuple(frozen_fields))
        object.__setattr__(self, "parent_reductions", parent_reductions)
        object.__setattr__(self, "configuration_projection", configuration)
        object.__setattr__(self, "section_digests", _freeze_json(sections))
        object.__setattr__(self, "residuals", residuals)
        object.__setattr__(self, "identity_payloads", _freeze_json(payloads))
        object.__setattr__(self, "identity_binding", _freeze_json(binding))
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        object.__setattr__(
            self,
            "delta_digest",
            _record_digest(
                "constructed_atlas_c2_delta",
                ConstructedAtlasC2Delta.digest_dict(self),
            ),
        )

    def digest_dict(self) -> dict[str, Any]:
        return {
            "delta_id": self.delta_id,
            "extension_spec_digest": self.extension_spec_digest,
            "member_order": list(self.member_order),
            "accepted_c1_materialization_pin_digest": self.accepted_c1_materialization_pin.pin_digest,
            "accepted_c1_root_pin_digest": self.accepted_c1_root_pin.pin_digest,
            "record_entry_digests": [entry.entry_digest for entry in self.record_table],
            "forward_incidence": _thaw_json(self.forward_incidence),
            "reverse_indexes": _thaw_json(self.reverse_indexes),
            "field_projections": [_thaw_json(row) for row in self.field_projections],
            "parent_reductions": list(self.parent_reductions),
            "configuration_projection": _thaw_json(self.configuration_projection),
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
            "accepted_c1_materialization_pin": _canonical_dataclass_wire(
                self.accepted_c1_materialization_pin,
                AcceptedC1MaterializationPin,
                path="c2_delta.materialization_pin",
            ),
            "accepted_c1_root_pin": _canonical_dataclass_wire(
                self.accepted_c1_root_pin,
                AcceptedC1RootPin,
                path="c2_delta.root_pin",
            ),
            "record_table": [C2RecordTableEntry.as_dict(entry) for entry in self.record_table],
            "forward_incidence": _thaw_json(self.forward_incidence),
            "reverse_indexes": _thaw_json(self.reverse_indexes),
            "field_projections": [_thaw_json(row) for row in self.field_projections],
            "parent_reductions": list(self.parent_reductions),
            "configuration_projection": _thaw_json(self.configuration_projection),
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
    def from_mapping(cls, value: Any) -> "ConstructedAtlasC2Delta":
        return constructed_atlas_c2_delta_from_mapping(value)


def _construct_delta_from_wire(wire: dict[str, Any]) -> ConstructedAtlasC2Delta:
    list_fields = ("member_order", "record_table", "field_projections", "parent_reductions")
    if any(type(wire[name]) is not list for name in list_fields):
        raise ValueError("ConstructedAtlasC2Delta list wire mismatch")
    return ConstructedAtlasC2Delta(
        delta_id=wire["delta_id"],
        extension_spec_digest=wire["extension_spec_digest"],
        member_order=tuple(wire["member_order"]),
        accepted_c1_materialization_pin=accepted_c1_materialization_pin_from_mapping(
            wire["accepted_c1_materialization_pin"]
        ),
        accepted_c1_root_pin=accepted_c1_root_pin_from_mapping(wire["accepted_c1_root_pin"]),
        record_table=tuple(c2_record_table_entry_from_mapping(item) for item in wire["record_table"]),
        forward_incidence=wire["forward_incidence"],
        reverse_indexes=wire["reverse_indexes"],
        field_projections=tuple(wire["field_projections"]),
        parent_reductions=tuple(wire["parent_reductions"]),
        configuration_projection=wire["configuration_projection"],
        residuals=wire["residuals"],
        identity_schema_version=wire["identity_schema_version"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        schema_version=wire["schema_version"],
    )


def constructed_atlas_c2_delta_from_mapping(value: Any) -> ConstructedAtlasC2Delta:
    keys = tuple(field.name for field in fields(ConstructedAtlasC2Delta))
    wire = _exact_mapping(value, keys, name="ConstructedAtlasC2Delta")
    result = _construct_delta_from_wire(wire)
    if not type_exact_equal(ConstructedAtlasC2Delta.as_dict(result), wire):
        raise ValueError("ConstructedAtlasC2Delta digest/wire mismatch")
    return result


def seal_constructed_atlas_c2_delta(value: Any) -> ConstructedAtlasC2Delta:
    keys = tuple(field.name for field in fields(ConstructedAtlasC2Delta))
    wire = _exact_mapping(value, keys, name="ConstructedAtlasC2Delta draft")
    if wire["delta_digest"] != _ZERO_DIGEST or wire["identity_binding_digest"] != _ZERO_DIGEST:
        raise ValueError("C2 delta sealer refuses caller-authored nonzero root digests")
    sections = wire["section_digests"]
    if (
        type(sections) is not dict
        or tuple(sections) != C2_SECTION_KEYS
        or any(value != _ZERO_DIGEST for value in sections.values())
    ):
        raise ValueError("C2 delta sealer requires zero section-digest placeholders")
    return _construct_delta_from_wire(wire)


def load_constructed_atlas_c2_delta(
    value: Any,
) -> ConstructedAtlasC2Delta | ConstructedAtlasC2Refusal:
    try:
        if type(value) is ConstructedAtlasC2Delta:
            return constructed_atlas_c2_delta_from_mapping(
                ConstructedAtlasC2Delta.as_dict(value)
            )
        return constructed_atlas_c2_delta_from_mapping(value)
    except (
        TypeError,
        ValueError,
        KeyError,
        IndexError,
        AttributeError,
        OverflowError,
    ) as exc:
        text = str(exc).lower()
        if "identity" in text:
            reason = "identity_mismatch"
        elif "pin" in text:
            reason = "parent_pin_mismatch"
        elif "future" in text:
            reason = "future_mismatch"
        elif "configuration" in text or "pulse" in text or "schedule" in text:
            reason = "configuration_mismatch"
        elif "trajectory" in text:
            reason = "trajectory_mismatch"
        elif "incidence" in text or "reverse" in text:
            reason = "incidence_mismatch"
        elif "field projection" in text:
            reason = "field_projection_mismatch"
        elif "order" in text:
            reason = "record_order_mismatch"
        elif "digest" in text:
            reason = "record_digest_mismatch"
        elif "record" in text or "table" in text:
            reason = "record_table_mismatch"
        else:
            reason = "schema_mismatch"
        return c2_refusal(reason, "load_delta", {"error": type(exc).__name__})


def validate_constructed_atlas_c2_delta(
    delta: Any,
    *,
    expected_delta_digest: str | None = None,
) -> tuple[str, ...]:
    issues: list[str] = []
    if type(delta) is not ConstructedAtlasC2Delta:
        return ("CONSTRUCTED_ATLAS_C2_DELTA_TYPE",)
    try:
        canonical = constructed_atlas_c2_delta_from_mapping(
            ConstructedAtlasC2Delta.as_dict(delta)
        )
    except (
        TypeError,
        ValueError,
        KeyError,
        IndexError,
        AttributeError,
        OverflowError,
    ):
        return ("CONSTRUCTED_ATLAS_C2_DELTA_REPLAY",)
    if expected_delta_digest is not None:
        if type(expected_delta_digest) is not str or HASH_RE.fullmatch(expected_delta_digest) is None:
            issues.append("EXPECTED_DELTA_DIGEST")
        elif delta.delta_digest != expected_delta_digest:
            issues.append("DELTA_DIGEST")
    if delta.delta_digest != _record_digest(
        "constructed_atlas_c2_delta",
        ConstructedAtlasC2Delta.digest_dict(delta),
    ):
        issues.append("DELTA_DIGEST")
    if canonical.delta_digest != delta.delta_digest:
        issues.append("DELTA_REPLAY")
    if tuple(delta.member_order) != C2_MEMBER_ORDER:
        issues.append("MEMBER_ORDER")
    if tuple(entry.record_id for entry in delta.record_table) != C2_RECORD_ID_ORDER:
        issues.append("RECORD_ORDER")
    if tuple(entry.record_type for entry in delta.record_table) != C2_RECORD_TYPE_ORDER:
        issues.append("RECORD_TYPE_ORDER")
    if tuple(delta.section_digests) != C2_SECTION_KEYS:
        issues.append("SECTION_ORDER")
    if tuple(delta.residuals) != C2_RESIDUAL_KEYS:
        issues.append("RESIDUAL_ORDER")
    if delta.identity_schema_version != IDENTITY_SCHEMA_VERSION:
        issues.append("IDENTITY_SCHEMA_VERSION")
    if delta.identity_binding_digest != identity_binding_digest(delta.identity_binding):
        issues.append("IDENTITY_BINDING_DIGEST")
    return tuple(dict.fromkeys(issues))


@dataclass(frozen=True)
class C2ToC1ReductionRecord:
    """Frozen P8-C reduction wire; acceptance remains proof-aware and external."""

    reduction_id: str
    reduction_name: str
    c2_delta_digest: str
    parent_c1_delta_digest: str
    accepted_c1_root_pin_digest: str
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
    schema_version: int
    reduction_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if self.reduction_id != C2_TO_C1_REDUCTION_ID:
            raise ValueError("C2-to-C1 reduction identifier mismatch")
        if self.reduction_name != TEMPORAL_CONTROL_REDUCTION:
            raise ValueError("C2-to-C1 reduction name mismatch")
        _hex("c2_to_c1.c2_delta_digest", self.c2_delta_digest)
        if (
            self.parent_c1_delta_digest != ACCEPTED_C1_DELTA_DIGEST
            or self.retained_parent_delta_digest != ACCEPTED_C1_DELTA_DIGEST
        ):
            raise ValueError("C2-to-C1 retained parent delta mismatch")
        if self.accepted_c1_root_pin_digest != ACCEPTED_C1_ROOT_PIN_DIGEST:
            raise ValueError("C2-to-C1 accepted root pin mismatch")
        children = _strings("c2_to_c1.child_member_order", self.child_member_order)
        parents = _strings("c2_to_c1.parent_member_order", self.parent_member_order)
        if children != C2_MEMBER_ORDER or parents != C2_PARENT_MEMBER_ORDER:
            raise ValueError("C2-to-C1 member roster mismatch")
        mapping = _strict_mapping(
            self.child_to_parent_mapping,
            C2_MEMBER_ORDER,
            name="c2_to_c1.child_to_parent_mapping",
        )
        if not type_exact_equal(_thaw_json(mapping), C2_CHILD_TO_PARENT):
            raise ValueError("C2-to-C1 child mapping mismatch")
        member_reductions = _digests(
            "c2_to_c1.member_reduction_digests",
            self.member_reduction_digests,
            unique=True,
        )
        if len(member_reductions) != len(C2_MEMBER_ORDER):
            raise ValueError("C2-to-C1 member reduction roster mismatch")
        removed = _strings("c2_to_c1.removed_record_ids", self.removed_record_ids)
        if removed != C2_RECORD_ID_ORDER:
            raise ValueError("C2-to-C1 removed record roster mismatch")
        payloads, binding, binding_digest = _identity(
            self.identity_payloads,
            self.identity_binding,
            identity_schema_version=self.identity_schema_version,
            path="c2_to_c1",
        )
        _schema(self.schema_version)
        object.__setattr__(self, "child_member_order", children)
        object.__setattr__(self, "parent_member_order", parents)
        object.__setattr__(self, "child_to_parent_mapping", mapping)
        object.__setattr__(self, "member_reduction_digests", member_reductions)
        object.__setattr__(self, "removed_record_ids", removed)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        object.__setattr__(
            self,
            "reduction_digest",
            _record_digest(
                "c2_to_c1_reduction_record",
                C2ToC1ReductionRecord.semantic_dict(self),
            ),
        )

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "reduction_id": self.reduction_id,
            "reduction_name": self.reduction_name,
            "c2_delta_digest": self.c2_delta_digest,
            "parent_c1_delta_digest": self.parent_c1_delta_digest,
            "accepted_c1_root_pin_digest": self.accepted_c1_root_pin_digest,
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
        return {
            **C2ToC1ReductionRecord.semantic_dict(self),
            "reduction_digest": self.reduction_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "C2ToC1ReductionRecord":
        return c2_to_c1_reduction_record_from_mapping(value)


def _construct_c2_to_c1_reduction_record_from_wire(
    wire: dict[str, Any],
) -> C2ToC1ReductionRecord:
    for name in (
        "child_member_order",
        "parent_member_order",
        "member_reduction_digests",
        "removed_record_ids",
    ):
        if type(wire[name]) is not list:
            raise ValueError(f"C2ToC1ReductionRecord {name} wire mismatch")
    return C2ToC1ReductionRecord(
        reduction_id=wire["reduction_id"],
        reduction_name=wire["reduction_name"],
        c2_delta_digest=wire["c2_delta_digest"],
        parent_c1_delta_digest=wire["parent_c1_delta_digest"],
        accepted_c1_root_pin_digest=wire["accepted_c1_root_pin_digest"],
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


def c2_to_c1_reduction_record_from_mapping(value: Any) -> C2ToC1ReductionRecord:
    keys = tuple(field.name for field in fields(C2ToC1ReductionRecord))
    wire = _exact_mapping(value, keys, name="C2ToC1ReductionRecord")
    record = _construct_c2_to_c1_reduction_record_from_wire(wire)
    if not type_exact_equal(C2ToC1ReductionRecord.as_dict(record), wire):
        raise ValueError("C2ToC1ReductionRecord digest/wire mismatch")
    return record


def seal_c2_to_c1_reduction_record(value: Any) -> C2ToC1ReductionRecord:
    keys = tuple(field.name for field in fields(C2ToC1ReductionRecord))
    wire = _exact_mapping(value, keys, name="C2ToC1ReductionRecord draft")
    if (
        wire["identity_binding_digest"] != _ZERO_DIGEST
        or wire["reduction_digest"] != _ZERO_DIGEST
    ):
        raise ValueError("C2-to-C1 sealer refuses caller-authored nonzero root digests")
    return _construct_c2_to_c1_reduction_record_from_wire(wire)


_C2_RECOVERY_KEYS = (
    "reduction_name",
    "path_a_digest",
    "path_b_digest",
    "parent_digest",
    "a_b_mapping_equal",
    "a_parent_mapping_equal",
    "b_parent_mapping_equal",
    "a_b_digest_equal",
    "a_parent_digest_equal",
    "b_parent_digest_equal",
    "a_b_detached",
    "a_parent_detached",
    "b_parent_detached",
)


def _c2_recovery_record(value: Any) -> Mapping[str, Any]:
    recovery = _strict_mapping(value, _C2_RECOVERY_KEYS, name="c2_certificate.recovery")
    if recovery["reduction_name"] != TEMPORAL_CONTROL_REDUCTION:
        raise ValueError("C2 certificate recovery name mismatch")
    if any(
        recovery[key] != ACCEPTED_C1_CERTIFICATE_DIGEST
        for key in ("path_a_digest", "path_b_digest", "parent_digest")
    ):
        raise ValueError("C2 certificate recovered parent digest mismatch")
    if any(type(recovery[key]) is not bool or recovery[key] is not True for key in _C2_RECOVERY_KEYS[4:]):
        raise ValueError("C2 certificate recovery equality/detachment mismatch")
    return recovery


def constructed_atlas_c2_identity_projection(
    parent_c1: ConstructedAtlasC1Certificate,
    delta: ConstructedAtlasC2Delta,
) -> dict[str, Any]:
    """Project parent and delta identity; this is not proof-aware acceptance."""

    if type(parent_c1) is not ConstructedAtlasC1Certificate:
        raise ValueError("C2 identity projection parent type mismatch")
    if type(delta) is not ConstructedAtlasC2Delta:
        raise ValueError("C2 identity projection delta type mismatch")
    if parent_c1.certificate_digest != ACCEPTED_C1_CERTIFICATE_DIGEST:
        raise ValueError("C2 identity projection parent digest mismatch")
    return strict_json_snapshot(
        {
            coordinate: {
                "scope": "constructed_c2_parent_delta_identity_projection",
                "parent_c1": {
                    "payload": _thaw_json(parent_c1.identity_payloads[coordinate]),
                    "binding": _thaw_json(parent_c1.identity_binding[coordinate]),
                },
                "c2_delta": {
                    "payload": _thaw_json(delta.identity_payloads[coordinate]),
                    "binding": _thaw_json(delta.identity_binding[coordinate]),
                },
            }
            for coordinate in IDENTITY_MEMBERS
        },
        path="c2_certificate.identity_projection",
    )


@dataclass(frozen=True)
class ConstructedAtlasC2Certificate:
    """Frozen C2 certificate wire; P8-C owns proof-aware admission."""

    certificate_id: str
    parent_c1: ConstructedAtlasC1Certificate
    parent_c1_digest: str = field(init=False)
    delta: ConstructedAtlasC2Delta
    delta_digest: str = field(init=False)
    recovery: Mapping[str, Any]
    residuals: Mapping[str, Any]
    identity_schema_version: str
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_binding_digest: str = field(init=False)
    schema_version: int
    certificate_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if self.certificate_id != CONSTRUCTED_ATLAS_C2_CERTIFICATE_ID:
            raise ValueError("C2 certificate identifier mismatch")
        if type(self.parent_c1) is not ConstructedAtlasC1Certificate:
            raise ValueError("C2 certificate parent type mismatch")
        if self.parent_c1.certificate_digest != ACCEPTED_C1_CERTIFICATE_DIGEST:
            raise ValueError("C2 certificate accepted parent digest mismatch")
        if type(self.delta) is not ConstructedAtlasC2Delta:
            raise ValueError("C2 certificate delta type mismatch")
        recovery = _c2_recovery_record(self.recovery)
        residuals = _residuals(self.residuals, final=True)
        if any(
            not type_exact_equal(residuals[key], self.delta.residuals[key])
            for key in C2_RESIDUAL_KEYS
            if key != "r_parent"
        ):
            raise ValueError("C2 certificate final/delta residual mismatch")
        expected_payloads = constructed_atlas_c2_identity_projection(
            self.parent_c1, self.delta
        )
        payloads, binding, binding_digest = _canonical_identity(
            self.identity_payloads,
            self.identity_binding,
            identity_schema_version=self.identity_schema_version,
            path="c2_certificate",
        )
        if not type_exact_equal(_thaw_json(payloads), expected_payloads):
            raise ValueError("C2 certificate parent/delta identity projection mismatch")
        _schema(self.schema_version)
        object.__setattr__(self, "parent_c1_digest", self.parent_c1.certificate_digest)
        object.__setattr__(self, "delta_digest", self.delta.delta_digest)
        object.__setattr__(self, "recovery", recovery)
        object.__setattr__(self, "residuals", residuals)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        object.__setattr__(
            self,
            "certificate_digest",
            _record_digest(
                "constructed_atlas_c2_certificate",
                ConstructedAtlasC2Certificate.digest_dict(self),
            ),
        )

    def digest_dict(self) -> dict[str, Any]:
        return {
            "certificate_id": self.certificate_id,
            "parent_c1_digest": self.parent_c1_digest,
            "delta_digest": self.delta_digest,
            "recovery_digest": _record_digest(
                "constructed_atlas_c2_recovery", self.recovery
            ),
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
            "parent_c1": ConstructedAtlasC1Certificate.as_dict(self.parent_c1),
            "parent_c1_digest": self.parent_c1_digest,
            "delta": ConstructedAtlasC2Delta.as_dict(self.delta),
            "delta_digest": self.delta_digest,
            "recovery": _thaw_json(self.recovery),
            "residuals": _thaw_json(self.residuals),
            "identity_schema_version": self.identity_schema_version,
            "identity_payloads": _thaw_json(self.identity_payloads),
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_binding_digest": self.identity_binding_digest,
            "schema_version": self.schema_version,
            "certificate_digest": self.certificate_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasC2Certificate":
        return constructed_atlas_c2_certificate_from_mapping(value)


def _construct_atlas_c2_certificate_from_wire(
    wire: dict[str, Any],
) -> ConstructedAtlasC2Certificate:
    return ConstructedAtlasC2Certificate(
        certificate_id=wire["certificate_id"],
        parent_c1=constructed_atlas_c1_certificate_from_mapping(wire["parent_c1"]),
        delta=constructed_atlas_c2_delta_from_mapping(wire["delta"]),
        recovery=wire["recovery"],
        residuals=wire["residuals"],
        identity_schema_version=wire["identity_schema_version"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        schema_version=wire["schema_version"],
    )


def constructed_atlas_c2_certificate_from_mapping(
    value: Any,
) -> ConstructedAtlasC2Certificate:
    keys = tuple(field.name for field in fields(ConstructedAtlasC2Certificate))
    wire = _exact_mapping(value, keys, name="ConstructedAtlasC2Certificate")
    record = _construct_atlas_c2_certificate_from_wire(wire)
    if not type_exact_equal(ConstructedAtlasC2Certificate.as_dict(record), wire):
        raise ValueError("ConstructedAtlasC2Certificate digest/wire mismatch")
    return record


def seal_constructed_atlas_c2_certificate(
    value: Any,
) -> ConstructedAtlasC2Certificate:
    keys = tuple(field.name for field in fields(ConstructedAtlasC2Certificate))
    wire = _exact_mapping(value, keys, name="ConstructedAtlasC2Certificate draft")
    if any(
        wire[key] != _ZERO_DIGEST
        for key in (
            "parent_c1_digest",
            "delta_digest",
            "identity_binding_digest",
            "certificate_digest",
        )
    ):
        raise ValueError("C2 certificate sealer refuses caller-authored nonzero root digests")
    return _construct_atlas_c2_certificate_from_wire(wire)

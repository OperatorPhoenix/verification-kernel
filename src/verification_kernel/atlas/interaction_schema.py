"""Strict wires for the finite constructed ``C0 -> C1`` interaction lift.

The records in this module are deliberately tape-only.  They retain exact
already-read arrays, canonical identity bindings, typed C0 pins, and a single
digest-addressed C1 record table.  They never accept a model, backend, forward
callable, callback, RNG, or gate-side truth object.

Every array wire binds dtype, shape, C order, values, and bytes.  The byte
descriptor is authoritative, so signed zero and row order survive replay.
Every record digest is produced by :func:`protocol.manifest.manifest_digest`
from owned fields and ordered child digests; nested child wires are carried
only by the top-level self-contained table/certificate wire and never enter a
parent record's digest payload.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, field
import math
import re
from typing import Any, Mapping

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..policy.boundary import PolicyBoundaryCertificate, policy_boundary_from_mapping
from ..policy.schema import (
    _freeze_json,
    _thaw_json,
    array_from_wire,
    strict_json_snapshot,
    type_exact_equal,
)
from ..protocol.manifest import HASH_RE, manifest_digest
from ..sufficiency.state_fiber import validate_score_fiber_certificate
from ..terminal.schema import (
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)
from .schema import ConstructedAtlasCertificate, constructed_atlas_certificate_from_mapping


CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION = 1
MECHANISM_INTERACTION_SCHEMA_VERSION = 1
CONSTRUCTED_CLASS_EXTENSION_SCHEMA_VERSION = 1

CORNER_ORDER = ("00", "10", "01", "11")
CONTROL_ORDER = ("read", "write")
C1_MEMBER_ORDER = ("F1.low", "F1.high", "F2.low", "F2.high")
MECHANISM_INTERACTION_AXIS = "mechanism_interaction"
DISABLE_WRITE_REDUCTION = "disable_write_to_m10"
C0_PARENT_OCCURRENCE_ORDER = (
    "future.greedy.memory.row0",
    "future.greedy.memory.row4",
)

C0_PIN_RECORD_TYPES = (
    "ConstructedAtlasC0Occurrence",
    "FiniteTerminalCertificate",
    "TerminalPolicyJoinCertificate",
    "ConstructedFutureQuotientCertificate",
    "ConstructedBoundaryInputPopulation",
    "PolicyBoundaryCertificate",
    "PolicyCycleObstructionCertificate",
)

C0_ROOT_RECORD_TYPE_ORDER = (
    "FiniteTerminalCertificate",
    "FiniteTerminalCertificate",
    "TerminalPolicyJoinCertificate",
    "TerminalPolicyJoinCertificate",
    "ConstructedFutureQuotientCertificate",
    "ConstructedFutureQuotientCertificate",
    "ConstructedBoundaryInputPopulation",
    *(("PolicyBoundaryCertificate",) * 16),
    "PolicyCycleObstructionCertificate",
    "PolicyCycleObstructionCertificate",
    "PolicyCycleObstructionCertificate",
)

C0_ROOT_PIN_ID_ORDER = (
    "fp11.network.single_channel",
    "fp11.network.two_channel",
    "fp11.network.single_channel.join",
    "fp11.network.two_channel.join",
    "future.greedy.memory",
    "future.sampled.uniform",
    "c0.boundary.inputs",
    *(f"future.greedy.memory.row{index}" for index in range(8)),
    *(f"future.sampled.uniform.row{index}" for index in range(8)),
    "nonzero",
    "cyclic_zero",
    "acyclic",
)

C0_PIN_ID_ORDER = (*C0_PARENT_OCCURRENCE_ORDER, *C0_ROOT_PIN_ID_ORDER)
C0_PIN_KIND_ORDER = ("ROW", "ROW", *("ROOT" for _ in C0_ROOT_PIN_ID_ORDER))
C0_PIN_RECORD_TYPE_ORDER = (
    "ConstructedAtlasC0Occurrence",
    "ConstructedAtlasC0Occurrence",
    *C0_ROOT_RECORD_TYPE_ORDER,
)

C1_RECORD_ID_ORDER = (
    "extension:C0_to_C1",
    "mechanism_spec:shared.score_carrier",
    *(
        f"corner:{member_id}:{corner_label}"
        for member_id in C1_MEMBER_ORDER
        for corner_label in CORNER_ORDER
    ),
    *(f"future:{member_id}" for member_id in C1_MEMBER_ORDER),
    *(f"boundary:{member_id}" for member_id in C1_MEMBER_ORDER),
    "score_fiber:C1.full_on",
    *(f"interaction:{member_id}" for member_id in C1_MEMBER_ORDER),
    *(f"member:{member_id}" for member_id in C1_MEMBER_ORDER),
)

C1_RECORD_TYPE_ORDER = (
    "ConstructedClassExtensionSpec",
    "MechanismInteractionSpec",
    *("MechanismCornerRecord" for _ in range(len(C1_MEMBER_ORDER) * len(CORNER_ORDER))),
    *("ConstructedC1FutureRecord" for _ in C1_MEMBER_ORDER),
    *("PolicyBoundaryCertificate" for _ in C1_MEMBER_ORDER),
    "ScoreFiberCertificate",
    *("MechanismInteractionCertificate" for _ in C1_MEMBER_ORDER),
    *("ConstructedAtlasC1Member" for _ in C1_MEMBER_ORDER),
)

_MEMBER_PARENT_OCCURRENCE = {
    "F1.low": "future.greedy.memory.row0",
    "F1.high": "future.greedy.memory.row4",
    "F2.low": "future.greedy.memory.row0",
    "F2.high": "future.greedy.memory.row4",
}

_MEMBER_FAMILY = {
    "F1.low": "F1",
    "F1.high": "F1",
    "F2.low": "F2",
    "F2.high": "F2",
}

_FROZEN_CORNER_ROWS = {
    "F1.low": ((0.5, 0.0), (1.0, 0.0), (2.5, 0.0), (5.0, 0.0)),
    "F1.high": ((2.0, 0.0), (4.0, 0.0), (2.5, 0.0), (5.0, 0.0)),
    "F2.low": ((0.5, 0.0), (1.0, 0.0), (3.0, 0.5), (6.0, 1.0)),
    "F2.high": ((2.0, 0.0), (4.0, 0.0), (3.0, 0.5), (6.0, 1.0)),
}
_FROZEN_DETERMINANTS = {
    "F1.low": 0.0,
    "F1.high": 0.0,
    "F2.low": 1.0,
    "F2.high": 4.0,
}

C1_FIELD_PROJECTION_KEYS = (
    "terminal_projection_digest",
    "program_digest",
    "processor_digest",
    "selector_digest",
    "selected_event_id",
    "transition_digest",
    "guard_digest",
    "append_digest",
    "pre_state_digest",
    "post_state_digest",
    "physical_reachability_digest",
    "policy_reachability_digest",
    "physical_cost_digest",
    "policy_cost_digest",
    "boundary_owner_event_ids",
    "boundary_selected_event_id",
    "declared_future_digest",
    "future_fiber_certificate_digest",
)

DELTA_RESIDUAL_KEYS = (
    "r_125",
    "r_conditional_graft",
    "r_126",
    "r_769",
    "r_identity",
    "r_parent",
    "r_native",
    "r_policy",
    "r_future",
)

DELTA_SECTION_KEYS = (
    "c0_pins",
    "records",
    "incidence",
    "fields",
    "mechanism_fiber",
    "identity",
)

TABLE_RECORD_TYPES = (
    "ConstructedClassExtensionSpec",
    "MechanismInteractionSpec",
    "MechanismCornerRecord",
    "MechanismInteractionCertificate",
    "ConstructedC1FutureRecord",
    "PolicyBoundaryCertificate",
    "ScoreFiberCertificate",
    "ConstructedAtlasC1Member",
)

_TABLE_DIGEST_FIELDS = {
    "ConstructedClassExtensionSpec": "spec_digest",
    "MechanismInteractionSpec": "spec_digest",
    "MechanismCornerRecord": "record_digest",
    "MechanismInteractionCertificate": "certificate_digest",
    "ConstructedC1FutureRecord": "record_digest",
    "PolicyBoundaryCertificate": "certificate_digest",
    "ScoreFiberCertificate": "certificate_digest",
    "ConstructedAtlasC1Member": "member_digest",
}

_CORNER_CONTROLS = {
    "00": (False, False),
    "10": (True, False),
    "01": (False, True),
    "11": (True, True),
}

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
    "cyclic_record",
    "corner_mismatch",
    "interaction_mismatch",
    "policy_mismatch",
    "future_mismatch",
    "reduction_mismatch",
    "parent_recovery_mismatch",
    "detachment_mismatch",
})

__all__ = [
    "CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION",
    "MECHANISM_INTERACTION_SCHEMA_VERSION",
    "CONSTRUCTED_CLASS_EXTENSION_SCHEMA_VERSION",
    "CORNER_ORDER",
    "CONTROL_ORDER",
    "C1_MEMBER_ORDER",
    "MECHANISM_INTERACTION_AXIS",
    "DISABLE_WRITE_REDUCTION",
    "C0_PARENT_OCCURRENCE_ORDER",
    "C0_PIN_RECORD_TYPES",
    "C0_ROOT_RECORD_TYPE_ORDER",
    "C0_ROOT_PIN_ID_ORDER",
    "C0_PIN_ID_ORDER",
    "C0_PIN_KIND_ORDER",
    "C0_PIN_RECORD_TYPE_ORDER",
    "C1_RECORD_ID_ORDER",
    "C1_RECORD_TYPE_ORDER",
    "C1_FIELD_PROJECTION_KEYS",
    "ConstructedAtlasC0Pin",
    "ConstructedClassExtensionSpec",
    "MechanismInteractionSpec",
    "MechanismCornerRecord",
    "MechanismInteractionCertificate",
    "MechanismInteractionRefusal",
    "ConstructedC1FutureRecord",
    "ConstructedAtlasC1Member",
    "C1RecordTableEntry",
    "ConstructedAtlasC1Delta",
    "ConstructedAtlasC1Certificate",
    "ConstructedAtlasC1Refusal",
    "constructed_atlas_c0_pin_from_mapping",
    "constructed_class_extension_spec_from_mapping",
    "mechanism_interaction_spec_from_mapping",
    "mechanism_corner_record_from_mapping",
    "mechanism_interaction_certificate_from_mapping",
    "mechanism_interaction_refusal_from_mapping",
    "constructed_c1_future_record_from_mapping",
    "constructed_atlas_c1_member_from_mapping",
    "c1_record_table_entry_from_mapping",
    "constructed_atlas_c1_delta_from_mapping",
    "constructed_atlas_c1_certificate_from_mapping",
    "constructed_atlas_c1_refusal_from_mapping",
    "constructed_c1_terminal_projection_digest",
    "constructed_atlas_c1_delta_identity_projection",
    "constructed_atlas_c1_identity_projection",
    "validate_constructed_atlas_c1_delta",
    "validate_constructed_atlas_c1_certificate",
]


def _hex(value: Any) -> bool:
    return type(value) is str and HASH_RE.fullmatch(value) is not None


def _identifier(name: str, value: Any) -> str:
    if type(value) is not str or not value or value.strip() != value:
        raise ValueError(f"{name} requires a nonempty canonical built-in string")
    return value


def _string_tuple(
    name: str,
    value: Any,
    *,
    nonempty: bool = True,
    unique: bool = True,
) -> tuple[str, ...]:
    if (
        type(value) is not tuple
        or (nonempty and not value)
        or any(type(item) is not str or not item or item.strip() != item for item in value)
        or (unique and len(set(value)) != len(value))
    ):
        raise ValueError(f"{name} requires an exact canonical string tuple")
    return tuple(value)


def _digest_tuple(name: str, value: Any, *, nonempty: bool = True) -> tuple[str, ...]:
    result = _string_tuple(name, value, nonempty=nonempty)
    if any(not _hex(item) for item in result):
        raise ValueError(f"{name} requires canonical sha256 digests")
    return result


def _finite_float(name: str, value: Any) -> float:
    if type(value) is not float or not math.isfinite(value):
        raise ValueError(f"{name} requires a finite built-in float")
    return value


def _strict_dict(name: str, value: Any) -> dict[str, Any]:
    if type(value) is not dict or any(type(key) is not str for key in value):
        raise ValueError(f"{name} requires an exact string-keyed built-in dict")
    return strict_json_snapshot(value, path=name)


def _contains_numerical_leaf(value: Any) -> bool:
    if type(value) in (int, float):
        return True
    if isinstance(value, Mapping):
        return any(_contains_numerical_leaf(item) for item in value.values())
    if type(value) in (list, tuple):
        return any(_contains_numerical_leaf(item) for item in value)
    return False


def _refusal_identity(
    *,
    identity_status: Any,
    attempted_identity_binding: Any,
    validated_identity_binding: Any,
    identity_schema_version: Any,
    path: str,
) -> tuple[Mapping[str, Any] | None, Mapping[str, Any] | None]:
    if (
        type(identity_schema_version) is not str
        or identity_schema_version != IDENTITY_SCHEMA_VERSION
        or type(identity_status) is not str
        or identity_status not in {"UNBOUND", "BOUND"}
    ):
        raise ValueError(f"{path} identity status/schema mismatch")
    attempted: Mapping[str, Any] | None = None
    validated: Mapping[str, Any] | None = None
    if identity_status == "UNBOUND":
        if validated_identity_binding is not None:
            raise ValueError(f"{path} unbound refusal cannot carry validated identity")
        if attempted_identity_binding is not None:
            wire = _strict_dict(
                f"{path}.attempted_identity_binding", attempted_identity_binding
            )
            if (
                tuple(wire) != IDENTITY_MEMBERS
                or _contains_numerical_leaf(wire)
                or identity_binding_issues(
                    wire, identity_schema_version=identity_schema_version
                )
            ):
                raise ValueError(f"{path} attempted identity mismatch")
            attempted = _freeze_json(wire)
    else:
        if attempted_identity_binding is not None or type(validated_identity_binding) is not dict:
            raise ValueError(f"{path} bound refusal requires only validated identity")
        wire = _strict_dict(
            f"{path}.validated_identity_binding", validated_identity_binding
        )
        if tuple(wire) != IDENTITY_MEMBERS or identity_binding_issues(
            wire, identity_schema_version=identity_schema_version
        ):
            raise ValueError(f"{path} validated identity mismatch")
        validated = _freeze_json(wire)
    return attempted, validated


def _exact_mapping(value: Any, keys: tuple[str, ...], *, name: str) -> dict[str, Any]:
    if type(value) is not dict or tuple(value) != keys:
        raise ValueError(f"{name} exact field/order mismatch")
    return deepcopy(value)


def _digest(tag: str, payload: Mapping[str, Any]) -> str:
    return manifest_digest({
        "schema_version": CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION,
        tag: deepcopy(dict(payload)),
    })


def _snapshot_fp64_vector(name: str, value: Any, *, width: int | None = None) -> np.ndarray:
    if type(value) is not np.ndarray:
        raise ValueError(f"{name} requires an exact numpy.ndarray")
    if value.dtype != np.dtype(np.float64) or value.ndim != 1 or value.size == 0:
        raise ValueError(f"{name} requires a nonempty rank-one native float64 array")
    if width is not None and value.shape != (width,):
        raise ValueError(f"{name} width mismatch")
    if not value.flags.c_contiguous or not bool(np.all(np.isfinite(value))):
        raise ValueError(f"{name} requires finite C-contiguous storage")
    copied = np.array(value, dtype=np.float64, order="C", copy=True)
    return np.frombuffer(copied.tobytes(order="C"), dtype=np.float64).reshape(
        copied.shape, order="C"
    )


def _array_wire(value: np.ndarray) -> dict[str, Any]:
    array = _snapshot_fp64_vector("array", value)
    return {
        "dtype": array.dtype.str,
        "shape": [int(size) for size in array.shape],
        "order": "C",
        "bytes": array.tobytes(order="C").hex(),
        "values": array.tolist(),
    }


def _array_from_wire(value: Any, *, name: str, width: int | None = None) -> np.ndarray:
    keys = ("dtype", "shape", "order", "bytes", "values")
    wire = _exact_mapping(value, keys, name=name)
    if wire["dtype"] != np.dtype(np.float64).str:
        raise ValueError(f"{name} dtype mismatch")
    if (
        type(wire["shape"]) is not list
        or len(wire["shape"]) != 1
        or type(wire["shape"][0]) is not int
        or wire["shape"][0] <= 0
        or wire["order"] != "C"
        or type(wire["bytes"]) is not str
        or type(wire["values"]) is not list
    ):
        raise ValueError(f"{name} descriptor mismatch")
    try:
        raw = bytes.fromhex(wire["bytes"])
        array = np.frombuffer(raw, dtype=np.float64).copy().reshape(
            tuple(wire["shape"]), order="C"
        )
    except (TypeError, ValueError) as exc:
        raise ValueError(f"{name} bytes cannot be reconstructed") from exc
    frozen = _snapshot_fp64_vector(name, array, width=width)
    if not type_exact_equal(_array_wire(frozen), wire):
        raise ValueError(f"{name} values/bytes mismatch")
    return frozen


def _array_payload(value: np.ndarray) -> dict[str, Any]:
    """Return only the exact descriptor used inside a record digest."""
    wire = _array_wire(value)
    return {key: wire[key] for key in ("dtype", "shape", "order", "bytes")}


def _identity(
    payloads_value: Any,
    binding_value: Any,
    *,
    path: str,
    identity_schema_version: Any,
) -> tuple[Mapping[str, Any], Mapping[str, Any]]:
    if (
        type(identity_schema_version) is not str
        or identity_schema_version != IDENTITY_SCHEMA_VERSION
    ):
        raise ValueError(f"{path} identity schema mismatch")
    payloads = _strict_dict(f"{path}.identity_payloads", payloads_value)
    binding = _strict_dict(f"{path}.identity_binding", binding_value)
    if tuple(payloads) != IDENTITY_MEMBERS or tuple(binding) != IDENTITY_MEMBERS:
        raise ValueError(f"{path} identity member/order mismatch")
    if _contains_control_state_key(payloads):
        raise ValueError(f"{path} identity payload contains controller/control state")
    canonical = canonical_identity_binding(payloads)
    if (
        identity_binding_issues(
            binding,
            expected=canonical,
            identity_schema_version=identity_schema_version,
        )
        or not type_exact_equal(binding, canonical)
    ):
        raise ValueError(f"{path} identity binding mismatch")
    return _freeze_json(payloads), _freeze_json(binding)


def _contains_control_state_key(value: Any) -> bool:
    """Controls are program/state, never a tenth FM.767 identity coordinate."""
    if type(value) is dict:
        for key, item in value.items():
            if type(key) is not str:
                return True
            snake = re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", key).lower()
            tokens = tuple(token for token in re.split(r"[^a-z0-9]+", snake) if token)
            if (
                "control" in snake
                or "controller" in snake
                or "memory" in tokens
                or key in ("read_enabled", "write_enabled")
            ):
                return True
            if _contains_control_state_key(item):
                return True
        return False
    if type(value) is list:
        return any(_contains_control_state_key(item) for item in value)
    return False


def _pin_identity(binding_value: Any, *, path: str, identity_schema_version: Any) -> Mapping[str, Any]:
    if (
        type(identity_schema_version) is not str
        or identity_schema_version != IDENTITY_SCHEMA_VERSION
        or type(binding_value) is not dict
    ):
        raise ValueError(f"{path} identity schema/wire mismatch")
    binding = _strict_dict(f"{path}.identity_binding", binding_value)
    if tuple(binding) != IDENTITY_MEMBERS or identity_binding_issues(
        binding, identity_schema_version=identity_schema_version
    ):
        raise ValueError(f"{path} identity binding mismatch")
    return _freeze_json(binding)


def _identity_fields(record: Any) -> dict[str, Any]:
    return {
        "identity_schema_version": record.identity_schema_version,
        "identity_payloads": _thaw_json(record.identity_payloads),
        "identity_binding": _thaw_json(record.identity_binding),
        "identity_binding_digest": record.identity_binding_digest,
    }


def constructed_c1_terminal_projection_digest(
    *,
    member_id: str,
    raw_score: np.ndarray,
    centered_score: np.ndarray,
    support_order: tuple[str, ...],
    selected_output: str,
) -> str:
    member = _identifier("terminal_projection.member_id", member_id)
    support = _string_tuple("terminal_projection.support_order", support_order)
    raw = _snapshot_fp64_vector("terminal_projection.raw_score", raw_score, width=len(support))
    centered = _snapshot_fp64_vector(
        "terminal_projection.centered_score", centered_score, width=len(support)
    )
    _identifier("terminal_projection.selected_output", selected_output)
    if selected_output not in support:
        raise ValueError("terminal projection selected output is outside support")
    return _digest("constructed_c1_terminal_projection", {
        "member_id": member,
        "raw_score": _array_payload(raw),
        "centered_score": _array_payload(centered),
        "support_order": list(support),
        "selected_output": selected_output,
    })


@dataclass(frozen=True)
class ConstructedAtlasC0Pin:
    """A typed digest-only C0 row or direct-root pin used by the routine C1 path."""

    pin_id: str
    pin_kind: str
    record_type: str
    record_digest: str
    parent_occurrence_id: str | None
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    pin_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _identifier("c0_pin.pin_id", self.pin_id)
        if self.pin_kind not in {"ROW", "ROOT"} or type(self.pin_kind) is not str:
            raise ValueError("C0 pin kind must be exact ROW or ROOT")
        if self.record_type not in C0_PIN_RECORD_TYPES or type(self.record_type) is not str:
            raise ValueError("C0 pin record type mismatch")
        if not _hex(self.record_digest):
            raise ValueError("C0 pin record digest mismatch")
        if self.pin_kind == "ROW":
            _identifier("c0_pin.parent_occurrence_id", self.parent_occurrence_id)
            if self.record_type != "ConstructedAtlasC0Occurrence":
                raise ValueError("C0 ROW pin type mismatch")
            if (
                self.parent_occurrence_id not in C0_PARENT_OCCURRENCE_ORDER
                or self.pin_id != self.parent_occurrence_id
            ):
                raise ValueError("C0 ROW pin id/occurrence mismatch")
        elif self.parent_occurrence_id is not None:
            raise ValueError("C0 ROOT pin cannot carry an occurrence id")
        else:
            if self.pin_id not in C0_ROOT_PIN_ID_ORDER:
                raise ValueError("C0 ROOT pin id mismatch")
            expected_type = C0_ROOT_RECORD_TYPE_ORDER[
                C0_ROOT_PIN_ID_ORDER.index(self.pin_id)
            ]
            if self.record_type != expected_type:
                raise ValueError("C0 ROOT pin id/type mismatch")
        if type(self.schema_version) is not int or self.schema_version != CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION:
            raise ValueError("C0 pin schema mismatch")
        binding = _pin_identity(
            self.identity_binding,
            path="c0_pin",
            identity_schema_version=self.identity_schema_version,
        )
        object.__setattr__(self, "identity_binding", binding)
        binding_digest = identity_binding_digest(binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        object.__setattr__(self, "pin_digest", _digest("constructed_atlas_c0_pin", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "pin_id": self.pin_id,
            "pin_kind": self.pin_kind,
            "record_type": self.record_type,
            "record_digest": self.record_digest,
            "parent_occurrence_id": self.parent_occurrence_id,
            "identity_binding": _thaw_json(self.identity_binding),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
            "identity_binding_digest": self.identity_binding_digest,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "pin_digest": self.pin_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasC0Pin":
        return constructed_atlas_c0_pin_from_mapping(value)


def constructed_atlas_c0_pin_from_mapping(value: Any) -> ConstructedAtlasC0Pin:
    keys = (
        "pin_id", "pin_kind", "record_type", "record_digest", "parent_occurrence_id",
        "identity_binding", "identity_schema_version", "schema_version",
        "identity_binding_digest", "pin_digest",
    )
    wire = _exact_mapping(value, keys, name="ConstructedAtlasC0Pin")
    record = ConstructedAtlasC0Pin(
        wire["pin_id"], wire["pin_kind"], wire["record_type"], wire["record_digest"],
        wire["parent_occurrence_id"], wire["identity_binding"],
        wire["identity_schema_version"], wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedAtlasC0Pin digest/wire mismatch")
    return record


@dataclass(frozen=True)
class ConstructedClassExtensionSpec:
    extension_id: str
    parent_class_id: str
    child_class_id: str
    axis: str
    member_order: tuple[str, ...]
    corner_order: tuple[str, ...]
    control_domain: Mapping[str, Any]
    reduction_name: str
    parent_occurrence_order: tuple[str, ...]
    parent_c0_spec_digest: str
    c0_parent_pin_digests: tuple[str, ...]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_CLASS_EXTENSION_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    spec_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _identifier("extension_id", self.extension_id)
        if self.extension_id != "constructed.class_extension.C0_to_C1.mechanism_interaction":
            raise ValueError("class extension id mismatch")
        if self.parent_class_id != "C0" or self.child_class_id != "C1":
            raise ValueError("class extension must be the exact C0 -> C1 lift")
        if self.axis != MECHANISM_INTERACTION_AXIS:
            raise ValueError("class extension axis mismatch")
        members = _string_tuple("extension.member_order", self.member_order)
        if members != C1_MEMBER_ORDER:
            raise ValueError("class extension member order mismatch")
        corners = _string_tuple("extension.corner_order", self.corner_order)
        if corners != CORNER_ORDER:
            raise ValueError("class extension corner order mismatch")
        domain = _strict_dict("extension.control_domain", self.control_domain)
        if tuple(domain) != CONTROL_ORDER or not type_exact_equal(domain, {
            "read": [False, True], "write": [False, True]
        }):
            raise ValueError("class extension control domain mismatch")
        if self.reduction_name != DISABLE_WRITE_REDUCTION:
            raise ValueError("class extension reduction mismatch")
        occurrences = _string_tuple(
            "extension.parent_occurrence_order", self.parent_occurrence_order
        )
        if occurrences != C0_PARENT_OCCURRENCE_ORDER:
            raise ValueError("class extension parent occurrence order mismatch")
        if not _hex(self.parent_c0_spec_digest):
            raise ValueError("class extension C0 spec digest mismatch")
        pins = _digest_tuple("extension.c0_parent_pin_digests", self.c0_parent_pin_digests)
        if len(pins) != len(C0_PIN_ID_ORDER):
            raise ValueError("class extension requires the exact 28 parent pins")
        if type(self.schema_version) is not int or self.schema_version != CONSTRUCTED_CLASS_EXTENSION_SCHEMA_VERSION:
            raise ValueError("class extension schema mismatch")
        payloads, binding = _identity(
            self.identity_payloads,
            self.identity_binding,
            path="class_extension",
            identity_schema_version=self.identity_schema_version,
        )
        object.__setattr__(self, "member_order", members)
        object.__setattr__(self, "corner_order", corners)
        object.__setattr__(self, "control_domain", _freeze_json(domain))
        object.__setattr__(self, "parent_occurrence_order", occurrences)
        object.__setattr__(self, "c0_parent_pin_digests", pins)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(binding))
        object.__setattr__(self, "spec_digest", _digest("constructed_class_extension_spec", self.digest_dict()))

    def digest_dict(self) -> dict[str, Any]:
        return {
            "extension_id": self.extension_id,
            "parent_class_id": self.parent_class_id,
            "child_class_id": self.child_class_id,
            "axis": self.axis,
            "member_order": list(self.member_order),
            "corner_order": list(self.corner_order),
            "control_domain": _thaw_json(self.control_domain),
            "reduction_name": self.reduction_name,
            "parent_occurrence_order": list(self.parent_occurrence_order),
            "parent_c0_spec_digest": self.parent_c0_spec_digest,
            "c0_parent_pin_digests": list(self.c0_parent_pin_digests),
            **_identity_fields(self),
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.digest_dict(), "spec_digest": self.spec_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedClassExtensionSpec":
        return constructed_class_extension_spec_from_mapping(value)


def constructed_class_extension_spec_from_mapping(value: Any) -> ConstructedClassExtensionSpec:
    keys = (
        "extension_id", "parent_class_id", "child_class_id", "axis", "member_order",
        "corner_order", "control_domain", "reduction_name", "parent_occurrence_order",
        "parent_c0_spec_digest", "c0_parent_pin_digests", "identity_schema_version", "identity_payloads",
        "identity_binding", "identity_binding_digest", "schema_version", "spec_digest",
    )
    wire = _exact_mapping(value, keys, name="ConstructedClassExtensionSpec")
    for name in ("member_order", "corner_order", "parent_occurrence_order", "c0_parent_pin_digests"):
        if type(wire[name]) is not list:
            raise ValueError(f"ConstructedClassExtensionSpec {name} wire mismatch")
    record = ConstructedClassExtensionSpec(
        extension_id=wire["extension_id"],
        parent_class_id=wire["parent_class_id"],
        child_class_id=wire["child_class_id"],
        axis=wire["axis"],
        member_order=tuple(wire["member_order"]),
        corner_order=tuple(wire["corner_order"]),
        control_domain=wire["control_domain"],
        reduction_name=wire["reduction_name"],
        parent_occurrence_order=tuple(wire["parent_occurrence_order"]),
        parent_c0_spec_digest=wire["parent_c0_spec_digest"],
        c0_parent_pin_digests=tuple(wire["c0_parent_pin_digests"]),
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedClassExtensionSpec digest/wire mismatch")
    return record


@dataclass(frozen=True)
class MechanismInteractionSpec:
    spec_id: str
    extension_spec_digest: str
    carrier_id: str
    read_mechanism_id: str
    write_mechanism_id: str
    support_order: tuple[str, ...]
    corner_order: tuple[str, ...]
    a: float
    a_r: float
    observation_rule: str
    selector_rule: str
    reduction_name: str
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = MECHANISM_INTERACTION_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    spec_digest: str = field(init=False)

    def __post_init__(self) -> None:
        for name in ("spec_id", "carrier_id", "read_mechanism_id", "write_mechanism_id"):
            _identifier(f"interaction_spec.{name}", getattr(self, name))
        if (
            self.spec_id != "mechanism.interaction.shared_score_carrier"
            or self.carrier_id != "shared.score_carrier"
            or self.read_mechanism_id != "read.gain"
            or self.write_mechanism_id != "write.graft"
        ):
            raise ValueError("interaction spec frozen mechanism/carrier mismatch")
        if not _hex(self.extension_spec_digest):
            raise ValueError("interaction spec extension digest mismatch")
        support = _string_tuple("interaction_spec.support_order", self.support_order)
        if support != ("A", "B"):
            raise ValueError("interaction spec requires the frozen (A, B) support")
        corners = _string_tuple("interaction_spec.corner_order", self.corner_order)
        if corners != CORNER_ORDER:
            raise ValueError("interaction spec corner order mismatch")
        _finite_float("interaction_spec.a", self.a)
        _finite_float("interaction_spec.a_r", self.a_r)
        if not type_exact_equal(self.a, 0.5) or not type_exact_equal(self.a_r, 1.0):
            raise ValueError("interaction spec requires the frozen dyadic read controls")
        _identifier("interaction_spec.observation_rule", self.observation_rule)
        _identifier("interaction_spec.selector_rule", self.selector_rule)
        if (
            self.observation_rule != "shared_carrier_exact_fp64"
            or self.selector_rule != "greedy_first_declared"
        ):
            raise ValueError("interaction spec observation/selector rule mismatch")
        if self.reduction_name != DISABLE_WRITE_REDUCTION:
            raise ValueError("interaction spec reduction mismatch")
        if type(self.schema_version) is not int or self.schema_version != MECHANISM_INTERACTION_SCHEMA_VERSION:
            raise ValueError("interaction spec schema mismatch")
        payloads, binding = _identity(
            self.identity_payloads,
            self.identity_binding,
            path="interaction_spec",
            identity_schema_version=self.identity_schema_version,
        )
        object.__setattr__(self, "support_order", support)
        object.__setattr__(self, "corner_order", corners)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(binding))
        object.__setattr__(self, "spec_digest", _digest("mechanism_interaction_spec", self.digest_dict()))

    def digest_dict(self) -> dict[str, Any]:
        return {
            "spec_id": self.spec_id,
            "extension_spec_digest": self.extension_spec_digest,
            "carrier_id": self.carrier_id,
            "read_mechanism_id": self.read_mechanism_id,
            "write_mechanism_id": self.write_mechanism_id,
            "support_order": list(self.support_order),
            "corner_order": list(self.corner_order),
            "a": self.a,
            "a_r": self.a_r,
            "observation_rule": self.observation_rule,
            "selector_rule": self.selector_rule,
            "reduction_name": self.reduction_name,
            **_identity_fields(self),
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.digest_dict(), "spec_digest": self.spec_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "MechanismInteractionSpec":
        return mechanism_interaction_spec_from_mapping(value)


def mechanism_interaction_spec_from_mapping(value: Any) -> MechanismInteractionSpec:
    keys = (
        "spec_id", "extension_spec_digest", "carrier_id", "read_mechanism_id",
        "write_mechanism_id", "support_order", "corner_order", "a", "a_r",
        "observation_rule", "selector_rule", "reduction_name", "identity_schema_version",
        "identity_payloads", "identity_binding", "identity_binding_digest", "schema_version",
        "spec_digest",
    )
    wire = _exact_mapping(value, keys, name="MechanismInteractionSpec")
    if type(wire["support_order"]) is not list or type(wire["corner_order"]) is not list:
        raise ValueError("MechanismInteractionSpec order wire mismatch")
    record = MechanismInteractionSpec(
        spec_id=wire["spec_id"],
        extension_spec_digest=wire["extension_spec_digest"],
        carrier_id=wire["carrier_id"],
        read_mechanism_id=wire["read_mechanism_id"],
        write_mechanism_id=wire["write_mechanism_id"],
        support_order=tuple(wire["support_order"]),
        corner_order=tuple(wire["corner_order"]),
        a=wire["a"],
        a_r=wire["a_r"],
        observation_rule=wire["observation_rule"],
        selector_rule=wire["selector_rule"],
        reduction_name=wire["reduction_name"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("MechanismInteractionSpec digest/wire mismatch")
    return record


@dataclass(frozen=True)
class MechanismCornerRecord:
    corner_id: str
    member_id: str
    corner_label: str
    control_state: Mapping[str, Any]
    carrier_row: np.ndarray
    raw_score: np.ndarray
    centered_score: np.ndarray
    support_order: tuple[str, ...]
    selected_output: str
    mechanism_spec_digest: str
    state_digest: str
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = MECHANISM_INTERACTION_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    record_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _identifier("corner.corner_id", self.corner_id)
        _identifier("corner.member_id", self.member_id)
        if self.member_id not in C1_MEMBER_ORDER:
            raise ValueError("corner member id mismatch")
        if self.corner_label not in CORNER_ORDER or type(self.corner_label) is not str:
            raise ValueError("corner label mismatch")
        if self.corner_id != f"{self.member_id}.{self.corner_label}":
            raise ValueError("corner id/member/label mismatch")
        controls = _strict_dict("corner.control_state", self.control_state)
        expected_read, expected_write = _CORNER_CONTROLS[self.corner_label]
        if tuple(controls) != ("read_enabled", "write_enabled") or not type_exact_equal(controls, {
            "read_enabled": expected_read,
            "write_enabled": expected_write,
        }):
            raise ValueError("corner control state mismatch")
        support = _string_tuple("corner.support_order", self.support_order)
        if support != ("A", "B"):
            raise ValueError("corner support order mismatch")
        width = len(support)
        carrier = _snapshot_fp64_vector("corner.carrier_row", self.carrier_row, width=width)
        raw = _snapshot_fp64_vector("corner.raw_score", self.raw_score, width=width)
        centered = _snapshot_fp64_vector("corner.centered_score", self.centered_score, width=width)
        if not _same_array_bytes(carrier, raw):
            raise ValueError("corner shared-carrier row must equal raw score byte-for-byte")
        expected_centered = np.ascontiguousarray(raw - np.mean(raw))
        if not _same_array_bytes(centered, expected_centered):
            raise ValueError("corner centered score is not the exact support mean removal")
        _identifier("corner.selected_output", self.selected_output)
        if self.selected_output not in support:
            raise ValueError("corner selector output is outside declared support")
        if self.selected_output != support[int(np.argmax(raw))]:
            raise ValueError("corner selector is not greedy first-max on the raw score")
        if not _hex(self.mechanism_spec_digest) or not _hex(self.state_digest):
            raise ValueError("corner parent digest mismatch")
        if type(self.schema_version) is not int or self.schema_version != MECHANISM_INTERACTION_SCHEMA_VERSION:
            raise ValueError("corner schema mismatch")
        payloads, binding = _identity(
            self.identity_payloads,
            self.identity_binding,
            path="mechanism_corner",
            identity_schema_version=self.identity_schema_version,
        )
        object.__setattr__(self, "control_state", _freeze_json(controls))
        object.__setattr__(self, "carrier_row", carrier)
        object.__setattr__(self, "raw_score", raw)
        object.__setattr__(self, "centered_score", centered)
        object.__setattr__(self, "support_order", support)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(binding))
        object.__setattr__(self, "record_digest", _digest("mechanism_corner_record", self.digest_dict()))

    def digest_dict(self) -> dict[str, Any]:
        return {
            "corner_id": self.corner_id,
            "member_id": self.member_id,
            "corner_label": self.corner_label,
            "control_state": _thaw_json(self.control_state),
            "carrier_row": _array_payload(self.carrier_row),
            "raw_score": _array_payload(self.raw_score),
            "centered_score": _array_payload(self.centered_score),
            "support_order": list(self.support_order),
            "selected_output": self.selected_output,
            "mechanism_spec_digest": self.mechanism_spec_digest,
            "state_digest": self.state_digest,
            **_identity_fields(self),
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        result = self.digest_dict()
        result["carrier_row"] = _array_wire(self.carrier_row)
        result["raw_score"] = _array_wire(self.raw_score)
        result["centered_score"] = _array_wire(self.centered_score)
        result["record_digest"] = self.record_digest
        return result

    @classmethod
    def from_mapping(cls, value: Any) -> "MechanismCornerRecord":
        return mechanism_corner_record_from_mapping(value)


def mechanism_corner_record_from_mapping(value: Any) -> MechanismCornerRecord:
    keys = (
        "corner_id", "member_id", "corner_label", "control_state", "carrier_row",
        "raw_score", "centered_score", "support_order", "selected_output",
        "mechanism_spec_digest", "state_digest", "identity_schema_version",
        "identity_payloads", "identity_binding", "identity_binding_digest", "schema_version",
        "record_digest",
    )
    wire = _exact_mapping(value, keys, name="MechanismCornerRecord")
    if type(wire["support_order"]) is not list:
        raise ValueError("MechanismCornerRecord support wire mismatch")
    width = len(wire["support_order"])
    record = MechanismCornerRecord(
        corner_id=wire["corner_id"],
        member_id=wire["member_id"],
        corner_label=wire["corner_label"],
        control_state=wire["control_state"],
        carrier_row=_array_from_wire(wire["carrier_row"], name="corner.carrier_row", width=width),
        raw_score=_array_from_wire(wire["raw_score"], name="corner.raw_score", width=width),
        centered_score=_array_from_wire(wire["centered_score"], name="corner.centered_score", width=width),
        support_order=tuple(wire["support_order"]),
        selected_output=wire["selected_output"],
        mechanism_spec_digest=wire["mechanism_spec_digest"],
        state_digest=wire["state_digest"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("MechanismCornerRecord digest/wire mismatch")
    return record


def _same_array_bytes(left: np.ndarray, right: np.ndarray) -> bool:
    return (
        type(left) is np.ndarray
        and type(right) is np.ndarray
        and left.dtype.str == right.dtype.str
        and left.shape == right.shape
        and left.flags.c_contiguous
        and right.flags.c_contiguous
        and left.tobytes(order="C") == right.tobytes(order="C")
    )


def _same_array_wire(left: Any, right: Any) -> bool:
    return type(left) is dict and type(right) is dict and type_exact_equal(left, right)


def _wire_fp64_vector(value: Any, *, name: str, width: int = 2) -> np.ndarray:
    return _array_from_wire(value, name=name, width=width)


def _all_exact_zero(value: Any) -> bool:
    if isinstance(value, Mapping) and type(value) is not dict:
        value = _thaw_json(value)
    if type(value) is tuple:
        value = list(value)
    if type(value) is float:
        return type_exact_equal(value, 0.0)
    if type(value) is int:
        return value == 0
    if type(value) is list:
        return bool(value) and all(_all_exact_zero(item) for item in value)
    if type(value) is dict and tuple(value) == ("__void__", "detail"):
        detail = value["detail"]
        return (
            value["__void__"] == "zero_total_variation"
            and type(detail) is dict
            and tuple(detail) == ("total", "binning")
            and detail["binning"] == "exact"
            and _all_exact_zero(detail["total"])
        )
    return False


def _max_abs(value: np.ndarray) -> float:
    return float(np.max(np.abs(value), initial=0.0))


@dataclass(frozen=True)
class MechanismInteractionCertificate:
    """Exact FM.126/FM.769 record for one independently supplied member."""

    certificate_id: str
    member_id: str
    mechanism_spec_digest: str
    corner_digests: tuple[str, ...]
    a: float
    a_r: float
    w: np.ndarray
    delta: np.ndarray
    corner_residuals_125: tuple[np.ndarray, ...]
    r_125: float
    conditional_graft_effect: np.ndarray
    expected_conditional_graft_effect: np.ndarray
    conditional_graft_residual: np.ndarray
    r_conditional_graft: float
    interaction_value: np.ndarray
    expected_interaction: np.ndarray
    residual_126: np.ndarray
    total_change: np.ndarray
    read_term: np.ndarray
    write_term: np.ndarray
    cross_term: np.ndarray
    expected_total_change: np.ndarray
    residual_769: np.ndarray
    r_126: float
    r_769: float
    determinant: float
    full_on_raw_score: np.ndarray
    full_on_centered_score: np.ndarray
    support_order: tuple[str, ...]
    selected_output: str
    parent_occurrence_id: str
    parent_row_digest: str
    reduction_corner_digest: str
    reduction_pin_digest: str
    declared_future_digest: str
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = MECHANISM_INTERACTION_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    certificate_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _identifier("interaction.certificate_id", self.certificate_id)
        _identifier("interaction.member_id", self.member_id)
        if self.member_id not in C1_MEMBER_ORDER:
            raise ValueError("interaction certificate member id mismatch")
        if self.certificate_id != f"mechanism.interaction:{self.member_id}":
            raise ValueError("interaction certificate id/member mismatch")
        if not _hex(self.mechanism_spec_digest):
            raise ValueError("interaction mechanism-spec digest mismatch")
        corner_digests = _digest_tuple("interaction.corner_digests", self.corner_digests)
        if len(corner_digests) != len(CORNER_ORDER):
            raise ValueError("interaction corner digest cardinality mismatch")
        a = _finite_float("interaction.a", self.a)
        a_r = _finite_float("interaction.a_r", self.a_r)
        if not type_exact_equal(a, 0.5) or not type_exact_equal(a_r, 1.0):
            raise ValueError("interaction certificate read-control mismatch")
        support = _string_tuple("interaction.support_order", self.support_order)
        if support != ("A", "B"):
            raise ValueError("interaction certificate support order mismatch")
        width = len(support)
        arrays: dict[str, np.ndarray] = {}
        for name in (
            "w", "delta", "conditional_graft_effect", "expected_conditional_graft_effect",
            "conditional_graft_residual", "interaction_value", "expected_interaction", "residual_126",
            "total_change", "read_term", "write_term", "cross_term",
            "expected_total_change", "residual_769", "full_on_raw_score",
            "full_on_centered_score",
        ):
            arrays[name] = _snapshot_fp64_vector(
                f"interaction.{name}", getattr(self, name), width=width
            )
        if type(self.corner_residuals_125) is not tuple or len(self.corner_residuals_125) != len(CORNER_ORDER):
            raise ValueError("FM.125 corner residual tuple mismatch")
        residuals_125 = tuple(
            _snapshot_fp64_vector(
                f"interaction.corner_residuals_125[{index}]", residual, width=width
            )
            for index, residual in enumerate(self.corner_residuals_125)
        )
        r_125 = _finite_float("interaction.r_125", self.r_125)
        if not type_exact_equal(r_125, max(_max_abs(residual) for residual in residuals_125)):
            raise ValueError("FM.125 scalar residual mismatch")
        expected_conditional = np.ascontiguousarray(a_r * arrays["delta"])
        conditional_residual = np.ascontiguousarray(
            arrays["conditional_graft_effect"]
            - arrays["expected_conditional_graft_effect"]
        )
        if not _same_array_bytes(
            arrays["expected_conditional_graft_effect"], expected_conditional
        ) or not _same_array_bytes(arrays["conditional_graft_residual"], conditional_residual):
            raise ValueError("FM.125 conditional graft effect mismatch")
        r_conditional = _finite_float(
            "interaction.r_conditional_graft", self.r_conditional_graft
        )
        if not type_exact_equal(
            r_conditional, _max_abs(arrays["conditional_graft_residual"])
        ):
            raise ValueError("FM.125 conditional graft scalar residual mismatch")
        expected_interaction_formula = np.ascontiguousarray((a_r - a) * arrays["delta"])
        if not _same_array_bytes(arrays["expected_interaction"], expected_interaction_formula):
            raise ValueError("FM.126 expected interaction mismatch")
        expected_126 = np.ascontiguousarray(
            arrays["interaction_value"] - arrays["expected_interaction"]
        )
        expected_total = np.ascontiguousarray(
            arrays["read_term"] + arrays["write_term"] + arrays["cross_term"]
        )
        expected_769 = np.ascontiguousarray(
            arrays["total_change"] - arrays["expected_total_change"]
        )
        if not _same_array_bytes(arrays["residual_126"], expected_126):
            raise ValueError("FM.126 residual array mismatch")
        if not _same_array_bytes(arrays["expected_total_change"], expected_total):
            raise ValueError("FM.769 term decomposition mismatch")
        if (
            not _same_array_bytes(arrays["read_term"], np.ascontiguousarray((a_r - a) * arrays["w"]))
            or not _same_array_bytes(arrays["write_term"], np.ascontiguousarray(a * arrays["delta"]))
            or not _same_array_bytes(arrays["cross_term"], np.ascontiguousarray((a_r - a) * arrays["delta"]))
        ):
            raise ValueError("FM.769 owned term mismatch")
        if not _same_array_bytes(arrays["residual_769"], expected_769):
            raise ValueError("FM.769 residual array mismatch")
        r_126 = _finite_float("interaction.r_126", self.r_126)
        r_769 = _finite_float("interaction.r_769", self.r_769)
        if not type_exact_equal(r_126, _max_abs(arrays["residual_126"])):
            raise ValueError("FM.126 scalar residual mismatch")
        if not type_exact_equal(r_769, _max_abs(arrays["residual_769"])):
            raise ValueError("FM.769 scalar residual mismatch")
        _finite_float("interaction.determinant", self.determinant)
        if width != 2:
            raise ValueError("interaction determinant requires the frozen two-output support")
        expected_determinant = float(
            arrays["w"][0] * arrays["delta"][1]
            - arrays["w"][1] * arrays["delta"][0]
        )
        if not type_exact_equal(self.determinant, expected_determinant):
            raise ValueError("interaction determinant mismatch")
        _identifier("interaction.selected_output", self.selected_output)
        if self.selected_output not in support:
            raise ValueError("interaction selector output is outside declared support")
        _identifier("interaction.parent_occurrence_id", self.parent_occurrence_id)
        if self.parent_occurrence_id != _MEMBER_PARENT_OCCURRENCE[self.member_id]:
            raise ValueError("interaction certificate parent/coarsening mismatch")
        for name in (
            "parent_row_digest", "reduction_corner_digest", "reduction_pin_digest",
            "declared_future_digest",
        ):
            if not _hex(getattr(self, name)):
                raise ValueError(f"interaction {name} mismatch")
        if type(self.schema_version) is not int or self.schema_version != MECHANISM_INTERACTION_SCHEMA_VERSION:
            raise ValueError("interaction certificate schema mismatch")
        payloads, binding = _identity(
            self.identity_payloads,
            self.identity_binding,
            path="mechanism_interaction",
            identity_schema_version=self.identity_schema_version,
        )
        object.__setattr__(self, "corner_digests", corner_digests)
        object.__setattr__(self, "corner_residuals_125", residuals_125)
        object.__setattr__(self, "support_order", support)
        for name, array in arrays.items():
            object.__setattr__(self, name, array)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(binding))
        object.__setattr__(
            self,
            "certificate_digest",
            _digest("mechanism_interaction_certificate", self.digest_dict()),
        )

    def digest_dict(self) -> dict[str, Any]:
        result = {
            "certificate_id": self.certificate_id,
            "member_id": self.member_id,
            "mechanism_spec_digest": self.mechanism_spec_digest,
            "corner_digests": list(self.corner_digests),
            "a": self.a,
            "a_r": self.a_r,
            "corner_residuals_125": [
                _array_payload(residual) for residual in self.corner_residuals_125
            ],
            "r_125": self.r_125,
        }
        for name in (
            "w", "delta", "conditional_graft_effect", "expected_conditional_graft_effect",
            "conditional_graft_residual", "interaction_value", "expected_interaction", "residual_126",
            "total_change", "read_term", "write_term", "cross_term",
            "expected_total_change", "residual_769",
        ):
            result[name] = _array_payload(getattr(self, name))
        result.update({
            "r_conditional_graft": self.r_conditional_graft,
            "r_126": self.r_126,
            "r_769": self.r_769,
            "determinant": self.determinant,
            "full_on_raw_score": _array_payload(self.full_on_raw_score),
            "full_on_centered_score": _array_payload(self.full_on_centered_score),
            "support_order": list(self.support_order),
            "selected_output": self.selected_output,
            "parent_occurrence_id": self.parent_occurrence_id,
            "parent_row_digest": self.parent_row_digest,
            "reduction_corner_digest": self.reduction_corner_digest,
            "reduction_pin_digest": self.reduction_pin_digest,
            "declared_future_digest": self.declared_future_digest,
            **_identity_fields(self),
            "schema_version": self.schema_version,
        })
        return result

    def as_dict(self) -> dict[str, Any]:
        result = self.digest_dict()
        for name in (
            "w", "delta", "conditional_graft_effect", "expected_conditional_graft_effect",
            "conditional_graft_residual", "interaction_value", "expected_interaction", "residual_126",
            "total_change", "read_term", "write_term", "cross_term",
            "expected_total_change", "residual_769", "full_on_raw_score",
            "full_on_centered_score",
        ):
            result[name] = _array_wire(getattr(self, name))
        result["corner_residuals_125"] = [
            _array_wire(residual) for residual in self.corner_residuals_125
        ]
        result["certificate_digest"] = self.certificate_digest
        return result

    @classmethod
    def from_mapping(cls, value: Any) -> "MechanismInteractionCertificate":
        return mechanism_interaction_certificate_from_mapping(value)


_INTERACTION_CERTIFICATE_KEYS = (
    "certificate_id", "member_id", "mechanism_spec_digest", "corner_digests", "a", "a_r",
    "corner_residuals_125", "r_125", "w", "delta", "conditional_graft_effect",
    "expected_conditional_graft_effect", "conditional_graft_residual", "interaction_value",
    "expected_interaction", "residual_126", "total_change",
    "read_term", "write_term", "cross_term", "expected_total_change", "residual_769",
    "r_conditional_graft", "r_126", "r_769", "determinant", "full_on_raw_score", "full_on_centered_score",
    "support_order", "selected_output", "parent_occurrence_id", "parent_row_digest",
    "reduction_corner_digest", "reduction_pin_digest", "declared_future_digest",
    "identity_schema_version", "identity_payloads", "identity_binding",
    "identity_binding_digest", "schema_version", "certificate_digest",
)


def mechanism_interaction_certificate_from_mapping(value: Any) -> MechanismInteractionCertificate:
    wire = _exact_mapping(
        value, _INTERACTION_CERTIFICATE_KEYS, name="MechanismInteractionCertificate"
    )
    if (
        type(wire["corner_digests"]) is not list
        or type(wire["corner_residuals_125"]) is not list
        or type(wire["support_order"]) is not list
    ):
        raise ValueError("MechanismInteractionCertificate order wire mismatch")
    width = len(wire["support_order"])
    array_names = (
        "w", "delta", "conditional_graft_effect", "expected_conditional_graft_effect",
        "conditional_graft_residual", "interaction_value", "expected_interaction", "residual_126",
        "total_change", "read_term", "write_term", "cross_term",
        "expected_total_change", "residual_769", "full_on_raw_score",
        "full_on_centered_score",
    )
    arrays = {
        name: _array_from_wire(wire[name], name=f"interaction.{name}", width=width)
        for name in array_names
    }
    record = MechanismInteractionCertificate(
        certificate_id=wire["certificate_id"],
        member_id=wire["member_id"],
        mechanism_spec_digest=wire["mechanism_spec_digest"],
        corner_digests=tuple(wire["corner_digests"]),
        a=wire["a"],
        a_r=wire["a_r"],
        corner_residuals_125=tuple(
            _array_from_wire(item, name=f"interaction.corner_residuals_125[{index}]", width=width)
            for index, item in enumerate(wire["corner_residuals_125"])
        ),
        r_125=wire["r_125"],
        **arrays,
        r_conditional_graft=wire["r_conditional_graft"],
        r_126=wire["r_126"],
        r_769=wire["r_769"],
        determinant=wire["determinant"],
        support_order=tuple(wire["support_order"]),
        selected_output=wire["selected_output"],
        parent_occurrence_id=wire["parent_occurrence_id"],
        parent_row_digest=wire["parent_row_digest"],
        reduction_corner_digest=wire["reduction_corner_digest"],
        reduction_pin_digest=wire["reduction_pin_digest"],
        declared_future_digest=wire["declared_future_digest"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("MechanismInteractionCertificate digest/wire mismatch")
    return record


@dataclass(frozen=True)
class MechanismInteractionRefusal:
    reason: str
    stage: str
    detail: Mapping[str, Any]
    identity_status: str = "UNBOUND"
    attempted_identity_binding: Mapping[str, Any] | None = None
    validated_identity_binding: Mapping[str, Any] | None = None
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = MECHANISM_INTERACTION_SCHEMA_VERSION
    refusal_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if self.reason not in _REFUSAL_REASONS or type(self.reason) is not str:
            raise ValueError("mechanism-interaction refusal reason mismatch")
        _identifier("mechanism_refusal.stage", self.stage)
        detail = _strict_dict("mechanism_refusal.detail", self.detail)
        if _contains_numerical_leaf(detail):
            raise ValueError("mechanism-interaction refusal cannot carry a live numerical finding")
        attempted, validated = _refusal_identity(
            identity_status=self.identity_status,
            attempted_identity_binding=self.attempted_identity_binding,
            validated_identity_binding=self.validated_identity_binding,
            identity_schema_version=self.identity_schema_version,
            path="mechanism_refusal",
        )
        if type(self.schema_version) is not int or self.schema_version != MECHANISM_INTERACTION_SCHEMA_VERSION:
            raise ValueError("mechanism-interaction refusal schema mismatch")
        object.__setattr__(self, "detail", _freeze_json(detail))
        object.__setattr__(self, "attempted_identity_binding", attempted)
        object.__setattr__(self, "validated_identity_binding", validated)
        object.__setattr__(
            self,
            "refusal_digest",
            _digest("mechanism_interaction_refusal", self.semantic_dict()),
        )

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "reason": self.reason,
            "stage": self.stage,
            "detail": _thaw_json(self.detail),
            "identity_status": self.identity_status,
            "attempted_identity_binding": (
                None if self.attempted_identity_binding is None
                else _thaw_json(self.attempted_identity_binding)
            ),
            "validated_identity_binding": (
                None if self.validated_identity_binding is None
                else _thaw_json(self.validated_identity_binding)
            ),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "refusal_digest": self.refusal_digest}

    def __bool__(self) -> bool:
        return False

    @classmethod
    def from_mapping(cls, value: Any) -> "MechanismInteractionRefusal":
        return mechanism_interaction_refusal_from_mapping(value)


def mechanism_interaction_refusal_from_mapping(value: Any) -> MechanismInteractionRefusal:
    keys = (
        "reason", "stage", "detail", "identity_status", "attempted_identity_binding",
        "validated_identity_binding", "identity_schema_version", "schema_version",
        "refusal_digest",
    )
    wire = _exact_mapping(value, keys, name="MechanismInteractionRefusal")
    record = MechanismInteractionRefusal(
        reason=wire["reason"], stage=wire["stage"], detail=wire["detail"],
        identity_status=wire["identity_status"],
        attempted_identity_binding=wire["attempted_identity_binding"],
        validated_identity_binding=wire["validated_identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("MechanismInteractionRefusal digest/wire mismatch")
    return record


@dataclass(frozen=True)
class ConstructedC1FutureRecord:
    future_id: str
    member_id: str
    quantity_name: str
    quantity_order: tuple[str, ...]
    future_quantity: np.ndarray
    support_order: tuple[str, ...]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION
    identity_binding_digest: str = field(init=False)
    future_quantity_digest: str = field(init=False)
    record_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _identifier("c1_future.future_id", self.future_id)
        _identifier("c1_future.member_id", self.member_id)
        _identifier("c1_future.quantity_name", self.quantity_name)
        if self.member_id not in C1_MEMBER_ORDER:
            raise ValueError("C1 future member id mismatch")
        if self.future_id != f"declared.future:{self.member_id}":
            raise ValueError("C1 future id/member mismatch")
        if self.quantity_name != "declared.fine.future":
            raise ValueError("C1 future quantity name mismatch")
        quantity_order = _string_tuple("c1_future.quantity_order", self.quantity_order)
        if quantity_order != ("memory.future",):
            raise ValueError("C1 future quantity order mismatch")
        support = _string_tuple("c1_future.support_order", self.support_order)
        if support != ("A", "B"):
            raise ValueError("C1 future support order mismatch")
        future = _snapshot_fp64_vector(
            "c1_future.future_quantity", self.future_quantity, width=len(quantity_order)
        )
        if type(self.schema_version) is not int or self.schema_version != CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION:
            raise ValueError("C1 future schema mismatch")
        payloads, binding = _identity(
            self.identity_payloads,
            self.identity_binding,
            path="c1_future",
            identity_schema_version=self.identity_schema_version,
        )
        object.__setattr__(self, "support_order", support)
        object.__setattr__(self, "quantity_order", quantity_order)
        object.__setattr__(self, "future_quantity", future)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(binding))
        object.__setattr__(
            self,
            "future_quantity_digest",
            _digest("constructed_c1_future_quantity", {
                "quantity_name": self.quantity_name,
                "quantity_order": list(quantity_order),
                "future_quantity": _array_payload(future),
                "support_order": list(support),
            }),
        )
        object.__setattr__(
            self,
            "record_digest",
            _digest("constructed_c1_future_record", self.digest_dict()),
        )

    def digest_dict(self) -> dict[str, Any]:
        return {
            "future_id": self.future_id,
            "member_id": self.member_id,
            "quantity_name": self.quantity_name,
            "quantity_order": list(self.quantity_order),
            "future_quantity": _array_payload(self.future_quantity),
            "support_order": list(self.support_order),
            "future_quantity_digest": self.future_quantity_digest,
            **_identity_fields(self),
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        result = self.digest_dict()
        result["future_quantity"] = _array_wire(self.future_quantity)
        result["record_digest"] = self.record_digest
        return result

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedC1FutureRecord":
        return constructed_c1_future_record_from_mapping(value)


def constructed_c1_future_record_from_mapping(value: Any) -> ConstructedC1FutureRecord:
    keys = (
        "future_id", "member_id", "quantity_name", "quantity_order", "future_quantity", "support_order",
        "future_quantity_digest", "identity_schema_version", "identity_payloads",
        "identity_binding", "identity_binding_digest", "schema_version", "record_digest",
    )
    wire = _exact_mapping(value, keys, name="ConstructedC1FutureRecord")
    if type(wire["support_order"]) is not list or type(wire["quantity_order"]) is not list:
        raise ValueError("ConstructedC1FutureRecord order wire mismatch")
    record = ConstructedC1FutureRecord(
        future_id=wire["future_id"],
        member_id=wire["member_id"],
        quantity_name=wire["quantity_name"],
        quantity_order=tuple(wire["quantity_order"]),
        future_quantity=_array_from_wire(
            wire["future_quantity"], name="c1_future.future_quantity",
            width=len(wire["quantity_order"]),
        ),
        support_order=tuple(wire["support_order"]),
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedC1FutureRecord digest/wire mismatch")
    return record


def _field_projection(value: Any, *, path: str) -> Mapping[str, Any]:
    projection = _strict_dict(path, value)
    if tuple(projection) != C1_FIELD_PROJECTION_KEYS:
        raise ValueError(f"{path} exact field/order mismatch")
    digest_fields = tuple(
        key for key in C1_FIELD_PROJECTION_KEYS
        if key.endswith("_digest") and key != "declared_future_digest"
    ) + ("declared_future_digest",)
    for key in digest_fields:
        if not _hex(projection[key]):
            raise ValueError(f"{path}.{key} digest mismatch")
    for key in ("selected_event_id", "boundary_selected_event_id"):
        _identifier(f"{path}.{key}", projection[key])
    owners = projection["boundary_owner_event_ids"]
    if (
        type(owners) is not list
        or not owners
        or any(type(item) is not str or not item for item in owners)
        or len(set(owners)) != len(owners)
    ):
        raise ValueError(f"{path}.boundary_owner_event_ids mismatch")
    return _freeze_json(projection)


@dataclass(frozen=True)
class ConstructedAtlasC1Member:
    member_id: str
    family_id: str
    extension_spec_digest: str
    parent_occurrence_id: str
    parent_row_pin_digest: str
    reduction_pin_digest: str
    support_order: tuple[str, ...]
    raw_score: np.ndarray
    centered_score: np.ndarray
    selected_output: str
    policy_step_digest: str
    boundary_certificate_digest: str
    score_fiber_certificate_digest: str
    mechanism_spec_digest: str
    corner_digests: tuple[str, ...]
    mechanism_certificate_digest: str
    declared_future_digest: str
    forward_incidence: tuple[str, ...]
    reverse_incidence: tuple[str, ...]
    field_projection: Mapping[str, Any]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION
    terminal_projection_digest: str = field(init=False)
    identity_binding_digest: str = field(init=False)
    member_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _identifier("c1_member.member_id", self.member_id)
        _identifier("c1_member.family_id", self.family_id)
        _identifier("c1_member.parent_occurrence_id", self.parent_occurrence_id)
        if self.member_id not in C1_MEMBER_ORDER:
            raise ValueError("C1 member id is outside the frozen roster")
        if self.family_id != _MEMBER_FAMILY[self.member_id]:
            raise ValueError("C1 member family/id mismatch")
        if self.parent_occurrence_id != _MEMBER_PARENT_OCCURRENCE[self.member_id]:
            raise ValueError("C1 member parent occurrence/coarsening mismatch")
        for name in (
            "extension_spec_digest", "parent_row_pin_digest", "reduction_pin_digest",
            "policy_step_digest", "boundary_certificate_digest",
            "score_fiber_certificate_digest", "mechanism_spec_digest",
            "mechanism_certificate_digest", "declared_future_digest",
        ):
            if not _hex(getattr(self, name)):
                raise ValueError(f"C1 member {name} mismatch")
        corners = _digest_tuple("c1_member.corner_digests", self.corner_digests)
        if len(corners) != len(CORNER_ORDER):
            raise ValueError("C1 member corner digest cardinality mismatch")
        support = _string_tuple("c1_member.support_order", self.support_order)
        if support != ("A", "B"):
            raise ValueError("C1 member requires the frozen (A, B) support")
        raw = _snapshot_fp64_vector("c1_member.raw_score", self.raw_score, width=len(support))
        centered = _snapshot_fp64_vector(
            "c1_member.centered_score", self.centered_score, width=len(support)
        )
        _identifier("c1_member.selected_output", self.selected_output)
        if self.selected_output != "A":
            raise ValueError("C1 full-on member must select the frozen output A")
        forward = _string_tuple("c1_member.forward_incidence", self.forward_incidence)
        expected_forward = (
            "extension:C0_to_C1",
            "mechanism_spec:shared.score_carrier",
            *(f"corner:{self.member_id}:{label}" for label in CORNER_ORDER),
            f"future:{self.member_id}",
            f"boundary:{self.member_id}",
            "score_fiber:C1.full_on",
            f"interaction:{self.member_id}",
        )
        if forward != expected_forward:
            raise ValueError("C1 member forward-incidence roster/order mismatch")
        reverse = _string_tuple("c1_member.reverse_incidence", self.reverse_incidence)
        if reverse != (
            "record_to_members",
            "parent_pin_to_members",
            "score_fibers",
            "mechanism_fibers",
        ):
            raise ValueError("C1 member reverse-incidence roster/order mismatch")
        projection = _field_projection(
            self.field_projection, path="c1_member.field_projection"
        )
        terminal_digest = constructed_c1_terminal_projection_digest(
            member_id=self.member_id,
            raw_score=raw,
            centered_score=centered,
            support_order=support,
            selected_output=self.selected_output,
        )
        if projection["terminal_projection_digest"] != terminal_digest:
            raise ValueError("C1 member terminal projection pin mismatch")
        if projection["declared_future_digest"] != self.declared_future_digest:
            raise ValueError("C1 member future projection pin mismatch")
        if projection["future_fiber_certificate_digest"] != self.score_fiber_certificate_digest:
            raise ValueError("C1 member future-fiber projection pin mismatch")
        if type(self.schema_version) is not int or self.schema_version != CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION:
            raise ValueError("C1 member schema mismatch")
        payloads, binding = _identity(
            self.identity_payloads,
            self.identity_binding,
            path="c1_member",
            identity_schema_version=self.identity_schema_version,
        )
        object.__setattr__(self, "corner_digests", corners)
        object.__setattr__(self, "support_order", support)
        object.__setattr__(self, "raw_score", raw)
        object.__setattr__(self, "centered_score", centered)
        object.__setattr__(self, "forward_incidence", forward)
        object.__setattr__(self, "reverse_incidence", reverse)
        object.__setattr__(self, "field_projection", projection)
        object.__setattr__(self, "terminal_projection_digest", terminal_digest)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", identity_binding_digest(binding))
        object.__setattr__(self, "member_digest", _digest("constructed_atlas_c1_member", self.digest_dict()))

    def digest_dict(self) -> dict[str, Any]:
        return {
            "member_id": self.member_id,
            "family_id": self.family_id,
            "extension_spec_digest": self.extension_spec_digest,
            "parent_occurrence_id": self.parent_occurrence_id,
            "parent_row_pin_digest": self.parent_row_pin_digest,
            "reduction_pin_digest": self.reduction_pin_digest,
            "support_order": list(self.support_order),
            "raw_score": _array_payload(self.raw_score),
            "centered_score": _array_payload(self.centered_score),
            "selected_output": self.selected_output,
            "terminal_projection_digest": self.terminal_projection_digest,
            "policy_step_digest": self.policy_step_digest,
            "boundary_certificate_digest": self.boundary_certificate_digest,
            "score_fiber_certificate_digest": self.score_fiber_certificate_digest,
            "mechanism_spec_digest": self.mechanism_spec_digest,
            "corner_digests": list(self.corner_digests),
            "mechanism_certificate_digest": self.mechanism_certificate_digest,
            "declared_future_digest": self.declared_future_digest,
            "forward_incidence": list(self.forward_incidence),
            "reverse_incidence": list(self.reverse_incidence),
            "field_projection": _thaw_json(self.field_projection),
            **_identity_fields(self),
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        result = self.digest_dict()
        result["raw_score"] = _array_wire(self.raw_score)
        result["centered_score"] = _array_wire(self.centered_score)
        result["member_digest"] = self.member_digest
        return result

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasC1Member":
        return constructed_atlas_c1_member_from_mapping(value)


def constructed_atlas_c1_member_from_mapping(value: Any) -> ConstructedAtlasC1Member:
    keys = (
        "member_id", "family_id", "extension_spec_digest", "parent_occurrence_id",
        "parent_row_pin_digest", "reduction_pin_digest", "support_order", "raw_score",
        "centered_score", "selected_output", "terminal_projection_digest", "policy_step_digest",
        "boundary_certificate_digest", "score_fiber_certificate_digest",
        "mechanism_spec_digest", "corner_digests", "mechanism_certificate_digest",
        "declared_future_digest", "forward_incidence", "reverse_incidence", "field_projection",
        "identity_schema_version", "identity_payloads", "identity_binding",
        "identity_binding_digest", "schema_version", "member_digest",
    )
    wire = _exact_mapping(value, keys, name="ConstructedAtlasC1Member")
    for name in ("support_order", "corner_digests", "forward_incidence", "reverse_incidence"):
        if type(wire[name]) is not list:
            raise ValueError(f"ConstructedAtlasC1Member {name} wire mismatch")
    width = len(wire["support_order"])
    record = ConstructedAtlasC1Member(
        member_id=wire["member_id"],
        family_id=wire["family_id"],
        extension_spec_digest=wire["extension_spec_digest"],
        parent_occurrence_id=wire["parent_occurrence_id"],
        parent_row_pin_digest=wire["parent_row_pin_digest"],
        reduction_pin_digest=wire["reduction_pin_digest"],
        support_order=tuple(wire["support_order"]),
        raw_score=_array_from_wire(wire["raw_score"], name="c1_member.raw_score", width=width),
        centered_score=_array_from_wire(
            wire["centered_score"], name="c1_member.centered_score", width=width
        ),
        selected_output=wire["selected_output"],
        policy_step_digest=wire["policy_step_digest"],
        boundary_certificate_digest=wire["boundary_certificate_digest"],
        score_fiber_certificate_digest=wire["score_fiber_certificate_digest"],
        mechanism_spec_digest=wire["mechanism_spec_digest"],
        corner_digests=tuple(wire["corner_digests"]),
        mechanism_certificate_digest=wire["mechanism_certificate_digest"],
        declared_future_digest=wire["declared_future_digest"],
        forward_incidence=tuple(wire["forward_incidence"]),
        reverse_incidence=tuple(wire["reverse_incidence"]),
        field_projection=wire["field_projection"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedAtlasC1Member digest/wire mismatch")
    return record


def _load_table_record(record_type: str, wire: Any) -> tuple[Mapping[str, Any], str]:
    if type(record_type) is not str or record_type not in TABLE_RECORD_TYPES:
        raise ValueError("C1 table record type mismatch")
    if type(wire) is not dict:
        raise ValueError("C1 table record requires an exact built-in dict wire")
    if record_type == "ConstructedClassExtensionSpec":
        rebuilt = constructed_class_extension_spec_from_mapping(wire)
    elif record_type == "MechanismInteractionSpec":
        rebuilt = mechanism_interaction_spec_from_mapping(wire)
    elif record_type == "MechanismCornerRecord":
        rebuilt = mechanism_corner_record_from_mapping(wire)
    elif record_type == "MechanismInteractionCertificate":
        rebuilt = mechanism_interaction_certificate_from_mapping(wire)
    elif record_type == "ConstructedC1FutureRecord":
        rebuilt = constructed_c1_future_record_from_mapping(wire)
    elif record_type == "PolicyBoundaryCertificate":
        rebuilt = policy_boundary_from_mapping(wire)
    elif record_type == "ConstructedAtlasC1Member":
        rebuilt = constructed_atlas_c1_member_from_mapping(wire)
    else:
        snapshot = deepcopy(wire)
        issues = validate_score_fiber_certificate(snapshot)
        if issues:
            raise ValueError(f"ScoreFiberCertificate semantic mismatch: {issues}")
        digest = snapshot.get("certificate_digest")
        if not _hex(digest):
            raise ValueError("ScoreFiberCertificate digest mismatch")
        return _freeze_json(snapshot), digest
    rebuilt_wire = rebuilt.as_dict()
    if not type_exact_equal(rebuilt_wire, wire):
        raise ValueError(f"{record_type} strict replay mismatch")
    digest_field = _TABLE_DIGEST_FIELDS[record_type]
    digest = rebuilt_wire[digest_field]
    if not _hex(digest):
        raise ValueError(f"{record_type} canonical digest mismatch")
    # The owning strict loader above has already replayed the complete wire.  Keep
    # its exact JSON snapshot locally rather than routing it through the narrower
    # future-state snapshot helper: valid policy-boundary wires contain explicit
    # ``None`` leaves (for example a reachable witness with no VOID reason).
    return _freeze_json(rebuilt_wire), digest


def _table_child_digests(record_type: str, wire: Mapping[str, Any]) -> tuple[str, ...]:
    if record_type == "ConstructedClassExtensionSpec":
        return tuple(wire["c0_parent_pin_digests"])
    if record_type == "MechanismInteractionSpec":
        return (wire["extension_spec_digest"],)
    if record_type == "MechanismCornerRecord":
        return (wire["mechanism_spec_digest"],)
    if record_type == "MechanismInteractionCertificate":
        return (
            wire["mechanism_spec_digest"],
            *tuple(wire["corner_digests"]),
            wire["reduction_pin_digest"],
            wire["declared_future_digest"],
        )
    if record_type in {"ConstructedC1FutureRecord", "PolicyBoundaryCertificate", "ScoreFiberCertificate"}:
        return ()
    if record_type == "ConstructedAtlasC1Member":
        return (
            wire["extension_spec_digest"],
            wire["parent_row_pin_digest"],
            wire["reduction_pin_digest"],
            wire["boundary_certificate_digest"],
            wire["score_fiber_certificate_digest"],
            wire["mechanism_spec_digest"],
            *tuple(wire["corner_digests"]),
            wire["mechanism_certificate_digest"],
            wire["declared_future_digest"],
        )
    raise ValueError("unsupported C1 table record type")


@dataclass(frozen=True)
class C1RecordTableEntry:
    record_id: str
    record_type: str
    record_digest: str
    record: Mapping[str, Any]
    schema_version: int = CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION
    entry_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _identifier("c1_table.record_id", self.record_id)
        if self.record_type not in TABLE_RECORD_TYPES or type(self.record_type) is not str:
            raise ValueError("C1 table record type mismatch")
        if not _hex(self.record_digest):
            raise ValueError("C1 table record digest mismatch")
        if type(self.schema_version) is not int or self.schema_version != CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION:
            raise ValueError("C1 table entry schema mismatch")
        record, canonical_digest = _load_table_record(self.record_type, self.record)
        if self.record_digest != canonical_digest:
            raise ValueError("C1 table entry canonical record digest mismatch")
        object.__setattr__(self, "record", record)
        object.__setattr__(self, "entry_digest", _digest("c1_record_table_entry", self.digest_dict()))

    def digest_dict(self) -> dict[str, Any]:
        return {
            "record_id": self.record_id,
            "record_type": self.record_type,
            "record_digest": self.record_digest,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {
            **self.digest_dict(),
            "record": _thaw_json(self.record),
            "entry_digest": self.entry_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "C1RecordTableEntry":
        return c1_record_table_entry_from_mapping(value)


def c1_record_table_entry_from_mapping(value: Any) -> C1RecordTableEntry:
    keys = (
        "record_id", "record_type", "record_digest", "schema_version", "record",
        "entry_digest",
    )
    wire = _exact_mapping(value, keys, name="C1RecordTableEntry")
    record = C1RecordTableEntry(
        wire["record_id"], wire["record_type"], wire["record_digest"], wire["record"],
        wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("C1RecordTableEntry digest/wire mismatch")
    return record


def _forward_incidence(
    value: Any,
    *,
    member_order: tuple[str, ...],
    members: Mapping[str, Mapping[str, Any]],
) -> Mapping[str, Any]:
    forward = _strict_dict("c1_delta.forward_incidence", value)
    if tuple(forward) != ("member_order", "rows"):
        raise ValueError("C1 forward incidence field/order mismatch")
    if forward["member_order"] != list(member_order) or type(forward["rows"]) is not list:
        raise ValueError("C1 forward incidence member order mismatch")
    if len(forward["rows"]) != len(member_order):
        raise ValueError("C1 forward incidence cardinality mismatch")
    for index, (member_id, row) in enumerate(zip(member_order, forward["rows"])):
        if type(row) is not dict or tuple(row) != (
            "member_id", "member_digest", "parent_pin_digest", "record_ids"
        ):
            raise ValueError(f"C1 forward row {index} shape mismatch")
        member = members[member_id]
        if (
            row["member_id"] != member_id
            or row["member_digest"] != member["member_digest"]
            or row["parent_pin_digest"] != member["parent_row_pin_digest"]
            or row["record_ids"] != member["forward_incidence"]
        ):
            raise ValueError(f"C1 forward row {member_id} mismatch")
    return _freeze_json(forward)


def _expected_reverse_indexes(
    *,
    member_order: tuple[str, ...],
    members: Mapping[str, Mapping[str, Any]],
) -> dict[str, Any]:
    record_to_members: dict[str, list[str]] = {}
    parent_to_members: dict[str, list[str]] = {}
    score_to_members: dict[str, list[str]] = {}
    mechanism_to_members: dict[str, list[str]] = {}
    for member_id in member_order:
        member = members[member_id]
        for record_id in member["forward_incidence"]:
            record_to_members.setdefault(record_id, []).append(member_id)
        parent_to_members.setdefault(member["parent_row_pin_digest"], []).append(member_id)
        score_to_members.setdefault(member["score_fiber_certificate_digest"], []).append(member_id)
        mechanism_to_members.setdefault(member["mechanism_spec_digest"], []).append(member_id)
    return {
        "record_to_members": [
            {"record_id": key, "member_ids": value}
            for key, value in record_to_members.items()
        ],
        "parent_pin_to_members": [
            {"pin_digest": key, "member_ids": value}
            for key, value in parent_to_members.items()
        ],
        "score_fibers": [
            {"fiber_digest": key, "member_ids": value}
            for key, value in score_to_members.items()
        ],
        "mechanism_fibers": [
            {"fiber_digest": key, "member_ids": value}
            for key, value in mechanism_to_members.items()
        ],
    }


def _reverse_indexes(
    value: Any,
    *,
    member_order: tuple[str, ...],
    members: Mapping[str, Mapping[str, Any]],
) -> Mapping[str, Any]:
    reverse = _strict_dict("c1_delta.reverse_indexes", value)
    expected = _expected_reverse_indexes(member_order=member_order, members=members)
    if not type_exact_equal(reverse, expected):
        raise ValueError("C1 reverse indexes mismatch")
    for member in members.values():
        if member["reverse_incidence"] != list(expected):
            raise ValueError("C1 member reverse incidence pin mismatch")
    return _freeze_json(reverse)


def _field_projection_rows(
    value: Any,
    *,
    member_order: tuple[str, ...],
    members: Mapping[str, Mapping[str, Any]],
) -> tuple[Mapping[str, Any], ...]:
    if type(value) is not tuple or len(value) != len(member_order):
        raise ValueError("C1 field projection rows require an exact member-sized tuple")
    rows: list[Mapping[str, Any]] = []
    for index, (member_id, raw) in enumerate(zip(member_order, value)):
        row = _strict_dict(f"c1_delta.field_projections[{index}]", raw)
        if tuple(row) != ("member_id", *C1_FIELD_PROJECTION_KEYS):
            raise ValueError("C1 field projection row shape mismatch")
        if row["member_id"] != member_id:
            raise ValueError("C1 field projection member order mismatch")
        projection = {key: row[key] for key in C1_FIELD_PROJECTION_KEYS}
        if not type_exact_equal(projection, members[member_id]["field_projection"]):
            raise ValueError("C1 field projection does not match member record")
        _field_projection(projection, path=f"c1_delta.field_projections[{index}]")
        rows.append(_freeze_json(row))
    return tuple(rows)


def _policy_id_value(value: Any, *, path: str) -> str:
    if (
        type(value) is not dict
        or tuple(value) != ("kind", "value")
        or value["kind"] != "string"
    ):
        raise ValueError(f"{path} requires an exact string PolicyID wire")
    return _identifier(path, value["value"])


def _expected_boundary_field_projection(
    member: Mapping[str, Any],
    boundary: Mapping[str, Any],
) -> dict[str, Any]:
    """Recompute every C1 field projection from its linked fresh P1/P3 record."""

    if not isinstance(boundary, Mapping):
        raise ValueError("C1 boundary projection requires a mapping")
    step = boundary["step"]
    processor = step["processor"]
    selection = step["selection"]
    raw = array_from_wire(processor["raw_scores"], dtype=np.float64, ndim=1)
    centered = array_from_wire(processor["centered_scores"], dtype=np.float64, ndim=1)
    member_raw = _array_from_wire(
        _thaw_json(member["raw_score"]), name="c1_projection.member_raw", width=2
    )
    member_centered = _array_from_wire(
        _thaw_json(member["centered_score"]),
        name="c1_projection.member_centered",
        width=2,
    )
    support = tuple(
        _policy_id_value(_thaw_json(item), path="c1_projection.processor_support")
        for item in processor["support"]
    )
    selected_event = _policy_id_value(
        _thaw_json(selection["selected_event_id"]),
        path="c1_projection.selected_event",
    )
    if (
        support != tuple(member["support_order"])
        or not _same_array_bytes(raw, member_raw)
        or not _same_array_bytes(centered, member_centered)
        or selected_event != member["selected_output"]
    ):
        raise ValueError("C1 member score/selector does not match its fresh policy step")

    boundary_selection = boundary["boundary_selection"]
    owner_ids = [
        _policy_id_value(_thaw_json(item), path="c1_projection.boundary_owner")
        for item in boundary_selection["owner_event_ids"]
    ]
    boundary_selected = _policy_id_value(
        _thaw_json(boundary_selection["selected_event_id"]),
        path="c1_projection.boundary_selected",
    )
    append_digest = _digest(
        "constructed_c1_policy_append",
        {
            "member_id": member["member_id"],
            "pre_state_digest": step["pre_state"]["state_digest"],
            "selected_event_id": selected_event,
            "post_state_digest": step["post_state"]["state_digest"],
            "disposition": step["disposition"],
        },
    )
    costs = boundary["costs"]
    physical_cost_digest = _digest(
        "constructed_c1_physical_cost",
        {
            "event_ids": [
                _policy_id_value(_thaw_json(item), path="c1_projection.physical_cost_event")
                for item in costs["physical_event_ids"]
            ],
            "costs": list(costs["physical_costs"]),
            "metric_id": costs["metric_id"],
            "domain_tag": costs["physical_domain_tag"],
        },
    )
    policy_cost_digest = _digest(
        "constructed_c1_policy_cost",
        {
            "event_ids": [
                _policy_id_value(_thaw_json(item), path="c1_projection.policy_cost_event")
                for item in costs["policy_event_ids"]
            ],
            "costs": list(costs["policy_costs"]),
            "metric_id": costs["metric_id"],
            "domain_tag": costs["policy_domain_tag"],
        },
    )
    return {
        "terminal_projection_digest": member["terminal_projection_digest"],
        "program_digest": step["program"]["program_record_digest"],
        "processor_digest": processor["result_digest"],
        "selector_digest": selection["result_digest"],
        "selected_event_id": selected_event,
        "transition_digest": step["transition"]["result_digest"],
        "guard_digest": step["guard"]["result_digest"],
        "append_digest": append_digest,
        "pre_state_digest": step["pre_state"]["state_digest"],
        "post_state_digest": step["post_state"]["state_digest"],
        "physical_reachability_digest": boundary["physical"]["record_digest"],
        "policy_reachability_digest": boundary["eligibility"]["result_digest"],
        "physical_cost_digest": physical_cost_digest,
        "policy_cost_digest": policy_cost_digest,
        "boundary_owner_event_ids": owner_ids,
        "boundary_selected_event_id": boundary_selected,
        "declared_future_digest": member["declared_future_digest"],
        "future_fiber_certificate_digest": member["score_fiber_certificate_digest"],
    }


def _mechanism_fiber(
    value: Any,
    *,
    member_order: tuple[str, ...],
    members: Mapping[str, Mapping[str, Any]],
    records_by_digest: Mapping[str, tuple[str, Mapping[str, Any]]],
) -> Mapping[str, Any]:
    fiber = _strict_dict("c1_delta.mechanism_fiber", value)
    if tuple(fiber) != (
        "fiber_id", "member_order", "mechanism_certificate_digests",
        "interaction_value_digests",
    ):
        raise ValueError("C1 mechanism fiber shape mismatch")
    _identifier("c1_delta.mechanism_fiber.fiber_id", fiber["fiber_id"])
    if fiber["fiber_id"] != "mechanism.fiber:C1.shared_score_carrier":
        raise ValueError("C1 mechanism fiber id mismatch")
    expected_certificates = [members[member]["mechanism_certificate_digest"] for member in member_order]
    expected_values: list[str] = []
    for digest in expected_certificates:
        record_type, record = records_by_digest[digest]
        if record_type != "MechanismInteractionCertificate":
            raise ValueError("C1 mechanism fiber points to a non-interaction certificate")
        expected_values.append(_digest("mechanism_interaction_value", record["interaction_value"]))
    if (
        fiber["member_order"] != list(member_order)
        or fiber["mechanism_certificate_digests"] != expected_certificates
        or fiber["interaction_value_digests"] != expected_values
    ):
        raise ValueError("C1 mechanism fiber membership/value mismatch")
    return _freeze_json(fiber)


def _residuals(value: Any, *, final: bool) -> Mapping[str, Any]:
    residuals = _strict_dict("c1.residuals", value)
    if tuple(residuals) != DELTA_RESIDUAL_KEYS:
        raise ValueError("C1 residual tuple field/order mismatch")
    for key, item in residuals.items():
        if type(item) is float and math.isfinite(item):
            continue
        if type(item) is dict and tuple(item) == ("NA",) and type(item["NA"]) is str and item["NA"].strip():
            continue
        raise ValueError(f"C1 residual {key} requires a finite float or typed NA")
    for key in (
        "r_125", "r_conditional_graft", "r_126", "r_769",
        "r_identity", "r_policy", "r_future",
    ):
        if not type_exact_equal(residuals[key], 0.0):
            raise ValueError(f"accepted C1 residual {key} must be exact +0.0")
    if not type_exact_equal(
        residuals["r_native"],
        {"NA": "gate_side_native_witness_not_compiler_parent"},
    ):
        raise ValueError("C1 native residual must retain the exact gate-side typed NA")
    expected_parent = (
        0.0 if final else {"NA": "slow_independent_parent_recovery"}
    )
    if not type_exact_equal(residuals["r_parent"], expected_parent):
        raise ValueError("C1 parent residual stage contract mismatch")
    return _freeze_json(residuals)


def _aggregate_member_identity_payloads(
    member_order: tuple[str, ...],
    members: Mapping[str, Mapping[str, Any]],
) -> dict[str, Any]:
    return {
        coordinate: {
            "scope": "ordered_c1_member_identity_projection",
            "member_order": list(member_order),
            "members": [
                {
                    "member_id": member_id,
                    "payload": deepcopy(members[member_id]["identity_payloads"][coordinate]),
                    "binding": deepcopy(members[member_id]["identity_binding"][coordinate]),
                }
                for member_id in member_order
            ],
        }
        for coordinate in IDENTITY_MEMBERS
    }


def _aggregate_parent_delta_identity_payloads(
    parent: ConstructedAtlasCertificate,
    delta: "ConstructedAtlasC1Delta",
) -> dict[str, Any]:
    return {
        coordinate: {
            "scope": "constructed_c1_parent_delta_identity_projection",
            "parent_c0": {
                "payload": _thaw_json(parent.identity_payloads[coordinate]),
                "binding": _thaw_json(parent.identity_binding[coordinate]),
            },
            "c1_delta": {
                "payload": _thaw_json(delta.identity_payloads[coordinate]),
                "binding": _thaw_json(delta.identity_binding[coordinate]),
            },
        }
        for coordinate in IDENTITY_MEMBERS
    }


def _aggregate_identity_members(
    record: Mapping[str, Any],
    *,
    scope: str,
    member_order: tuple[str, ...],
    path: str,
) -> dict[str, Any]:
    """Replay the nested all-nine member evidence in one aggregate identity record."""

    payloads = _thaw_json(record["identity_payloads"])
    inner_payloads = {member_id: {} for member_id in member_order}
    inner_bindings = {member_id: {} for member_id in member_order}
    for coordinate in IDENTITY_MEMBERS:
        block = payloads[coordinate]
        if (
            type(block) is not dict
            or tuple(block) != ("scope", "member_order", "members")
            or block["scope"] != scope
            or block["member_order"] != list(member_order)
            or type(block["members"]) is not list
            or len(block["members"]) != len(member_order)
        ):
            raise ValueError(f"{path} aggregate identity shape mismatch")
        for member_id, item in zip(member_order, block["members"]):
            if (
                type(item) is not dict
                or tuple(item) != ("member_id", "payload", "binding")
                or item["member_id"] != member_id
            ):
                raise ValueError(f"{path} aggregate identity member order mismatch")
            inner_payloads[member_id][coordinate] = deepcopy(item["payload"])
            inner_bindings[member_id][coordinate] = deepcopy(item["binding"])
    for member_id in member_order:
        expected = canonical_identity_binding(inner_payloads[member_id])
        if (
            identity_binding_issues(
                inner_bindings[member_id],
                expected=expected,
                identity_schema_version=record["identity_schema_version"],
            )
            or not type_exact_equal(inner_bindings[member_id], expected)
        ):
            raise ValueError(f"{path} nested member identity mismatch")
    return {
        "payloads": inner_payloads,
        "bindings": inner_bindings,
    }


def _expected_score_fiber_identity_binding(
    *,
    member_order: tuple[str, ...],
    support_order: tuple[str, ...],
    processor_identity: Mapping[str, Any],
    state_digests: tuple[str, ...],
) -> dict[str, Any]:
    payloads: dict[str, Any] = {
        "source": {
            "plant": "constructed.mechanism_interaction.c1",
            "member_order": list(member_order),
        },
        "frame": {
            "support_order": list(support_order),
            "score_order": "declared_support",
        },
        "consumer": {"quantity": "declared.future.on.exact_score_fiber"},
        "committee": {"NA": "score quotient is not committee membership"},
        "branch": {"population": "C1.full_on"},
        "metric": {
            "dtype": np.dtype(np.float64).str,
            "equality": "byte_dtype_shape_order_exact",
        },
        "artifact": {"state_digests": list(state_digests)},
        "reference": {"NA": "finite_plant_has_no_external_reference"},
        "policy": {"processor_identity": deepcopy(dict(processor_identity))},
    }
    if tuple(payloads) != IDENTITY_MEMBERS:
        raise ValueError("C1 score-fiber identity projection order mismatch")
    return canonical_identity_binding(payloads)


def _validate_score_future_fiber_crosslinks(
    *,
    score_fiber: Mapping[str, Any],
    member_order: tuple[str, ...],
    members: Mapping[str, Mapping[str, Any]],
    records_by_digest: Mapping[str, tuple[str, Mapping[str, Any]]],
) -> None:
    support_order = tuple(members[member_order[0]]["support_order"])
    state_digests = tuple(
        records_by_digest[members[member_id]["corner_digests"][3]][1]["state_digest"]
        for member_id in member_order
    )
    if (
        score_fiber["state_digests"] != list(state_digests)
        or score_fiber["exact_fiber_membership"] != [list(state_digests)]
        or score_fiber["support_order"] != list(support_order)
    ):
        raise ValueError("C1 score fiber state/member/support order mismatch")

    processor_identities: list[dict[str, Any]] = []
    future_rows: list[np.ndarray] = []
    for member_id in member_order:
        member = members[member_id]
        boundary = records_by_digest[member["boundary_certificate_digest"]][1]
        step = boundary["step"]
        processor = step["processor"]
        selection = step["selection"]
        candidate_order = tuple(_thaw_json(item) for item in processor["candidate_order"])
        support = tuple(_thaw_json(item) for item in processor["support"])
        processor_identity = {
            "processor_contract_digest": manifest_digest({
                "schema_version": 1,
                "program_processor": _thaw_json(step["program"]["processor"]),
                "candidate_order": candidate_order,
                "support_order": support,
                "selector": selection["selector"],
            }),
            "support_order_digest": manifest_digest({
                "schema_version": 1,
                "support_order": support,
                "candidate_order": candidate_order,
            }),
            "mode": processor["mode"],
            "selector": selection["selector"],
        }
        processor_identities.append(processor_identity)
        future = records_by_digest[member["declared_future_digest"]][1]
        future_rows.append(
            _array_from_wire(
                _thaw_json(future["future_quantity"]),
                name=f"{member_id}.declared_future",
                width=len(future["quantity_order"]),
            )
        )
    if any(
        not type_exact_equal(processor_identities[0], item)
        for item in processor_identities[1:]
    ):
        raise ValueError("C1 score-fiber processor identity is not common")
    processor_identity = processor_identities[0]
    if not type_exact_equal(_thaw_json(score_fiber["processor_identity"]), processor_identity):
        raise ValueError("C1 score-fiber processor identity linkage mismatch")
    expected_score_identity = _expected_score_fiber_identity_binding(
        member_order=member_order,
        support_order=support_order,
        processor_identity=processor_identity,
        state_digests=state_digests,
    )
    if not type_exact_equal(
        _thaw_json(score_fiber["identity_binding"]), expected_score_identity
    ):
        raise ValueError("C1 score-fiber all-nine identity linkage mismatch")

    future_matrix = np.ascontiguousarray(np.stack(future_rows), dtype=np.float64)
    expected_descriptor = {
        "dtype": future_matrix.dtype.str,
        "shape": [int(size) for size in future_matrix.shape],
        "order": "row_major",
        "bytes": future_matrix.tobytes(order="C").hex(),
    }
    if not type_exact_equal(
        _thaw_json(score_fiber["future_quantity_descriptor"]), expected_descriptor
    ):
        raise ValueError("C1 score-fiber declared-future descriptor mismatch")


def constructed_atlas_c1_delta_identity_projection(
    members: tuple[ConstructedAtlasC1Member, ...],
) -> dict[str, Any]:
    """Public all-nine projection over the exact ordered C1 member roster."""
    if (
        type(members) is not tuple
        or len(members) != len(C1_MEMBER_ORDER)
        or any(type(member) is not ConstructedAtlasC1Member for member in members)
        or tuple(member.member_id for member in members) != C1_MEMBER_ORDER
    ):
        raise ValueError("C1 delta identity projection member roster mismatch")
    wires = {member.member_id: member.as_dict() for member in members}
    return strict_json_snapshot(
        _aggregate_member_identity_payloads(C1_MEMBER_ORDER, wires),
        path="c1_delta.identity_projection",
    )


def constructed_atlas_c1_identity_projection(
    parent_c0: ConstructedAtlasCertificate,
    delta: "ConstructedAtlasC1Delta",
) -> dict[str, Any]:
    """Public all-nine projection joining one accepted C0 parent to its C1 delta."""
    if type(parent_c0) is not ConstructedAtlasCertificate:
        raise ValueError("C1 identity projection C0 parent type mismatch")
    if type(delta) is not ConstructedAtlasC1Delta:
        raise ValueError("C1 identity projection delta type mismatch")
    return strict_json_snapshot(
        _aggregate_parent_delta_identity_payloads(parent_c0, delta),
        path="c1_certificate.identity_projection",
    )


def _validate_delta_crosslinks(
    *,
    extension_spec_digest: str,
    member_order: tuple[str, ...],
    c0_pins: tuple[ConstructedAtlasC0Pin, ...],
    record_table: tuple[C1RecordTableEntry, ...],
) -> tuple[dict[str, tuple[str, Mapping[str, Any]]], dict[str, Mapping[str, Any]]]:
    pin_by_digest = {pin.pin_digest: pin for pin in c0_pins}
    if (
        len(pin_by_digest) != len(c0_pins)
        or len({(pin.pin_kind, pin.pin_id) for pin in c0_pins}) != len(c0_pins)
    ):
        raise ValueError("duplicate C0 pin")
    if (
        tuple(pin.pin_id for pin in c0_pins) != C0_PIN_ID_ORDER
        or tuple(pin.pin_kind for pin in c0_pins) != C0_PIN_KIND_ORDER
        or tuple(pin.record_type for pin in c0_pins) != C0_PIN_RECORD_TYPE_ORDER
    ):
        raise ValueError("C1 delta exact 28-pin id/kind/type order mismatch")
    row_pins = tuple(pin for pin in c0_pins if pin.pin_kind == "ROW")
    root_pins = tuple(pin for pin in c0_pins if pin.pin_kind == "ROOT")
    if (
        tuple(pin.parent_occurrence_id for pin in row_pins) != C0_PARENT_OCCURRENCE_ORDER
        or tuple(pin.record_type for pin in root_pins) != C0_ROOT_RECORD_TYPE_ORDER
    ):
        raise ValueError("C1 delta C0 row/root pin roster mismatch")

    if (
        not record_table
        or tuple(entry.record_id for entry in record_table) != C1_RECORD_ID_ORDER
        or tuple(entry.record_type for entry in record_table) != C1_RECORD_TYPE_ORDER
        or len({entry.record_id for entry in record_table}) != len(record_table)
        or len({entry.record_digest for entry in record_table}) != len(record_table)
        or len({entry.entry_digest for entry in record_table}) != len(record_table)
    ):
        raise ValueError("C1 record table exact order/type/uniqueness mismatch")
    records_by_digest = {
        entry.record_digest: (entry.record_type, _thaw_json(entry.record))
        for entry in record_table
    }
    entries_by_id = {entry.record_id: entry for entry in record_table}
    available = set(pin_by_digest)
    incoming = {entry.record_digest: 0 for entry in record_table}
    for entry in record_table:
        children = _table_child_digests(entry.record_type, entry.record)
        for child in children:
            if child not in available:
                raise ValueError(
                    f"C1 record {entry.record_id} has missing/forward/cyclic child digest"
                )
            if child in incoming:
                incoming[child] += 1
        available.add(entry.record_digest)

    extension_entries = [
        entry for entry in record_table
        if entry.record_type == "ConstructedClassExtensionSpec"
    ]
    if len(extension_entries) != 1 or extension_entries[0].record_digest != extension_spec_digest:
        raise ValueError("C1 delta extension record mismatch")
    extension = records_by_digest[extension_entries[0].record_digest][1]
    if (
        extension["member_order"] != list(member_order)
        or extension["c0_parent_pin_digests"] != [pin.pin_digest for pin in c0_pins]
    ):
        raise ValueError("C1 extension/table/C0-pin cross-link mismatch")
    mechanism_spec_entry = entries_by_id["mechanism_spec:shared.score_carrier"]
    extension_identity_members = _aggregate_identity_members(
        extension,
        scope="constructed_class_extension.C0_to_C1",
        member_order=member_order,
        path="C1 extension",
    )
    mechanism_identity_members = _aggregate_identity_members(
        records_by_digest[mechanism_spec_entry.record_digest][1],
        scope="declared_shared_carrier_mechanism_pair",
        member_order=member_order,
        path="C1 mechanism spec",
    )
    if not type_exact_equal(extension_identity_members, mechanism_identity_members):
        raise ValueError("C1 extension/mechanism nested identity mismatch")

    member_entries = [
        entry for entry in record_table if entry.record_type == "ConstructedAtlasC1Member"
    ]
    if [records_by_digest[entry.record_digest][1]["member_id"] for entry in member_entries] != list(member_order):
        raise ValueError("C1 member record order mismatch")
    members = {
        records_by_digest[entry.record_digest][1]["member_id"]:
        records_by_digest[entry.record_digest][1]
        for entry in member_entries
    }
    member_digests = {entry.record_digest for entry in member_entries}
    unreferenced = [
        digest for digest, count in incoming.items()
        if count == 0 and digest not in member_digests
    ]
    if unreferenced:
        raise ValueError("unreferenced C1 record table entry")

    for member_id in member_order:
        member = members[member_id]
        if member["extension_spec_digest"] != extension_spec_digest:
            raise ValueError("C1 member extension cross-link mismatch")
        row_pin = pin_by_digest.get(member["parent_row_pin_digest"])
        reduction_pin = pin_by_digest.get(member["reduction_pin_digest"])
        if (
            row_pin is None
            or row_pin.pin_kind != "ROW"
            or row_pin.parent_occurrence_id != member["parent_occurrence_id"]
            or reduction_pin is None
            or reduction_pin.pin_digest != row_pin.pin_digest
        ):
            raise ValueError("C1 member reduction/parent pin mismatch")
        spec_type, spec = records_by_digest[member["mechanism_spec_digest"]]
        if (
            spec_type != "MechanismInteractionSpec"
            or mechanism_spec_entry.record_digest != member["mechanism_spec_digest"]
            or spec["extension_spec_digest"] != extension_spec_digest
            or spec["support_order"] != member["support_order"]
        ):
            raise ValueError("C1 member mechanism-spec cross-link mismatch")
        corners: list[Mapping[str, Any]] = []
        for label, digest in zip(CORNER_ORDER, member["corner_digests"]):
            record_type, corner = records_by_digest[digest]
            if (
                record_type != "MechanismCornerRecord"
                or entries_by_id[f"corner:{member_id}:{label}"].record_digest != digest
                or corner["member_id"] != member_id
                or corner["corner_label"] != label
                or corner["mechanism_spec_digest"] != member["mechanism_spec_digest"]
                or corner["support_order"] != member["support_order"]
            ):
                raise ValueError("C1 member corner cross-link mismatch")
            corners.append(corner)
        cert_type, certificate = records_by_digest[member["mechanism_certificate_digest"]]
        if (
            cert_type != "MechanismInteractionCertificate"
            or entries_by_id[f"interaction:{member_id}"].record_digest
            != member["mechanism_certificate_digest"]
            or certificate["member_id"] != member_id
            or certificate["mechanism_spec_digest"] != member["mechanism_spec_digest"]
            or not type_exact_equal(certificate["a"], spec["a"])
            or not type_exact_equal(certificate["a_r"], spec["a_r"])
            or certificate["corner_digests"] != member["corner_digests"]
            or certificate["reduction_corner_digest"] != member["corner_digests"][1]
            or certificate["reduction_pin_digest"] != member["reduction_pin_digest"]
            or certificate["parent_occurrence_id"] != member["parent_occurrence_id"]
            or certificate["parent_row_digest"] != row_pin.record_digest
            or certificate["declared_future_digest"] != member["declared_future_digest"]
            or certificate["support_order"] != member["support_order"]
            or certificate["selected_output"] != member["selected_output"]
            or not _same_array_wire(certificate["full_on_raw_score"], member["raw_score"])
            or not _same_array_wire(certificate["full_on_centered_score"], member["centered_score"])
            or not _same_array_wire(corners[3]["raw_score"], member["raw_score"])
            or not _same_array_wire(corners[3]["centered_score"], member["centered_score"])
        ):
            raise ValueError("C1 member interaction certificate cross-link mismatch")
        future_type, future = records_by_digest[member["declared_future_digest"]]
        if (
            future_type != "ConstructedC1FutureRecord"
            or entries_by_id[f"future:{member_id}"].record_digest
            != member["declared_future_digest"]
            or future["member_id"] != member_id
            or future["support_order"] != member["support_order"]
        ):
            raise ValueError("C1 member declared-future cross-link mismatch")
        boundary_type, boundary = records_by_digest[member["boundary_certificate_digest"]]
        if (
            boundary_type != "PolicyBoundaryCertificate"
            or entries_by_id[f"boundary:{member_id}"].record_digest
            != member["boundary_certificate_digest"]
            or boundary["step"]["record_digest"] != member["policy_step_digest"]
        ):
            raise ValueError("C1 member step/boundary cross-link mismatch")
        expected_projection = _expected_boundary_field_projection(member, boundary)
        if not type_exact_equal(member["field_projection"], expected_projection):
            raise ValueError("C1 member complete field projection replay mismatch")
        fiber_type, _fiber = records_by_digest[member["score_fiber_certificate_digest"]]
        if fiber_type != "ScoreFiberCertificate":
            raise ValueError("C1 member score-fiber cross-link mismatch")
        if (
            entries_by_id["score_fiber:C1.full_on"].record_digest
            != member["score_fiber_certificate_digest"]
            or entries_by_id[f"member:{member_id}"].record_digest
            != member["member_digest"]
        ):
            raise ValueError("C1 member table-id/digest cross-link mismatch")
        for owned in (*corners, certificate, future, boundary):
            if not type_exact_equal(owned["identity_binding"], member["identity_binding"]):
                raise ValueError("C1 member owned-record identity cross-link mismatch")
        expected_forward = (
            "extension:C0_to_C1",
            "mechanism_spec:shared.score_carrier",
            *(f"corner:{member_id}:{label}" for label in CORNER_ORDER),
            f"future:{member_id}",
            f"boundary:{member_id}",
            "score_fiber:C1.full_on",
            f"interaction:{member_id}",
        )
        if (
            tuple(member["forward_incidence"]) != expected_forward
            or any(record_id not in entries_by_id for record_id in expected_forward)
        ):
            raise ValueError("C1 member forward incidence has an unknown record id")

        # Replay FM.126/FM.769 from the linked spec and exact four corners.  This catches a
        # coherently resealed certificate whose individual wire is internally self-consistent but
        # no longer describes the table's actual shared-carrier plant.
        m00, m10, m01, m11 = (
            _wire_fp64_vector(corner["raw_score"], name=f"{member_id}.{label}")
            for label, corner in zip(CORNER_ORDER, corners)
        )
        frozen_corners = tuple(
            np.ascontiguousarray(row, dtype=np.float64)
            for row in _FROZEN_CORNER_ROWS[member_id]
        )
        if (
            any(
                not _same_array_bytes(actual, frozen)
                for actual, frozen in zip((m00, m10, m01, m11), frozen_corners)
            )
            or not type_exact_equal(
                certificate["determinant"], _FROZEN_DETERMINANTS[member_id]
            )
        ):
            raise ValueError("C1 frozen §25.2 corner/determinant mismatch")
        w = _wire_fp64_vector(certificate["w"], name=f"{member_id}.w")
        delta = _wire_fp64_vector(certificate["delta"], name=f"{member_id}.delta")
        a = spec["a"]
        a_r = spec["a_r"]
        expected_arrays = {
            "w": m10,
            "delta": np.ascontiguousarray(m11 - m10),
            "m00": np.ascontiguousarray(a * w),
            "m10": np.ascontiguousarray(a_r * w),
            "m01": np.ascontiguousarray(a * (w + delta)),
            "m11": np.ascontiguousarray(a_r * (w + delta)),
            "interaction_value": np.ascontiguousarray(m11 - m10 - m01 + m00),
            "expected_interaction": np.ascontiguousarray((a_r - a) * delta),
            "total_change": np.ascontiguousarray(m11 - m00),
            "read_term": np.ascontiguousarray((a_r - a) * w),
            "write_term": np.ascontiguousarray(a * delta),
            "cross_term": np.ascontiguousarray((a_r - a) * delta),
        }
        expected_arrays["expected_total_change"] = np.ascontiguousarray(
            expected_arrays["read_term"]
            + expected_arrays["write_term"]
            + expected_arrays["cross_term"]
        )
        linked_arrays = {
            "w": w,
            "delta": delta,
            "m00": m00,
            "m10": m10,
            "m01": m01,
            "m11": m11,
        }
        for name in (
            "interaction_value", "expected_interaction", "total_change", "read_term",
            "write_term", "cross_term", "expected_total_change",
        ):
            linked_arrays[name] = _wire_fp64_vector(
                certificate[name], name=f"{member_id}.{name}"
            )
        if any(
            not _same_array_bytes(linked_arrays[name], expected)
            for name, expected in expected_arrays.items()
        ):
            raise ValueError("C1 linked FM.126/FM.769 replay mismatch")
        expected_corners = (
            np.ascontiguousarray(a * w),
            np.ascontiguousarray(a_r * w),
            np.ascontiguousarray(a * (w + delta)),
            np.ascontiguousarray(a_r * (w + delta)),
        )
        actual_corners = (m00, m10, m01, m11)
        replayed_125 = tuple(
            np.ascontiguousarray(actual - expected)
            for actual, expected in zip(actual_corners, expected_corners)
        )
        stored_125 = tuple(
            _wire_fp64_vector(item, name=f"{member_id}.residual_125.{label}")
            for label, item in zip(CORNER_ORDER, certificate["corner_residuals_125"])
        )
        if (
            any(
                not _same_array_bytes(stored, replayed)
                for stored, replayed in zip(stored_125, replayed_125)
            )
            or not type_exact_equal(
                certificate["r_125"], max(_max_abs(item) for item in replayed_125)
            )
        ):
            raise ValueError("C1 linked FM.125 corner replay mismatch")
        conditional_effect = np.ascontiguousarray(m11 - m10)
        expected_conditional = np.ascontiguousarray(a_r * delta)
        conditional_residual = np.ascontiguousarray(
            conditional_effect - expected_conditional
        )
        if (
            not _same_array_bytes(
                _wire_fp64_vector(
                    certificate["conditional_graft_effect"],
                    name=f"{member_id}.conditional_graft_effect",
                ),
                conditional_effect,
            )
            or not _same_array_bytes(
                _wire_fp64_vector(
                    certificate["expected_conditional_graft_effect"],
                    name=f"{member_id}.expected_conditional_graft_effect",
                ),
                expected_conditional,
            )
            or not _same_array_bytes(
                _wire_fp64_vector(
                    certificate["conditional_graft_residual"],
                    name=f"{member_id}.conditional_graft_residual",
                ),
                conditional_residual,
            )
            or not type_exact_equal(
                certificate["r_conditional_graft"], _max_abs(conditional_residual)
            )
        ):
            raise ValueError("C1 linked conditional-graft replay mismatch")

    score_fiber_digests = {
        members[member]["score_fiber_certificate_digest"] for member in member_order
    }
    if len(score_fiber_digests) != 1:
        raise ValueError("C1 full-on members must share one exact score-fiber certificate")
    score_type, score_fiber = records_by_digest[next(iter(score_fiber_digests))]
    if score_type != "ScoreFiberCertificate":
        raise ValueError("C1 shared score-fiber record type mismatch")
    if (
        score_fiber["support_order"] != members[member_order[0]]["support_order"]
        or len(score_fiber["score_rows"]) != len(member_order)
        or len(score_fiber["exact_fiber_membership"]) != 1
        or len(score_fiber["exact_fiber_membership"][0]) != len(member_order)
        or not _all_exact_zero(score_fiber["future_residual"]["within"])
        or not _all_exact_zero(score_fiber["future_residual"]["r_alg"])
    ):
        raise ValueError("C1 shared score/future fiber closure mismatch")
    _validate_score_future_fiber_crosslinks(
        score_fiber=score_fiber,
        member_order=member_order,
        members=members,
        records_by_digest=records_by_digest,
    )
    centered_bytes = [members[member]["centered_score"]["bytes"] for member in member_order]
    if len(set(centered_bytes)) != 1:
        raise ValueError("C1 full-on centered scores are not one exact fiber")
    for member_id, score_row in zip(member_order, score_fiber["score_rows"]):
        member_wire = members[member_id]["centered_score"]
        if (
            score_row["dtype"] != member_wire["dtype"]
            or score_row["shape"] != member_wire["shape"]
            or score_row["bytes"] != member_wire["bytes"]
        ):
            raise ValueError("C1 score-fiber row/member centered-score mismatch")
    future_wires = [
        records_by_digest[members[member]["declared_future_digest"]][1]["future_quantity"]
        for member in member_order
    ]
    if any(not _same_array_wire(future_wires[0], wire) for wire in future_wires[1:]):
        raise ValueError("C1 declared future is not constant on the exact score fiber")
    m10_rows = []
    m10_selectors = []
    for member in member_order:
        corner = records_by_digest[members[member]["corner_digests"][1]][1]
        m10_rows.append(corner["centered_score"]["bytes"])
        m10_selectors.append(corner["selected_output"])
    if len(set(m10_rows)) != 2 or len(set(m10_selectors)) != 1:
        raise ValueError("C1 selector-fiber trap was not retained")
    return records_by_digest, members


@dataclass(frozen=True)
class ConstructedAtlasC1Delta:
    """Complete routine-speed C1-owned atlas section with digest-only C0 pins."""

    delta_id: str
    extension_spec_digest: str
    member_order: tuple[str, ...]
    c0_pins: tuple[ConstructedAtlasC0Pin, ...]
    record_table: tuple[C1RecordTableEntry, ...]
    forward_incidence: Mapping[str, Any]
    reverse_indexes: Mapping[str, Any]
    field_projections: tuple[Mapping[str, Any], ...]
    mechanism_fiber: Mapping[str, Any]
    residuals: Mapping[str, Any]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION
    section_digests: Mapping[str, Any] = field(init=False)
    identity_binding_digest: str = field(init=False)
    delta_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _identifier("c1_delta.delta_id", self.delta_id)
        if self.delta_id != "constructed_atlas.C1.delta.mechanism_interaction":
            raise ValueError("C1 delta id mismatch")
        if not _hex(self.extension_spec_digest):
            raise ValueError("C1 delta extension digest mismatch")
        members_order = _string_tuple("c1_delta.member_order", self.member_order)
        if members_order != C1_MEMBER_ORDER:
            raise ValueError("C1 delta member order mismatch")
        if type(self.c0_pins) is not tuple or not self.c0_pins:
            raise ValueError("C1 delta requires an exact nonempty C0 pin tuple")
        pins = tuple(
            constructed_atlas_c0_pin_from_mapping(pin.as_dict())
            if type(pin) is ConstructedAtlasC0Pin
            else (_ for _ in ()).throw(ValueError("C1 delta C0 pin type mismatch"))
            for pin in self.c0_pins
        )
        if type(self.record_table) is not tuple or not self.record_table:
            raise ValueError("C1 delta requires an exact nonempty record-table tuple")
        table = tuple(
            c1_record_table_entry_from_mapping(entry.as_dict())
            if type(entry) is C1RecordTableEntry
            else (_ for _ in ()).throw(ValueError("C1 delta record-table entry type mismatch"))
            for entry in self.record_table
        )
        records_by_digest, members = _validate_delta_crosslinks(
            extension_spec_digest=self.extension_spec_digest,
            member_order=members_order,
            c0_pins=pins,
            record_table=table,
        )
        forward = _forward_incidence(
            self.forward_incidence, member_order=members_order, members=members
        )
        reverse = _reverse_indexes(
            self.reverse_indexes, member_order=members_order, members=members
        )
        fields = _field_projection_rows(
            self.field_projections, member_order=members_order, members=members
        )
        mechanism = _mechanism_fiber(
            self.mechanism_fiber,
            member_order=members_order,
            members=members,
            records_by_digest=records_by_digest,
        )
        residuals = _residuals(self.residuals, final=False)
        certificates = [
            records_by_digest[members[member]["mechanism_certificate_digest"]][1]
            for member in members_order
        ]
        if not type_exact_equal(
            residuals["r_126"], max(cert["r_126"] for cert in certificates)
        ):
            raise ValueError("C1 delta FM.126 section residual mismatch")
        if not type_exact_equal(
            residuals["r_125"], max(cert["r_125"] for cert in certificates)
        ):
            raise ValueError("C1 delta FM.125 section residual mismatch")
        if not type_exact_equal(
            residuals["r_conditional_graft"],
            max(cert["r_conditional_graft"] for cert in certificates),
        ):
            raise ValueError("C1 delta conditional-graft section residual mismatch")
        if not type_exact_equal(
            residuals["r_769"], max(cert["r_769"] for cert in certificates)
        ):
            raise ValueError("C1 delta FM.769 section residual mismatch")
        if not type_exact_equal(residuals["r_identity"], 0.0):
            raise ValueError("C1 delta identity residual mismatch")
        if type(self.schema_version) is not int or self.schema_version != CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION:
            raise ValueError("C1 delta schema mismatch")
        payloads, binding = _identity(
            self.identity_payloads,
            self.identity_binding,
            path="c1_delta",
            identity_schema_version=self.identity_schema_version,
        )
        expected_payloads = _aggregate_member_identity_payloads(members_order, members)
        if not type_exact_equal(_thaw_json(payloads), expected_payloads):
            raise ValueError("C1 delta aggregate member identity projection mismatch")
        binding_digest = identity_binding_digest(binding)
        sections = {
            "c0_pins": _digest("c1_delta_c0_pins", {
                "pin_digests": [pin.pin_digest for pin in pins]
            }),
            "records": _digest("c1_delta_records", {
                "entry_digests": [entry.entry_digest for entry in table]
            }),
            "incidence": _digest("c1_delta_incidence", {
                "forward": _thaw_json(forward), "reverse": _thaw_json(reverse)
            }),
            "fields": _digest("c1_delta_fields", {
                "rows": [_thaw_json(row) for row in fields]
            }),
            "mechanism_fiber": _digest("c1_delta_mechanism_fiber", _thaw_json(mechanism)),
            "identity": binding_digest,
        }
        object.__setattr__(self, "member_order", members_order)
        object.__setattr__(self, "c0_pins", pins)
        object.__setattr__(self, "record_table", table)
        object.__setattr__(self, "forward_incidence", forward)
        object.__setattr__(self, "reverse_indexes", reverse)
        object.__setattr__(self, "field_projections", fields)
        object.__setattr__(self, "mechanism_fiber", mechanism)
        object.__setattr__(self, "residuals", residuals)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "section_digests", _freeze_json(sections))
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        object.__setattr__(self, "delta_digest", _digest("constructed_atlas_c1_delta", self.digest_dict()))

    def digest_dict(self) -> dict[str, Any]:
        return {
            "delta_id": self.delta_id,
            "extension_spec_digest": self.extension_spec_digest,
            "member_order": list(self.member_order),
            "c0_pin_digests": [pin.pin_digest for pin in self.c0_pins],
            "record_entry_digests": [entry.entry_digest for entry in self.record_table],
            "forward_incidence": _thaw_json(self.forward_incidence),
            "reverse_indexes": _thaw_json(self.reverse_indexes),
            "field_projections": [_thaw_json(row) for row in self.field_projections],
            "mechanism_fiber": _thaw_json(self.mechanism_fiber),
            "section_digests": _thaw_json(self.section_digests),
            "residuals": _thaw_json(self.residuals),
            **_identity_fields(self),
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {
            "delta_id": self.delta_id,
            "extension_spec_digest": self.extension_spec_digest,
            "member_order": list(self.member_order),
            "c0_pins": [pin.as_dict() for pin in self.c0_pins],
            "record_table": [entry.as_dict() for entry in self.record_table],
            "forward_incidence": _thaw_json(self.forward_incidence),
            "reverse_indexes": _thaw_json(self.reverse_indexes),
            "field_projections": [_thaw_json(row) for row in self.field_projections],
            "mechanism_fiber": _thaw_json(self.mechanism_fiber),
            "section_digests": _thaw_json(self.section_digests),
            "residuals": _thaw_json(self.residuals),
            **_identity_fields(self),
            "schema_version": self.schema_version,
            "delta_digest": self.delta_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasC1Delta":
        return constructed_atlas_c1_delta_from_mapping(value)


def constructed_atlas_c1_delta_from_mapping(value: Any) -> ConstructedAtlasC1Delta:
    keys = (
        "delta_id", "extension_spec_digest", "member_order", "c0_pins", "record_table",
        "forward_incidence", "reverse_indexes", "field_projections", "mechanism_fiber",
        "section_digests", "residuals", "identity_schema_version", "identity_payloads",
        "identity_binding", "identity_binding_digest", "schema_version", "delta_digest",
    )
    wire = _exact_mapping(value, keys, name="ConstructedAtlasC1Delta")
    for name in ("member_order", "c0_pins", "record_table", "field_projections"):
        if type(wire[name]) is not list:
            raise ValueError(f"ConstructedAtlasC1Delta {name} wire mismatch")
    record = ConstructedAtlasC1Delta(
        delta_id=wire["delta_id"],
        extension_spec_digest=wire["extension_spec_digest"],
        member_order=tuple(wire["member_order"]),
        c0_pins=tuple(constructed_atlas_c0_pin_from_mapping(item) for item in wire["c0_pins"]),
        record_table=tuple(c1_record_table_entry_from_mapping(item) for item in wire["record_table"]),
        forward_incidence=wire["forward_incidence"],
        reverse_indexes=wire["reverse_indexes"],
        field_projections=tuple(wire["field_projections"]),
        mechanism_fiber=wire["mechanism_fiber"],
        residuals=wire["residuals"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedAtlasC1Delta digest/wire mismatch")
    return record


def _recovery_record(value: Any, *, parent_digest: str) -> Mapping[str, Any]:
    recovery = _strict_dict("c1_certificate.recovery", value)
    if tuple(recovery) != (
        "reduction_name", "path_a_digest", "path_b_digest", "parent_digest",
        "a_b_mapping_equal", "a_parent_mapping_equal", "b_parent_mapping_equal",
        "a_b_digest_equal", "a_parent_digest_equal", "b_parent_digest_equal",
        "a_b_detached", "a_parent_detached", "b_parent_detached",
    ):
        raise ValueError("C1 recovery field/order mismatch")
    if recovery["reduction_name"] != DISABLE_WRITE_REDUCTION:
        raise ValueError("C1 recovery reduction mismatch")
    if (
        recovery["path_a_digest"] != parent_digest
        or recovery["path_b_digest"] != parent_digest
        or recovery["parent_digest"] != parent_digest
        or any(
            type(recovery[key]) is not bool or not recovery[key]
            for key in (
                "a_b_mapping_equal", "a_parent_mapping_equal", "b_parent_mapping_equal",
                "a_b_digest_equal", "a_parent_digest_equal", "b_parent_digest_equal",
                "a_b_detached", "a_parent_detached", "b_parent_detached",
            )
        )
    ):
        raise ValueError("C1 recovery did not establish exact detached parent equality")
    return _freeze_json(recovery)


def _attached_c0_row_pin_expectations(
    parent: ConstructedAtlasCertificate,
) -> tuple[dict[str, Any], ...]:
    """Recover the two exact row-parent pins from the separately accepted C0 wire."""

    if parent.core.spec.population_order[0] != "future.greedy.memory":
        raise ValueError("attached C0 greedy population order mismatch")
    greedy = parent.core.future_parents[0]
    boundary_population = parent.core.boundary_population
    expected: list[dict[str, Any]] = []
    for occurrence_id, row_index in zip(C0_PARENT_OCCURRENCE_ORDER, (0, 4)):
        if greedy.spec.population_order[row_index] != occurrence_id:
            raise ValueError("attached C0 row occurrence order mismatch")
        try:
            boundary_index = boundary_population.row_order.index(occurrence_id)
        except ValueError as exc:
            raise ValueError("attached C0 row occurrence is absent") from exc
        join = greedy.joins[row_index]
        boundary = boundary_population.certificates[boundary_index]
        if boundary.step.record_digest != join.step.record_digest:
            raise ValueError("attached C0 row join/boundary step mismatch")
        record_digest = manifest_digest({
            "schema_version": 1,
            "occurrence_id": occurrence_id,
            "row_index": row_index,
            "join_digest": join.certificate_digest,
            "physical_digest": boundary.physical.record_digest,
            "boundary_spec_digest": boundary.spec.spec_digest,
            "c0_boundary_digest": boundary.certificate_digest,
        })
        expected.append({
            "pin_id": occurrence_id,
            "pin_kind": "ROW",
            "record_type": "ConstructedAtlasC0Occurrence",
            "record_digest": record_digest,
            "parent_occurrence_id": occurrence_id,
            "identity_binding": join.as_dict()["identity_binding"],
        })
    return tuple(expected)


@dataclass(frozen=True)
class ConstructedAtlasC1Certificate:
    """Self-contained C1 wire: one accepted C0 wire plus one C1 delta table."""

    certificate_id: str
    parent_c0: ConstructedAtlasCertificate
    delta: ConstructedAtlasC1Delta
    recovery: Mapping[str, Any]
    residuals: Mapping[str, Any]
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION
    parent_c0_digest: str = field(init=False)
    identity_binding_digest: str = field(init=False)
    certificate_digest: str = field(init=False)

    def __post_init__(self) -> None:
        _identifier("c1_certificate.certificate_id", self.certificate_id)
        if self.certificate_id != "constructed_atlas.C1.mechanism_interaction":
            raise ValueError("C1 certificate id mismatch")
        if type(self.parent_c0) is not ConstructedAtlasCertificate:
            raise ValueError("C1 certificate requires one exact accepted C0 certificate")
        parent = constructed_atlas_certificate_from_mapping(self.parent_c0.as_dict())
        if type(self.delta) is not ConstructedAtlasC1Delta:
            raise ValueError("C1 certificate requires one exact C1 delta")
        delta = constructed_atlas_c1_delta_from_mapping(self.delta.as_dict())
        extension_entries = tuple(
            entry for entry in delta.record_table
            if entry.record_type == "ConstructedClassExtensionSpec"
        )
        if (
            len(extension_entries) != 1
            or extension_entries[0].record["parent_c0_spec_digest"]
            != parent.core.spec.spec_digest
        ):
            raise ValueError("C1 extension does not bind the attached C0 spec")
        delta_row_pins = tuple(pin for pin in delta.c0_pins if pin.pin_kind == "ROW")
        expected_row_pins = _attached_c0_row_pin_expectations(parent)
        if len(delta_row_pins) != len(expected_row_pins) or any(
            c1_pin.pin_id != expected["pin_id"]
            or c1_pin.pin_kind != expected["pin_kind"]
            or c1_pin.record_type != expected["record_type"]
            or c1_pin.record_digest != expected["record_digest"]
            or c1_pin.parent_occurrence_id != expected["parent_occurrence_id"]
            or not type_exact_equal(
                _thaw_json(c1_pin.identity_binding), expected["identity_binding"]
            )
            for c1_pin, expected in zip(delta_row_pins, expected_row_pins)
        ):
            raise ValueError("C1 row pins do not exactly bind the attached C0 occurrences")
        delta_root_pins = tuple(pin for pin in delta.c0_pins if pin.pin_kind == "ROOT")
        parent_pins = parent.core.spec.parent_pins
        if len(delta_root_pins) != len(parent_pins) or any(
            c1_pin.pin_id != c0_pin.parent_id
            or c1_pin.record_type != c0_pin.record_type
            or c1_pin.record_digest != c0_pin.record_digest
            or not type_exact_equal(
                _thaw_json(c1_pin.identity_binding),
                _thaw_json(c0_pin.identity_binding),
            )
            for c1_pin, c0_pin in zip(delta_root_pins, parent_pins)
        ):
            raise ValueError("C1 root pins do not exactly bind the attached C0 parent roster")
        recovery = _recovery_record(
            self.recovery, parent_digest=parent.certificate_digest
        )
        residuals = _residuals(self.residuals, final=True)
        if any(
            not type_exact_equal(residuals[key], delta.residuals[key])
            for key in (
                "r_125", "r_conditional_graft", "r_126", "r_769",
                "r_identity", "r_native", "r_policy", "r_future",
            )
        ):
            raise ValueError("C1 final/delta residual mismatch")
        if type(self.schema_version) is not int or self.schema_version != CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION:
            raise ValueError("C1 certificate schema mismatch")
        payloads, binding = _identity(
            self.identity_payloads,
            self.identity_binding,
            path="c1_certificate",
            identity_schema_version=self.identity_schema_version,
        )
        expected_payloads = _aggregate_parent_delta_identity_payloads(parent, delta)
        if not type_exact_equal(_thaw_json(payloads), expected_payloads):
            raise ValueError("C1 certificate parent/delta identity projection mismatch")
        binding_digest = identity_binding_digest(binding)
        object.__setattr__(self, "parent_c0", parent)
        object.__setattr__(self, "delta", delta)
        object.__setattr__(self, "recovery", recovery)
        object.__setattr__(self, "residuals", residuals)
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "parent_c0_digest", parent.certificate_digest)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        object.__setattr__(
            self,
            "certificate_digest",
            _digest("constructed_atlas_c1_certificate", self.digest_dict()),
        )

    def digest_dict(self) -> dict[str, Any]:
        return {
            "certificate_id": self.certificate_id,
            "parent_c0_digest": self.parent_c0_digest,
            "delta_digest": self.delta.delta_digest,
            "recovery_digest": _digest("constructed_atlas_c1_recovery", _thaw_json(self.recovery)),
            "residuals": _thaw_json(self.residuals),
            **_identity_fields(self),
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {
            "certificate_id": self.certificate_id,
            "parent_c0": self.parent_c0.as_dict(),
            "parent_c0_digest": self.parent_c0_digest,
            "delta": self.delta.as_dict(),
            "delta_digest": self.delta.delta_digest,
            "recovery": _thaw_json(self.recovery),
            "residuals": _thaw_json(self.residuals),
            **_identity_fields(self),
            "schema_version": self.schema_version,
            "certificate_digest": self.certificate_digest,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasC1Certificate":
        return constructed_atlas_c1_certificate_from_mapping(value)


def constructed_atlas_c1_certificate_from_mapping(value: Any) -> ConstructedAtlasC1Certificate:
    keys = (
        "certificate_id", "parent_c0", "parent_c0_digest", "delta", "delta_digest",
        "recovery", "residuals", "identity_schema_version", "identity_payloads",
        "identity_binding", "identity_binding_digest", "schema_version", "certificate_digest",
    )
    wire = _exact_mapping(value, keys, name="ConstructedAtlasC1Certificate")
    record = ConstructedAtlasC1Certificate(
        certificate_id=wire["certificate_id"],
        parent_c0=constructed_atlas_certificate_from_mapping(wire["parent_c0"]),
        delta=constructed_atlas_c1_delta_from_mapping(wire["delta"]),
        recovery=wire["recovery"],
        residuals=wire["residuals"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedAtlasC1Certificate digest/wire mismatch")
    return record


@dataclass(frozen=True)
class ConstructedAtlasC1Refusal:
    reason: str
    stage: str
    detail: Mapping[str, Any]
    identity_status: str = "UNBOUND"
    attempted_identity_binding: Mapping[str, Any] | None = None
    validated_identity_binding: Mapping[str, Any] | None = None
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION
    refusal_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if self.reason not in _REFUSAL_REASONS or type(self.reason) is not str:
            raise ValueError("C1 refusal reason mismatch")
        _identifier("c1_refusal.stage", self.stage)
        detail = _strict_dict("c1_refusal.detail", self.detail)
        if _contains_numerical_leaf(detail):
            raise ValueError("C1 refusal cannot carry a live numerical finding")
        attempted, validated = _refusal_identity(
            identity_status=self.identity_status,
            attempted_identity_binding=self.attempted_identity_binding,
            validated_identity_binding=self.validated_identity_binding,
            identity_schema_version=self.identity_schema_version,
            path="c1_refusal",
        )
        if type(self.schema_version) is not int or self.schema_version != CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION:
            raise ValueError("C1 refusal schema mismatch")
        object.__setattr__(self, "detail", _freeze_json(detail))
        object.__setattr__(self, "attempted_identity_binding", attempted)
        object.__setattr__(self, "validated_identity_binding", validated)
        object.__setattr__(self, "refusal_digest", _digest("constructed_atlas_c1_refusal", self.semantic_dict()))

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "reason": self.reason,
            "stage": self.stage,
            "detail": _thaw_json(self.detail),
            "identity_status": self.identity_status,
            "attempted_identity_binding": (
                None if self.attempted_identity_binding is None
                else _thaw_json(self.attempted_identity_binding)
            ),
            "validated_identity_binding": (
                None if self.validated_identity_binding is None
                else _thaw_json(self.validated_identity_binding)
            ),
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "refusal_digest": self.refusal_digest}

    def __bool__(self) -> bool:
        return False

    @classmethod
    def from_mapping(cls, value: Any) -> "ConstructedAtlasC1Refusal":
        return constructed_atlas_c1_refusal_from_mapping(value)


def constructed_atlas_c1_refusal_from_mapping(value: Any) -> ConstructedAtlasC1Refusal:
    keys = (
        "reason", "stage", "detail", "identity_status", "attempted_identity_binding",
        "validated_identity_binding", "identity_schema_version", "schema_version",
        "refusal_digest",
    )
    wire = _exact_mapping(value, keys, name="ConstructedAtlasC1Refusal")
    record = ConstructedAtlasC1Refusal(
        reason=wire["reason"], stage=wire["stage"], detail=wire["detail"],
        identity_status=wire["identity_status"],
        attempted_identity_binding=wire["attempted_identity_binding"],
        validated_identity_binding=wire["validated_identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedAtlasC1Refusal digest/wire mismatch")
    return record


def validate_constructed_atlas_c1_delta(
    delta: ConstructedAtlasC1Delta,
    *,
    expected_delta_digest: str | None = None,
) -> tuple[str, ...]:
    issues: list[str] = []
    if type(delta) is not ConstructedAtlasC1Delta:
        return ("TYPE",)
    try:
        wire = delta.as_dict()
        rebuilt = constructed_atlas_c1_delta_from_mapping(wire)
        if not type_exact_equal(rebuilt.as_dict(), wire):
            issues.append("WIRE")
    except Exception:
        issues.append("WIRE")
    if expected_delta_digest is not None and (
        not _hex(expected_delta_digest) or delta.delta_digest != expected_delta_digest
    ):
        issues.append("EXPECTED_DIGEST")
    return tuple(dict.fromkeys(issues))


def validate_constructed_atlas_c1_certificate(
    certificate: ConstructedAtlasC1Certificate,
    *,
    expected_certificate_digest: str | None = None,
) -> tuple[str, ...]:
    issues: list[str] = []
    if type(certificate) is not ConstructedAtlasC1Certificate:
        return ("TYPE",)
    try:
        wire = certificate.as_dict()
        rebuilt = constructed_atlas_c1_certificate_from_mapping(wire)
        if not type_exact_equal(rebuilt.as_dict(), wire):
            issues.append("WIRE")
    except Exception:
        issues.append("WIRE")
    if expected_certificate_digest is not None and (
        not _hex(expected_certificate_digest)
        or certificate.certificate_digest != expected_certificate_digest
    ):
        issues.append("EXPECTED_DIGEST")
    return tuple(dict.fromkeys(issues))

"""Parametric finite additive-residual terminal mechanics (Run Queue FP-11).

This module is the structural sibling of the fixed FP-10 adapters.  It accepts only already-read
``numpy.float64`` arrays, compiles one complete ordered additive stage, and checks that compilation
against independently declared truths.  No model, backend, callback, or forward path is accepted.

The operation split is deliberate: a scalar signed fan, its organ pushforward, the physical assembly,
complete resultant exposure, and terminal delivery remain separately typed records.  In particular,
score agreement cannot substitute for physical delivery (the FP-10 score-blind control).
"""
from __future__ import annotations

from dataclasses import dataclass, fields
import math
from typing import Any, Mapping

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..lifts.adapters import attach_fan_lift
from ..lifts.schema import LiftRecord, validate_lift
from .schema import (
    TerminalRefusal,
    array_descriptor,
    canonical_identity_binding,
    decode_terminal,
    encode_terminal,
    identity_binding_digest,
    identity_binding_issues,
    payload_digest,
)

__all__ = [
    "STRUCTURAL_TERMINAL_SCHEMA_VERSION",
    "FiniteTerminalProgram",
    "TerminalOrganRecord",
    "TerminalAssemblyRecord",
    "TerminalResultantRecord",
    "TerminalDeliveryRecord",
    "FiniteTerminalCertificate",
    "finite_terminal_identity_payloads",
    "finite_terminal_certificate",
    "validate_finite_terminal_certificate",
]


STRUCTURAL_TERMINAL_SCHEMA_VERSION = 1
_DTYPE = np.dtype(np.float64)
_DELIVERY_RULE = "ordered_additive_linear"
_CENTERING_RULE = "support_mean"
_PARENT_NA = {"NA": "forward relation; no coarsening parent"}
_COMMITTEE_NA = {"NA": "structural organ membership is not committee membership"}
_REFERENCE_NA = {"NA": "no external reference object in structural terminal mechanics"}


def _payload(record: Any) -> Any:
    if isinstance(record, TerminalRefusal):
        return record.as_dict()
    if hasattr(record, "as_dict"):
        return record.as_dict()
    return encode_terminal(record)


def _record_from_mapping(cls, value: Mapping[str, Any]):
    if (
        type(value) is not dict
        or any(type(key) is not str for key in value)
        or not _strict_json(value)
    ):
        raise ValueError(f"{cls.__name__} must be a string-keyed mapping")
    expected = {item.name for item in fields(cls)}
    missing = sorted(expected - set(value))
    extra = sorted(set(value) - expected)
    if missing or extra:
        raise ValueError(f"{cls.__name__} field mismatch: missing={missing}, extra={extra}")
    return cls(**{key: decode_terminal(value[key]) for key in expected})


def _record_dict(record: Any) -> dict[str, Any]:
    return {item.name: _payload(getattr(record, item.name)) for item in fields(record)}


@dataclass(frozen=True)
class FiniteTerminalProgram:
    schema_version: int
    program_id: str
    dtype: str
    atom_order: object
    type_order: object
    source_order: object
    role_order: object
    organ_order: object
    atom_types: object
    atom_sources: object
    atom_roles: object
    atom_organs: object
    structured_order: object
    physical_order: object
    output_order: object
    support_order: object
    activity_rule: str
    delivery_rule: str
    centering_rule: str
    carrier_descriptor: object
    delivery_descriptor: object
    readout_descriptor: object
    output_bias_descriptor: object
    consumer_descriptor: object
    program_digest: object

    def as_dict(self) -> dict[str, Any]:
        return _record_dict(self)

    @classmethod
    def from_mapping(cls, value: Mapping[str, Any]) -> "FiniteTerminalProgram":
        return _record_from_mapping(cls, value)


@dataclass(frozen=True)
class TerminalOrganRecord:
    schema_version: int
    atom_order: object
    organ_order: object
    atom_organs: object
    fine_fan: object
    declared_fine_fan: object
    organ_fan: object
    declared_organ_fan: object
    coarsening_map: object
    organ_lift: object
    child_residual: object
    parent_residual: object

    def as_dict(self) -> dict[str, Any]:
        return _record_dict(self)

    @classmethod
    def from_mapping(cls, value: Mapping[str, Any]) -> "TerminalOrganRecord":
        return _record_from_mapping(cls, value)


@dataclass(frozen=True)
class TerminalAssemblyRecord:
    schema_version: int
    structured_rows: object
    declared_structured_rows: object
    physical_rows: object
    declared_physical_rows: object
    structured_residual: object
    physical_residual: object
    r_parent: object

    def as_dict(self) -> dict[str, Any]:
        return _record_dict(self)

    @classmethod
    def from_mapping(cls, value: Mapping[str, Any]) -> "TerminalAssemblyRecord":
        return _record_from_mapping(cls, value)


@dataclass(frozen=True)
class TerminalResultantRecord:
    schema_version: int
    atom_order: object
    structured_order: object
    rows: object
    descriptor: object
    declared_descriptor: object
    exposure_residual: object
    r_parent: object

    def as_dict(self) -> dict[str, Any]:
        return _record_dict(self)

    @classmethod
    def from_mapping(cls, value: Mapping[str, Any]) -> "TerminalResultantRecord":
        return _record_from_mapping(cls, value)


@dataclass(frozen=True)
class TerminalDeliveryRecord:
    schema_version: int
    raw_residual: object
    declared_raw_residual: object
    logits: object
    declared_logits: object
    centered_score: object
    declared_centered_score: object
    delivery_residual: object
    logits_residual: object
    centered_score_residual: object
    no_bypass_residual: object
    r_parent: object

    def as_dict(self) -> dict[str, Any]:
        return _record_dict(self)

    @classmethod
    def from_mapping(cls, value: Mapping[str, Any]) -> "TerminalDeliveryRecord":
        return _record_from_mapping(cls, value)


@dataclass(frozen=True)
class FiniteTerminalCertificate:
    schema_version: int
    certificate_id: str
    program: object
    source_record: object
    truth_record: object
    state_digest: object
    ordering_digest: object
    support_digest: object
    organ: object
    assembly: object
    resultant: object
    delivery: object
    r_alg: object
    r_parent: object
    r_native: object
    r_identity: object
    r_time: object
    r_policy: object
    r_endpoint: object
    identity_schema_version: str
    identity_payloads: object
    identity_binding: object
    identity_binding_digest: object
    identity_payload_digest: object
    artifact_digest: object
    certificate_digest: object
    void: object = None

    def as_dict(self) -> dict[str, Any]:
        return _certificate_payload(self, include_digest=True)

    @classmethod
    def from_mapping(cls, value: Mapping[str, Any]) -> "FiniteTerminalCertificate":
        if (
            type(value) is not dict
            or any(type(key) is not str for key in value)
            or not _strict_json(value)
        ):
            raise ValueError("FiniteTerminalCertificate must be a string-keyed mapping")
        expected = {item.name for item in fields(cls)}
        missing = sorted(expected - set(value))
        extra = sorted(set(value) - expected)
        if missing or extra:
            raise ValueError(
                f"FiniteTerminalCertificate field mismatch: missing={missing}, extra={extra}"
            )
        raw = {key: decode_terminal(value[key]) for key in expected}
        if type(raw["schema_version"]) is not int:
            raise ValueError("schema_version must be an integer")
        if type(raw["certificate_id"]) is not str:
            raise ValueError("certificate_id must be a string")
        if type(raw["identity_schema_version"]) is not str:
            raise ValueError("identity_schema_version must be a string")
        if raw["void"] is None:
            raw["program"] = FiniteTerminalProgram.from_mapping(raw["program"])
            raw["organ"] = TerminalOrganRecord.from_mapping(raw["organ"])
            raw["assembly"] = TerminalAssemblyRecord.from_mapping(raw["assembly"])
            raw["resultant"] = TerminalResultantRecord.from_mapping(raw["resultant"])
            raw["delivery"] = TerminalDeliveryRecord.from_mapping(raw["delivery"])
        return cls(**raw)


def _certificate_payload(
    record: FiniteTerminalCertificate,
    *,
    include_digest: bool,
) -> dict[str, Any]:
    payload = {
        item.name: _payload(getattr(record, item.name))
        for item in fields(record)
        if item.name != "certificate_digest"
    }
    if include_digest:
        payload["certificate_digest"] = _payload(record.certificate_digest)
    return payload


def _exact_json_equal(left: Any, right: Any) -> bool:
    if type(left) is not type(right):
        return False
    if isinstance(right, dict):
        return set(left) == set(right) and all(
            _exact_json_equal(left[key], right[key]) for key in right
        )
    if isinstance(right, (list, tuple)):
        return len(left) == len(right) and all(
            _exact_json_equal(a, b) for a, b in zip(left, right, strict=True)
        )
    if isinstance(right, float):
        return np.float64(left).tobytes() == np.float64(right).tobytes()
    return left == right


def _string(value: Any, name: str) -> tuple[str | None, TerminalRefusal | None]:
    if type(value) is not str or not value.strip() or value != value.strip():
        return None, TerminalRefusal("state_equation_mismatch", {"name": name})
    return value, None


def _string_tuple(
    value: Any,
    name: str,
    *,
    allow_empty: bool = False,
) -> tuple[tuple[str, ...] | None, TerminalRefusal | None]:
    if type(value) is not tuple or any(
        type(item) is not str or not item.strip() or item != item.strip() for item in value
    ):
        return None, TerminalRefusal("atom_roster_mismatch", {"name": name})
    if not allow_empty and not value:
        return None, TerminalRefusal("atom_roster_mismatch", {"name": name, "empty": True})
    if len(set(value)) != len(value):
        return None, TerminalRefusal("atom_roster_mismatch", {"name": name, "duplicate": True})
    return value, None


def _assignment_tuple(
    value: Any,
    name: str,
    *,
    n: int,
    allowed: tuple[str, ...],
) -> tuple[tuple[str, ...] | None, TerminalRefusal | None]:
    if type(value) is not tuple or len(value) != n or any(type(item) is not str for item in value):
        return None, TerminalRefusal("atom_roster_mismatch", {"name": name, "expected": n})
    unknown = [item for item in value if item not in allowed]
    if unknown:
        return None, TerminalRefusal("atom_roster_mismatch", {"name": name, "unknown": unknown})
    return value, None


def _array(
    value: Any,
    name: str,
    shape: tuple[int, ...],
) -> tuple[np.ndarray | None, TerminalRefusal | None]:
    if type(value) is not np.ndarray:
        return None, TerminalRefusal(
            "array_contract_mismatch",
            {"name": name, "expected": f"numpy.ndarray[float64]{shape}"},
        )
    if value.dtype != _DTYPE or value.shape != shape or not value.flags.c_contiguous:
        return None, TerminalRefusal(
            "array_contract_mismatch",
            {
                "name": name,
                "expected_dtype": _DTYPE.str,
                "actual_dtype": value.dtype.str,
                "expected_shape": list(shape),
                "actual_shape": list(value.shape),
                "c_contiguous": bool(value.flags.c_contiguous),
            },
        )
    if not np.all(np.isfinite(value)):
        return None, TerminalRefusal("non_finite_input", {"name": name})
    return value.copy(order="C"), None


def _array_wire(value: np.ndarray) -> dict[str, Any]:
    return {"descriptor": array_descriptor(value), "values": value.tolist()}


def _float_list_contract(value: Any, shape: tuple[int, ...]) -> bool:
    if not shape:
        return type(value) is float and math.isfinite(value)
    return (
        type(value) is list
        and len(value) == shape[0]
        and all(_float_list_contract(item, shape[1:]) for item in value)
    )


def _array_from_wire(
    value: Any,
    name: str,
    shape: tuple[int, ...],
) -> tuple[np.ndarray | None, str | None]:
    if type(value) is not dict or set(value) != {"descriptor", "values"}:
        return None, f"{name.upper()}_WIRE"
    if type(value["descriptor"]) is not dict or type(value["values"]) is not list:
        return None, f"{name.upper()}_WIRE"
    if not _float_list_contract(value["values"], shape):
        return None, f"{name.upper()}_VALUES"
    descriptor = value["descriptor"]
    if set(descriptor) != {"dtype", "shape", "order", "bytes_hex"}:
        return None, f"{name.upper()}_DESCRIPTOR"
    if (
        type(descriptor["dtype"]) is not str
        or descriptor["dtype"] != _DTYPE.str
        or type(descriptor["shape"]) is not list
        or any(type(size) is not int for size in descriptor["shape"])
        or tuple(descriptor["shape"]) != shape
        or type(descriptor["order"]) is not str
        or descriptor["order"] != "C"
        or type(descriptor["bytes_hex"]) is not str
    ):
        return None, f"{name.upper()}_DESCRIPTOR"
    try:
        array = np.array(value["values"], dtype=np.float64, order="C")
    except (TypeError, ValueError, OverflowError):
        return None, f"{name.upper()}_VALUES"
    if array.shape != shape or not np.all(np.isfinite(array)):
        return None, f"{name.upper()}_VALUES"
    if array_descriptor(array) != descriptor:
        return None, f"{name.upper()}_DESCRIPTOR"
    return array, None


def _strict_json(value: Any) -> bool:
    if value is None or type(value) in {str, bool, int}:
        return True
    if type(value) is float:
        return math.isfinite(value)
    if type(value) is list:
        return all(_strict_json(item) for item in value)
    if type(value) is dict:
        return all(type(key) is str and _strict_json(item) for key, item in value.items())
    return False


def _exact_residual(actual: np.ndarray, expected: np.ndarray) -> float:
    if array_descriptor(actual) == array_descriptor(expected):
        return 0.0
    return max(float(np.max(np.abs(actual - expected), initial=0.0)), 1.0)


def _program_payload(
    *,
    program_id: str,
    atom_order: tuple[str, ...],
    type_order: tuple[str, ...],
    source_order: tuple[str, ...],
    role_order: tuple[str, ...],
    organ_order: tuple[str, ...],
    atom_types: tuple[str, ...],
    atom_sources: tuple[str, ...],
    atom_roles: tuple[str, ...],
    atom_organs: tuple[str, ...],
    structured_order: tuple[str, ...],
    physical_order: tuple[str, ...],
    output_order: tuple[str, ...],
    support_order: tuple[str, ...],
    activity_rule: str,
    carriers: np.ndarray,
    delivery: np.ndarray,
    readout: np.ndarray,
    output_bias: np.ndarray,
    consumer: np.ndarray,
) -> dict[str, Any]:
    return {
        "schema_version": STRUCTURAL_TERMINAL_SCHEMA_VERSION,
        "program_id": program_id,
        "dtype": _DTYPE.str,
        "atom_order": list(atom_order),
        "type_order": list(type_order),
        "source_order": list(source_order),
        "role_order": list(role_order),
        "organ_order": list(organ_order),
        "atom_types": list(atom_types),
        "atom_sources": list(atom_sources),
        "atom_roles": list(atom_roles),
        "atom_organs": list(atom_organs),
        "structured_order": list(structured_order),
        "physical_order": list(physical_order),
        "output_order": list(output_order),
        "support_order": list(support_order),
        "activity_rule": activity_rule,
        "delivery_rule": _DELIVERY_RULE,
        "centering_rule": _CENTERING_RULE,
        "carrier_descriptor": array_descriptor(carriers),
        "delivery_descriptor": array_descriptor(delivery),
        "readout_descriptor": array_descriptor(readout),
        "output_bias_descriptor": array_descriptor(output_bias),
        "consumer_descriptor": array_descriptor(consumer),
    }


def _program_from_payload(payload: Mapping[str, Any], digest: str) -> FiniteTerminalProgram:
    return FiniteTerminalProgram(
        schema_version=payload["schema_version"],
        program_id=payload["program_id"],
        dtype=payload["dtype"],
        atom_order=payload["atom_order"],
        type_order=payload["type_order"],
        source_order=payload["source_order"],
        role_order=payload["role_order"],
        organ_order=payload["organ_order"],
        atom_types=payload["atom_types"],
        atom_sources=payload["atom_sources"],
        atom_roles=payload["atom_roles"],
        atom_organs=payload["atom_organs"],
        structured_order=payload["structured_order"],
        physical_order=payload["physical_order"],
        output_order=payload["output_order"],
        support_order=payload["support_order"],
        activity_rule=payload["activity_rule"],
        delivery_rule=payload["delivery_rule"],
        centering_rule=payload["centering_rule"],
        carrier_descriptor=payload["carrier_descriptor"],
        delivery_descriptor=payload["delivery_descriptor"],
        readout_descriptor=payload["readout_descriptor"],
        output_bias_descriptor=payload["output_bias_descriptor"],
        consumer_descriptor=payload["consumer_descriptor"],
        program_digest=digest,
    )


def finite_terminal_identity_payloads(
    *,
    program_id: str,
    atom_order: tuple[str, ...],
    type_order: tuple[str, ...],
    source_order: tuple[str, ...],
    role_order: tuple[str, ...],
    organ_order: tuple[str, ...],
    atom_types: tuple[str, ...],
    atom_sources: tuple[str, ...],
    atom_roles: tuple[str, ...],
    atom_organs: tuple[str, ...],
    structured_order: tuple[str, ...],
    physical_order: tuple[str, ...],
    output_order: tuple[str, ...],
    support_order: tuple[str, ...],
    activity_rule: str,
    state_payload: Mapping[str, Any],
    activity: np.ndarray,
    carriers: np.ndarray,
    delivery: np.ndarray,
    input_residual: np.ndarray,
    readout: np.ndarray,
    output_bias: np.ndarray,
    consumer: np.ndarray,
) -> dict[str, Any]:
    """Return the exact nine-member identity payload expected by the structural compiler.

    The helper authors no semantic defaults: every value comes from the declared program, while
    committee/reference are explicit typed NA because this operation claims neither object.
    """
    parsed_program_id, refusal = _string(program_id, "program_id")
    if refusal is not None:
        raise ValueError(str(refusal))
    order_values = {
        "atom_order": atom_order,
        "type_order": type_order,
        "source_order": source_order,
        "role_order": role_order,
        "organ_order": organ_order,
        "structured_order": structured_order,
        "physical_order": physical_order,
        "output_order": output_order,
        "support_order": support_order,
    }
    parsed_orders: dict[str, tuple[str, ...]] = {}
    for name, value in order_values.items():
        parsed, refusal = _string_tuple(value, name)
        if refusal is not None:
            raise ValueError(str(refusal))
        parsed_orders[name] = parsed
    if any(item not in parsed_orders["output_order"] for item in parsed_orders["support_order"]):
        raise ValueError("support_order contains a member outside output_order")
    n = len(parsed_orders["atom_order"])
    k = len(parsed_orders["structured_order"])
    d = len(parsed_orders["physical_order"])
    o = len(parsed_orders["output_order"])
    assignment_values = {
        "atom_types": (atom_types, parsed_orders["type_order"]),
        "atom_sources": (atom_sources, parsed_orders["source_order"]),
        "atom_roles": (atom_roles, parsed_orders["role_order"]),
        "atom_organs": (atom_organs, parsed_orders["organ_order"]),
    }
    parsed_assignments: dict[str, tuple[str, ...]] = {}
    for name, (value, allowed) in assignment_values.items():
        parsed, refusal = _assignment_tuple(value, name, n=n, allowed=allowed)
        if refusal is not None or set(parsed or ()) != set(allowed):
            raise ValueError(str(refusal or TerminalRefusal("atom_roster_mismatch", {"name": name})))
        parsed_assignments[name] = parsed
    parsed_activity_rule, refusal = _string(activity_rule, "activity_rule")
    if refusal is not None:
        raise ValueError(str(refusal))
    if (
        type(state_payload) is not dict
        or not state_payload
        or not _strict_json(state_payload)
        or "branch" not in state_payload
        or "controller" not in state_payload
        or "memory" not in state_payload
    ):
        raise ValueError(
            "state_payload must be a nonempty strict-JSON dict with branch/controller/memory"
        )
    array_values = {
        "activity": (activity, (n,)),
        "carriers": (carriers, (n, k)),
        "delivery": (delivery, (k, d)),
        "input_residual": (input_residual, (d,)),
        "readout": (readout, (o, d)),
        "output_bias": (output_bias, (o,)),
        "consumer": (consumer, (o,)),
    }
    parsed_arrays: dict[str, np.ndarray] = {}
    for name, (value, shape) in array_values.items():
        parsed, refusal = _array(value, name, shape)
        if refusal is not None:
            raise ValueError(str(refusal))
        parsed_arrays[name] = parsed
    for index, role in enumerate(parsed_assignments["atom_roles"]):
        if role == "bias" and parsed_arrays["activity"][index].tobytes() != np.float64(1.0).tobytes():
            raise ValueError(f"bias atom {parsed_orders['atom_order'][index]!r} must have exact activity 1.0")

    program_id = parsed_program_id
    atom_order = parsed_orders["atom_order"]
    type_order = parsed_orders["type_order"]
    source_order = parsed_orders["source_order"]
    role_order = parsed_orders["role_order"]
    organ_order = parsed_orders["organ_order"]
    structured_order = parsed_orders["structured_order"]
    physical_order = parsed_orders["physical_order"]
    output_order = parsed_orders["output_order"]
    support_order = parsed_orders["support_order"]
    atom_types = parsed_assignments["atom_types"]
    atom_sources = parsed_assignments["atom_sources"]
    atom_roles = parsed_assignments["atom_roles"]
    atom_organs = parsed_assignments["atom_organs"]
    activity_rule = parsed_activity_rule
    activity = parsed_arrays["activity"]
    carriers = parsed_arrays["carriers"]
    delivery = parsed_arrays["delivery"]
    input_residual = parsed_arrays["input_residual"]
    readout = parsed_arrays["readout"]
    output_bias = parsed_arrays["output_bias"]
    consumer = parsed_arrays["consumer"]
    state_digest = payload_digest({
        "state_payload": state_payload,
        "activity": array_descriptor(activity),
        "input_residual": array_descriptor(input_residual),
    })
    program_payload = _program_payload(
        program_id=program_id,
        atom_order=atom_order,
        type_order=type_order,
        source_order=source_order,
        role_order=role_order,
        organ_order=organ_order,
        atom_types=atom_types,
        atom_sources=atom_sources,
        atom_roles=atom_roles,
        atom_organs=atom_organs,
        structured_order=structured_order,
        physical_order=physical_order,
        output_order=output_order,
        support_order=support_order,
        activity_rule=activity_rule,
        carriers=carriers,
        delivery=delivery,
        readout=readout,
        output_bias=output_bias,
        consumer=consumer,
    )
    program_digest = payload_digest({"finite_terminal_program": program_payload})
    return {
        "source": {
            "program_id": program_id,
            "atom_order": list(atom_order),
            "type_order": list(type_order),
            "source_order": list(source_order),
            "role_order": list(role_order),
            "atom_types": list(atom_types),
            "atom_sources": list(atom_sources),
            "atom_roles": list(atom_roles),
            "state_digest": state_digest,
        },
        "frame": {
            "structured_order": list(structured_order),
            "physical_order": list(physical_order),
            "delivery_descriptor": array_descriptor(delivery),
        },
        "consumer": {
            "output_order": list(output_order),
            "support_order": list(support_order),
            "readout_descriptor": array_descriptor(readout),
            "output_bias_descriptor": array_descriptor(output_bias),
            "consumer_descriptor": array_descriptor(consumer),
        },
        "committee": dict(_COMMITTEE_NA),
        "branch": {
            "activity_rule": activity_rule,
            "state_branch": state_payload["branch"],
            "state_digest": state_digest,
        },
        "metric": {"dtype": _DTYPE.str, "equality": "byte_dtype_shape_order_exact"},
        "artifact": {
            "program_id": program_id,
            "program_digest": program_digest,
            "carrier_descriptor": array_descriptor(carriers),
        },
        "reference": dict(_REFERENCE_NA),
        "policy": {
            "delivery_rule": _DELIVERY_RULE,
            "centering_rule": _CENTERING_RULE,
            "atom_order": list(atom_order),
            "organ_order": list(organ_order),
            "atom_organs": list(atom_organs),
            "support_order": list(support_order),
        },
    }


def _refused_certificate(
    refusal: TerminalRefusal,
    *,
    certificate_id: Any,
    identity_schema_version: Any,
    identity_binding: Any = None,
) -> FiniteTerminalCertificate:
    binding = dict(identity_binding) if isinstance(identity_binding, Mapping) else {}
    return FiniteTerminalCertificate(
        schema_version=STRUCTURAL_TERMINAL_SCHEMA_VERSION,
        certificate_id=certificate_id if type(certificate_id) is str else "refused.structural_terminal",
        program=refusal,
        source_record=refusal,
        truth_record=refusal,
        state_digest=refusal,
        ordering_digest=refusal,
        support_digest=refusal,
        organ=refusal,
        assembly=refusal,
        resultant=refusal,
        delivery=refusal,
        r_alg=refusal,
        r_parent=refusal,
        r_native=refusal,
        r_identity=refusal,
        r_time=refusal,
        r_policy=refusal,
        r_endpoint=refusal,
        identity_schema_version=(
            identity_schema_version if type(identity_schema_version) is str else ""
        ),
        identity_payloads=refusal,
        identity_binding=binding,
        identity_binding_digest=refusal,
        identity_payload_digest=refusal,
        artifact_digest=refusal,
        certificate_digest=refusal,
        void=refusal,
    )


def finite_terminal_certificate(
    *,
    certificate_id: str,
    program_id: str,
    atom_order: tuple[str, ...],
    type_order: tuple[str, ...],
    source_order: tuple[str, ...],
    role_order: tuple[str, ...],
    organ_order: tuple[str, ...],
    atom_types: tuple[str, ...],
    atom_sources: tuple[str, ...],
    atom_roles: tuple[str, ...],
    atom_organs: tuple[str, ...],
    structured_order: tuple[str, ...],
    physical_order: tuple[str, ...],
    output_order: tuple[str, ...],
    support_order: tuple[str, ...],
    activity_rule: str,
    activity: np.ndarray,
    carriers: np.ndarray,
    delivery: np.ndarray,
    input_residual: np.ndarray,
    readout: np.ndarray,
    output_bias: np.ndarray,
    consumer: np.ndarray,
    declared_fine_fan: np.ndarray,
    declared_organ_fan: np.ndarray,
    declared_structured_rows: np.ndarray,
    declared_physical_rows: np.ndarray,
    declared_raw_residual: np.ndarray,
    declared_logits: np.ndarray,
    declared_centered_score: np.ndarray,
    state_payload: Mapping[str, Any],
    identity_payloads: Mapping[str, Any],
    identity_binding: Mapping[str, Any],
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
) -> FiniteTerminalCertificate:
    """Compile and certify one declared finite additive-residual stage.

    Every numerical input must already be a C-contiguous ``numpy.float64`` array.  Independent
    declared truths are mandatory; this function never obtains them from a model or callback.
    """
    cid, refusal = _string(certificate_id, "certificate_id")
    if refusal is not None:
        return _refused_certificate(
            refusal, certificate_id=certificate_id, identity_schema_version=identity_schema_version
        )
    pid, refusal = _string(program_id, "program_id")
    if refusal is not None:
        return _refused_certificate(refusal, certificate_id=cid, identity_schema_version=identity_schema_version)

    orders: dict[str, tuple[str, ...]] = {}
    for name, value in (
        ("atom_order", atom_order),
        ("type_order", type_order),
        ("source_order", source_order),
        ("role_order", role_order),
        ("organ_order", organ_order),
        ("structured_order", structured_order),
        ("physical_order", physical_order),
        ("output_order", output_order),
        ("support_order", support_order),
    ):
        parsed, refusal = _string_tuple(value, name)
        if refusal is not None:
            return _refused_certificate(refusal, certificate_id=cid, identity_schema_version=identity_schema_version)
        orders[name] = parsed
    if any(item not in orders["output_order"] for item in orders["support_order"]):
        return _refused_certificate(
            TerminalRefusal("member_order_mismatch", {"name": "support_order"}),
            certificate_id=cid,
            identity_schema_version=identity_schema_version,
        )

    n = len(orders["atom_order"])
    k = len(orders["structured_order"])
    d = len(orders["physical_order"])
    o = len(orders["output_order"])
    g = len(orders["organ_order"])
    assignments: dict[str, tuple[str, ...]] = {}
    for name, value, allowed in (
        ("atom_types", atom_types, orders["type_order"]),
        ("atom_sources", atom_sources, orders["source_order"]),
        ("atom_roles", atom_roles, orders["role_order"]),
        ("atom_organs", atom_organs, orders["organ_order"]),
    ):
        parsed, refusal = _assignment_tuple(value, name, n=n, allowed=allowed)
        if refusal is not None:
            return _refused_certificate(refusal, certificate_id=cid, identity_schema_version=identity_schema_version)
        assignments[name] = parsed
        if set(parsed) != set(allowed):
            return _refused_certificate(
                TerminalRefusal(
                    "atom_roster_mismatch",
                    {"name": name, "unused_labels": sorted(set(allowed) - set(parsed))},
                ),
                certificate_id=cid,
                identity_schema_version=identity_schema_version,
            )
    arule, refusal = _string(activity_rule, "activity_rule")
    if refusal is not None:
        return _refused_certificate(refusal, certificate_id=cid, identity_schema_version=identity_schema_version)
    if (
        type(state_payload) is not dict
        or not state_payload
        or not _strict_json(state_payload)
        or "branch" not in state_payload
        or "controller" not in state_payload
        or "memory" not in state_payload
    ):
        return _refused_certificate(
            TerminalRefusal("state_equation_mismatch", {"name": "state_payload"}),
            certificate_id=cid,
            identity_schema_version=identity_schema_version,
        )

    array_specs = {
        "activity": (activity, (n,)),
        "carriers": (carriers, (n, k)),
        "delivery": (delivery, (k, d)),
        "input_residual": (input_residual, (d,)),
        "readout": (readout, (o, d)),
        "output_bias": (output_bias, (o,)),
        "consumer": (consumer, (o,)),
        "declared_fine_fan": (declared_fine_fan, (n,)),
        "declared_organ_fan": (declared_organ_fan, (g,)),
        "declared_structured_rows": (declared_structured_rows, (n, k)),
        "declared_physical_rows": (declared_physical_rows, (n, d)),
        "declared_raw_residual": (declared_raw_residual, (d,)),
        "declared_logits": (declared_logits, (o,)),
        "declared_centered_score": (declared_centered_score, (o,)),
    }
    arrays: dict[str, np.ndarray] = {}
    for name, (value, shape) in array_specs.items():
        parsed, refusal = _array(value, name, shape)
        if refusal is not None:
            return _refused_certificate(refusal, certificate_id=cid, identity_schema_version=identity_schema_version)
        arrays[name] = parsed
    for index, role in enumerate(assignments["atom_roles"]):
        if role == "bias" and arrays["activity"][index].tobytes() != np.float64(1.0).tobytes():
            return _refused_certificate(
                TerminalRefusal(
                    "active_mask_mismatch",
                    {"name": "bias_activity", "atom": orders["atom_order"][index]},
                ),
                certificate_id=cid,
                identity_schema_version=identity_schema_version,
            )

    state_digest = payload_digest({
        "state_payload": state_payload,
        "activity": array_descriptor(arrays["activity"]),
        "input_residual": array_descriptor(arrays["input_residual"]),
    })
    program_payload = _program_payload(
        program_id=pid,
        atom_order=orders["atom_order"],
        type_order=orders["type_order"],
        source_order=orders["source_order"],
        role_order=orders["role_order"],
        organ_order=orders["organ_order"],
        atom_types=assignments["atom_types"],
        atom_sources=assignments["atom_sources"],
        atom_roles=assignments["atom_roles"],
        atom_organs=assignments["atom_organs"],
        structured_order=orders["structured_order"],
        physical_order=orders["physical_order"],
        output_order=orders["output_order"],
        support_order=orders["support_order"],
        activity_rule=arule,
        carriers=arrays["carriers"],
        delivery=arrays["delivery"],
        readout=arrays["readout"],
        output_bias=arrays["output_bias"],
        consumer=arrays["consumer"],
    )
    program_digest = payload_digest({"finite_terminal_program": program_payload})
    program = _program_from_payload(program_payload, program_digest)
    expected_identity_payloads = finite_terminal_identity_payloads(
        program_id=pid,
        atom_order=orders["atom_order"],
        type_order=orders["type_order"],
        source_order=orders["source_order"],
        role_order=orders["role_order"],
        organ_order=orders["organ_order"],
        atom_types=assignments["atom_types"],
        atom_sources=assignments["atom_sources"],
        atom_roles=assignments["atom_roles"],
        atom_organs=assignments["atom_organs"],
        structured_order=orders["structured_order"],
        physical_order=orders["physical_order"],
        output_order=orders["output_order"],
        support_order=orders["support_order"],
        activity_rule=arule,
        state_payload=state_payload,
        activity=arrays["activity"],
        carriers=arrays["carriers"],
        delivery=arrays["delivery"],
        input_residual=arrays["input_residual"],
        readout=arrays["readout"],
        output_bias=arrays["output_bias"],
        consumer=arrays["consumer"],
    )
    if (
        identity_schema_version != IDENTITY_SCHEMA_VERSION
        or type(identity_payloads) is not dict
        or not _strict_json(identity_payloads)
        or not _exact_json_equal(identity_payloads, expected_identity_payloads)
    ):
        return _refused_certificate(
            TerminalRefusal("identity_binding_mismatch", {"program_id": pid}),
            certificate_id=cid,
            identity_schema_version=identity_schema_version,
        )
    try:
        expected_identity_binding = canonical_identity_binding(identity_payloads)
    except (TypeError, ValueError, KeyError) as exc:
        return _refused_certificate(
            TerminalRefusal("invalid_identity_binding", {"error": type(exc).__name__}),
            certificate_id=cid,
            identity_schema_version=identity_schema_version,
        )
    if (
        type(identity_binding) is not dict
        or not _strict_json(identity_binding)
        or not _exact_json_equal(identity_binding, expected_identity_binding)
    ):
        return _refused_certificate(
            TerminalRefusal("identity_binding_mismatch", {"program_id": pid}),
            certificate_id=cid,
            identity_schema_version=identity_schema_version,
            identity_binding=identity_binding,
        )
    bound_identity = dict(identity_binding)
    identity_issues = identity_binding_issues(
        bound_identity,
        expected=expected_identity_binding,
        identity_schema_version=identity_schema_version,
    )
    if identity_issues:
        return _refused_certificate(
            TerminalRefusal("invalid_identity_binding", {"issues": list(identity_issues)}),
            certificate_id=cid,
            identity_schema_version=identity_schema_version,
            identity_binding=bound_identity,
        )

    structured = arrays["activity"][:, None] * arrays["carriers"]
    physical = structured @ arrays["delivery"]
    raw = arrays["input_residual"].copy()
    for row in physical:
        raw = raw + row
    logits = arrays["readout"] @ raw + arrays["output_bias"]
    support_indices = [orders["output_order"].index(label) for label in orders["support_order"]]
    centered = logits - float(np.mean(logits[support_indices], dtype=np.float64))
    fine = np.empty((n,), dtype=np.float64)
    for index in range(n):
        fine[index] = float(arrays["consumer"] @ (arrays["readout"] @ physical[index]))
    organ_fan = np.zeros((g,), dtype=np.float64)
    organ_index = {label: index for index, label in enumerate(orders["organ_order"])}
    for index, label in enumerate(assignments["atom_organs"]):
        organ_fan[organ_index[label]] += fine[index]

    fine_residual = _exact_residual(fine, arrays["declared_fine_fan"])
    organ_residual = _exact_residual(organ_fan, arrays["declared_organ_fan"])
    structured_residual = _exact_residual(structured, arrays["declared_structured_rows"])
    physical_residual = _exact_residual(physical, arrays["declared_physical_rows"])
    delivery_residual = _exact_residual(raw, arrays["declared_raw_residual"])
    logits_residual = _exact_residual(logits, arrays["declared_logits"])
    centered_residual = _exact_residual(centered, arrays["declared_centered_score"])
    no_bypass = max(delivery_residual, logits_residual, centered_residual)

    ordering_digest = payload_digest({
        "atom_order": list(orders["atom_order"]),
        "type_order": list(orders["type_order"]),
        "source_order": list(orders["source_order"]),
        "role_order": list(orders["role_order"]),
        "organ_order": list(orders["organ_order"]),
        "structured_order": list(orders["structured_order"]),
        "physical_order": list(orders["physical_order"]),
        "output_order": list(orders["output_order"]),
    })
    support_digest = payload_digest({
        "output_order": list(orders["output_order"]),
        "support_order": list(orders["support_order"]),
        "centering_rule": _CENTERING_RULE,
    })
    binding_digest = identity_binding_digest(bound_identity)
    identity_payload_digest_value = payload_digest({
        "identity_schema_version": identity_schema_version,
        "identity_payloads": dict(identity_payloads),
    })

    child_fan_map = {
        atom: float(fine[index]) for index, atom in enumerate(orders["atom_order"])
    }
    coarsening = {
        atom: assignments["atom_organs"][index]
        for index, atom in enumerate(orders["atom_order"])
    }
    declared_parent = {
        organ: float(arrays["declared_organ_fan"][index])
        for index, organ in enumerate(orders["organ_order"])
    }
    lift = attach_fan_lift(
        child_fan_map,
        coarsening,
        lift_id=f"{cid}.organ",
        child_grain="cell",
        parent_grain="organ",
        coarsening_name="pi_organ",
        coarsening_kind="declared_membership",
        declared_parent=declared_parent,
        child_residual=fine_residual,
        read_identity_digest=state_digest,
        identity=bound_identity,
        scored=True,
        edge_kind="pushes_forward",
        residual_floor=0.0,
        maturity="DERIVED_CONTRACT",
        fm_refs=("FM.245", "FM.766", "FM.767"),
        theory_refs=("C95", "C102", "C105", "C108"),
    )
    lift_report = validate_lift(lift)
    if not lift_report.ok:
        return _refused_certificate(
            TerminalRefusal(
                "state_equation_mismatch",
                {"name": "organ_lift", "issues": [issue.code for issue in lift_report.issues]},
            ),
            certificate_id=cid,
            identity_schema_version=identity_schema_version,
            identity_binding=bound_identity,
        )

    source_record = {
        "state_payload": dict(state_payload),
        "activity": _array_wire(arrays["activity"]),
        "carriers": _array_wire(arrays["carriers"]),
        "delivery": _array_wire(arrays["delivery"]),
        "input_residual": _array_wire(arrays["input_residual"]),
        "readout": _array_wire(arrays["readout"]),
        "output_bias": _array_wire(arrays["output_bias"]),
        "consumer": _array_wire(arrays["consumer"]),
    }
    truth_record = {
        "fine_fan": _array_wire(arrays["declared_fine_fan"]),
        "organ_fan": _array_wire(arrays["declared_organ_fan"]),
        "structured_rows": _array_wire(arrays["declared_structured_rows"]),
        "physical_rows": _array_wire(arrays["declared_physical_rows"]),
        "raw_residual": _array_wire(arrays["declared_raw_residual"]),
        "logits": _array_wire(arrays["declared_logits"]),
        "centered_score": _array_wire(arrays["declared_centered_score"]),
    }
    organ_record = TerminalOrganRecord(
        schema_version=STRUCTURAL_TERMINAL_SCHEMA_VERSION,
        atom_order=list(orders["atom_order"]),
        organ_order=list(orders["organ_order"]),
        atom_organs=list(assignments["atom_organs"]),
        fine_fan=_array_wire(fine),
        declared_fine_fan=_array_wire(arrays["declared_fine_fan"]),
        organ_fan=_array_wire(organ_fan),
        declared_organ_fan=_array_wire(arrays["declared_organ_fan"]),
        coarsening_map={"name": "pi_organ", "mapping": coarsening},
        organ_lift=lift.as_dict(),
        child_residual=fine_residual,
        parent_residual=float(lift.parent_residual),
    )
    assembly_record = TerminalAssemblyRecord(
        schema_version=STRUCTURAL_TERMINAL_SCHEMA_VERSION,
        structured_rows=_array_wire(structured),
        declared_structured_rows=_array_wire(arrays["declared_structured_rows"]),
        physical_rows=_array_wire(physical),
        declared_physical_rows=_array_wire(arrays["declared_physical_rows"]),
        structured_residual=structured_residual,
        physical_residual=physical_residual,
        r_parent=dict(_PARENT_NA),
    )
    resultant_context = {
        "atom_order": list(orders["atom_order"]),
        "structured_order": list(orders["structured_order"]),
        "program_digest": program_digest,
        "state_digest": state_digest,
        "ordering_digest": ordering_digest,
        "support_digest": support_digest,
        "identity_binding_digest": binding_digest,
    }
    resultant_record = TerminalResultantRecord(
        schema_version=STRUCTURAL_TERMINAL_SCHEMA_VERSION,
        atom_order=list(orders["atom_order"]),
        structured_order=list(orders["structured_order"]),
        rows=_array_wire(structured),
        descriptor={"array": array_descriptor(structured), **resultant_context},
        declared_descriptor={
            "array": array_descriptor(arrays["declared_structured_rows"]),
            **resultant_context,
        },
        exposure_residual=structured_residual,
        r_parent=dict(_PARENT_NA),
    )
    delivery_record = TerminalDeliveryRecord(
        schema_version=STRUCTURAL_TERMINAL_SCHEMA_VERSION,
        raw_residual=_array_wire(raw),
        declared_raw_residual=_array_wire(arrays["declared_raw_residual"]),
        logits=_array_wire(logits),
        declared_logits=_array_wire(arrays["declared_logits"]),
        centered_score=_array_wire(centered),
        declared_centered_score=_array_wire(arrays["declared_centered_score"]),
        delivery_residual=delivery_residual,
        logits_residual=logits_residual,
        centered_score_residual=centered_residual,
        no_bypass_residual=no_bypass,
        r_parent=dict(_PARENT_NA),
    )
    r_alg = max(
        fine_residual,
        organ_residual,
        structured_residual,
        physical_residual,
        delivery_residual,
        logits_residual,
        centered_residual,
    )
    artifact_payload = {
        "program": program.as_dict(),
        "source_record": source_record,
        "truth_record": truth_record,
        "state_digest": state_digest,
        "ordering_digest": ordering_digest,
        "support_digest": support_digest,
        "organ": organ_record.as_dict(),
        "assembly": assembly_record.as_dict(),
        "resultant": resultant_record.as_dict(),
        "delivery": delivery_record.as_dict(),
        "identity_binding_digest": binding_digest,
    }
    artifact_digest = payload_digest({"finite_terminal_artifact": artifact_payload})
    provisional = FiniteTerminalCertificate(
        schema_version=STRUCTURAL_TERMINAL_SCHEMA_VERSION,
        certificate_id=cid,
        program=program,
        source_record=source_record,
        truth_record=truth_record,
        state_digest=state_digest,
        ordering_digest=ordering_digest,
        support_digest=support_digest,
        organ=organ_record,
        assembly=assembly_record,
        resultant=resultant_record,
        delivery=delivery_record,
        r_alg=r_alg,
        r_parent={"organ": float(lift.parent_residual), "forward_relations": dict(_PARENT_NA)},
        r_native={"NA": "pure-array adapter over already-read data"},
        r_identity=0.0,
        r_time={"NA": "no transition or trajectory"},
        r_policy=0.0,
        r_endpoint={"NA": "no edit endpoint"},
        identity_schema_version=identity_schema_version,
        identity_payloads=dict(identity_payloads),
        identity_binding=bound_identity,
        identity_binding_digest=binding_digest,
        identity_payload_digest=identity_payload_digest_value,
        artifact_digest=artifact_digest,
        certificate_digest="",
        void=None,
    )
    certificate_digest = payload_digest({
        "finite_terminal_certificate": _certificate_payload(provisional, include_digest=False)
    })
    return FiniteTerminalCertificate(
        **{
            **{item.name: getattr(provisional, item.name) for item in fields(provisional)},
            "certificate_digest": certificate_digest,
        }
    )


def _digest_contract(value: Any) -> bool:
    return (
        type(value) is str
        and len(value) == 64
        and value == value.lower()
        and all(char in "0123456789abcdef" for char in value)
    )


def _descriptor_contract(value: Any, shape: tuple[int, ...]) -> bool:
    return (
        type(value) is dict
        and set(value) == {"dtype", "shape", "order", "bytes_hex"}
        and type(value["dtype"]) is str
        and value["dtype"] == _DTYPE.str
        and type(value["shape"]) is list
        and all(type(size) is int for size in value["shape"])
        and tuple(value["shape"]) == shape
        and type(value["order"]) is str
        and value["order"] == "C"
        and type(value["bytes_hex"]) is str
        and value["bytes_hex"] == value["bytes_hex"].lower()
        and len(value["bytes_hex"]) == int(np.prod(shape, dtype=np.int64)) * 16
        and all(char in "0123456789abcdef" for char in value["bytes_hex"])
    )


def _string_list_contract(value: Any, *, unique: bool) -> bool:
    return (
        type(value) is list
        and bool(value)
        and all(type(item) is str and item.strip() == item and item for item in value)
        and (not unique or len(set(value)) == len(value))
    )


def _float_contract(value: Any) -> bool:
    return type(value) is float and math.isfinite(value)


def validate_finite_terminal_certificate(
    record: FiniteTerminalCertificate,
    *,
    expected_program_digest: str | None = None,
    expected_identity_binding: Mapping[str, Any] | None = None,
    expected_certificate_digest: str | None = None,
) -> tuple[str, ...]:
    """Deeply replay a structural certificate and return machine-readable issue codes."""
    issues: list[str] = []
    if type(record) is not FiniteTerminalCertificate:
        return ("CERTIFICATE_TYPE",)
    if type(record.schema_version) is not int or record.schema_version != STRUCTURAL_TERMINAL_SCHEMA_VERSION:
        issues.append("SCHEMA_VERSION")
    if type(record.certificate_id) is not str or not record.certificate_id or record.certificate_id.strip() != record.certificate_id:
        issues.append("CERTIFICATE_ID")
    if type(record.identity_schema_version) is not str or record.identity_schema_version != IDENTITY_SCHEMA_VERSION:
        issues.append("IDENTITY_SCHEMA")
    if record.void is not None:
        if type(record.void) is not TerminalRefusal or type(record.void.detail) is not dict or not _strict_json(record.void.detail):
            issues.append("VOID_TYPE")
        for name in (
            "program", "source_record", "truth_record", "state_digest", "ordering_digest",
            "support_digest", "organ", "assembly", "resultant", "delivery", "r_alg",
            "r_parent", "r_native", "r_identity", "r_time", "r_policy", "r_endpoint",
            "identity_payloads", "identity_binding_digest", "identity_payload_digest",
            "artifact_digest", "certificate_digest",
        ):
            value = getattr(record, name)
            if type(value) is not TerminalRefusal or value != record.void:
                issues.append("REFUSAL_LEAK")
                break
        if type(record.identity_binding) is not dict or not _strict_json(record.identity_binding):
            issues.append("REFUSAL_IDENTITY_WIRE")
        return tuple(dict.fromkeys(issues))

    for value, code in (
        (record.program, "PROGRAM_TYPE"),
        (record.organ, "ORGAN_TYPE"),
        (record.assembly, "ASSEMBLY_TYPE"),
        (record.resultant, "RESULTANT_TYPE"),
        (record.delivery, "DELIVERY_TYPE"),
    ):
        expected_type = {
            "PROGRAM_TYPE": FiniteTerminalProgram,
            "ORGAN_TYPE": TerminalOrganRecord,
            "ASSEMBLY_TYPE": TerminalAssemblyRecord,
            "RESULTANT_TYPE": TerminalResultantRecord,
            "DELIVERY_TYPE": TerminalDeliveryRecord,
        }[code]
        if type(value) is not expected_type:
            issues.append(code)
    if issues:
        return tuple(dict.fromkeys(issues))

    for name in (
        "state_digest", "ordering_digest", "support_digest", "identity_binding_digest",
        "identity_payload_digest", "artifact_digest", "certificate_digest",
    ):
        if not _digest_contract(getattr(record, name)):
            issues.append(f"{name.upper()}_WIRE")
    for name in ("r_alg", "r_identity", "r_policy"):
        if not _float_contract(getattr(record, name)):
            issues.append(f"{name.upper()}_WIRE")
    if (
        type(record.r_parent) is not dict
        or set(record.r_parent) != {"organ", "forward_relations"}
        or not _float_contract(record.r_parent.get("organ"))
        or record.r_parent.get("forward_relations") != _PARENT_NA
        or type(record.r_parent.get("forward_relations")) is not dict
    ):
        issues.append("R_PARENT_WIRE")
    for name, expected in (
        ("r_native", {"NA": "pure-array adapter over already-read data"}),
        ("r_time", {"NA": "no transition or trajectory"}),
        ("r_endpoint", {"NA": "no edit endpoint"}),
    ):
        value = getattr(record, name)
        if type(value) is not dict or value != expected:
            issues.append(f"{name.upper()}_WIRE")
    if type(record.identity_payloads) is not dict or not _strict_json(record.identity_payloads):
        issues.append("IDENTITY_PAYLOAD_WIRE")
    if type(record.identity_binding) is not dict or not _strict_json(record.identity_binding):
        issues.append("IDENTITY_BINDING_WIRE")

    program = record.program
    if type(program.schema_version) is not int or program.schema_version != STRUCTURAL_TERMINAL_SCHEMA_VERSION:
        issues.append("PROGRAM_SCHEMA")
    for name in ("program_id", "dtype", "activity_rule", "delivery_rule", "centering_rule"):
        value = getattr(program, name)
        if type(value) is not str or not value or value.strip() != value:
            issues.append(f"PROGRAM_{name.upper()}")
    if program.dtype != _DTYPE.str or program.delivery_rule != _DELIVERY_RULE or program.centering_rule != _CENTERING_RULE:
        issues.append("PROGRAM_CONTRACT")
    order_names = (
        "atom_order", "type_order", "source_order", "role_order", "organ_order",
        "structured_order", "physical_order", "output_order", "support_order",
    )
    parsed_orders: dict[str, tuple[str, ...]] = {}
    for name in order_names:
        raw = getattr(program, name)
        if not _string_list_contract(raw, unique=True):
            issues.append(f"{name.upper()}_WIRE")
        else:
            parsed_orders[name] = tuple(raw)
    assignment_names = ("atom_types", "atom_sources", "atom_roles", "atom_organs")
    parsed_assignments: dict[str, tuple[str, ...]] = {}
    for name in assignment_names:
        raw = getattr(program, name)
        if type(raw) is not list or any(type(item) is not str for item in raw):
            issues.append(f"{name.upper()}_WIRE")
        else:
            parsed_assignments[name] = tuple(raw)
    if not _digest_contract(program.program_digest):
        issues.append("PROGRAM_DIGEST_WIRE")
    if issues:
        return tuple(dict.fromkeys(issues))

    n = len(parsed_orders["atom_order"])
    k = len(parsed_orders["structured_order"])
    d = len(parsed_orders["physical_order"])
    o = len(parsed_orders["output_order"])
    g = len(parsed_orders["organ_order"])
    assignment_domains = {
        "atom_types": parsed_orders["type_order"],
        "atom_sources": parsed_orders["source_order"],
        "atom_roles": parsed_orders["role_order"],
        "atom_organs": parsed_orders["organ_order"],
    }
    for name, values in parsed_assignments.items():
        if len(values) != n or set(values) != set(assignment_domains[name]):
            issues.append(f"{name.upper()}_COVERAGE")
    if any(item not in parsed_orders["output_order"] for item in parsed_orders["support_order"]):
        issues.append("SUPPORT_MEMBERSHIP")
    descriptor_shapes = {
        "carrier_descriptor": (n, k),
        "delivery_descriptor": (k, d),
        "readout_descriptor": (o, d),
        "output_bias_descriptor": (o,),
        "consumer_descriptor": (o,),
    }
    for name, shape in descriptor_shapes.items():
        if not _descriptor_contract(getattr(program, name), shape):
            issues.append(f"PROGRAM_{name.upper()}")

    if type(record.source_record) is not dict or set(record.source_record) != {
        "state_payload", "activity", "carriers", "delivery", "input_residual",
        "readout", "output_bias", "consumer",
    }:
        return tuple(dict.fromkeys([*issues, "SOURCE_RECORD_WIRE"]))
    if type(record.truth_record) is not dict or set(record.truth_record) != {
        "fine_fan", "organ_fan", "structured_rows", "physical_rows", "raw_residual",
        "logits", "centered_score",
    }:
        return tuple(dict.fromkeys([*issues, "TRUTH_RECORD_WIRE"]))
    state_payload = record.source_record["state_payload"]
    if (
        type(state_payload) is not dict
        or not state_payload
        or not _strict_json(state_payload)
        or any(name not in state_payload for name in ("branch", "controller", "memory"))
    ):
        issues.append("STATE_PAYLOAD_WIRE")
    source_shapes = {
        "activity": (n,), "carriers": (n, k), "delivery": (k, d),
        "input_residual": (d,), "readout": (o, d), "output_bias": (o,), "consumer": (o,),
    }
    truth_shapes = {
        "fine_fan": (n,), "organ_fan": (g,), "structured_rows": (n, k),
        "physical_rows": (n, d), "raw_residual": (d,), "logits": (o,), "centered_score": (o,),
    }
    source_arrays: dict[str, np.ndarray] = {}
    truth_arrays: dict[str, np.ndarray] = {}
    for name, shape in source_shapes.items():
        array, issue = _array_from_wire(record.source_record[name], name, shape)
        if issue:
            issues.append(issue)
        else:
            source_arrays[name] = array
    for name, shape in truth_shapes.items():
        array, issue = _array_from_wire(record.truth_record[name], f"declared_{name}", shape)
        if issue:
            issues.append(issue)
        else:
            truth_arrays[name] = array

    def check_wire(value: Any, name: str, shape: tuple[int, ...]) -> None:
        _, issue = _array_from_wire(value, name, shape)
        if issue:
            issues.append(issue)

    organ = record.organ
    if type(organ.schema_version) is not int or organ.schema_version != STRUCTURAL_TERMINAL_SCHEMA_VERSION:
        issues.append("ORGAN_SCHEMA")
    if not _string_list_contract(organ.atom_order, unique=True) or not _string_list_contract(organ.organ_order, unique=True):
        issues.append("ORGAN_ORDER_WIRE")
    if type(organ.atom_organs) is not list or any(type(item) is not str for item in organ.atom_organs):
        issues.append("ORGAN_ASSIGNMENT_WIRE")
    check_wire(organ.fine_fan, "organ_fine_fan", (n,))
    check_wire(organ.declared_fine_fan, "organ_declared_fine_fan", (n,))
    check_wire(organ.organ_fan, "organ_fan", (g,))
    check_wire(organ.declared_organ_fan, "organ_declared_organ_fan", (g,))
    if (
        type(organ.coarsening_map) is not dict
        or set(organ.coarsening_map) != {"name", "mapping"}
        or type(organ.coarsening_map.get("name")) is not str
        or type(organ.coarsening_map.get("mapping")) is not dict
        or any(type(key) is not str or type(value) is not str for key, value in organ.coarsening_map.get("mapping", {}).items())
    ):
        issues.append("ORGAN_MAP_WIRE")
    if type(organ.organ_lift) is not dict or not _strict_json(organ.organ_lift):
        issues.append("ORGAN_LIFT_WIRE")
    for name in ("child_residual", "parent_residual"):
        if not _float_contract(getattr(organ, name)):
            issues.append(f"ORGAN_{name.upper()}_WIRE")

    assembly = record.assembly
    if type(assembly.schema_version) is not int or assembly.schema_version != STRUCTURAL_TERMINAL_SCHEMA_VERSION:
        issues.append("ASSEMBLY_SCHEMA")
    check_wire(assembly.structured_rows, "assembly_structured", (n, k))
    check_wire(assembly.declared_structured_rows, "assembly_declared_structured", (n, k))
    check_wire(assembly.physical_rows, "assembly_physical", (n, d))
    check_wire(assembly.declared_physical_rows, "assembly_declared_physical", (n, d))
    for name in ("structured_residual", "physical_residual"):
        if not _float_contract(getattr(assembly, name)):
            issues.append(f"ASSEMBLY_{name.upper()}_WIRE")
    if type(assembly.r_parent) is not dict or assembly.r_parent != _PARENT_NA:
        issues.append("ASSEMBLY_PARENT_WIRE")

    resultant = record.resultant
    if type(resultant.schema_version) is not int or resultant.schema_version != STRUCTURAL_TERMINAL_SCHEMA_VERSION:
        issues.append("RESULTANT_SCHEMA")
    if not _string_list_contract(resultant.atom_order, unique=True) or not _string_list_contract(resultant.structured_order, unique=True):
        issues.append("RESULTANT_ORDER_WIRE")
    check_wire(resultant.rows, "resultant_rows", (n, k))
    descriptor_keys = {
        "array", "atom_order", "structured_order", "program_digest", "state_digest",
        "ordering_digest", "support_digest", "identity_binding_digest",
    }
    for name in ("descriptor", "declared_descriptor"):
        descriptor = getattr(resultant, name)
        if type(descriptor) is not dict or set(descriptor) != descriptor_keys:
            issues.append(f"RESULTANT_{name.upper()}_WIRE")
            continue
        if not _descriptor_contract(descriptor["array"], (n, k)):
            issues.append(f"RESULTANT_{name.upper()}_ARRAY")
        if not _string_list_contract(descriptor["atom_order"], unique=True) or not _string_list_contract(descriptor["structured_order"], unique=True):
            issues.append(f"RESULTANT_{name.upper()}_ORDER")
        if any(not _digest_contract(descriptor[key]) for key in descriptor_keys - {"array", "atom_order", "structured_order"}):
            issues.append(f"RESULTANT_{name.upper()}_DIGEST")
    if not _float_contract(resultant.exposure_residual):
        issues.append("RESULTANT_EXPOSURE_WIRE")
    if type(resultant.r_parent) is not dict or resultant.r_parent != _PARENT_NA:
        issues.append("RESULTANT_PARENT_WIRE")

    delivery_record = record.delivery
    if type(delivery_record.schema_version) is not int or delivery_record.schema_version != STRUCTURAL_TERMINAL_SCHEMA_VERSION:
        issues.append("DELIVERY_SCHEMA")
    for name, shape in (
        ("raw_residual", (d,)), ("declared_raw_residual", (d,)),
        ("logits", (o,)), ("declared_logits", (o,)),
        ("centered_score", (o,)), ("declared_centered_score", (o,)),
    ):
        check_wire(getattr(delivery_record, name), f"delivery_{name}", shape)
    for name in (
        "delivery_residual", "logits_residual", "centered_score_residual", "no_bypass_residual",
    ):
        if not _float_contract(getattr(delivery_record, name)):
            issues.append(f"DELIVERY_{name.upper()}_WIRE")
    if type(delivery_record.r_parent) is not dict or delivery_record.r_parent != _PARENT_NA:
        issues.append("DELIVERY_PARENT_WIRE")
    if issues:
        return tuple(dict.fromkeys(issues))

    residual_checks = (
        (organ.child_residual, "FINE_TRUTH_NONZERO"),
        (organ.parent_residual, "ORGAN_TRUTH_NONZERO"),
        (assembly.structured_residual, "STRUCTURED_TRUTH_NONZERO"),
        (assembly.physical_residual, "PHYSICAL_TRUTH_NONZERO"),
        (resultant.exposure_residual, "RESULTANT_EXPOSURE_NONZERO"),
        (delivery_record.delivery_residual, "DELIVERY_TRUTH_NONZERO"),
        (delivery_record.logits_residual, "LOGITS_TRUTH_NONZERO"),
        (delivery_record.centered_score_residual, "CENTERED_SCORE_TRUTH_NONZERO"),
        (delivery_record.no_bypass_residual, "NO_BYPASS_NONZERO"),
        (record.r_alg, "R_ALG_NONZERO"),
        (record.r_parent["organ"], "R_PARENT_NONZERO"),
        (record.r_identity, "R_IDENTITY_NONZERO"),
        (record.r_policy, "R_POLICY_NONZERO"),
    )
    for value, code in residual_checks:
        if value != 0.0:
            issues.append(code)

    replay = finite_terminal_certificate(
        certificate_id=record.certificate_id,
        program_id=program.program_id,
        atom_order=parsed_orders["atom_order"],
        type_order=parsed_orders["type_order"],
        source_order=parsed_orders["source_order"],
        role_order=parsed_orders["role_order"],
        organ_order=parsed_orders["organ_order"],
        atom_types=parsed_assignments["atom_types"],
        atom_sources=parsed_assignments["atom_sources"],
        atom_roles=parsed_assignments["atom_roles"],
        atom_organs=parsed_assignments["atom_organs"],
        structured_order=parsed_orders["structured_order"],
        physical_order=parsed_orders["physical_order"],
        output_order=parsed_orders["output_order"],
        support_order=parsed_orders["support_order"],
        activity_rule=program.activity_rule,
        activity=source_arrays["activity"],
        carriers=source_arrays["carriers"],
        delivery=source_arrays["delivery"],
        input_residual=source_arrays["input_residual"],
        readout=source_arrays["readout"],
        output_bias=source_arrays["output_bias"],
        consumer=source_arrays["consumer"],
        declared_fine_fan=truth_arrays["fine_fan"],
        declared_organ_fan=truth_arrays["organ_fan"],
        declared_structured_rows=truth_arrays["structured_rows"],
        declared_physical_rows=truth_arrays["physical_rows"],
        declared_raw_residual=truth_arrays["raw_residual"],
        declared_logits=truth_arrays["logits"],
        declared_centered_score=truth_arrays["centered_score"],
        state_payload=state_payload,
        identity_payloads=record.identity_payloads,
        identity_binding=record.identity_binding,
        identity_schema_version=record.identity_schema_version,
    )
    if replay.void is not None:
        issues.append("REPLAY_REFUSED")
    elif not _exact_json_equal(record.as_dict(), replay.as_dict()):
        issues.append("CERTIFICATE_REPLAY")
    try:
        lift = LiftRecord.from_mapping(record.organ.organ_lift)
        lift_report = validate_lift(lift)
        if not lift_report.ok:
            issues.append("ORGAN_LIFT")
    except (TypeError, ValueError, KeyError):
        issues.append("ORGAN_LIFT")

    if expected_identity_binding is not None and (
        type(expected_identity_binding) is not dict or not _strict_json(expected_identity_binding)
    ):
        issues.append("EXPECTED_IDENTITY_TYPE")
        expected_binding = None
    else:
        expected_binding = expected_identity_binding
    binding_issues = identity_binding_issues(
        record.identity_binding,
        expected=expected_binding,
        identity_schema_version=record.identity_schema_version,
    )
    if binding_issues:
        issues.append("IDENTITY_BINDING")
    if expected_program_digest is not None:
        if not _digest_contract(expected_program_digest):
            issues.append("EXPECTED_PROGRAM_TYPE")
        elif record.program.program_digest != expected_program_digest:
            issues.append("EXPECTED_PROGRAM")
    if expected_certificate_digest is not None:
        if not _digest_contract(expected_certificate_digest):
            issues.append("EXPECTED_CERTIFICATE_TYPE")
        elif record.certificate_digest != expected_certificate_digest:
            issues.append("EXPECTED_CERTIFICATE")
    return tuple(dict.fromkeys(issues))

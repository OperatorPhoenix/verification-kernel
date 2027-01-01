"""OA-01: exact common-atom signed fan and active-organ pushforward.

This module is intentionally scalar at the organ grain.  The physical vector carrier used by the
forward assembly is a different object and begins in ``terminal.assembly``.  Inputs are already-read
NumPy arrays; there is no model/backend/forward argument.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Any, Mapping, Sequence

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..lifts.adapters import attach_fan_lift
from ..lifts.schema import LiftRecord, validate_lift
from ..protocol.schema import ProtocolIssue, ValidationReport
from .schema import (
    TERMINAL_SCHEMA_VERSION,
    TerminalRefusal,
    array_descriptor,
    canonical_identity_binding,
    decode_terminal,
    encode_terminal,
    identity_binding_digest,
    identity_binding_issues,
    manifest_payload,
    payload_digest,
)

__all__ = [
    "ActiveOrganCertificate",
    "active_organ_certificate",
    "validate_active_organ_certificate",
]


_OA01_PLANT_ID = "fan_tower_terminal_v1"
_OA01_TYPE_ORDER = ("type_0", "type_1")
_OA01_SOURCE_ORDER = ("neuron_write", "head_write")
_OA01_ATOM_ORDER = tuple(
    (type_name, source_name)
    for type_name in _OA01_TYPE_ORDER
    for source_name in _OA01_SOURCE_ORDER
)
_OA01_SUPPORT_ORDER = ("logit_0", "logit_1")
_OA01_MARGIN_DIRECTION = np.array([1.0, -1.0], np.float64)
_OA01_BRIDGE = np.array([[1.0, 0.0], [-1.0, 2.0]], np.float64)
_OA01_READOUT = 0.5 * np.array([[1.0, 1.0], [-1.0, -1.0]], np.float64)
_OA01_BETA = np.array([-7.0 / 4.0, 7.0 / 4.0], np.float64)
_OA01_ROW_IDS = tuple(f"{type_name}:{source_name}" for type_name, source_name in _OA01_ATOM_ORDER) + (
    "decision_prior",
)


@dataclass(frozen=True)
class ActiveOrganCertificate:
    """Frozen JSON-round-trippable OA-01 certificate.

    ``fine_fan`` is the scalar consumer-composed signed measure.  ``type_parent``,
    ``source_parent``, and ``organ_parent`` are three pushforwards of that one measure.  No field is
    a verdict; validators only check the frozen identity and zero-residual contract.
    """

    schema_version: int
    certificate_id: str
    source_record: object
    state_digest: object
    atom_order: object
    type_order: object
    source_order: object
    fine_fan: object
    type_parent: object
    source_parent: object
    organ_parent: object
    coarsening_maps: object
    organ_lift: object
    child_residual: object
    parent_residuals: object
    signed_tv_child: object
    signed_tv_parents: object
    net_mass: object
    kappa_child: object
    kappa_parents: object
    identity_schema_version: str
    identity_payloads: object
    identity_binding: Mapping[str, Any]
    identity_binding_digest: object
    identity_payload_digest: object
    artifact_digest: object
    certificate_digest: object
    void: object = None

    def as_dict(self) -> dict[str, Any]:
        return _certificate_payload(self, include_digest=True)

    @classmethod
    def from_mapping(cls, value: Mapping[str, Any]) -> "ActiveOrganCertificate":
        raw = dict(value)
        if any(not isinstance(key, str) for key in raw):
            raise ValueError("ActiveOrganCertificate keys must be strings")
        expected_fields = set(cls.__dataclass_fields__)
        missing = sorted(expected_fields - set(raw))
        extra = sorted(set(raw) - expected_fields)
        if missing or extra:
            raise ValueError(f"ActiveOrganCertificate field mismatch: missing={missing}, extra={extra}")
        data = {key: decode_terminal(item) for key, item in raw.items()}
        if type(data["schema_version"]) is not int:
            raise ValueError("ActiveOrganCertificate schema_version must be an integer")
        if type(data["certificate_id"]) is not str:
            raise ValueError("ActiveOrganCertificate certificate_id must be a string")
        if type(data["identity_schema_version"]) is not str:
            raise ValueError("ActiveOrganCertificate identity_schema_version must be a string")
        if not isinstance(data["identity_binding"], Mapping):
            raise ValueError("ActiveOrganCertificate identity_binding must be a mapping")
        return cls(
            schema_version=data["schema_version"],
            certificate_id=data["certificate_id"],
            source_record=data["source_record"],
            state_digest=data["state_digest"],
            atom_order=data["atom_order"],
            type_order=data["type_order"],
            source_order=data["source_order"],
            fine_fan=data["fine_fan"],
            type_parent=data["type_parent"],
            source_parent=data["source_parent"],
            organ_parent=data["organ_parent"],
            coarsening_maps=data["coarsening_maps"],
            organ_lift=data["organ_lift"],
            child_residual=data["child_residual"],
            parent_residuals=data["parent_residuals"],
            signed_tv_child=data["signed_tv_child"],
            signed_tv_parents=data["signed_tv_parents"],
            net_mass=data["net_mass"],
            kappa_child=data["kappa_child"],
            kappa_parents=data["kappa_parents"],
            identity_schema_version=data["identity_schema_version"],
            identity_payloads=data["identity_payloads"],
            identity_binding=dict(data["identity_binding"]),
            identity_binding_digest=data["identity_binding_digest"],
            identity_payload_digest=data["identity_payload_digest"],
            artifact_digest=data["artifact_digest"],
            certificate_digest=data["certificate_digest"],
            void=data["void"],
        )


def _certificate_payload(
    record: ActiveOrganCertificate,
    *,
    include_digest: bool,
) -> dict[str, Any]:
    payload = {
        "schema_version": record.schema_version,
        "certificate_id": record.certificate_id,
        "source_record": encode_terminal(record.source_record),
        "state_digest": encode_terminal(record.state_digest),
        "atom_order": encode_terminal(record.atom_order),
        "type_order": encode_terminal(record.type_order),
        "source_order": encode_terminal(record.source_order),
        "fine_fan": encode_terminal(record.fine_fan),
        "type_parent": encode_terminal(record.type_parent),
        "source_parent": encode_terminal(record.source_parent),
        "organ_parent": encode_terminal(record.organ_parent),
        "coarsening_maps": encode_terminal(record.coarsening_maps),
        "organ_lift": encode_terminal(record.organ_lift),
        "child_residual": encode_terminal(record.child_residual),
        "parent_residuals": encode_terminal(record.parent_residuals),
        "signed_tv_child": encode_terminal(record.signed_tv_child),
        "signed_tv_parents": encode_terminal(record.signed_tv_parents),
        "net_mass": encode_terminal(record.net_mass),
        "kappa_child": encode_terminal(record.kappa_child),
        "kappa_parents": encode_terminal(record.kappa_parents),
        "identity_schema_version": record.identity_schema_version,
        "identity_payloads": encode_terminal(record.identity_payloads),
        "identity_binding": encode_terminal(record.identity_binding),
        "identity_binding_digest": encode_terminal(record.identity_binding_digest),
        "identity_payload_digest": encode_terminal(record.identity_payload_digest),
        "artifact_digest": encode_terminal(record.artifact_digest),
        "void": encode_terminal(record.void),
    }
    if include_digest:
        payload["certificate_digest"] = encode_terminal(record.certificate_digest)
    return payload


def _refused(
    refusal: TerminalRefusal,
    *,
    certificate_id: str,
    identity_binding: Any,
    identity_schema_version: str,
) -> ActiveOrganCertificate:
    binding = dict(identity_binding) if isinstance(identity_binding, Mapping) else {}
    return ActiveOrganCertificate(
        schema_version=TERMINAL_SCHEMA_VERSION,
        certificate_id=certificate_id,
        source_record=refusal,
        state_digest=refusal,
        atom_order=refusal,
        type_order=refusal,
        source_order=refusal,
        fine_fan=refusal,
        type_parent=refusal,
        source_parent=refusal,
        organ_parent=refusal,
        coarsening_maps=refusal,
        organ_lift=refusal,
        child_residual=refusal,
        parent_residuals=refusal,
        signed_tv_child=refusal,
        signed_tv_parents=refusal,
        net_mass=refusal,
        kappa_child=refusal,
        kappa_parents=refusal,
        identity_schema_version=identity_schema_version,
        identity_payloads=refusal,
        identity_binding=binding,
        identity_binding_digest=refusal,
        identity_payload_digest=refusal,
        artifact_digest=refusal,
        certificate_digest=refusal,
        void=refusal,
    )


def _array(
    name: str,
    value: Any,
    *,
    dtype: np.dtype,
    shape: tuple[int, ...],
) -> tuple[np.ndarray | None, TerminalRefusal | None]:
    if not isinstance(value, np.ndarray):
        return None, TerminalRefusal(
            "array_contract_mismatch",
            {"name": name, "expected": f"numpy.ndarray[{np.dtype(dtype).name}]{shape}"},
        )
    if value.dtype != np.dtype(dtype) or value.shape != shape or not value.flags.c_contiguous:
        return None, TerminalRefusal(
            "array_contract_mismatch",
            {
                "name": name,
                "expected_dtype": np.dtype(dtype).str,
                "actual_dtype": value.dtype.str,
                "expected_shape": list(shape),
                "actual_shape": list(value.shape),
                "c_contiguous": bool(value.flags.c_contiguous),
            },
        )
    if np.dtype(dtype).kind != "b" and not np.all(np.isfinite(value)):
        return None, TerminalRefusal("non_finite_input", {"name": name})
    return value.copy(), None


def _canonical_roster(
    type_order: Sequence[str],
    source_order: Sequence[str],
) -> tuple[tuple[str, str], ...]:
    return tuple((str(type_name), str(source_name)) for type_name in type_order for source_name in source_order)


def _coarsening_maps(n_types: int, n_sources: int) -> dict[str, list[list[int]]]:
    n_atoms = n_types * n_sources
    pi_type = np.zeros((n_types, n_atoms), np.int64)
    pi_source = np.zeros((n_sources, n_atoms), np.int64)
    for tau in range(n_types):
        for source in range(n_sources):
            atom = tau * n_sources + source
            pi_type[tau, atom] = 1
            pi_source[source, atom] = 1
    return {
        "pi_type": pi_type.tolist(),
        "pi_source": pi_source.tolist(),
        "pi_organ": np.ones((1, n_atoms), np.int64).tolist(),
    }


def _expected_fine(
    bridge: np.ndarray,
    source: np.ndarray,
    active: np.ndarray,
    consumer: np.ndarray,
) -> np.ndarray:
    n_types, n_sources = bridge.shape
    fine = np.zeros(n_types * n_sources, np.float64)
    for tau in range(n_types):
        for source_index in range(n_sources):
            value = float(consumer[tau] * bridge[tau, source_index] * source[source_index])
            if active[tau] and value != 0.0:
                fine[tau * n_sources + source_index] = value
    return fine


def _byte_residual(actual: np.ndarray, expected: np.ndarray) -> float:
    if array_descriptor(actual) != array_descriptor(expected):
        return 1.0
    return 0.0


def _artifact_payload(record: ActiveOrganCertificate) -> dict[str, Any]:
    return {
        "source_record": record.source_record,
        "state_digest": record.state_digest,
        "atom_order": record.atom_order,
        "type_order": record.type_order,
        "source_order": record.source_order,
        "fine_fan": record.fine_fan,
        "type_parent": record.type_parent,
        "source_parent": record.source_parent,
        "organ_parent": record.organ_parent,
        "coarsening_maps": record.coarsening_maps,
        "organ_lift": record.organ_lift,
        "identity_payloads": record.identity_payloads,
        "identity_payload_digest": record.identity_payload_digest,
    }


def _exact_json_equal(actual: Any, expected: Any) -> bool:
    """Type- and byte-exact equality for canonical JSON-like certificate payloads."""
    if type(actual) is not type(expected):
        return False
    if isinstance(expected, dict):
        return set(actual) == set(expected) and all(
            _exact_json_equal(actual[key], expected[key]) for key in expected
        )
    if isinstance(expected, (list, tuple)):
        return len(actual) == len(expected) and all(
            _exact_json_equal(left, right) for left, right in zip(actual, expected, strict=True)
        )
    if isinstance(expected, float):
        return np.asarray(actual, np.float64).tobytes() == np.asarray(expected, np.float64).tobytes()
    return bool(actual == expected)


def _is_typed_na(value: Any) -> bool:
    return bool(
        isinstance(value, Mapping)
        and set(value) == {"NA"}
        and type(value["NA"]) is str
        and value["NA"].strip()
    )


def _manifest_array(
    wrapped: Any,
    *,
    dtype: np.dtype,
    shape: tuple[int, ...],
) -> np.ndarray:
    """Decode one canonical array descriptor while preserving dtype, shape, order, and bytes."""
    dtype = np.dtype(dtype)
    if not isinstance(wrapped, Mapping) or set(wrapped) != {"__array__"}:
        raise ValueError("array payload is not canonically tagged")
    descriptor = wrapped["__array__"]
    required = {"dtype", "shape", "order", "bytes_hex"}
    if not isinstance(descriptor, Mapping) or set(descriptor) != required:
        raise ValueError("array descriptor field set drift")
    if type(descriptor["dtype"]) is not str or descriptor["dtype"] != dtype.str:
        raise ValueError("array descriptor dtype drift")
    if (
        type(descriptor["shape"]) is not list
        or any(type(size) is not int for size in descriptor["shape"])
        or descriptor["shape"] != list(shape)
    ):
        raise ValueError("array descriptor shape drift")
    if type(descriptor["order"]) is not str or descriptor["order"] != "C":
        raise ValueError("array descriptor order drift")
    if type(descriptor["bytes_hex"]) is not str:
        raise ValueError("array descriptor bytes must be hexadecimal text")
    try:
        raw = bytes.fromhex(descriptor["bytes_hex"])
    except ValueError as exc:
        raise ValueError("array descriptor bytes are not valid hexadecimal") from exc
    expected_size = int(np.prod(shape, dtype=np.int64)) * dtype.itemsize
    if len(raw) != expected_size:
        raise ValueError("array descriptor byte length drift")
    array = np.frombuffer(raw, dtype=dtype).copy().reshape(shape)
    if dtype.kind != "b" and not np.all(np.isfinite(array)):
        raise ValueError("array descriptor contains non-finite data")
    if not _exact_json_equal(dict(descriptor), array_descriptor(array)):
        raise ValueError("array descriptor is not in canonical byte form")
    return array


def _identity_array_mismatches(
    identity_payloads: Any,
    arrays: Mapping[str, np.ndarray],
) -> tuple[str, ...]:
    """Return OA-01 array bindings not reproduced by the stored canonical identity payload."""
    bindings = (
        ("source", "bridge", "bridge"),
        ("source", "source", "source"),
        ("source", "preactivation", "preactivation"),
        ("source", "active", "active"),
        ("source", "hidden", "hidden"),
        ("consumer", "margin_consumer", "margin_consumer"),
    )
    mismatches: list[str] = []
    for member, payload_key, array_key in bindings:
        try:
            member_payload = identity_payloads[member]
            wrapped = member_payload[payload_key]
            if not isinstance(wrapped, Mapping) or set(wrapped) != {"__array__"}:
                raise ValueError("array payload is not canonically tagged")
            descriptor = wrapped["__array__"]
            if not isinstance(descriptor, Mapping) or not _exact_json_equal(
                dict(descriptor), array_descriptor(arrays[array_key])
            ):
                raise ValueError("array descriptor drift")
        except (KeyError, TypeError, ValueError):
            mismatches.append(f"{member}.{payload_key}")
    return tuple(mismatches)


def _identity_order_mismatches(
    identity_payloads: Any,
    *,
    type_order: Sequence[str],
    source_order: Sequence[str],
    atom_order: Sequence[Sequence[str]],
) -> tuple[str, ...]:
    """Bind semantic row labels to the frame and artifact payloads, not merely to product shape."""
    expected = (
        ("frame.hidden_axes", [str(value) for value in type_order]),
        ("frame.source_labels", [str(value) for value in source_order]),
        ("artifact.atom_order", [[str(part) for part in atom] for atom in atom_order]),
    )
    mismatches: list[str] = []
    for path, value in expected:
        member, key = path.split(".", 1)
        try:
            actual = identity_payloads[member][key]
        except (KeyError, TypeError):
            mismatches.append(path)
            continue
        if not _exact_json_equal(actual, value):
            mismatches.append(path)
    return tuple(mismatches)


def _identity_contract_mismatches(
    identity_payloads: Any,
    arrays: Mapping[str, np.ndarray],
    *,
    atom_order: Sequence[Sequence[str]],
) -> tuple[str, ...]:
    """Replay the frozen FP-10 state, frame, program, committee, reference, and policy schema."""
    mismatches: list[str] = []

    def member(name: str, keys: set[str]) -> dict[str, Any] | None:
        value = identity_payloads.get(name) if isinstance(identity_payloads, Mapping) else None
        if type(value) is not dict or set(value) != keys:
            mismatches.append(f"{name}.__fields__")
            return None
        return value

    def literal(path: str, actual: Any, expected: Any) -> None:
        if not _exact_json_equal(actual, expected):
            mismatches.append(path)

    def manifest_array_at(
        payload: Mapping[str, Any] | None,
        key: str,
        *,
        dtype: np.dtype,
        shape: tuple[int, ...],
        path: str,
    ) -> np.ndarray | None:
        if payload is None or key not in payload:
            if path not in mismatches:
                mismatches.append(path)
            return None
        try:
            return _manifest_array(payload[key], dtype=dtype, shape=shape)
        except (KeyError, TypeError, ValueError):
            mismatches.append(path)
            return None

    source_payload = member(
        "source",
        {
            "plant",
            "state_id",
            "bridge",
            "source",
            "preactivation",
            "active",
            "hidden",
            "logits",
            "controller",
            "memory",
            "external_tape",
        },
    )
    state_id: str | None = None
    if source_payload is not None:
        literal("source.plant", source_payload["plant"], _OA01_PLANT_ID)
        if type(source_payload["state_id"]) is not str or not source_payload["state_id"].strip():
            mismatches.append("source.state_id")
        else:
            state_id = source_payload["state_id"]
        for key in ("controller", "memory", "external_tape"):
            if not _is_typed_na(source_payload[key]):
                mismatches.append(f"source.{key}")

    frame_payload = member(
        "frame",
        {"source_basis", "source_labels", "hidden_basis", "hidden_axes"},
    )
    if frame_payload is not None:
        literal("frame.source_labels", frame_payload["source_labels"], list(_OA01_SOURCE_ORDER))
        literal("frame.hidden_axes", frame_payload["hidden_axes"], list(_OA01_TYPE_ORDER))
        source_basis = manifest_array_at(
            frame_payload,
            "source_basis",
            dtype=np.dtype(np.float64),
            shape=(2, 2),
            path="frame.source_basis",
        )
        hidden_basis = manifest_array_at(
            frame_payload,
            "hidden_basis",
            dtype=np.dtype(np.float64),
            shape=(2, 2),
            path="frame.hidden_basis",
        )
        if source_basis is not None and _byte_residual(source_basis, np.eye(2, dtype=np.float64)) != 0.0:
            mismatches.append("frame.source_basis")
        if hidden_basis is not None and _byte_residual(hidden_basis, np.eye(2, dtype=np.float64)) != 0.0:
            mismatches.append("frame.hidden_basis")

    consumer_payload = member(
        "consumer",
        {
            "readout",
            "margin_direction",
            "margin_consumer",
            "orientation",
            "support_order",
            "processor",
        },
    )
    readout = manifest_array_at(
        consumer_payload,
        "readout",
        dtype=np.dtype(np.float64),
        shape=(2, 2),
        path="consumer.readout",
    )
    margin_direction = manifest_array_at(
        consumer_payload,
        "margin_direction",
        dtype=np.dtype(np.float64),
        shape=(2,),
        path="consumer.margin_direction",
    )
    manifest_margin_consumer = manifest_array_at(
        consumer_payload,
        "margin_consumer",
        dtype=np.dtype(np.float64),
        shape=(2,),
        path="consumer.margin_consumer",
    )
    if consumer_payload is not None:
        literal(
            "consumer.orientation",
            consumer_payload["orientation"],
            "positive_logit_0_minus_logit_1",
        )
        literal("consumer.support_order", consumer_payload["support_order"], list(_OA01_SUPPORT_ORDER))
        literal(
            "consumer.processor",
            consumer_payload["processor"],
            "exact_fp64_support_mean_centering",
        )
    if readout is not None and _byte_residual(readout, _OA01_READOUT) != 0.0:
        mismatches.append("consumer.readout")
    if margin_direction is not None and _byte_residual(margin_direction, _OA01_MARGIN_DIRECTION) != 0.0:
        mismatches.append("consumer.margin_direction")
    if (
        readout is not None
        and margin_direction is not None
        and _byte_residual(margin_direction @ readout, arrays["margin_consumer"]) != 0.0
    ):
        mismatches.append("consumer.margin_consumer_equation")
    if (
        manifest_margin_consumer is not None
        and _byte_residual(manifest_margin_consumer, arrays["margin_consumer"]) != 0.0
    ):
        mismatches.append("consumer.margin_consumer")

    artifact_payload = member(
        "artifact",
        {
            "plant_id",
            "bridge",
            "readout",
            "beta",
            "margin_direction",
            "active_rule",
            "zero_rows",
            "atom_order",
            "delivery_order",
        },
    )
    artifact_bridge = manifest_array_at(
        artifact_payload,
        "bridge",
        dtype=np.dtype(np.float64),
        shape=(2, 2),
        path="artifact.bridge",
    )
    artifact_readout = manifest_array_at(
        artifact_payload,
        "readout",
        dtype=np.dtype(np.float64),
        shape=(2, 2),
        path="artifact.readout",
    )
    beta = manifest_array_at(
        artifact_payload,
        "beta",
        dtype=np.dtype(np.float64),
        shape=(2,),
        path="artifact.beta",
    )
    artifact_margin_direction = manifest_array_at(
        artifact_payload,
        "margin_direction",
        dtype=np.dtype(np.float64),
        shape=(2,),
        path="artifact.margin_direction",
    )
    if artifact_payload is not None:
        literal("artifact.plant_id", artifact_payload["plant_id"], _OA01_PLANT_ID)
        literal("artifact.active_rule", artifact_payload["active_rule"], "preactivation>0")
        literal(
            "artifact.zero_rows",
            artifact_payload["zero_rows"],
            "retain_structural_positive_zero",
        )
        literal(
            "artifact.atom_order",
            artifact_payload["atom_order"],
            [[str(part) for part in atom] for atom in atom_order],
        )
        literal("artifact.delivery_order", artifact_payload["delivery_order"], "sequential_atom_order")
    for path, actual, expected in (
        ("artifact.bridge", artifact_bridge, _OA01_BRIDGE),
        ("artifact.readout", artifact_readout, _OA01_READOUT),
        ("artifact.beta", beta, _OA01_BETA),
        ("artifact.margin_direction", artifact_margin_direction, _OA01_MARGIN_DIRECTION),
    ):
        if actual is not None and _byte_residual(actual, expected) != 0.0:
            mismatches.append(path)
    if _byte_residual(arrays["bridge"], _OA01_BRIDGE) != 0.0:
        mismatches.append("source.bridge_program")

    logits = manifest_array_at(
        source_payload,
        "logits",
        dtype=np.dtype(np.float64),
        shape=(2,),
        path="source.logits",
    )
    if logits is not None and readout is not None and beta is not None:
        expected_logits = readout @ arrays["hidden"] + beta
        if _byte_residual(logits, expected_logits) != 0.0:
            mismatches.append("source.logits_equation")

    branch_payload = member("branch", {"native_branch", "margin_sign_rule"})
    native_branch: int | None = None
    if branch_payload is not None:
        if type(branch_payload["native_branch"]) is not int or branch_payload["native_branch"] not in (0, 1):
            mismatches.append("branch.native_branch")
        else:
            native_branch = branch_payload["native_branch"]
        literal(
            "branch.margin_sign_rule",
            branch_payload["margin_sign_rule"],
            "0 if margin>0 else 1",
        )
    if logits is not None and margin_direction is not None:
        margin = float(margin_direction @ logits)
        expected_branch = 0 if margin > 0.0 else 1 if margin < 0.0 else -1
        if native_branch != expected_branch:
            mismatches.append("branch.margin_equation")

    committee_payload = identity_payloads.get("committee") if isinstance(identity_payloads, Mapping) else None
    if native_branch in (0, 1) and logits is not None and margin_direction is not None and beta is not None:
        fine = _expected_fine(arrays["bridge"], arrays["source"], arrays["active"], arrays["margin_consumer"])
        prior = float(margin_direction @ beta)
        oriented = (1.0 if native_branch == 0 else -1.0) * np.concatenate(
            [fine, np.array([prior], np.float64)]
        )
        oriented[oriented == 0.0] = 0.0
        margin_magnitude = abs(float(margin_direction @ logits))
        positive = sorted(
            ((float(value), index) for index, value in enumerate(oriented) if value > 0.0),
            key=lambda item: (-item[0], item[1]),
        )
        cumulative = 0.0
        k_star = 0
        for value, _index in positive:
            cumulative += value
            k_star += 1
            if cumulative >= margin_magnitude:
                break
        if cumulative < margin_magnitude or not positive:
            mismatches.append("committee.closure")
        else:
            from itertools import combinations

            multiplicity = sum(
                1
                for subset in combinations(positive, k_star)
                if sum(value for value, _index in subset) >= margin_magnitude
            )
            canonical_member = _OA01_ROW_IDS[positive[0][1]]
            fan_key = "complete_fan" if native_branch == 0 else "complete_fan_oriented_to_branch"
            expected_committee = {
                "kind": "decision_committee",
                fan_key: [float(value) for value in oriented],
                "row_ids": list(_OA01_ROW_IDS),
                "k_star": int(k_star),
                "canonical_member": canonical_member,
                "multiplicity": int(multiplicity),
            }
            if not _exact_json_equal(committee_payload, expected_committee):
                mismatches.append("committee")
    elif type(committee_payload) is not dict:
        mismatches.append("committee")

    metric_payload = member(
        "metric",
        {"array_dtype", "hidden_metric", "signed_fan_tv", "residual_floor"},
    )
    if metric_payload is not None:
        literal("metric.array_dtype", metric_payload["array_dtype"], "float64")
        literal("metric.hidden_metric", metric_payload["hidden_metric"], "ordered_euclidean")
        literal("metric.signed_fan_tv", metric_payload["signed_fan_tv"], "l1_total_variation")
        literal("metric.residual_floor", metric_payload["residual_floor"], 0.0)

    reference_payload = identity_payloads.get("reference") if isinstance(identity_payloads, Mapping) else None
    if not _is_typed_na(reference_payload):
        mismatches.append("reference")

    policy_payload = member(
        "policy",
        {"support_order", "processor", "tie_rule", "branch_rule", "population_order", "weights"},
    )
    if policy_payload is not None:
        literal("policy.support_order", policy_payload["support_order"], list(_OA01_SUPPORT_ORDER))
        literal("policy.processor", policy_payload["processor"], "exact_fp64_support_mean_centering")
        literal("policy.tie_rule", policy_payload["tie_rule"], "lower_index_only_after_exact_score_tie")
        literal("policy.branch_rule", policy_payload["branch_rule"], "argmax_two_logits")
        if state_id is not None:
            literal("policy.population_order", policy_payload["population_order"], [state_id])
        literal("policy.weights", policy_payload["weights"], "uniform")

    return tuple(dict.fromkeys(mismatches))


def _complete_state_digest(identity_payloads: Mapping[str, Any]) -> str:
    """Digest FP-10's declared complete state, including branch and explicit state NAs."""
    return payload_digest(
        {
            "complete_state": identity_payloads["source"],
            "branch": identity_payloads["branch"],
        }
    )


def _json_array_leaf_contract(
    value: Any,
    shape: tuple[int, ...],
    leaf_type: type,
) -> bool:
    if not shape:
        return type(value) is leaf_type
    return bool(
        type(value) is list
        and len(value) == shape[0]
        and all(_json_array_leaf_contract(item, shape[1:], leaf_type) for item in value)
    )


def _source_record_arrays(
    value: Any,
    *,
    n_types: int,
    n_sources: int,
) -> tuple[dict[str, np.ndarray], tuple[tuple[str, str], ...]]:
    """Replay the exact fp64/bool OA-01 source-record contract without trusting stored dtypes."""
    fields = (
        "bridge",
        "source",
        "preactivation",
        "active",
        "hidden",
        "margin_consumer",
    )
    if type(value) is not dict:
        return {}, (("source_record", "source record must be a mapping"),)
    record = dict(value)
    expected_keys = set(fields) | {"dtypes"}
    problems: list[tuple[str, str]] = []
    if set(record) != expected_keys:
        problems.append(("source_record", "source record field set drift"))
    dtypes = record.get("dtypes")
    if type(dtypes) is not dict:
        problems.append(("source_record.dtypes", "dtype declarations must be a mapping"))
        dtypes = {}
    elif set(dtypes) != set(fields):
        problems.append(("source_record.dtypes", "dtype declaration field set drift"))

    specs = {
        "bridge": (np.dtype(np.float64), (n_types, n_sources)),
        "source": (np.dtype(np.float64), (n_sources,)),
        "preactivation": (np.dtype(np.float64), (n_types,)),
        "active": (np.dtype(np.bool_), (n_types,)),
        "hidden": (np.dtype(np.float64), (n_types,)),
        "margin_consumer": (np.dtype(np.float64), (n_types,)),
    }
    arrays: dict[str, np.ndarray] = {}
    for name, (expected_dtype, expected_shape) in specs.items():
        if type(dtypes.get(name)) is not str or dtypes.get(name) != expected_dtype.str:
            problems.append((f"source_record.dtypes.{name}", f"expected {expected_dtype.str}"))
        if name not in record:
            problems.append((f"source_record.{name}", "array value is absent"))
            continue
        leaf_type = bool if expected_dtype.kind == "b" else float
        if not _json_array_leaf_contract(record[name], expected_shape, leaf_type):
            problems.append(
                (f"source_record.{name}", f"expected exact JSON {leaf_type.__name__} leaves at {expected_shape}")
            )
        try:
            observed = np.asarray(record[name])
            array = np.asarray(record[name], dtype=expected_dtype)
        except (TypeError, ValueError) as exc:
            problems.append((f"source_record.{name}", str(exc)))
            continue
        if observed.dtype != expected_dtype:
            problems.append(
                (f"source_record.{name}", f"expected JSON/in-memory dtype {expected_dtype.str}, got {observed.dtype.str}")
            )
        if array.shape != expected_shape:
            problems.append(
                (f"source_record.{name}", f"expected shape {expected_shape}, got {array.shape}")
            )
        elif expected_dtype.kind != "b" and not np.all(np.isfinite(array)):
            problems.append((f"source_record.{name}", "array contains non-finite data"))
        arrays[name] = np.ascontiguousarray(array)
    return arrays, tuple(problems)


def _canonical_float_vector(value: Any, size: int) -> bool:
    """True only for the strict JSON/live fp64 vector form emitted by this certificate."""
    return bool(
        isinstance(value, (tuple, list))
        and len(value) == size
        and all(type(item) is float and np.isfinite(item) for item in value)
    )


def _canonical_float_mapping(value: Any, keys: set[str]) -> bool:
    return bool(
        type(value) is dict
        and set(value) == keys
        and all(type(value[key]) is float and np.isfinite(value[key]) for key in keys)
    )


def active_organ_certificate(
    *,
    certificate_id: str,
    bridge: np.ndarray,
    source: np.ndarray,
    preactivation: np.ndarray,
    active: np.ndarray,
    hidden: np.ndarray,
    margin_consumer: np.ndarray,
    type_order: Sequence[str],
    source_order: Sequence[str],
    atom_order: Sequence[Sequence[str]],
    fine_fan: np.ndarray,
    type_parent: np.ndarray,
    source_parent: np.ndarray,
    organ_parent: float,
    identity_binding: Mapping[str, Any],
    identity_payloads: Mapping[str, Any],
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
) -> ActiveOrganCertificate:
    """Build the OA-01 plant certificate from already-read arrays and declared parents."""
    certificate_id = str(certificate_id)
    if not certificate_id.strip():
        refusal = TerminalRefusal("descriptor_mismatch", {"field": "certificate_id"})
        return _refused(
            refusal,
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    type_names = tuple(type_order)
    source_names = tuple(source_order)
    if (
        any(type(value) is not str for value in type_names + source_names)
        or type_names != _OA01_TYPE_ORDER
        or source_names != _OA01_SOURCE_ORDER
    ):
        refusal = TerminalRefusal("atom_roster_mismatch", {"where": "type_or_source_order"})
        return _refused(
            refusal,
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    expected_roster = _canonical_roster(type_names, source_names)
    try:
        supplied_roster = tuple(tuple(atom) for atom in atom_order)
    except TypeError:
        supplied_roster = ()
    if any(type(part) is not str for atom in supplied_roster for part in atom):
        supplied_roster = ()
    if supplied_roster != expected_roster:
        refusal = TerminalRefusal(
            "atom_roster_mismatch",
            {"expected": [list(atom) for atom in expected_roster], "actual": [list(atom) for atom in supplied_roster]},
        )
        return _refused(
            refusal,
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    n_types, n_sources = len(type_names), len(source_names)
    arrays: dict[str, np.ndarray] = {}
    specs = (
        ("bridge", bridge, np.float64, (n_types, n_sources)),
        ("source", source, np.float64, (n_sources,)),
        ("preactivation", preactivation, np.float64, (n_types,)),
        ("active", active, np.bool_, (n_types,)),
        ("hidden", hidden, np.float64, (n_types,)),
        ("margin_consumer", margin_consumer, np.float64, (n_types,)),
        ("fine_fan", fine_fan, np.float64, (n_types * n_sources,)),
        ("type_parent", type_parent, np.float64, (n_types,)),
        ("source_parent", source_parent, np.float64, (n_sources,)),
    )
    for name, value, dtype, shape in specs:
        array, refusal = _array(name, value, dtype=np.dtype(dtype), shape=shape)
        if refusal is not None:
            return _refused(
                refusal,
                certificate_id=certificate_id,
                identity_binding=identity_binding,
                identity_schema_version=identity_schema_version,
            )
        arrays[name] = array  # type: ignore[assignment]

    organ_array = np.asarray(organ_parent)
    if organ_array.shape != () or organ_array.dtype != np.dtype(np.float64):
        refusal = TerminalRefusal(
            "array_contract_mismatch",
            {
                "name": "organ_parent",
                "expected_dtype": np.dtype(np.float64).str,
                "actual_dtype": organ_array.dtype.str,
                "expected_shape": [],
                "actual_shape": list(organ_array.shape),
            },
        )
        return _refused(
            refusal,
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    organ_value = float(organ_array)
    if not np.isfinite(organ_value):
        refusal = TerminalRefusal("non_finite_input", {"name": "organ_parent"})
        return _refused(
            refusal,
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    expected_preactivation = arrays["bridge"] @ arrays["source"]
    if _byte_residual(expected_preactivation, arrays["preactivation"]) != 0.0:
        refusal = TerminalRefusal(
            "state_equation_mismatch",
            {"equation": "preactivation=bridge@source"},
        )
        return _refused(
            refusal,
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    expected_active = arrays["preactivation"] > 0.0
    if not np.array_equal(expected_active, arrays["active"]):
        refusal = TerminalRefusal("active_mask_mismatch", {"rule": "preactivation>0"})
        return _refused(
            refusal,
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    expected_hidden = np.maximum(arrays["preactivation"], 0.0)
    expected_hidden[expected_hidden == 0.0] = 0.0
    if _byte_residual(expected_hidden, arrays["hidden"]) != 0.0:
        refusal = TerminalRefusal("state_equation_mismatch", {"equation": "hidden=relu(preactivation)"})
        return _refused(
            refusal,
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    try:
        canonical_payloads = manifest_payload(identity_payloads)
        expected_identity = canonical_identity_binding(canonical_payloads)
        identity_payload_hash = payload_digest(canonical_payloads)
    except (TypeError, ValueError) as error:
        refusal = TerminalRefusal("manifest_unserializable", {"error": str(error)})
        return _refused(
            refusal,
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    identity_issues = identity_binding_issues(
        identity_binding,
        expected=expected_identity,
        identity_schema_version=identity_schema_version,
    )
    if identity_issues:
        reason = identity_issues[0]
        refusal = TerminalRefusal(reason, {"issues": list(identity_issues)})
        return _refused(
            refusal,
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    source_identity_mismatches = _identity_array_mismatches(canonical_payloads, arrays)
    order_identity_mismatches = _identity_order_mismatches(
        canonical_payloads,
        type_order=type_names,
        source_order=source_names,
        atom_order=expected_roster,
    )
    contract_identity_mismatches = _identity_contract_mismatches(
        canonical_payloads,
        arrays,
        atom_order=expected_roster,
    )
    identity_mismatches = (
        source_identity_mismatches
        + order_identity_mismatches
        + contract_identity_mismatches
    )
    if identity_mismatches:
        refusal = TerminalRefusal(
            "identity_binding_mismatch",
            {"structural_mismatches": list(identity_mismatches)},
        )
        return _refused(
            refusal,
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    maps = _coarsening_maps(n_types, n_sources)
    pi_type = np.asarray(maps["pi_type"], np.float64)
    pi_source = np.asarray(maps["pi_source"], np.float64)
    pi_organ = np.asarray(maps["pi_organ"], np.float64)
    expected_fine = _expected_fine(
        arrays["bridge"], arrays["source"], arrays["active"], arrays["margin_consumer"]
    )
    learned_margin = float(arrays["margin_consumer"] @ arrays["hidden"])
    child_residual = max(
        float(np.max(np.abs(arrays["fine_fan"] - expected_fine))),
        abs(float(arrays["fine_fan"].sum()) - learned_margin),
        _byte_residual(arrays["fine_fan"], expected_fine),
    )

    recovered_type = pi_type @ arrays["fine_fan"]
    recovered_source = pi_source @ arrays["fine_fan"]
    recovered_organ = pi_organ @ arrays["fine_fan"]
    parent_residuals = {
        "type": max(
            float(np.max(np.abs(recovered_type - arrays["type_parent"]))),
            _byte_residual(recovered_type, arrays["type_parent"]),
        ),
        "source": max(
            float(np.max(np.abs(recovered_source - arrays["source_parent"]))),
            _byte_residual(recovered_source, arrays["source_parent"]),
        ),
        "organ": max(abs(float(recovered_organ[0]) - organ_value), 0.0),
    }

    tv_child = float(np.abs(arrays["fine_fan"]).sum())
    tv_parents = {
        "type": float(np.abs(arrays["type_parent"]).sum()),
        "source": float(np.abs(arrays["source_parent"]).sum()),
        "organ": abs(organ_value),
    }
    net = float(arrays["fine_fan"].sum())
    if net == 0.0:
        refusal = TerminalRefusal("state_equation_mismatch", {"equation": "admitted organ net must be nonzero"})
        return _refused(
            refusal,
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    kappa_child = float(tv_child / abs(net))
    kappa_parents = {name: float(value / abs(net)) for name, value in tv_parents.items()}

    source_record = {
        "bridge": arrays["bridge"].tolist(),
        "source": arrays["source"].tolist(),
        "preactivation": arrays["preactivation"].tolist(),
        "active": arrays["active"].tolist(),
        "hidden": arrays["hidden"].tolist(),
        "margin_consumer": arrays["margin_consumer"].tolist(),
        "dtypes": {
            "bridge": arrays["bridge"].dtype.str,
            "source": arrays["source"].dtype.str,
            "preactivation": arrays["preactivation"].dtype.str,
            "active": arrays["active"].dtype.str,
            "hidden": arrays["hidden"].dtype.str,
            "margin_consumer": arrays["margin_consumer"].dtype.str,
        },
    }
    state_digest = _complete_state_digest(canonical_payloads)
    identity_digest = identity_binding_digest(identity_binding)
    atom_ids = tuple(f"{type_name}:{source_name}" for type_name, source_name in expected_roster)
    child_fan = {
        atom_id: float(value) for atom_id, value in zip(atom_ids, arrays["fine_fan"], strict=True)
    }
    organ_lift = attach_fan_lift(
        child_fan,
        {atom_id: "active_organ" for atom_id in atom_ids},
        lift_id=f"{certificate_id}:active_cells.pushes.active_organ_plant",
        child_grain="fan.cell.active_plant",
        parent_grain="fan.organ.active_plant",
        coarsening_name="pi_organ",
        coarsening_kind="complete_active_organ_pushforward",
        declared_parent={"active_organ": organ_value},
        child_residual=float(child_residual),
        read_identity_digest=state_digest,
        identity=identity_binding,
        scored=True,
        residual_floor=0.0,
        maturity="GATED_PLANT",
        fm_refs=("FM.245", "FM.766", "FM.767"),
        theory_refs=("C102", "C105", "C108"),
    )

    provisional = ActiveOrganCertificate(
        schema_version=TERMINAL_SCHEMA_VERSION,
        certificate_id=certificate_id,
        source_record=source_record,
        state_digest=state_digest,
        atom_order=expected_roster,
        type_order=type_names,
        source_order=source_names,
        fine_fan=tuple(float(value) for value in arrays["fine_fan"]),
        type_parent=tuple(float(value) for value in arrays["type_parent"]),
        source_parent=tuple(float(value) for value in arrays["source_parent"]),
        organ_parent=organ_value,
        coarsening_maps=maps,
        organ_lift=organ_lift.as_dict(),
        child_residual=float(child_residual),
        parent_residuals=parent_residuals,
        signed_tv_child=tv_child,
        signed_tv_parents=tv_parents,
        net_mass=net,
        kappa_child=kappa_child,
        kappa_parents=kappa_parents,
        identity_schema_version=identity_schema_version,
        identity_payloads=canonical_payloads,
        identity_binding={member: identity_binding[member] for member in IDENTITY_MEMBERS},
        identity_binding_digest=identity_digest,
        identity_payload_digest=identity_payload_hash,
        artifact_digest="",
        certificate_digest="",
        void=None,
    )
    artifact_hash = payload_digest(_artifact_payload(provisional))
    provisional = replace(provisional, artifact_digest=artifact_hash)
    certificate_hash = payload_digest(_certificate_payload(provisional, include_digest=False))
    return replace(provisional, certificate_digest=certificate_hash)


def validate_active_organ_certificate(
    record: ActiveOrganCertificate,
    *,
    expected_identity_binding: Mapping[str, Any] | None = None,
    expected_identity_payload_digest: str | None = None,
) -> ValidationReport:
    """Independently replay the OA-01 record and return every detected issue."""
    issues: list[ProtocolIssue] = []

    def error(code: str, path: str, message: str) -> None:
        issues.append(ProtocolIssue(code=code, path=path, message=message))

    if isinstance(record.void, TerminalRefusal):
        error("UPSTREAM_REFUSAL", "void", repr(record.void))
        return ValidationReport(issues=tuple(issues))
    if record.void is not None:
        error(
            "VOID_STATE_MISMATCH",
            "void",
            "a live OA-01 certificate must carry void=None",
        )
    if type(record.schema_version) is not int or record.schema_version != TERMINAL_SCHEMA_VERSION:
        error("SCHEMA_VERSION_MISMATCH", "schema_version", "terminal schema version drift")
    if type(record.certificate_id) is not str or not record.certificate_id.strip():
        error("DESCRIPTOR_MISMATCH", "certificate_id", "certificate id must be non-empty text")
    if type(record.identity_schema_version) is not str:
        error(
            "IDENTITY_SCHEMA_MISMATCH",
            "identity_schema_version",
            "identity schema version must be text",
        )
    for code in identity_binding_issues(
        record.identity_binding,
        expected=expected_identity_binding,
        identity_schema_version=record.identity_schema_version,
    ):
        error(code.upper(), "identity_binding", code)

    canonical_payloads: Mapping[str, Any] | None = None
    if not isinstance(record.identity_payloads, Mapping):
        error(
            "IDENTITY_PAYLOAD_MISMATCH",
            "identity_payloads",
            "stored identity payloads must be a canonical mapping",
        )
    else:
        try:
            normalized_payloads = manifest_payload(record.identity_payloads)
            if not isinstance(normalized_payloads, Mapping):
                raise ValueError("normalized identity payloads are not a mapping")
            canonical_payloads = normalized_payloads
            if encode_terminal(record.identity_payloads) != canonical_payloads:
                error(
                    "IDENTITY_PAYLOAD_MISMATCH",
                    "identity_payloads",
                    "stored identity payloads are not in canonical descriptor form",
                )
            replayed_binding = canonical_identity_binding(canonical_payloads)
            if dict(record.identity_binding) != replayed_binding:
                error(
                    "IDENTITY_PAYLOAD_BINDING_MISMATCH",
                    "identity_binding",
                    "identity binding does not replay from the stored payloads",
                )
            replayed_payload_digest = payload_digest(canonical_payloads)
            if record.identity_payload_digest != replayed_payload_digest:
                error(
                    "IDENTITY_PAYLOAD_DIGEST_MISMATCH",
                    "identity_payload_digest",
                    "identity payload digest does not replay from the stored payloads",
                )
        except (KeyError, TypeError, ValueError) as exc:
            error("IDENTITY_PAYLOAD_MISMATCH", "identity_payloads", str(exc))
    if (
        expected_identity_payload_digest is not None
        and record.identity_payload_digest != expected_identity_payload_digest
    ):
        error("IDENTITY_PAYLOAD_DIGEST_MISMATCH", "identity_payload_digest", "plant identity payload drift")

    try:
        bad_diagnostic_contract = False
        for field in (
            "child_residual",
            "signed_tv_child",
            "net_mass",
            "kappa_child",
            "organ_parent",
        ):
            value = getattr(record, field)
            if type(value) is not float or not np.isfinite(value):
                bad_diagnostic_contract = True
                error(
                    "VALUE_CONTRACT_MISMATCH",
                    field,
                    "diagnostic scalars must be canonical finite JSON floats",
                )
        for field, keys in (
            ("parent_residuals", {"type", "source", "organ"}),
            ("signed_tv_parents", {"type", "source", "organ"}),
            ("kappa_parents", {"type", "source", "organ"}),
        ):
            if not _canonical_float_mapping(getattr(record, field), keys):
                bad_diagnostic_contract = True
                error(
                    "VALUE_CONTRACT_MISMATCH",
                    field,
                    "diagnostic maps must have the exact key set and finite JSON-float leaves",
                )
        if bad_diagnostic_contract:
            raise ValueError("OA-01 diagnostic wire contract does not replay")

        if (
            not isinstance(record.type_order, (tuple, list))
            or not isinstance(record.source_order, (tuple, list))
            or any(type(value) is not str for value in record.type_order)
            or any(type(value) is not str for value in record.source_order)
        ):
            error("ATOM_ROSTER_MISMATCH", "type_order", "type/source orders must be string sequences")
            raise ValueError("type/source order wire contract does not replay")
        type_order = tuple(record.type_order)
        source_order = tuple(record.source_order)
        if type_order != _OA01_TYPE_ORDER or source_order != _OA01_SOURCE_ORDER:
            error("ATOM_ROSTER_MISMATCH", "type_order", "OA-01 type/source semantics drift")
        if not isinstance(record.atom_order, (tuple, list)):
            error("ATOM_ROSTER_MISMATCH", "atom_order", "atom order must be a sequence")
            raise ValueError("atom-order wire contract does not replay")
        if any(
            not isinstance(atom, (tuple, list))
            or len(atom) != 2
            or any(type(part) is not str for part in atom)
            for atom in record.atom_order
        ):
            error("ATOM_ROSTER_MISMATCH", "atom_order", "atom members must be string pairs")
            raise ValueError("atom-order wire contract does not replay")
        roster = tuple(tuple(atom) for atom in record.atom_order)
        expected_roster = _canonical_roster(type_order, source_order)
        if roster != expected_roster:
            error("ATOM_ROSTER_MISMATCH", "atom_order", "atom roster is not the declared product order")
        source_record = dict(record.source_record)
        source_arrays, source_problems = _source_record_arrays(
            source_record,
            n_types=len(type_order),
            n_sources=len(source_order),
        )
        for path, message in source_problems:
            error("ARRAY_CONTRACT_MISMATCH", path, message)
        if source_problems:
            raise ValueError("source-record array contract does not replay")
        bridge = source_arrays["bridge"]
        source = source_arrays["source"]
        preactivation = source_arrays["preactivation"]
        active = source_arrays["active"]
        hidden = source_arrays["hidden"]
        consumer = source_arrays["margin_consumer"]
        if canonical_payloads is not None:
            source_identity_mismatches = _identity_array_mismatches(
                canonical_payloads,
                source_arrays,
            )
            if source_identity_mismatches:
                error(
                    "SOURCE_IDENTITY_MISMATCH",
                    "identity_payloads",
                    "source/consumer arrays drift from identity payloads: "
                    + ", ".join(source_identity_mismatches),
                )
            order_identity_mismatches = _identity_order_mismatches(
                canonical_payloads,
                type_order=type_order,
                source_order=source_order,
                atom_order=roster,
            )
            if order_identity_mismatches:
                error(
                    "ORDER_IDENTITY_MISMATCH",
                    "identity_payloads",
                    "type/source/atom order drifts from frame or artifact identity: "
                    + ", ".join(order_identity_mismatches),
                )
            contract_identity_mismatches = _identity_contract_mismatches(
                canonical_payloads,
                source_arrays,
                atom_order=roster,
            )
            if contract_identity_mismatches:
                error(
                    "IDENTITY_CONTRACT_MISMATCH",
                    "identity_payloads",
                    "frozen FP-10 identity/program contract drift: "
                    + ", ".join(contract_identity_mismatches),
                )
        value_contracts = (
            ("fine_fan", record.fine_fan, len(expected_roster)),
            ("type_parent", record.type_parent, len(type_order)),
            ("source_parent", record.source_parent, len(source_order)),
        )
        bad_value_contract = False
        for field, value, size in value_contracts:
            if not _canonical_float_vector(value, size):
                bad_value_contract = True
                error(
                    "VALUE_CONTRACT_MISMATCH",
                    field,
                    f"expected a canonical finite fp64 JSON vector of length {size}",
                )
        if type(record.organ_parent) is not float or not np.isfinite(record.organ_parent):
            bad_value_contract = True
            error(
                "VALUE_CONTRACT_MISMATCH",
                "organ_parent",
                "expected one canonical finite fp64 JSON scalar",
            )
        if bad_value_contract:
            raise ValueError("live OA-01 value contract does not replay")
        fine = np.asarray(record.fine_fan, np.float64)
        type_parent = np.asarray(record.type_parent, np.float64)
        source_parent = np.asarray(record.source_parent, np.float64)
        organ_parent = float(record.organ_parent)
        if _byte_residual(bridge @ source, preactivation) != 0.0:
            error("STATE_EQUATION_MISMATCH", "source_record.preactivation", "preactivation replay failed")
        if not np.array_equal(preactivation > 0.0, active):
            error("ACTIVE_MASK_MISMATCH", "source_record.active", "active-mask replay failed")
        expected_hidden = np.maximum(preactivation, 0.0)
        expected_hidden[expected_hidden == 0.0] = 0.0
        if _byte_residual(expected_hidden, hidden) != 0.0:
            error("STATE_EQUATION_MISMATCH", "source_record.hidden", "hidden replay failed")
        expected_fine = _expected_fine(bridge, source, active, consumer)
        learned_margin = float(consumer @ hidden)
        child = max(
            float(np.max(np.abs(fine - expected_fine))),
            abs(float(fine.sum()) - learned_margin),
            _byte_residual(fine, expected_fine),
        )
        maps = _coarsening_maps(len(type_order), len(source_order))
        if not _exact_json_equal(record.coarsening_maps, maps):
            error("COARSENING_MAP_MISMATCH", "coarsening_maps", "stored maps do not replay")
        pi_type = np.asarray(maps["pi_type"], np.float64)
        pi_source = np.asarray(maps["pi_source"], np.float64)
        pi_organ = np.asarray(maps["pi_organ"], np.float64)
        recovered_type = pi_type @ fine
        recovered_source = pi_source @ fine
        recovered_organ = pi_organ @ fine
        parents = {
            "type": max(
                float(np.max(np.abs(recovered_type - type_parent))),
                _byte_residual(recovered_type, type_parent),
            ),
            "source": max(
                float(np.max(np.abs(recovered_source - source_parent))),
                _byte_residual(recovered_source, source_parent),
            ),
            "organ": abs(float(recovered_organ[0]) - organ_parent),
        }
        if not _exact_json_equal(record.child_residual, child):
            error("CHILD_RESIDUAL_MISMATCH", "child_residual", "child residual does not replay")
        if not _exact_json_equal(record.parent_residuals, parents):
            error("PARENT_RESIDUAL_MISMATCH", "parent_residuals", "parent residuals do not replay")
        if child != 0.0 or any(float(value) != 0.0 for value in parents.values()):
            error("RESIDUAL_NONZERO", "residuals", "OA-01 requires exact plant closure")
        tv_child = float(np.abs(fine).sum())
        tv_parents = {
            "type": float(np.abs(type_parent).sum()),
            "source": float(np.abs(source_parent).sum()),
            "organ": abs(organ_parent),
        }
        net = float(fine.sum())
        if not _exact_json_equal(record.signed_tv_child, tv_child) or not _exact_json_equal(
            record.signed_tv_parents, tv_parents
        ):
            error("SIGNED_TV_MISMATCH", "signed_tv", "signed total variation does not replay")
        if not _exact_json_equal(record.net_mass, net):
            error("NET_MASS_MISMATCH", "net_mass", "net mass does not replay")
        if net == 0.0:
            error("ZERO_NET", "net_mass", "frozen OA-01 plant requires nonzero net")
        else:
            kappas = {name: value / abs(net) for name, value in tv_parents.items()}
            if not _exact_json_equal(record.kappa_child, tv_child / abs(net)) or not _exact_json_equal(
                record.kappa_parents, kappas
            ):
                error("KAPPA_MISMATCH", "kappa", "conditioning does not replay")
        if canonical_payloads is None:
            raise ValueError("complete-state digest cannot replay without identity payloads")
        replayed_state_digest = _complete_state_digest(canonical_payloads)
        if record.state_digest != replayed_state_digest:
            error("STATE_DIGEST_MISMATCH", "state_digest", "state digest does not replay")
        if record.identity_binding_digest != identity_binding_digest(record.identity_binding):
            error("IDENTITY_DIGEST_MISMATCH", "identity_binding_digest", "identity digest does not replay")

        lift: LiftRecord | None = None
        try:
            if not isinstance(record.organ_lift, Mapping):
                raise TypeError("embedded organ lift must be a mapping")
            lift = LiftRecord.from_mapping(record.organ_lift)
            if not _exact_json_equal(encode_terminal(record.organ_lift), lift.as_dict()):
                error(
                    "ORGAN_LIFT_INVALID",
                    "organ_lift",
                    "embedded LiftRecord contains dropped, extra, or noncanonical fields",
                )
            lift_report = validate_lift(lift)
            for lift_issue in lift_report.issues:
                error(
                    "ORGAN_LIFT_INVALID",
                    f"organ_lift.{lift_issue.path}",
                    f"{lift_issue.code}: {lift_issue.message}",
                )
        except (KeyError, TypeError, ValueError) as exc:
            error("ORGAN_LIFT_INVALID", "organ_lift", str(exc))

        if lift is not None:
            atom_ids = tuple(
                f"{type_name}:{source_name}" for type_name, source_name in expected_roster
            )
            child_fan = {
                atom_id: float(value)
                for atom_id, value in zip(atom_ids, fine, strict=True)
            }
            expected_lift = attach_fan_lift(
                child_fan,
                {atom_id: "active_organ" for atom_id in atom_ids},
                lift_id=f"{record.certificate_id}:active_cells.pushes.active_organ_plant",
                child_grain="fan.cell.active_plant",
                parent_grain="fan.organ.active_plant",
                coarsening_name="pi_organ",
                coarsening_kind="complete_active_organ_pushforward",
                declared_parent={"active_organ": organ_parent},
                child_residual=float(child),
                read_identity_digest=replayed_state_digest,
                identity=record.identity_binding,
                scored=True,
                residual_floor=0.0,
                maturity="GATED_PLANT",
                fm_refs=("FM.245", "FM.766", "FM.767"),
                theory_refs=("C102", "C105", "C108"),
            )
            if not _exact_json_equal(lift.as_dict(), expected_lift.as_dict()):
                error(
                    "ORGAN_LIFT_MISMATCH",
                    "organ_lift",
                    "embedded LiftRecord does not replay from the OA-01 child and organ parent",
                )
        if record.artifact_digest != payload_digest(_artifact_payload(record)):
            error("ARTIFACT_DIGEST_MISMATCH", "artifact_digest", "artifact digest does not replay")
        expected_certificate = payload_digest(_certificate_payload(record, include_digest=False))
        if record.certificate_digest != expected_certificate:
            error("CERTIFICATE_DIGEST_MISMATCH", "certificate_digest", "certificate digest does not replay")
    except (KeyError, TypeError, ValueError, IndexError) as exc:
        error("DESCRIPTOR_MISMATCH", "record", str(exc))

    digest = None if isinstance(record.certificate_digest, TerminalRefusal) else str(record.certificate_digest)
    return ValidationReport(issues=tuple(issues), digest=digest)

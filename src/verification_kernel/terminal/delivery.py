"""OA-04: deterministic physical delivery and no-bypass on the FP-10 plant.

The adapter sequentially sums the complete ordered OA-03a row object, then applies only the frozen
FanTower readout, affine bias, and support-mean centering.  It consumes already-read arrays and has
no model, backend, forward, policy-transition, lift, future, or natural-authority route.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, replace
from typing import Any, Mapping, Sequence

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..protocol.manifest import HASH_RE
from ..protocol.schema import ProtocolIssue, ValidationReport
from .assembly import _exact_json_equal
from .organ import (
    _OA01_ATOM_ORDER,
    _OA01_SUPPORT_ORDER,
    _array,
    _byte_residual,
    _canonical_float_mapping,
    _complete_state_digest,
    _json_array_leaf_contract,
    _manifest_array,
)
from .resultant import (
    HiddenResultantCertificate,
    _canonical_json_wire,
    _certificate_payload as _resultant_certificate_payload,
    validate_hidden_resultant_certificate,
)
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
    "HiddenDeliveryCertificate",
    "hidden_delivery_certificate",
    "validate_hidden_delivery_certificate",
]


_PARENT_NA = {"NA": "Deliver_A is a forward delivery, not a grain lift or inverse recovery"}
_RESIDUAL_KEYS = {"delivery", "logits", "centered_score", "no_bypass"}
_DELIVERY_OPERATOR = {
    "kind": "sequential_atom_order",
    "accumulator": "positive_zero_float64",
    "row_order": [list(atom) for atom in _OA01_ATOM_ORDER],
}
_BASE_PROCESSOR = "exact_fp64_support_mean_centering"
_BYPASS_PROCESSOR = "exact_fp64_support_mean_centering+declared_bypass_b_v1"
_BYPASS_PROGRAM = {
    "kind": "declared_finite_source_bypass",
    "source_equals": [1.0, 0.25],
    "logit_delta": [1.0, -1.0],
    "otherwise": [0.0, 0.0],
}
_ARRAY_SHAPES = {
    "readout": (2, 2),
    "beta": (2,),
    "delivery_trace": (4, 2),
    "delivered_raw_residual": (2,),
    "declared_raw_residual": (2,),
    "replayed_logits": (2,),
    "declared_logits": (2,),
    "replayed_centered_score": (2,),
    "declared_centered_score": (2,),
}


def _sequential_delivery(rows: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    accumulator = np.zeros(rows.shape[1], np.float64)
    trace = np.zeros_like(rows, dtype=np.float64)
    for row_index in range(rows.shape[0]):
        accumulator = np.add(accumulator, rows[row_index], dtype=np.float64)
        trace[row_index] = accumulator
    return np.ascontiguousarray(trace), np.ascontiguousarray(accumulator)


def _center(values: np.ndarray) -> np.ndarray:
    return np.ascontiguousarray(values - np.mean(values, dtype=np.float64), dtype=np.float64)


def _max_abs(left: np.ndarray, right: np.ndarray) -> float:
    return float(np.max(np.abs(left - right)))


def _array_descriptors(arrays: Mapping[str, np.ndarray]) -> dict[str, Any]:
    return {name: array_descriptor(arrays[name]) for name in _ARRAY_SHAPES}


def _identity_declaration_wire(value: Any) -> bool:
    """Accept exact array declarations without normalizing scalar or container wire types."""
    if value is None or type(value) in (str, bool, int):
        return True
    if type(value) is float:
        return np.isfinite(value)
    if type(value) is np.ndarray:
        if value.dtype.hasobject or value.dtype.fields is not None:
            return False
        if not value.flags.c_contiguous:
            return False
        if value.dtype.kind in "fc" and not np.all(np.isfinite(value)):
            return False
        return True
    if type(value) is list:
        return all(_identity_declaration_wire(item) for item in value)
    if type(value) is dict:
        return all(
            type(key) is str and _identity_declaration_wire(item)
            for key, item in value.items()
        )
    return False


def _physical_identity_projection(payloads: Mapping[str, Any]) -> dict[str, Any]:
    """Return the exact OA-03a/OA-04 coordinates that the physical chain must share."""
    source_keys = (
        "plant",
        "state_id",
        "bridge",
        "source",
        "preactivation",
        "active",
        "hidden",
        "controller",
        "memory",
        "external_tape",
    )
    consumer_keys = (
        "readout",
        "margin_direction",
        "margin_consumer",
        "orientation",
        "support_order",
    )
    artifact_keys = (
        "plant_id",
        "bridge",
        "readout",
        "beta",
        "margin_direction",
        "active_rule",
        "zero_rows",
        "atom_order",
        "delivery_order",
    )
    policy_keys = ("support_order", "tie_rule", "branch_rule")
    return {
        "source": {key: payloads["source"][key] for key in source_keys},
        "frame": payloads["frame"],
        "consumer": {key: payloads["consumer"][key] for key in consumer_keys},
        "branch": payloads["branch"],
        "metric": payloads["metric"],
        "artifact": {key: payloads["artifact"][key] for key in artifact_keys},
        "reference": payloads["reference"],
        "policy": {key: payloads["policy"][key] for key in policy_keys},
    }


def _downstream_policy_contract(payloads: Mapping[str, Any]) -> bool:
    expected_support = list(_OA01_SUPPORT_ORDER)
    consumer_processor = payloads["consumer"]["processor"]
    policy_processor = payloads["policy"]["processor"]
    if consumer_processor != policy_processor:
        return False
    if not (
        _exact_json_equal(payloads["consumer"]["support_order"], expected_support)
        and _exact_json_equal(payloads["policy"]["support_order"], expected_support)
        and payloads["artifact"]["delivery_order"] == "sequential_atom_order"
    ):
        return False
    if consumer_processor == _BASE_PROCESSOR:
        return "bypass_program" not in payloads["artifact"]
    if consumer_processor == _BYPASS_PROCESSOR:
        return _exact_json_equal(payloads["artifact"].get("bypass_program"), _BYPASS_PROGRAM)
    return False


def _declared_program_logits(
    upstream_payloads: Mapping[str, Any],
    current_payloads: Mapping[str, Any],
) -> np.ndarray:
    """Apply the only two downstream score programs frozen by FP-10."""
    base_logits = _manifest_array(
        upstream_payloads["source"]["logits"],
        dtype=np.dtype(np.float64),
        shape=(2,),
    )
    processor = current_payloads["consumer"]["processor"]
    if processor == _BASE_PROCESSOR:
        return base_logits
    if processor != _BYPASS_PROCESSOR:
        raise ValueError("undeclared downstream processor")
    source = _manifest_array(
        current_payloads["source"]["source"],
        dtype=np.dtype(np.float64),
        shape=(2,),
    )
    match = np.array(_BYPASS_PROGRAM["source_equals"], np.float64)
    delta = np.array(
        _BYPASS_PROGRAM["logit_delta"]
        if _byte_residual(source, match) == 0.0
        else _BYPASS_PROGRAM["otherwise"],
        np.float64,
    )
    return np.ascontiguousarray(base_logits + delta, dtype=np.float64)


def _expected_downstream_payloads(
    upstream_payloads: Mapping[str, Any],
    current_payloads: Mapping[str, Any],
) -> dict[str, Any]:
    """Apply the complete, finite identity transform admitted between OA-03a and OA-04."""
    expected = deepcopy(dict(upstream_payloads))
    processor = current_payloads["consumer"]["processor"]
    if processor == _BASE_PROCESSOR:
        return expected
    if processor != _BYPASS_PROCESSOR:
        raise ValueError("undeclared downstream processor")
    program_logits = _declared_program_logits(upstream_payloads, current_payloads)
    expected["source"]["logits"] = manifest_payload(program_logits)
    expected["consumer"]["processor"] = _BYPASS_PROCESSOR
    expected["policy"]["processor"] = _BYPASS_PROCESSOR
    expected["artifact"]["bypass_program"] = deepcopy(_BYPASS_PROGRAM)
    expected["policy"]["population_order"] = [
        "factor_0",
        "factor_1",
        "factor_2",
        "factor_3",
    ]
    return expected


@dataclass(frozen=True)
class HiddenDeliveryCertificate:
    """Frozen JSON-round-trippable OA-04 delivery/no-bypass certificate."""

    schema_version: int
    certificate_id: str
    atom_order: object
    support_order: object
    delivery_operator: object
    readout: object
    beta: object
    delivery_trace: object
    delivered_raw_residual: object
    declared_raw_residual: object
    replayed_logits: object
    declared_logits: object
    replayed_centered_score: object
    declared_centered_score: object
    array_descriptors: object
    state_digest: object
    upstream_state_digest: object
    hidden_resultant_certificate: object
    upstream_hidden_resultant_digest: object
    residuals: object
    r_parent: object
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
    def from_mapping(cls, value: Mapping[str, Any]) -> "HiddenDeliveryCertificate":
        raw = dict(value)
        if any(type(key) is not str for key in raw):
            raise ValueError("HiddenDeliveryCertificate keys must be strings")
        expected_fields = set(cls.__dataclass_fields__)
        missing = sorted(expected_fields - set(raw))
        extra = sorted(set(raw) - expected_fields)
        if missing or extra:
            raise ValueError(
                f"HiddenDeliveryCertificate field mismatch: missing={missing}, extra={extra}"
            )
        data = {key: decode_terminal(item) for key, item in raw.items()}
        if type(data["schema_version"]) is not int:
            raise ValueError("HiddenDeliveryCertificate schema_version must be an integer")
        if type(data["certificate_id"]) is not str:
            raise ValueError("HiddenDeliveryCertificate certificate_id must be a string")
        if type(data["identity_schema_version"]) is not str:
            raise ValueError("HiddenDeliveryCertificate identity_schema_version must be a string")
        if not isinstance(data["identity_binding"], Mapping):
            raise ValueError("HiddenDeliveryCertificate identity_binding must be a mapping")
        return cls(
            schema_version=data["schema_version"],
            certificate_id=data["certificate_id"],
            atom_order=data["atom_order"],
            support_order=data["support_order"],
            delivery_operator=data["delivery_operator"],
            readout=data["readout"],
            beta=data["beta"],
            delivery_trace=data["delivery_trace"],
            delivered_raw_residual=data["delivered_raw_residual"],
            declared_raw_residual=data["declared_raw_residual"],
            replayed_logits=data["replayed_logits"],
            declared_logits=data["declared_logits"],
            replayed_centered_score=data["replayed_centered_score"],
            declared_centered_score=data["declared_centered_score"],
            array_descriptors=data["array_descriptors"],
            state_digest=data["state_digest"],
            upstream_state_digest=data["upstream_state_digest"],
            hidden_resultant_certificate=data["hidden_resultant_certificate"],
            upstream_hidden_resultant_digest=data["upstream_hidden_resultant_digest"],
            residuals=data["residuals"],
            r_parent=data["r_parent"],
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
    record: HiddenDeliveryCertificate,
    *,
    include_digest: bool,
) -> dict[str, Any]:
    payload = {
        "schema_version": record.schema_version,
        "certificate_id": record.certificate_id,
        "atom_order": encode_terminal(record.atom_order),
        "support_order": encode_terminal(record.support_order),
        "delivery_operator": encode_terminal(record.delivery_operator),
        "readout": encode_terminal(record.readout),
        "beta": encode_terminal(record.beta),
        "delivery_trace": encode_terminal(record.delivery_trace),
        "delivered_raw_residual": encode_terminal(record.delivered_raw_residual),
        "declared_raw_residual": encode_terminal(record.declared_raw_residual),
        "replayed_logits": encode_terminal(record.replayed_logits),
        "declared_logits": encode_terminal(record.declared_logits),
        "replayed_centered_score": encode_terminal(record.replayed_centered_score),
        "declared_centered_score": encode_terminal(record.declared_centered_score),
        "array_descriptors": encode_terminal(record.array_descriptors),
        "state_digest": encode_terminal(record.state_digest),
        "upstream_state_digest": encode_terminal(record.upstream_state_digest),
        "hidden_resultant_certificate": encode_terminal(record.hidden_resultant_certificate),
        "upstream_hidden_resultant_digest": encode_terminal(
            record.upstream_hidden_resultant_digest
        ),
        "residuals": encode_terminal(record.residuals),
        "r_parent": encode_terminal(record.r_parent),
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


def _artifact_payload(record: HiddenDeliveryCertificate) -> dict[str, Any]:
    return {
        "atom_order": record.atom_order,
        "support_order": record.support_order,
        "delivery_operator": record.delivery_operator,
        "readout": record.readout,
        "beta": record.beta,
        "delivery_trace": record.delivery_trace,
        "delivered_raw_residual": record.delivered_raw_residual,
        "declared_raw_residual": record.declared_raw_residual,
        "replayed_logits": record.replayed_logits,
        "declared_logits": record.declared_logits,
        "replayed_centered_score": record.replayed_centered_score,
        "declared_centered_score": record.declared_centered_score,
        "array_descriptors": record.array_descriptors,
        "state_digest": record.state_digest,
        "upstream_state_digest": record.upstream_state_digest,
        "upstream_hidden_resultant_digest": record.upstream_hidden_resultant_digest,
        "identity_payload_digest": record.identity_payload_digest,
    }


def _refused(
    refusal: TerminalRefusal,
    *,
    certificate_id: Any,
    identity_binding: Any,
    identity_schema_version: Any,
) -> HiddenDeliveryCertificate:
    safe_certificate_id = certificate_id if type(certificate_id) is str else ""
    safe_schema = (
        identity_schema_version
        if type(identity_schema_version) is str
        else IDENTITY_SCHEMA_VERSION
    )
    binding = dict(identity_binding) if isinstance(identity_binding, Mapping) else {}
    values = {field: refusal for field in _ARRAY_SHAPES}
    return HiddenDeliveryCertificate(
        schema_version=TERMINAL_SCHEMA_VERSION,
        certificate_id=safe_certificate_id,
        atom_order=refusal,
        support_order=refusal,
        delivery_operator=refusal,
        readout=values["readout"],
        beta=values["beta"],
        delivery_trace=values["delivery_trace"],
        delivered_raw_residual=values["delivered_raw_residual"],
        declared_raw_residual=values["declared_raw_residual"],
        replayed_logits=values["replayed_logits"],
        declared_logits=values["declared_logits"],
        replayed_centered_score=values["replayed_centered_score"],
        declared_centered_score=values["declared_centered_score"],
        array_descriptors=refusal,
        state_digest=refusal,
        upstream_state_digest=refusal,
        hidden_resultant_certificate=refusal,
        upstream_hidden_resultant_digest=refusal,
        residuals=refusal,
        r_parent=refusal,
        identity_schema_version=safe_schema,
        identity_payloads=refusal,
        identity_binding=binding,
        identity_binding_digest=refusal,
        identity_payload_digest=refusal,
        artifact_digest=refusal,
        certificate_digest=refusal,
        void=refusal,
    )


def hidden_delivery_certificate(
    *,
    certificate_id: str,
    hidden_resultant: HiddenResultantCertificate,
    readout: np.ndarray,
    beta: np.ndarray,
    raw_residual: np.ndarray,
    logits: np.ndarray,
    support_order: Sequence[str],
    identity_binding: Mapping[str, Any],
    identity_payloads: Mapping[str, Any],
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
) -> HiddenDeliveryCertificate:
    """Deliver one validated OA-03a resultant through the frozen terminal plant equations."""
    if type(certificate_id) is not str or not certificate_id.strip():
        return _refused(
            TerminalRefusal(
                "descriptor_mismatch",
                {"field": "certificate_id", "actual_type": type(certificate_id).__name__},
            ),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if type(identity_schema_version) is not str:
        return _refused(
            TerminalRefusal("identity_schema_mismatch", {"where": "OA-04 identity schema"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if type(support_order) not in (list, tuple):
        return _refused(
            TerminalRefusal(
                "identity_binding_mismatch",
                {"field": "support_order", "actual_type": type(support_order).__name__},
            ),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    support = tuple(support_order)
    if support != _OA01_SUPPORT_ORDER or any(type(item) is not str for item in support):
        return _refused(
            TerminalRefusal("identity_binding_mismatch", {"field": "support_order"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    arrays: dict[str, np.ndarray] = {}
    for name, value, shape in (
        ("readout", readout, (2, 2)),
        ("beta", beta, (2,)),
        ("declared_raw_residual", raw_residual, (2,)),
        ("declared_logits", logits, (2,)),
    ):
        array, refusal = _array(name, value, dtype=np.dtype(np.float64), shape=shape)
        if refusal is not None:
            return _refused(
                refusal,
                certificate_id=certificate_id,
                identity_binding=identity_binding,
                identity_schema_version=identity_schema_version,
            )
        arrays[name] = array  # type: ignore[assignment]

    try:
        if not _identity_declaration_wire(identity_payloads):
            raise ValueError(
                "identity payload must use built-in scalar/container wire types "
                "and exact C-contiguous primitive arrays"
            )
        canonical_payloads = manifest_payload(identity_payloads)
        if not _canonical_json_wire(canonical_payloads):
            raise ValueError("identity payload did not normalize to the canonical JSON wire")
        expected_identity = canonical_identity_binding(canonical_payloads)
        identity_payload_hash = payload_digest(canonical_payloads)
    except (TypeError, ValueError) as exc:
        return _refused(
            TerminalRefusal("manifest_unserializable", {"error": str(exc)}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    binding_issues = identity_binding_issues(
        identity_binding,
        expected=expected_identity,
        identity_schema_version=identity_schema_version,
    )
    if binding_issues or not (
        isinstance(identity_binding, Mapping)
        and _exact_json_equal(dict(identity_binding), expected_identity)
    ):
        return _refused(
            TerminalRefusal(
                binding_issues[0] if binding_issues else "identity_binding_mismatch",
                {"issues": list(binding_issues) or ["noncanonical_identity_binding"]},
            ),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if type(hidden_resultant) is not HiddenResultantCertificate:
        return _refused(
            TerminalRefusal("upstream_refusal", {"field": "hidden_resultant"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    original_upstream_report = validate_hidden_resultant_certificate(
        hidden_resultant,
    )
    if not original_upstream_report.ok or not _canonical_json_wire(
        hidden_resultant.identity_payloads
    ):
        issue_codes = [issue.code for issue in original_upstream_report.issues]
        if not _canonical_json_wire(hidden_resultant.identity_payloads):
            issue_codes.append("IDENTITY_PAYLOAD_WIRE_MISMATCH")
        return _refused(
            TerminalRefusal("upstream_refusal", {"issues": issue_codes}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    try:
        resultant_snapshot = _resultant_certificate_payload(
            hidden_resultant,
            include_digest=True,
        )
        upstream = HiddenResultantCertificate.from_mapping(resultant_snapshot)
    except (KeyError, TypeError, ValueError) as exc:
        return _refused(
            TerminalRefusal("upstream_refusal", {"field": "hidden_resultant", "error": str(exc)}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    upstream_report = validate_hidden_resultant_certificate(
        upstream,
    )
    if not upstream_report.ok:
        return _refused(
            TerminalRefusal(
                "upstream_refusal",
                {"issues": [issue.code for issue in upstream_report.issues]},
            ),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    try:
        upstream_physical = _physical_identity_projection(upstream.identity_payloads)
        current_physical = _physical_identity_projection(canonical_payloads)
    except (KeyError, TypeError, ValueError) as exc:
        return _refused(
            TerminalRefusal(
                "identity_binding_mismatch",
                {"field": "shared physical projection", "error": str(exc)},
            ),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if not _exact_json_equal(upstream_physical, current_physical):
        return _refused(
            TerminalRefusal(
                "identity_binding_mismatch",
                {"field": "shared physical projection"},
            ),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    try:
        expected_downstream_payloads = _expected_downstream_payloads(
            upstream.identity_payloads,
            canonical_payloads,
        )
    except (KeyError, TypeError, ValueError) as exc:
        return _refused(
            TerminalRefusal(
                "identity_binding_mismatch",
                {"field": "downstream identity transform", "error": str(exc)},
            ),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if not _exact_json_equal(canonical_payloads, expected_downstream_payloads):
        return _refused(
            TerminalRefusal(
                "identity_binding_mismatch",
                {"field": "downstream identity transform"},
            ),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    try:
        bound_readout = _manifest_array(
            canonical_payloads["consumer"]["readout"],
            dtype=np.dtype(np.float64),
            shape=(2, 2),
        )
        bound_beta = _manifest_array(
            canonical_payloads["artifact"]["beta"],
            dtype=np.dtype(np.float64),
            shape=(2,),
        )
        bound_raw_residual = _manifest_array(
            canonical_payloads["source"]["hidden"],
            dtype=np.dtype(np.float64),
            shape=(2,),
        )
        bound_logits = _manifest_array(
            canonical_payloads["source"]["logits"],
            dtype=np.dtype(np.float64),
            shape=(2,),
        )
    except (KeyError, TypeError, ValueError) as exc:
        return _refused(
            TerminalRefusal("identity_binding_mismatch", {"field": "delivery arrays", "error": str(exc)}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    for name, supplied, bound in (
        ("readout", arrays["readout"], bound_readout),
        ("beta", arrays["beta"], bound_beta),
        ("raw_residual", arrays["declared_raw_residual"], bound_raw_residual),
        ("logits", arrays["declared_logits"], bound_logits),
    ):
        if _byte_residual(supplied, bound) != 0.0:
            return _refused(
                TerminalRefusal("identity_binding_mismatch", {"field": name}),
                certificate_id=certificate_id,
                identity_binding=identity_binding,
                identity_schema_version=identity_schema_version,
            )
    try:
        support_contract = _downstream_policy_contract(canonical_payloads)
    except (KeyError, TypeError):
        support_contract = False
    if not support_contract:
        return _refused(
            TerminalRefusal("identity_binding_mismatch", {"field": "support/processor/delivery_order"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    try:
        program_logits = _declared_program_logits(
            upstream.identity_payloads,
            canonical_payloads,
        )
    except (KeyError, TypeError, ValueError) as exc:
        return _refused(
            TerminalRefusal(
                "identity_binding_mismatch",
                {"field": "declared downstream program", "error": str(exc)},
            ),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if _byte_residual(arrays["declared_logits"], program_logits) != 0.0:
        return _refused(
            TerminalRefusal(
                "identity_binding_mismatch",
                {"field": "declared downstream program logits"},
            ),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    if not _json_array_leaf_contract(upstream.resultant_rows, (4, 2), float):
        return _refused(
            TerminalRefusal("upstream_refusal", {"field": "hidden_resultant.resultant_rows"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    rows = np.asarray(upstream.resultant_rows, np.float64)
    trace, delivered = _sequential_delivery(rows)
    replayed_logits = arrays["readout"] @ delivered + arrays["beta"]
    replayed_centered = _center(replayed_logits)
    declared_centered = _center(arrays["declared_logits"])
    residuals = {
        "delivery": _max_abs(delivered, arrays["declared_raw_residual"]),
        "logits": _max_abs(replayed_logits, arrays["declared_logits"]),
        "centered_score": _max_abs(replayed_centered, declared_centered),
    }
    residuals["no_bypass"] = max(residuals.values())

    arrays.update(
        {
            "delivery_trace": trace,
            "delivered_raw_residual": delivered,
            "replayed_logits": np.ascontiguousarray(replayed_logits, dtype=np.float64),
            "replayed_centered_score": replayed_centered,
            "declared_centered_score": declared_centered,
        }
    )
    state_digest = _complete_state_digest(canonical_payloads)
    binding_digest = identity_binding_digest(identity_binding)
    provisional = HiddenDeliveryCertificate(
        schema_version=TERMINAL_SCHEMA_VERSION,
        certificate_id=certificate_id,
        atom_order=_OA01_ATOM_ORDER,
        support_order=_OA01_SUPPORT_ORDER,
        delivery_operator=dict(_DELIVERY_OPERATOR),
        readout=arrays["readout"].tolist(),
        beta=arrays["beta"].tolist(),
        delivery_trace=arrays["delivery_trace"].tolist(),
        delivered_raw_residual=arrays["delivered_raw_residual"].tolist(),
        declared_raw_residual=arrays["declared_raw_residual"].tolist(),
        replayed_logits=arrays["replayed_logits"].tolist(),
        declared_logits=arrays["declared_logits"].tolist(),
        replayed_centered_score=arrays["replayed_centered_score"].tolist(),
        declared_centered_score=arrays["declared_centered_score"].tolist(),
        array_descriptors=_array_descriptors(arrays),
        state_digest=state_digest,
        upstream_state_digest=upstream.state_digest,
        hidden_resultant_certificate=resultant_snapshot,
        upstream_hidden_resultant_digest=upstream.certificate_digest,
        residuals=residuals,
        r_parent=dict(_PARENT_NA),
        identity_schema_version=identity_schema_version,
        identity_payloads=canonical_payloads,
        identity_binding={member: identity_binding[member] for member in IDENTITY_MEMBERS},
        identity_binding_digest=binding_digest,
        identity_payload_digest=identity_payload_hash,
        artifact_digest="",
        certificate_digest="",
        void=None,
    )
    provisional = replace(
        provisional,
        artifact_digest=payload_digest(_artifact_payload(provisional)),
    )
    return replace(
        provisional,
        certificate_digest=payload_digest(_certificate_payload(provisional, include_digest=False)),
    )


def validate_hidden_delivery_certificate(
    record: HiddenDeliveryCertificate,
    *,
    expected_identity_binding: Mapping[str, Any] | None = None,
    expected_identity_payload_digest: str | None = None,
) -> ValidationReport:
    """Replay OA-04 from its complete OA-03a predecessor and bound physical declarations."""
    issues: list[ProtocolIssue] = []

    def error(code: str, path: str, message: str) -> None:
        issues.append(ProtocolIssue(code=code, path=path, message=message))

    if type(record) is not HiddenDeliveryCertificate:
        error(
            "RECORD_TYPE_MISMATCH",
            "record",
            "OA-04 validation requires the exact HiddenDeliveryCertificate type",
        )
        return ValidationReport(issues=tuple(issues))
    if isinstance(record.void, TerminalRefusal):
        error("UPSTREAM_REFUSAL", "void", repr(record.void))
        return ValidationReport(issues=tuple(issues))
    if record.void is not None:
        error("VOID_STATE_MISMATCH", "void", "a live OA-04 certificate must carry void=None")
    if type(record.schema_version) is not int or record.schema_version != TERMINAL_SCHEMA_VERSION:
        error("SCHEMA_VERSION_MISMATCH", "schema_version", "terminal schema version drift")
    if type(record.certificate_id) is not str or not record.certificate_id.strip():
        error("DESCRIPTOR_MISMATCH", "certificate_id", "certificate id must be non-empty text")
    for field, value in (
        ("state_digest", record.state_digest),
        ("upstream_state_digest", record.upstream_state_digest),
        ("upstream_hidden_resultant_digest", record.upstream_hidden_resultant_digest),
        ("identity_binding_digest", record.identity_binding_digest),
        ("identity_payload_digest", record.identity_payload_digest),
        ("artifact_digest", record.artifact_digest),
        ("certificate_digest", record.certificate_digest),
    ):
        if type(value) is not str or HASH_RE.fullmatch(value) is None:
            error(
                "DIGEST_CONTRACT_MISMATCH",
                field,
                "digest must be exact built-in text with 64 lowercase hexadecimal characters",
            )
    if type(record.identity_schema_version) is not str:
        error("IDENTITY_SCHEMA_MISMATCH", "identity_schema_version", "schema must be exact text")
    expected_binding_is_valid = expected_identity_binding is None or (
        isinstance(expected_identity_binding, Mapping)
        and _canonical_json_wire(expected_identity_binding)
    )
    if not expected_binding_is_valid:
        error("IDENTITY_BINDING_MISMATCH", "expected_identity_binding", "expected binding wire drift")
    for code in identity_binding_issues(
        record.identity_binding,
        expected=(expected_identity_binding if expected_binding_is_valid else None),
        identity_schema_version=record.identity_schema_version,
    ):
        error(code.upper(), "identity_binding", code)
    if expected_identity_binding is not None and not (
        expected_binding_is_valid
        and isinstance(record.identity_binding, Mapping)
        and _exact_json_equal(dict(record.identity_binding), dict(expected_identity_binding))
    ):
        error("IDENTITY_BINDING_MISMATCH", "expected_identity_binding", "binding mismatch")

    canonical_payloads: Mapping[str, Any] | None = None
    if not isinstance(record.identity_payloads, Mapping):
        error("IDENTITY_PAYLOAD_MISMATCH", "identity_payloads", "payloads must be a mapping")
    else:
        try:
            if not _canonical_json_wire(record.identity_payloads):
                error(
                    "IDENTITY_PAYLOAD_MISMATCH",
                    "identity_payloads",
                    "stored identity payload must use exact built-in JSON wire types",
                )
            normalized = manifest_payload(record.identity_payloads)
            if not isinstance(normalized, Mapping):
                raise ValueError("normalized identity payload is not a mapping")
            canonical_payloads = normalized
            if not _exact_json_equal(record.identity_payloads, canonical_payloads):
                error("IDENTITY_PAYLOAD_MISMATCH", "identity_payloads", "payload is not canonical")
            replayed_binding = canonical_identity_binding(canonical_payloads)
            if not (
                isinstance(record.identity_binding, Mapping)
                and _exact_json_equal(dict(record.identity_binding), replayed_binding)
            ):
                error("IDENTITY_PAYLOAD_BINDING_MISMATCH", "identity_binding", "binding does not replay")
            if record.identity_payload_digest != payload_digest(canonical_payloads):
                error("IDENTITY_PAYLOAD_DIGEST_MISMATCH", "identity_payload_digest", "payload digest drift")
        except (KeyError, TypeError, ValueError) as exc:
            error("IDENTITY_PAYLOAD_MISMATCH", "identity_payloads", str(exc))
    expected_payload_digest_valid = expected_identity_payload_digest is None or (
        type(expected_identity_payload_digest) is str
        and HASH_RE.fullmatch(expected_identity_payload_digest) is not None
    )
    if not expected_payload_digest_valid:
        error(
            "EXPECTED_DIGEST_CONTRACT_MISMATCH",
            "expected_identity_payload_digest",
            "expected digest must be exact built-in lowercase hexadecimal text",
        )
    elif (
        expected_identity_payload_digest is not None
        and record.identity_payload_digest != expected_identity_payload_digest
    ):
        error("IDENTITY_PAYLOAD_DIGEST_MISMATCH", "identity_payload_digest", "expected payload drift")

    try:
        atom_order = (
            tuple(tuple(atom) for atom in record.atom_order)
            if type(record.atom_order) in (tuple, list)
            else ()
        )
        support_order = (
            tuple(record.support_order) if type(record.support_order) in (tuple, list) else ()
        )
        if (
            atom_order != _OA01_ATOM_ORDER
            or any(type(part) is not str for atom in atom_order for part in atom)
        ):
            error("ATOM_ROSTER_MISMATCH", "atom_order", "delivery row order drift")
        if support_order != _OA01_SUPPORT_ORDER or any(
            type(item) is not str for item in support_order
        ):
            error("SUPPORT_ORDER_MISMATCH", "support_order", "support order drift")
        if not _exact_json_equal(record.delivery_operator, _DELIVERY_OPERATOR):
            error(
                "DELIVERY_OPERATOR_MISMATCH",
                "delivery_operator",
                "delivery must use the frozen sequential positive-zero operator",
            )
        if canonical_payloads is not None:
            state_digest = _complete_state_digest(canonical_payloads)
            if record.state_digest != state_digest:
                error("STATE_DIGEST_MISMATCH", "state_digest", "complete-state digest drift")

        upstream = HiddenResultantCertificate.from_mapping(record.hidden_resultant_certificate)
        canonical_upstream = _resultant_certificate_payload(upstream, include_digest=True)
        if not _exact_json_equal(record.hidden_resultant_certificate, canonical_upstream):
            error(
                "UPSTREAM_SNAPSHOT_MISMATCH",
                "hidden_resultant_certificate",
                "embedded OA-03a snapshot wire drift",
            )
        upstream_report = validate_hidden_resultant_certificate(
            upstream,
        )
        if not upstream_report.ok:
            error(
                "UPSTREAM_HIDDEN_RESULTANT_INVALID",
                "hidden_resultant_certificate",
                ",".join(issue.code for issue in upstream_report.issues),
            )
        if record.upstream_hidden_resultant_digest != upstream.certificate_digest:
            error("UPSTREAM_DIGEST_MISMATCH", "upstream_hidden_resultant_digest", "OA-03a digest drift")
        if record.upstream_state_digest != upstream.state_digest:
            error(
                "UPSTREAM_STATE_MISMATCH",
                "upstream_state_digest",
                "OA-03a state digest drift",
            )
        if canonical_payloads is not None:
            upstream_physical = _physical_identity_projection(upstream.identity_payloads)
            current_physical = _physical_identity_projection(canonical_payloads)
            if not _exact_json_equal(upstream_physical, current_physical):
                error(
                    "UPSTREAM_PHYSICAL_IDENTITY_MISMATCH",
                    "identity_payloads",
                    "OA-03a/OA-04 shared physical projection drift",
                )
            expected_downstream_payloads = _expected_downstream_payloads(
                upstream.identity_payloads,
                canonical_payloads,
            )
            if not _exact_json_equal(canonical_payloads, expected_downstream_payloads):
                error(
                    "DOWNSTREAM_IDENTITY_MISMATCH",
                    "identity_payloads",
                    "OA-04 identity is not one of the two frozen downstream transforms",
                )

        arrays: dict[str, np.ndarray] = {}
        for name, shape in _ARRAY_SHAPES.items():
            value = getattr(record, name)
            if not _json_array_leaf_contract(value, shape, float):
                error("VALUE_CONTRACT_MISMATCH", name, f"{name} must be strict finite fp64 JSON leaves")
                raise ValueError(f"{name} wire contract does not replay")
            arrays[name] = np.asarray(value, np.float64)
        expected_descriptors = _array_descriptors(arrays)
        if not _exact_json_equal(record.array_descriptors, expected_descriptors):
            error("ARRAY_DESCRIPTOR_MISMATCH", "array_descriptors", "array descriptor drift")

        if not _json_array_leaf_contract(upstream.resultant_rows, (4, 2), float):
            error("UPSTREAM_HIDDEN_RESULTANT_INVALID", "resultant_rows", "upstream row drift")
            raise ValueError("upstream row contract does not replay")
        rows = np.asarray(upstream.resultant_rows, np.float64)
        expected_trace, expected_delivered = _sequential_delivery(rows)
        expected_logits = arrays["readout"] @ expected_delivered + arrays["beta"]
        expected_centered = _center(expected_logits)
        declared_centered = _center(arrays["declared_logits"])
        expected_values = {
            "delivery_trace": expected_trace,
            "delivered_raw_residual": expected_delivered,
            "replayed_logits": expected_logits,
            "replayed_centered_score": expected_centered,
            "declared_centered_score": declared_centered,
        }
        for name, expected in expected_values.items():
            if _byte_residual(arrays[name], expected) != 0.0:
                error("DELIVERY_VALUE_MISMATCH", name, f"{name} does not replay")

        if canonical_payloads is not None:
            bound_arrays = {
                "readout": _manifest_array(
                    canonical_payloads["consumer"]["readout"],
                    dtype=np.dtype(np.float64),
                    shape=(2, 2),
                ),
                "beta": _manifest_array(
                    canonical_payloads["artifact"]["beta"],
                    dtype=np.dtype(np.float64),
                    shape=(2,),
                ),
                "declared_raw_residual": _manifest_array(
                    canonical_payloads["source"]["hidden"],
                    dtype=np.dtype(np.float64),
                    shape=(2,),
                ),
                "declared_logits": _manifest_array(
                    canonical_payloads["source"]["logits"],
                    dtype=np.dtype(np.float64),
                    shape=(2,),
                ),
            }
            for name, bound in bound_arrays.items():
                if _byte_residual(arrays[name], bound) != 0.0:
                    error("IDENTITY_ARRAY_MISMATCH", name, f"{name} differs from identity payload")
            if not _downstream_policy_contract(canonical_payloads):
                error("POLICY_CONTRACT_MISMATCH", "identity_payloads", "delivery policy drift")
            program_logits = _declared_program_logits(
                upstream.identity_payloads,
                canonical_payloads,
            )
            if _byte_residual(arrays["declared_logits"], program_logits) != 0.0:
                error(
                    "POLICY_CONTRACT_MISMATCH",
                    "declared_logits",
                    "declared logits do not replay the frozen downstream program",
                )

        residuals = {
            "delivery": _max_abs(expected_delivered, arrays["declared_raw_residual"]),
            "logits": _max_abs(expected_logits, arrays["declared_logits"]),
            "centered_score": _max_abs(expected_centered, declared_centered),
        }
        residuals["no_bypass"] = max(residuals.values())
        if not _canonical_float_mapping(record.residuals, _RESIDUAL_KEYS):
            error("VALUE_CONTRACT_MISMATCH", "residuals", "residual wire drift")
        elif not _exact_json_equal(record.residuals, residuals):
            error("RESIDUAL_MISMATCH", "residuals", "OA-04 residuals do not replay")
        if any(value != 0.0 for value in residuals.values()):
            error("RESIDUAL_NONZERO", "residuals", "OA-04 no-bypass requires exact plant closure")
        if not _exact_json_equal(record.r_parent, _PARENT_NA):
            error("PARENT_NA_MISMATCH", "r_parent", "forward delivery must carry typed N/A")

        if record.identity_binding_digest != identity_binding_digest(record.identity_binding):
            error("IDENTITY_DIGEST_MISMATCH", "identity_binding_digest", "identity digest drift")
        if record.artifact_digest != payload_digest(_artifact_payload(record)):
            error("ARTIFACT_DIGEST_MISMATCH", "artifact_digest", "artifact digest drift")
        expected_certificate = payload_digest(_certificate_payload(record, include_digest=False))
        if record.certificate_digest != expected_certificate:
            error("CERTIFICATE_DIGEST_MISMATCH", "certificate_digest", "certificate digest drift")
    except (KeyError, TypeError, ValueError, IndexError) as exc:
        error("DESCRIPTOR_MISMATCH", "record", str(exc))

    digest = None if isinstance(record.certificate_digest, TerminalRefusal) else str(record.certificate_digest)
    return ValidationReport(issues=tuple(issues), digest=digest)

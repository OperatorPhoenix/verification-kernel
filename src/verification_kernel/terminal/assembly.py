"""OA-02: exact physical hidden-coordinate row assembly on the FP-10 FanTower plant.

The OA-01 organ is a scalar consumer-composed signed measure.  This module begins a distinct
physical vector carrier: one hidden-coordinate row per ordered ``Omega`` atom.  It consumes only
already-read arrays and a validated OA-01 certificate; it has no model/backend/forward route.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
from typing import Any, Mapping, Sequence

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..protocol.manifest import HASH_RE
from ..protocol.schema import ProtocolIssue, ValidationReport
from .organ import (
    ActiveOrganCertificate,
    _OA01_ATOM_ORDER,
    _OA01_SOURCE_ORDER,
    _OA01_TYPE_ORDER,
    _array,
    _byte_residual,
    _canonical_float_mapping,
    _complete_state_digest,
    _exact_json_equal as _value_exact_json_equal,
    _json_array_leaf_contract,
    _manifest_array,
    _source_record_arrays,
    validate_active_organ_certificate,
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
    "HiddenAssemblyCertificate",
    "hidden_assembly_certificate",
    "validate_hidden_assembly_certificate",
]


_PARENT_NA = {"NA": "Gamma_A is a forward assembly, not a grain lift or inverse recovery"}
_RESIDUAL_KEYS = {
    "preactivation_equation",
    "active_mask",
    "member_order",
    "row_construction",
}


def _built_in_string_keys(value: Any) -> bool:
    if isinstance(value, Mapping):
        return all(
            type(key) is str and _built_in_string_keys(item)
            for key, item in value.items()
        )
    if isinstance(value, (tuple, list)):
        return all(_built_in_string_keys(item) for item in value)
    return True


def _exact_json_equal(actual: Any, expected: Any) -> bool:
    """OA-02 equality adds exact built-in mapping-key types to OA-01 value equality."""
    return _built_in_string_keys(actual) and _value_exact_json_equal(actual, expected)


@dataclass(frozen=True)
class HiddenAssemblyCertificate:
    """Frozen JSON-round-trippable OA-02 physical-row certificate."""

    schema_version: int
    certificate_id: str
    source_record: object
    state_digest: object
    atom_order: object
    type_order: object
    source_order: object
    hidden_frame_descriptor: object
    assembly_rows: object
    assembly_descriptor: object
    active_organ_certificate: object
    upstream_active_organ_digest: object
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
    def from_mapping(cls, value: Mapping[str, Any]) -> "HiddenAssemblyCertificate":
        raw = dict(value)
        if any(type(key) is not str for key in raw):
            raise ValueError("HiddenAssemblyCertificate keys must be strings")
        expected_fields = set(cls.__dataclass_fields__)
        missing = sorted(expected_fields - set(raw))
        extra = sorted(set(raw) - expected_fields)
        if missing or extra:
            raise ValueError(f"HiddenAssemblyCertificate field mismatch: missing={missing}, extra={extra}")
        data = {key: decode_terminal(item) for key, item in raw.items()}
        if type(data["schema_version"]) is not int:
            raise ValueError("HiddenAssemblyCertificate schema_version must be an integer")
        if type(data["certificate_id"]) is not str:
            raise ValueError("HiddenAssemblyCertificate certificate_id must be a string")
        if type(data["identity_schema_version"]) is not str:
            raise ValueError("HiddenAssemblyCertificate identity_schema_version must be a string")
        if not isinstance(data["identity_binding"], Mapping):
            raise ValueError("HiddenAssemblyCertificate identity_binding must be a mapping")
        return cls(
            schema_version=data["schema_version"],
            certificate_id=data["certificate_id"],
            source_record=data["source_record"],
            state_digest=data["state_digest"],
            atom_order=data["atom_order"],
            type_order=data["type_order"],
            source_order=data["source_order"],
            hidden_frame_descriptor=data["hidden_frame_descriptor"],
            assembly_rows=data["assembly_rows"],
            assembly_descriptor=data["assembly_descriptor"],
            active_organ_certificate=data["active_organ_certificate"],
            upstream_active_organ_digest=data["upstream_active_organ_digest"],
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
    record: HiddenAssemblyCertificate,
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
        "hidden_frame_descriptor": encode_terminal(record.hidden_frame_descriptor),
        "assembly_rows": encode_terminal(record.assembly_rows),
        "assembly_descriptor": encode_terminal(record.assembly_descriptor),
        "active_organ_certificate": encode_terminal(record.active_organ_certificate),
        "upstream_active_organ_digest": encode_terminal(record.upstream_active_organ_digest),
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


def _refused(
    refusal: TerminalRefusal,
    *,
    certificate_id: str,
    identity_binding: Any,
    identity_schema_version: str,
) -> HiddenAssemblyCertificate:
    certificate_id = certificate_id if type(certificate_id) is str else ""
    identity_schema_version = (
        identity_schema_version
        if type(identity_schema_version) is str
        else IDENTITY_SCHEMA_VERSION
    )
    binding = dict(identity_binding) if isinstance(identity_binding, Mapping) else {}
    return HiddenAssemblyCertificate(
        schema_version=TERMINAL_SCHEMA_VERSION,
        certificate_id=certificate_id,
        source_record=refusal,
        state_digest=refusal,
        atom_order=refusal,
        type_order=refusal,
        source_order=refusal,
        hidden_frame_descriptor=refusal,
        assembly_rows=refusal,
        assembly_descriptor=refusal,
        active_organ_certificate=refusal,
        upstream_active_organ_digest=refusal,
        residuals=refusal,
        r_parent=refusal,
        identity_schema_version=identity_schema_version,
        identity_payloads=refusal,
        identity_binding=binding,
        identity_binding_digest=refusal,
        identity_payload_digest=refusal,
        artifact_digest=refusal,
        certificate_digest=refusal,
        void=refusal,
    )


def _source_record(arrays: Mapping[str, np.ndarray]) -> dict[str, Any]:
    names = ("bridge", "source", "preactivation", "active", "hidden", "margin_consumer")
    return {
        **{name: arrays[name].tolist() for name in names},
        "dtypes": {name: arrays[name].dtype.str for name in names},
    }


def _assembly_rows(
    bridge: np.ndarray,
    source: np.ndarray,
    active: np.ndarray,
) -> np.ndarray:
    rows = np.zeros((len(_OA01_ATOM_ORDER), len(_OA01_TYPE_ORDER)), np.float64)
    for atom_index, (tau, source_index) in enumerate(
        (divmod(index, len(_OA01_SOURCE_ORDER)) for index in range(len(_OA01_ATOM_ORDER)))
    ):
        value = float(bridge[tau, source_index] * source[source_index])
        if active[tau] and value != 0.0:
            rows[atom_index, tau] = value
    return rows


def _artifact_payload(record: HiddenAssemblyCertificate) -> dict[str, Any]:
    return {
        "source_record": record.source_record,
        "state_digest": record.state_digest,
        "atom_order": record.atom_order,
        "hidden_frame_descriptor": record.hidden_frame_descriptor,
        "assembly_rows": record.assembly_rows,
        "assembly_descriptor": record.assembly_descriptor,
        "upstream_active_organ_digest": record.upstream_active_organ_digest,
        "identity_payload_digest": record.identity_payload_digest,
    }


def hidden_assembly_certificate(
    *,
    certificate_id: str,
    bridge: np.ndarray,
    source: np.ndarray,
    preactivation: np.ndarray,
    active: np.ndarray,
    hidden_basis: np.ndarray,
    type_order: Sequence[str],
    source_order: Sequence[str],
    atom_order: Sequence[Sequence[str]],
    active_organ: ActiveOrganCertificate,
    identity_binding: Mapping[str, Any],
    identity_payloads: Mapping[str, Any],
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
) -> HiddenAssemblyCertificate:
    """Build OA-02 from already-read arrays plus one validated scalar OA-01 predecessor."""
    if type(certificate_id) is not str or not certificate_id.strip():
        safe_certificate_id = certificate_id if type(certificate_id) is str else ""
        return _refused(
            TerminalRefusal(
                "descriptor_mismatch",
                {"field": "certificate_id", "actual_type": type(certificate_id).__name__},
            ),
            certificate_id=safe_certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    try:
        type_names = tuple(type_order)
        source_names = tuple(source_order)
        supplied_atoms = tuple(tuple(atom) for atom in atom_order)
    except TypeError:
        type_names = ()
        source_names = ()
        supplied_atoms = ()
    if (
        any(type(name) is not str for name in (*type_names, *source_names))
        or type(identity_schema_version) is not str
        or type_names != _OA01_TYPE_ORDER
        or source_names != _OA01_SOURCE_ORDER
        or supplied_atoms != _OA01_ATOM_ORDER
        or any(type(part) is not str for atom in supplied_atoms for part in atom)
    ):
        return _refused(
            TerminalRefusal(
                "identity_schema_mismatch"
                if type(identity_schema_version) is not str
                else "atom_roster_mismatch",
                {"where": "OA-02 ordered domain"},
            ),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=(
                identity_schema_version
                if type(identity_schema_version) is str
                else IDENTITY_SCHEMA_VERSION
            ),
        )

    arrays: dict[str, np.ndarray] = {}
    specs = (
        ("bridge", bridge, np.float64, (2, 2)),
        ("source", source, np.float64, (2,)),
        ("preactivation", preactivation, np.float64, (2,)),
        ("active", active, np.bool_, (2,)),
        ("hidden_basis", hidden_basis, np.float64, (2, 2)),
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
    if _byte_residual(arrays["bridge"] @ arrays["source"], arrays["preactivation"]) != 0.0:
        return _refused(
            TerminalRefusal("state_equation_mismatch", {"equation": "preactivation=bridge@source"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if not np.array_equal(arrays["preactivation"] > 0.0, arrays["active"]):
        return _refused(
            TerminalRefusal("active_mask_mismatch", {"rule": "preactivation>0"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if _byte_residual(arrays["hidden_basis"], np.eye(2, dtype=np.float64)) != 0.0:
        return _refused(
            TerminalRefusal("identity_binding_mismatch", {"field": "hidden_basis"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    try:
        canonical_payloads = manifest_payload(identity_payloads)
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
    if type(active_organ) is not ActiveOrganCertificate:
        return _refused(
            TerminalRefusal("upstream_refusal", {"field": "active_organ"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    try:
        active_organ_payload = active_organ.as_dict()
        upstream_active_organ = ActiveOrganCertificate.from_mapping(active_organ_payload)
    except (KeyError, TypeError, ValueError) as exc:
        return _refused(
            TerminalRefusal(
                "upstream_refusal",
                {"field": "active_organ", "error": str(exc)},
            ),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    upstream_report = validate_active_organ_certificate(
        upstream_active_organ,
        expected_identity_binding=identity_binding,
        expected_identity_payload_digest=identity_payload_hash,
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

    upstream_arrays, upstream_problems = _source_record_arrays(
        upstream_active_organ.source_record,
        n_types=2,
        n_sources=2,
    )
    if upstream_problems:
        return _refused(
            TerminalRefusal(
                "upstream_refusal",
                {"field": "active_organ.source_record", "issues": upstream_problems},
            ),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    arrays["hidden"] = upstream_arrays["hidden"].copy()
    arrays["margin_consumer"] = upstream_arrays["margin_consumer"].copy()
    expected_hidden = np.maximum(arrays["preactivation"], 0.0)
    expected_hidden[expected_hidden == 0.0] = 0.0
    if _byte_residual(expected_hidden, arrays["hidden"]) != 0.0:
        return _refused(
            TerminalRefusal("state_equation_mismatch", {"equation": "hidden=relu(preactivation)"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    source_record = _source_record(arrays)
    if not _exact_json_equal(source_record, upstream_active_organ.source_record):
        return _refused(
            TerminalRefusal("identity_binding_mismatch", {"field": "OA-01 source_record"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if not _exact_json_equal(upstream_active_organ.identity_payloads, canonical_payloads):
        return _refused(
            TerminalRefusal("identity_binding_mismatch", {"field": "OA-01 identity_payloads"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    try:
        bound_hidden_basis = _manifest_array(
            canonical_payloads["frame"]["hidden_basis"],
            dtype=np.dtype(np.float64),
            shape=(2, 2),
        )
    except (KeyError, TypeError, ValueError) as exc:
        return _refused(
            TerminalRefusal("identity_binding_mismatch", {"field": "frame.hidden_basis", "error": str(exc)}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if _byte_residual(bound_hidden_basis, arrays["hidden_basis"]) != 0.0:
        return _refused(
            TerminalRefusal("identity_binding_mismatch", {"field": "frame.hidden_basis"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    rows = _assembly_rows(arrays["bridge"], arrays["source"], arrays["active"])
    projected_scalar = rows @ arrays["margin_consumer"]
    upstream_scalar = np.asarray(upstream_active_organ.fine_fan, np.float64)
    projection_residual = max(
        float(np.max(np.abs(projected_scalar - upstream_scalar))),
        _byte_residual(projected_scalar, upstream_scalar),
    )
    if projection_residual != 0.0:
        return _refused(
            TerminalRefusal("upstream_refusal", {"field": "OA-01 scalar projection"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    residuals = {
        "preactivation_equation": 0.0,
        "active_mask": 0.0,
        "member_order": 0.0,
        "row_construction": 0.0,
    }
    state_digest = _complete_state_digest(canonical_payloads)
    provisional = HiddenAssemblyCertificate(
        schema_version=TERMINAL_SCHEMA_VERSION,
        certificate_id=certificate_id,
        source_record=source_record,
        state_digest=state_digest,
        atom_order=_OA01_ATOM_ORDER,
        type_order=_OA01_TYPE_ORDER,
        source_order=_OA01_SOURCE_ORDER,
        hidden_frame_descriptor=array_descriptor(arrays["hidden_basis"]),
        assembly_rows=rows.tolist(),
        assembly_descriptor=array_descriptor(rows),
        active_organ_certificate=active_organ_payload,
        upstream_active_organ_digest=upstream_active_organ.certificate_digest,
        residuals=residuals,
        r_parent=dict(_PARENT_NA),
        identity_schema_version=identity_schema_version,
        identity_payloads=canonical_payloads,
        identity_binding={member: identity_binding[member] for member in IDENTITY_MEMBERS},
        identity_binding_digest=identity_binding_digest(identity_binding),
        identity_payload_digest=identity_payload_hash,
        artifact_digest="",
        certificate_digest="",
        void=None,
    )
    provisional = replace(provisional, artifact_digest=payload_digest(_artifact_payload(provisional)))
    return replace(
        provisional,
        certificate_digest=payload_digest(_certificate_payload(provisional, include_digest=False)),
    )


def validate_hidden_assembly_certificate(
    record: HiddenAssemblyCertificate,
    *,
    expected_identity_binding: Mapping[str, Any] | None = None,
    expected_identity_payload_digest: str | None = None,
) -> ValidationReport:
    """Independently replay OA-02, including its complete OA-01 predecessor."""
    issues: list[ProtocolIssue] = []

    def error(code: str, path: str, message: str) -> None:
        issues.append(ProtocolIssue(code=code, path=path, message=message))

    if isinstance(record.void, TerminalRefusal):
        error("UPSTREAM_REFUSAL", "void", repr(record.void))
        return ValidationReport(issues=tuple(issues))
    if record.void is not None:
        error("VOID_STATE_MISMATCH", "void", "a live OA-02 certificate must carry void=None")
    if type(record.schema_version) is not int or record.schema_version != TERMINAL_SCHEMA_VERSION:
        error("SCHEMA_VERSION_MISMATCH", "schema_version", "terminal schema version drift")
    if type(record.certificate_id) is not str or not record.certificate_id.strip():
        error("DESCRIPTOR_MISMATCH", "certificate_id", "certificate id must be non-empty text")
    for field, value in (
        ("state_digest", record.state_digest),
        ("upstream_active_organ_digest", record.upstream_active_organ_digest),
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
        error(
            "IDENTITY_SCHEMA_MISMATCH",
            "identity_schema_version",
            "identity schema version must be exact text",
        )
    for code in identity_binding_issues(
        record.identity_binding,
        expected=expected_identity_binding,
        identity_schema_version=record.identity_schema_version,
    ):
        error(code.upper(), "identity_binding", code)
    if expected_identity_binding is not None and not (
        isinstance(record.identity_binding, Mapping)
        and
        isinstance(expected_identity_binding, Mapping)
        and _exact_json_equal(dict(record.identity_binding), dict(expected_identity_binding))
    ):
        error(
            "IDENTITY_BINDING_MISMATCH",
            "expected_identity_binding",
            "expected identity binding must match with exact JSON wire types",
        )

    canonical_payloads: Mapping[str, Any] | None = None
    if not isinstance(record.identity_payloads, Mapping):
        error("IDENTITY_PAYLOAD_MISMATCH", "identity_payloads", "identity payloads must be a mapping")
    else:
        try:
            normalized = manifest_payload(record.identity_payloads)
            if not isinstance(normalized, Mapping):
                raise ValueError("normalized identity payload is not a mapping")
            canonical_payloads = normalized
            if not _exact_json_equal(encode_terminal(record.identity_payloads), canonical_payloads):
                error("IDENTITY_PAYLOAD_MISMATCH", "identity_payloads", "identity payload is not canonical")
            replayed_binding = canonical_identity_binding(canonical_payloads)
            if not (
                isinstance(record.identity_binding, Mapping)
                and _exact_json_equal(dict(record.identity_binding), replayed_binding)
            ):
                error("IDENTITY_PAYLOAD_BINDING_MISMATCH", "identity_binding", "binding does not replay")
            replayed_payload_digest = payload_digest(canonical_payloads)
            if record.identity_payload_digest != replayed_payload_digest:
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
        record_type_order = tuple(record.type_order) if type(record.type_order) in (tuple, list) else ()
        record_source_order = (
            tuple(record.source_order) if type(record.source_order) in (tuple, list) else ()
        )
        record_atom_order = (
            tuple(tuple(atom) for atom in record.atom_order)
            if type(record.atom_order) in (tuple, list)
            else ()
        )
        if (
            type(record.type_order) not in (tuple, list)
            or record_type_order != _OA01_TYPE_ORDER
            or any(type(name) is not str for name in record_type_order)
            or type(record.source_order) not in (tuple, list)
            or record_source_order != _OA01_SOURCE_ORDER
            or any(type(name) is not str for name in record_source_order)
            or type(record.atom_order) not in (tuple, list)
            or record_atom_order != _OA01_ATOM_ORDER
            or any(type(part) is not str for atom in record_atom_order for part in atom)
        ):
            error("ATOM_ROSTER_MISMATCH", "atom_order", "OA-02 ordered domain drift")

        source_arrays, source_problems = _source_record_arrays(
            record.source_record,
            n_types=2,
            n_sources=2,
        )
        for path, message in source_problems:
            error("ARRAY_CONTRACT_MISMATCH", path, message)
        if source_problems:
            raise ValueError("source-record contract does not replay")
        if _byte_residual(source_arrays["bridge"] @ source_arrays["source"], source_arrays["preactivation"]) != 0.0:
            error("STATE_EQUATION_MISMATCH", "source_record.preactivation", "preactivation replay failed")
        if not np.array_equal(source_arrays["preactivation"] > 0.0, source_arrays["active"]):
            error("ACTIVE_MASK_MISMATCH", "source_record.active", "active-mask replay failed")
        expected_hidden = np.maximum(source_arrays["preactivation"], 0.0)
        expected_hidden[expected_hidden == 0.0] = 0.0
        if _byte_residual(expected_hidden, source_arrays["hidden"]) != 0.0:
            error("STATE_EQUATION_MISMATCH", "source_record.hidden", "hidden replay failed")

        hidden_basis = _manifest_array(
            {"__array__": record.hidden_frame_descriptor},
            dtype=np.dtype(np.float64),
            shape=(2, 2),
        )
        if _byte_residual(hidden_basis, np.eye(2, dtype=np.float64)) != 0.0:
            error("FRAME_MISMATCH", "hidden_frame_descriptor", "hidden frame is not frozen I_2")
        if canonical_payloads is not None:
            bound_hidden_basis = _manifest_array(
                canonical_payloads["frame"]["hidden_basis"],
                dtype=np.dtype(np.float64),
                shape=(2, 2),
            )
            if _byte_residual(bound_hidden_basis, hidden_basis) != 0.0:
                error("FRAME_MISMATCH", "hidden_frame_descriptor", "frame identity drift")
            replayed_state_digest = _complete_state_digest(canonical_payloads)
            if record.state_digest != replayed_state_digest:
                error("STATE_DIGEST_MISMATCH", "state_digest", "complete-state digest drift")

        upstream = ActiveOrganCertificate.from_mapping(record.active_organ_certificate)
        if not _exact_json_equal(record.active_organ_certificate, upstream.as_dict()):
            error(
                "UPSTREAM_SNAPSHOT_MISMATCH",
                "active_organ_certificate",
                "embedded OA-01 snapshot must use its exact canonical JSON wire form",
            )
        upstream_report = validate_active_organ_certificate(
            upstream,
            expected_identity_binding=record.identity_binding,
            expected_identity_payload_digest=record.identity_payload_digest,
        )
        if not upstream_report.ok:
            error(
                "UPSTREAM_ACTIVE_ORGAN_INVALID",
                "active_organ_certificate",
                ",".join(issue.code for issue in upstream_report.issues),
            )
        if record.upstream_active_organ_digest != upstream.certificate_digest:
            error("UPSTREAM_DIGEST_MISMATCH", "upstream_active_organ_digest", "OA-01 digest drift")
        if not _exact_json_equal(record.source_record, upstream.source_record):
            error("UPSTREAM_STATE_MISMATCH", "source_record", "OA-02 state differs from OA-01")

        if not _json_array_leaf_contract(record.assembly_rows, (4, 2), float):
            error("ASSEMBLY_VALUE_CONTRACT_MISMATCH", "assembly_rows", "rows must be finite fp64 JSON leaves")
            raise ValueError("assembly-row wire contract does not replay")
        rows = np.asarray(record.assembly_rows, np.float64)
        if not np.all(np.isfinite(rows)):
            error("NON_FINITE_INPUT", "assembly_rows", "assembly rows contain non-finite data")
        expected_rows = _assembly_rows(
            source_arrays["bridge"], source_arrays["source"], source_arrays["active"]
        )
        row_residual = float(np.max(np.abs(rows - expected_rows)))
        if _byte_residual(rows, expected_rows) != 0.0:
            error(
                "ASSEMBLY_BYTE_MISMATCH",
                "assembly_rows",
                "physical Gamma rows differ in dtype/shape/order/bytes",
            )
        expected_descriptor = array_descriptor(rows)
        if not _exact_json_equal(record.assembly_descriptor, expected_descriptor):
            error("ASSEMBLY_DESCRIPTOR_MISMATCH", "assembly_descriptor", "row descriptor drift")
        projected = rows @ source_arrays["margin_consumer"]
        upstream_scalar = np.asarray(upstream.fine_fan, np.float64)
        projection_residual = max(
            float(np.max(np.abs(projected - upstream_scalar))),
            _byte_residual(projected, upstream_scalar),
        )
        if projection_residual != 0.0:
            error(
                "SCALAR_PROJECTION_MISMATCH",
                "assembly_rows",
                "physical Gamma rows do not reproduce the validated OA-01 consumer projection",
            )
        residuals = {
            "preactivation_equation": float(
                _byte_residual(source_arrays["bridge"] @ source_arrays["source"], source_arrays["preactivation"])
            ),
            "active_mask": 0.0
            if np.array_equal(source_arrays["preactivation"] > 0.0, source_arrays["active"])
            else 1.0,
            "member_order": 0.0
            if record_atom_order == _OA01_ATOM_ORDER
            else 1.0,
            "row_construction": float(row_residual),
        }
        if not _canonical_float_mapping(record.residuals, _RESIDUAL_KEYS):
            error("VALUE_CONTRACT_MISMATCH", "residuals", "residual map wire contract drift")
        elif not _exact_json_equal(record.residuals, residuals):
            error("RESIDUAL_MISMATCH", "residuals", "OA-02 residuals do not replay")
        if any(value != 0.0 for value in residuals.values()):
            error("RESIDUAL_NONZERO", "residuals", "OA-02 requires exact plant closure")
        if not _exact_json_equal(record.r_parent, _PARENT_NA):
            error("PARENT_NA_MISMATCH", "r_parent", "forward Gamma must carry typed N/A")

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

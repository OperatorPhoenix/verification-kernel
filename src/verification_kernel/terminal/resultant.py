"""OA-03a: exact exposure of the complete FP-10 hidden resultant.

The resultant is one structured ``float64`` object: the complete ordered ``4 x 2`` physical row
array emitted by OA-02.  This adapter consumes an already-validated assembly certificate and has no
model, backend, forward, lift, future, or natural-authority route.
"""
from __future__ import annotations

from dataclasses import dataclass, replace
import math
from typing import Any, Mapping

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..protocol.manifest import HASH_RE
from ..protocol.schema import ProtocolIssue, ValidationReport
from .assembly import (
    HiddenAssemblyCertificate,
    _certificate_payload as _assembly_certificate_payload,
    _exact_json_equal,
    validate_hidden_assembly_certificate,
)
from .organ import (
    _OA01_ATOM_ORDER,
    _byte_residual,
    _canonical_float_mapping,
    _complete_state_digest,
    _json_array_leaf_contract,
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
    "HiddenResultantCertificate",
    "hidden_resultant_certificate",
    "validate_hidden_resultant_certificate",
]


_PARENT_NA = {"NA": "R_A is an exact forward exposure, not a grain lift or inverse recovery"}
_RESIDUAL_KEYS = {"member_order", "row_exposure"}


def _canonical_json_wire(value: Any) -> bool:
    """Recognize the exact built-in JSON wire emitted by ``manifest_payload``."""
    if value is None or type(value) in (str, bool, int):
        return True
    if type(value) is float:
        return math.isfinite(value)
    if type(value) is list:
        return all(_canonical_json_wire(item) for item in value)
    if type(value) is dict:
        return all(
            type(key) is str and _canonical_json_wire(item)
            for key, item in value.items()
        )
    return False


def _resultant_descriptor(
    rows: np.ndarray,
    *,
    atom_order: tuple[tuple[str, str], ...],
    state_digest: str,
    identity_digest: str,
) -> dict[str, Any]:
    """Bind the exact row array to its order, complete state, and FM.767 identity."""
    return {
        "array": array_descriptor(rows),
        "atom_order": [list(atom) for atom in atom_order],
        "state_digest": state_digest,
        "identity_binding_digest": identity_digest,
    }


@dataclass(frozen=True)
class HiddenResultantCertificate:
    """Frozen JSON-round-trippable OA-03a complete-resultant certificate."""

    schema_version: int
    certificate_id: str
    atom_order: object
    resultant_rows: object
    resultant_descriptor: object
    state_digest: object
    hidden_assembly_certificate: object
    upstream_hidden_assembly_digest: object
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
    def from_mapping(cls, value: Mapping[str, Any]) -> "HiddenResultantCertificate":
        raw = dict(value)
        if any(type(key) is not str for key in raw):
            raise ValueError("HiddenResultantCertificate keys must be strings")
        expected_fields = set(cls.__dataclass_fields__)
        missing = sorted(expected_fields - set(raw))
        extra = sorted(set(raw) - expected_fields)
        if missing or extra:
            raise ValueError(
                f"HiddenResultantCertificate field mismatch: missing={missing}, extra={extra}"
            )
        data = {key: decode_terminal(item) for key, item in raw.items()}
        if type(data["schema_version"]) is not int:
            raise ValueError("HiddenResultantCertificate schema_version must be an integer")
        if type(data["certificate_id"]) is not str:
            raise ValueError("HiddenResultantCertificate certificate_id must be a string")
        if type(data["identity_schema_version"]) is not str:
            raise ValueError("HiddenResultantCertificate identity_schema_version must be a string")
        if not isinstance(data["identity_binding"], Mapping):
            raise ValueError("HiddenResultantCertificate identity_binding must be a mapping")
        return cls(
            schema_version=data["schema_version"],
            certificate_id=data["certificate_id"],
            atom_order=data["atom_order"],
            resultant_rows=data["resultant_rows"],
            resultant_descriptor=data["resultant_descriptor"],
            state_digest=data["state_digest"],
            hidden_assembly_certificate=data["hidden_assembly_certificate"],
            upstream_hidden_assembly_digest=data["upstream_hidden_assembly_digest"],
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
    record: HiddenResultantCertificate,
    *,
    include_digest: bool,
) -> dict[str, Any]:
    payload = {
        "schema_version": record.schema_version,
        "certificate_id": record.certificate_id,
        "atom_order": encode_terminal(record.atom_order),
        "resultant_rows": encode_terminal(record.resultant_rows),
        "resultant_descriptor": encode_terminal(record.resultant_descriptor),
        "state_digest": encode_terminal(record.state_digest),
        "hidden_assembly_certificate": encode_terminal(record.hidden_assembly_certificate),
        "upstream_hidden_assembly_digest": encode_terminal(
            record.upstream_hidden_assembly_digest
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


def _artifact_payload(record: HiddenResultantCertificate) -> dict[str, Any]:
    return {
        "atom_order": record.atom_order,
        "resultant_rows": record.resultant_rows,
        "resultant_descriptor": record.resultant_descriptor,
        "state_digest": record.state_digest,
        "upstream_hidden_assembly_digest": record.upstream_hidden_assembly_digest,
        "identity_payload_digest": record.identity_payload_digest,
    }


def _refused(
    refusal: TerminalRefusal,
    *,
    certificate_id: Any,
    identity_binding: Any,
    identity_schema_version: Any,
) -> HiddenResultantCertificate:
    safe_certificate_id = certificate_id if type(certificate_id) is str else ""
    safe_schema = (
        identity_schema_version
        if type(identity_schema_version) is str
        else IDENTITY_SCHEMA_VERSION
    )
    binding = dict(identity_binding) if isinstance(identity_binding, Mapping) else {}
    return HiddenResultantCertificate(
        schema_version=TERMINAL_SCHEMA_VERSION,
        certificate_id=safe_certificate_id,
        atom_order=refusal,
        resultant_rows=refusal,
        resultant_descriptor=refusal,
        state_digest=refusal,
        hidden_assembly_certificate=refusal,
        upstream_hidden_assembly_digest=refusal,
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


def hidden_resultant_certificate(
    *,
    certificate_id: str,
    hidden_assembly: HiddenAssemblyCertificate,
    identity_binding: Mapping[str, Any],
    identity_payloads: Mapping[str, Any],
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
) -> HiddenResultantCertificate:
    """Expose the complete validated OA-02 row object without reducing or reinterpreting it."""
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
            TerminalRefusal("identity_schema_mismatch", {"where": "OA-03a identity schema"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    try:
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
    if type(hidden_assembly) is not HiddenAssemblyCertificate:
        return _refused(
            TerminalRefusal("upstream_refusal", {"field": "hidden_assembly"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    original_upstream_report = validate_hidden_assembly_certificate(
        hidden_assembly,
        expected_identity_binding=identity_binding,
        expected_identity_payload_digest=identity_payload_hash,
    )
    if not original_upstream_report.ok or not _canonical_json_wire(
        hidden_assembly.identity_payloads
    ):
        issue_codes = [issue.code for issue in original_upstream_report.issues]
        if not _canonical_json_wire(hidden_assembly.identity_payloads):
            issue_codes.append("IDENTITY_PAYLOAD_WIRE_MISMATCH")
        return _refused(
            TerminalRefusal("upstream_refusal", {"issues": issue_codes}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    try:
        assembly_snapshot = _assembly_certificate_payload(
            hidden_assembly,
            include_digest=True,
        )
        upstream = HiddenAssemblyCertificate.from_mapping(assembly_snapshot)
    except (KeyError, TypeError, ValueError) as exc:
        return _refused(
            TerminalRefusal(
                "upstream_refusal",
                {"field": "hidden_assembly", "error": str(exc)},
            ),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    upstream_report = validate_hidden_assembly_certificate(
        upstream,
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
    if not _exact_json_equal(upstream.identity_payloads, canonical_payloads):
        return _refused(
            TerminalRefusal("identity_binding_mismatch", {"field": "OA-02 identity_payloads"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if upstream.identity_schema_version != identity_schema_version:
        return _refused(
            TerminalRefusal("identity_schema_mismatch", {"field": "OA-02 identity schema"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    if not _json_array_leaf_contract(upstream.assembly_rows, (4, 2), float):
        return _refused(
            TerminalRefusal("upstream_refusal", {"field": "hidden_assembly.assembly_rows"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    rows = np.ascontiguousarray(np.asarray(upstream.assembly_rows, np.float64))
    atom_order = tuple(tuple(atom) for atom in upstream.atom_order)
    if atom_order != _OA01_ATOM_ORDER:
        return _refused(
            TerminalRefusal("atom_roster_mismatch", {"where": "OA-03a ordered resultant"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )
    residuals = {"member_order": 0.0, "row_exposure": 0.0}
    state_digest = _complete_state_digest(canonical_payloads)
    if upstream.state_digest != state_digest:
        return _refused(
            TerminalRefusal("identity_binding_mismatch", {"field": "OA-02 state_digest"}),
            certificate_id=certificate_id,
            identity_binding=identity_binding,
            identity_schema_version=identity_schema_version,
        )

    binding_digest = identity_binding_digest(identity_binding)
    provisional = HiddenResultantCertificate(
        schema_version=TERMINAL_SCHEMA_VERSION,
        certificate_id=certificate_id,
        atom_order=_OA01_ATOM_ORDER,
        resultant_rows=rows.tolist(),
        resultant_descriptor=_resultant_descriptor(
            rows,
            atom_order=_OA01_ATOM_ORDER,
            state_digest=state_digest,
            identity_digest=binding_digest,
        ),
        state_digest=state_digest,
        hidden_assembly_certificate=assembly_snapshot,
        upstream_hidden_assembly_digest=upstream.certificate_digest,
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


def validate_hidden_resultant_certificate(
    record: HiddenResultantCertificate,
    *,
    expected_identity_binding: Mapping[str, Any] | None = None,
    expected_identity_payload_digest: str | None = None,
) -> ValidationReport:
    """Replay the full OA-03a exposure and its complete OA-02 predecessor."""
    issues: list[ProtocolIssue] = []

    def error(code: str, path: str, message: str) -> None:
        issues.append(ProtocolIssue(code=code, path=path, message=message))

    if type(record) is not HiddenResultantCertificate:
        error(
            "RECORD_TYPE_MISMATCH",
            "record",
            "OA-03a validation requires the exact HiddenResultantCertificate type",
        )
        return ValidationReport(issues=tuple(issues))

    if isinstance(record.void, TerminalRefusal):
        error("UPSTREAM_REFUSAL", "void", repr(record.void))
        return ValidationReport(issues=tuple(issues))
    if record.void is not None:
        error("VOID_STATE_MISMATCH", "void", "a live OA-03a certificate must carry void=None")
    if type(record.schema_version) is not int or record.schema_version != TERMINAL_SCHEMA_VERSION:
        error("SCHEMA_VERSION_MISMATCH", "schema_version", "terminal schema version drift")
    if type(record.certificate_id) is not str or not record.certificate_id.strip():
        error("DESCRIPTOR_MISMATCH", "certificate_id", "certificate id must be non-empty text")
    for field, value in (
        ("state_digest", record.state_digest),
        ("upstream_hidden_assembly_digest", record.upstream_hidden_assembly_digest),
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
    expected_binding_is_valid = expected_identity_binding is None or (
        isinstance(expected_identity_binding, Mapping)
        and _canonical_json_wire(expected_identity_binding)
    )
    if not expected_binding_is_valid:
        error(
            "IDENTITY_BINDING_MISMATCH",
            "expected_identity_binding",
            "expected identity binding must be a mapping",
        )
    for code in identity_binding_issues(
        record.identity_binding,
        expected=(expected_identity_binding if expected_binding_is_valid else None),
        identity_schema_version=record.identity_schema_version,
    ):
        error(code.upper(), "identity_binding", code)
    if expected_identity_binding is not None and not (
        isinstance(record.identity_binding, Mapping)
        and isinstance(expected_identity_binding, Mapping)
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
        record_atom_order = (
            tuple(tuple(atom) for atom in record.atom_order)
            if type(record.atom_order) in (tuple, list)
            else ()
        )
        if (
            type(record.atom_order) not in (tuple, list)
            or record_atom_order != _OA01_ATOM_ORDER
            or any(type(part) is not str for atom in record_atom_order for part in atom)
        ):
            error("ATOM_ROSTER_MISMATCH", "atom_order", "OA-03a resultant row order drift")

        if canonical_payloads is not None:
            replayed_state_digest = _complete_state_digest(canonical_payloads)
            if record.state_digest != replayed_state_digest:
                error("STATE_DIGEST_MISMATCH", "state_digest", "complete-state digest drift")

        upstream = HiddenAssemblyCertificate.from_mapping(record.hidden_assembly_certificate)
        canonical_upstream = _assembly_certificate_payload(upstream, include_digest=True)
        if not _exact_json_equal(record.hidden_assembly_certificate, canonical_upstream):
            error(
                "UPSTREAM_SNAPSHOT_MISMATCH",
                "hidden_assembly_certificate",
                "embedded OA-02 snapshot must use its exact canonical JSON wire form",
            )
        upstream_report = validate_hidden_assembly_certificate(
            upstream,
            expected_identity_binding=record.identity_binding,
            expected_identity_payload_digest=record.identity_payload_digest,
        )
        if not upstream_report.ok:
            error(
                "UPSTREAM_HIDDEN_ASSEMBLY_INVALID",
                "hidden_assembly_certificate",
                ",".join(issue.code for issue in upstream_report.issues),
            )
        if record.upstream_hidden_assembly_digest != upstream.certificate_digest:
            error("UPSTREAM_DIGEST_MISMATCH", "upstream_hidden_assembly_digest", "OA-02 digest drift")
        if canonical_payloads is not None and not _exact_json_equal(
            upstream.identity_payloads,
            canonical_payloads,
        ):
            error("UPSTREAM_IDENTITY_MISMATCH", "identity_payloads", "OA-02 identity payload drift")
        if record.state_digest != upstream.state_digest:
            error("UPSTREAM_STATE_MISMATCH", "state_digest", "OA-03a state differs from OA-02")

        if not _json_array_leaf_contract(record.resultant_rows, (4, 2), float):
            error(
                "RESULTANT_VALUE_CONTRACT_MISMATCH",
                "resultant_rows",
                "resultant must be one complete finite fp64 4x2 JSON row object",
            )
            raise ValueError("resultant-row wire contract does not replay")
        if not _json_array_leaf_contract(upstream.assembly_rows, (4, 2), float):
            error(
                "UPSTREAM_HIDDEN_ASSEMBLY_INVALID",
                "hidden_assembly_certificate.assembly_rows",
                "OA-02 row wire contract does not replay",
            )
            raise ValueError("upstream assembly-row wire contract does not replay")
        rows = np.asarray(record.resultant_rows, np.float64)
        expected_rows = np.asarray(upstream.assembly_rows, np.float64)
        if not np.all(np.isfinite(rows)):
            error("NON_FINITE_INPUT", "resultant_rows", "resultant rows contain non-finite data")
        row_residual = float(np.max(np.abs(rows - expected_rows)))
        if _byte_residual(rows, expected_rows) != 0.0:
            error(
                "RESULTANT_BYTE_MISMATCH",
                "resultant_rows",
                "resultant differs from OA-02 in dtype/shape/order/bytes",
            )
        expected_descriptor = _resultant_descriptor(
            rows,
            atom_order=_OA01_ATOM_ORDER,
            state_digest=record.state_digest,
            identity_digest=record.identity_binding_digest,
        )
        if not _exact_json_equal(record.resultant_descriptor, expected_descriptor):
            error("RESULTANT_DESCRIPTOR_MISMATCH", "resultant_descriptor", "descriptor drift")
        descriptor_array = (
            record.resultant_descriptor.get("array")
            if isinstance(record.resultant_descriptor, Mapping)
            else None
        )
        if not _exact_json_equal(descriptor_array, upstream.assembly_descriptor):
            error(
                "UPSTREAM_DESCRIPTOR_MISMATCH",
                "resultant_descriptor",
                "exposed descriptor differs from the accepted OA-02 descriptor",
            )
        residuals = {
            "member_order": 0.0 if record_atom_order == _OA01_ATOM_ORDER else 1.0,
            "row_exposure": row_residual,
        }
        if not _canonical_float_mapping(record.residuals, _RESIDUAL_KEYS):
            error("VALUE_CONTRACT_MISMATCH", "residuals", "residual map wire contract drift")
        elif not _exact_json_equal(record.residuals, residuals):
            error("RESIDUAL_MISMATCH", "residuals", "OA-03a residuals do not replay")
        if any(value != 0.0 for value in residuals.values()):
            error("RESIDUAL_NONZERO", "residuals", "OA-03a requires exact plant exposure")
        if not _exact_json_equal(record.r_parent, _PARENT_NA):
            error("PARENT_NA_MISMATCH", "r_parent", "forward exposure must carry typed N/A")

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

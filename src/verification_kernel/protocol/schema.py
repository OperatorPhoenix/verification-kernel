"""Schemas and small value objects for ATLAS experimental protocol records.

These schemas deliberately describe *protocol metadata*, not a model read.  They
make the evidence contract inspectable before an experiment runs; the native
reader and its residual certificate remain the source of scientific evidence.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from typing import Any, Mapping


SCHEMA_VERSION = 1


@dataclass(frozen=True)
class ProtocolIssue:
    """One machine-readable lint finding."""

    code: str
    path: str
    message: str
    severity: str = "error"

    def as_dict(self) -> dict[str, str]:
        return asdict(self)


@dataclass(frozen=True)
class ValidationReport:
    """The complete result of validating one protocol artifact."""

    issues: tuple[ProtocolIssue, ...] = ()
    digest: str | None = None

    @property
    def ok(self) -> bool:
        return not any(issue.severity == "error" for issue in self.issues)

    @property
    def errors(self) -> tuple[ProtocolIssue, ...]:
        return tuple(issue for issue in self.issues if issue.severity == "error")

    @property
    def warnings(self) -> tuple[ProtocolIssue, ...]:
        return tuple(issue for issue in self.issues if issue.severity != "error")

    def has_code(self, code: str) -> bool:
        return any(issue.code == code for issue in self.issues)

    def as_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "digest": self.digest,
            "issues": [issue.as_dict() for issue in self.issues],
        }


class ProtocolValidationError(ValueError):
    """Raised when a deterministic sidecar join would be unsafe."""

    def __init__(self, report: ValidationReport):
        self.report = report
        detail = "; ".join(
            f"{issue.code}@{issue.path}" for issue in report.errors
        ) or "invalid protocol artifact"
        super().__init__(detail)


@dataclass(frozen=True)
class SidecarSpec:
    """The declared key and descriptors of one event sidecar."""

    name: str
    key_fields: tuple[str, ...]
    descriptor_fields: tuple[str, ...]

    @classmethod
    def from_mapping(cls, value: Mapping[str, Any]) -> "SidecarSpec":
        return cls(
            name=str(value["name"]),
            key_fields=tuple(value["key_fields"]),
            descriptor_fields=tuple(value["descriptor_fields"]),
        )

    def as_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "key_fields": list(self.key_fields),
            "descriptor_fields": list(self.descriptor_fields),
        }


@dataclass(frozen=True)
class EventSchema:
    """The stable event identity carried between a read and its scorers."""

    schema_version: int
    base_key_fields: tuple[str, ...]
    sidecars: tuple[SidecarSpec, ...] = ()

    @classmethod
    def from_mapping(cls, value: Mapping[str, Any]) -> "EventSchema":
        return cls(
            schema_version=int(value["schema_version"]),
            base_key_fields=tuple(value["base_key_fields"]),
            sidecars=tuple(SidecarSpec.from_mapping(x) for x in value.get("sidecars", [])),
        )

    def as_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "base_key_fields": list(self.base_key_fields),
            "sidecars": [sidecar.as_dict() for sidecar in self.sidecars],
        }


# Standard JSON-Schema documents are exported so tools which already use a
# JSON-Schema validator can consume the same contract.  The package's own
# linting is dependency-free and adds cross-field checks JSON Schema cannot
# express (selection leakage, reachability, and trajectory preservation).
PROTOCOL_MANIFEST_SCHEMA: dict[str, Any] = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "https://atlas.tools/schema/protocol-manifest-v1.json",
    "type": "object",
    "required": [
        "schema_version", "phase", "reader", "unit", "selection", "statistic",
        "null", "reachability", "guards", "evidence", "scope", "provenance",
    ],
    "properties": {
        "schema_version": {"const": SCHEMA_VERSION},
        "phase": {"enum": ["design", "frozen", "executing", "scoring", "banked", "parked"]},
        "reader": {"type": "object"},
        "unit": {"type": "object"},
        "selection": {"type": "object"},
        "statistic": {"type": "object"},
        "null": {"type": "object"},
        "reachability": {"type": "object"},
        "guards": {"type": "array"},
        "evidence": {"type": "object"},
        "scope": {"type": "object"},
        "provenance": {"type": "object"},
    },
}
RUN_MANIFEST_SCHEMA: dict[str, Any] = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "https://atlas.tools/schema/run-manifest-v1.json",
    "type": "object",
    "required": [
        "schema_version", "run_id", "protocol_digest", "phase", "status", "inputs",
        "artifacts", "events", "provenance",
    ],
    "properties": {
        "schema_version": {"const": SCHEMA_VERSION},
        "run_id": {"type": "string", "minLength": 1},
        "protocol_digest": {"type": "string", "pattern": "^[0-9a-f]{64}$"},
        "phase": {"enum": ["frozen", "executing", "scoring", "banked", "parked"]},
        "status": {"enum": ["planned", "running", "complete", "failed"]},
        "inputs": {"type": "array", "minItems": 1},
        "artifacts": {"type": "array", "minItems": 1},
        "events": {"type": "object"},
        "provenance": {"type": "object"},
    },
}

MANIPULATION_CLOSURE_SCHEMA: dict[str, Any] = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "https://atlas.tools/schema/manipulation-closure-v1.json",
    "type": "object",
    "required": [
        "schema_version", "phase", "target", "operation", "verification", "provenance",
    ],
    "properties": {
        "schema_version": {"const": SCHEMA_VERSION},
        "phase": {"enum": ["planned", "executed", "verified", "rejected"]},
        "target": {"type": "object"},
        "operation": {"type": "object"},
        "verification": {"type": "object"},
        "provenance": {"type": "object"},
    },
}

CLAIM_EVIDENCE_SCHEMA: dict[str, Any] = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "https://atlas.tools/schema/claim-evidence-v1.json",
    "type": "object",
    "required": [
        "schema_version", "claim_id", "protocol_digest", "run_id", "event_key_fields",
        "certificate", "statistic", "controls", "claim",
    ],
    "properties": {
        "schema_version": {"const": SCHEMA_VERSION},
        "claim_id": {"type": "string", "minLength": 1},
        "protocol_digest": {"type": "string", "pattern": "^[0-9a-f]{64}$"},
        "run_id": {"type": "string", "minLength": 1},
        "event_key_fields": {"type": "array", "minItems": 1},
        "certificate": {"type": "object"},
        "statistic": {"type": "object"},
        "controls": {"type": "array", "minItems": 1},
        "claim": {"type": "object"},
    },
}

NULL_AUDIT_SCHEMA: dict[str, Any] = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "https://atlas.tools/schema/null-audit-v1.json",
    "type": "object",
    "required": [
        "schema_version", "key_fields", "draw_field", "donor_key_fields", "score_field",
        "min_draws", "positive_control",
    ],
    "properties": {
        "schema_version": {"const": SCHEMA_VERSION},
        "key_fields": {"type": "array", "minItems": 1},
        "draw_field": {"type": "string", "minLength": 1},
        "donor_key_fields": {"type": "array", "minItems": 1},
        "score_field": {"type": "string", "minLength": 1},
        "min_draws": {"type": "integer", "minimum": 1},
        "positive_control": {"type": "object"},
        "calibration": {"type": "object"},
    },
}

CLOSURE_EXECUTION_SCHEMA: dict[str, Any] = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "https://atlas.tools/schema/closure-execution-v1.json",
    "type": "object",
    "required": ["status", "record", "forecast", "actual", "residual", "tolerance", "issues"],
    "properties": {
        "status": {"enum": ["PASS", "VOID"]},
        "record": {"type": "object"},
        "forecast": {"type": ["number", "null"]},
        "actual": {"type": ["number", "null"]},
        "residual": {"type": ["number", "null"]},
        "tolerance": {"type": ["number", "null"]},
        "warranty_bound": {"type": ["number", "null"]},
        "issues": {"type": "array"},
    },
}

TRAJECTORY_ALIGNMENT_SCHEMA: dict[str, Any] = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "$id": "https://atlas.tools/schema/trajectory-alignment-v1.json",
    "type": "object",
    "required": [
        "schema_version", "trajectory_id_fields", "event_id_field", "checkpoint_field",
        "checkpoint_order", "phase_field", "phase_by_checkpoint",
        "operating_point_identity_fields", "state_fields", "score_fields",
    ],
    "properties": {
        "schema_version": {"const": SCHEMA_VERSION},
        "trajectory_id_fields": {"type": "array", "minItems": 1},
        "event_id_field": {"type": "string", "minLength": 1},
        "checkpoint_field": {"type": "string", "minLength": 1},
        "checkpoint_order": {"type": "array", "minItems": 1},
        "phase_field": {"type": "string", "minLength": 1},
        "phase_by_checkpoint": {"type": "object"},
        "operating_point_identity_fields": {"type": "array", "minItems": 1},
        "state_fields": {"type": "array", "minItems": 1},
        "score_fields": {"type": "array", "minItems": 1},
    },
}

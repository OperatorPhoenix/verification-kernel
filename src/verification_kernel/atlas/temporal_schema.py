"""Strict schema for the finite ``C1 -> C2`` temporal/control lift.

This module owns only the frozen P8-A wire surface.  It binds the additive
extension-v2 record, the banked P7 proof attestation, the accepted-C1 pins,
and typed schema refusals.  Routine P8-A paths do not construct, compile,
load, or validate a live C0/C1 owner.  The transient authority constructor,
which is reserved for P8-C, structurally validates any supplied live C1 wire;
the historical P7 recovery owner graph is not recoverable from the banked
transcript and is never fabricated here.

All digests use :func:`protocol.manifest.manifest_digest`.  JSON loaders are
field- and order-strict, tuples serialize as JSON lists, identity uses the
canonical nine-member FM.767 binding, and frozen JSON containers are detached
from caller-owned mutable values.
"""
from __future__ import annotations

import math

from base64 import b64decode
from binascii import Error as BinasciiError
from dataclasses import dataclass, field
from hashlib import sha256
from pathlib import Path
from typing import Any, Mapping

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..policy.schema import (
    _freeze_json,
    _thaw_json,
    strict_json_snapshot,
    type_exact_equal,
)
from ..protocol.manifest import HASH_RE, manifest_digest
from ..terminal.schema import (
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)
from .interaction_schema import (
    C0_PIN_ID_ORDER,
    C0_PIN_KIND_ORDER,
    C0_PIN_RECORD_TYPE_ORDER,
    C1_MEMBER_ORDER,
    CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION,
    ConstructedAtlasC1Certificate,
    constructed_atlas_c1_certificate_from_mapping,
)


CONSTRUCTED_CLASS_EXTENSION_V2_SCHEMA_VERSION = 2
TEMPORAL_SCHEMA_VERSION = 1
P7_PROOF_ATTESTATION_SCHEMA_VERSION = 1
ACCEPTED_C1_PIN_SCHEMA_VERSION = 1

TEMPORAL_CONTROL_AXIS = "temporal_control_cycle"
TEMPORAL_CONTROL_REDUCTION = "disable_temporal_control_to_c1"
TEMPORAL_EXTENSION_ID = "constructed.class_extension.C1_to_C2.temporal_control_cycle"

TEMPORAL_EXTENSION_MEMBER_ORDER = (
    "F1.low@h49.windup",
    "F2.low@h49.windup",
    "F2.low@h49.antiwindup",
    "F2.low@h49.open_tree",
)
TEMPORAL_CHILD_TO_PARENT = _freeze_json({
    "F1.low@h49.windup": "F1.low",
    "F2.low@h49.windup": "F2.low",
    "F2.low@h49.antiwindup": "F2.low",
    "F2.low@h49.open_tree": "F2.low",
})
TEMPORAL_STATE_COORDINATE_ORDER = (
    "a",
    "u",
    "m",
    "chart_id",
    "event_phase",
)
TEMPORAL_TAPE_COORDINATE_ORDER = (
    "event_id",
    "event_type",
    "event_phase",
    "delta_a",
    "delta_u",
    "delta_m",
    "chart_before",
    "chart_after",
)
TEMPORAL_NEUTRAL_PROGRAM = _freeze_json({
    "program_id": "temporal_control.neutral",
    "enabled": False,
    "increment_coordinate_order": ["a", "u", "m"],
    "zero_increment": [0.0, 0.0, 0.0],
    "event_order": [],
})

TEMPORAL_EXTENSION_IDENTITY_PAYLOADS = _freeze_json({
    "source": {"source_id": "constructed.temporal_control.C2"},
    "frame": {"frame_id": "C2.temporal.state[a,u,m,chart_id,event_phase]"},
    "consumer": {"consumer_id": "constructed_atlas.C2"},
    "committee": {"NA": "no committee coordinate in deterministic extension law"},
    "branch": {"branch_id": TEMPORAL_CONTROL_AXIS},
    "metric": {"metric_id": "exact.dtype_shape_order_bytes"},
    "artifact": {"artifact_id": TEMPORAL_EXTENSION_ID},
    "reference": {"reference_id": "FORWARD_MECHANICS_RUN_QUEUE.FP19"},
    "policy": {"policy_id": TEMPORAL_CONTROL_REDUCTION},
})
TEMPORAL_EXTENSION_IDENTITY_BINDING_DIGEST = (
    "56fa2bef642d21473991d9ba1fb1b03039a71f4dd2fe7f3ca923782c4bb52c74"
)
TEMPORAL_EXTENSION_SPEC_DIGEST = (
    "a7ea48bfb83bbc6024f88f9f19c0f808d6547967644f9731ee1b05332e6c24b0"
)

P7_PROOF_ID = "FP18_P7_SLOW_PROOF_20260716"
P7_PROOF_STATUS = "BANKED_ACCEPTED"
P7_EVIDENCE_ENCODING = "BASE64_SINGLE_LINE_OF_EXACT_MIXED_ENCODING_BYTES"
P7_EVIDENCE_PATH = "atlas_tools/docs/history/FP18_P7_SLOW_PROOF_20260716.b64"
P7_TRANSCRIPT_DECODED_SIZE = 4307
P7_TRANSCRIPT_SHA256 = (
    "788468572d28c50ee9117d5497b5086c5afd4932f7f38af6379fe4d7d6e660b9"
)
P7_TOTAL_SECONDS = "11626.009"
P7_LAUNCH_BASE_COMMIT = "6d7c7b9bf76d20895b7ebc7df75383181288ca60"
P7_ADMITTED_COMMIT = "b5c1e10659022a3d7a10d234bda0d952bdab1426"
P7_ACCEPTED_C0_DIGEST = (
    "1ec9be195b3e5660095ba6d450795b3c436da2b73bf8b869cce27d00ef8b8fd9"
)
P7_EXTENSION_ID = "constructed.class_extension.C0_to_C1.mechanism_interaction"
P7_PROOF_ATTESTATION_DIGEST = (
    "67ebb278804befadfe63bc96fc9af366951ccce39a28a6f33105fa714c72d869"
)

P7_PROOF_CELL_VALUES = (
    ("computed_m10_path_a", "PASS", "33.717"),
    ("independent_path_b_and_final_c1_attach", "PASS", "2034.000"),
    ("recovery_topology_and_poison_controls", "PASS", "8761.372"),
)
P7_TESTED_SOURCE_HASH_VALUES = (
    (
        "atlas_tools/_check_constructed_class_lift.py",
        "c54245a6c678b71afa4850c6724c8cf5f2cc6dc61cf1fe8ad04652520d6c0a9e",
    ),
    (
        "atlas_tools/atlas/interaction.py",
        "67085e337efa68031454a6e67ad4911e0615a1f7c6d6c1ea5914eff92400e626",
    ),
    (
        "atlas_tools/atlas/interaction_schema.py",
        "fdeb2ad7557a3548ece0f582e597542df05c7026caad18da1739081c428da511",
    ),
    (
        "atlas_tools/atlas/interaction_plants.py",
        "5ac59cfa79cf1614425aef9bf6f1808fb8a7cfd0c9499836fdf0a442e8bccef8",
    ),
    (
        "atlas_tools/atlas/compiler.py",
        "623c25a1ba78ded7ab428db565d85bdbc9e897b6820f5b0533bcc226f6617612",
    ),
)

ACCEPTED_C1_DELTA_DIGEST = (
    "5fad11fdebd3a91ffab6f8413efe76a50a346e534fb7c3601570e39e27d24ac5"
)
ACCEPTED_C1_EXTENSION_SPEC_DIGEST = (
    "d399074f0e68d40b8430f04d85098bb7c659d126775c1a07a036d45e9fbfd07d"
)
ACCEPTED_C1_RECOVERY_COMPARISON_DIGEST = (
    "e3d8b5cd8a0de4caace7fc3cb4e6959b66c005f70efd398f23eac38c9c5d0f6d"
)
ACCEPTED_C1_IDENTITY_BINDING_DIGEST = (
    "ba00e75d7c763f984d80e0b42af0137e8c4b9756b85f6fbabcebd221e0f888f6"
)
ACCEPTED_C1_CERTIFICATE_DIGEST = (
    "0daf7085fa97a2cec1db1c7ba8e18fce91b2500eabc1cbc858fd333c8e87dc0b"
)
ACCEPTED_C1_MATERIALIZATION_PIN_DIGEST = (
    "5d04f5df719e8282cdb0e1b3e1ee2db4b196768b65d65341cd08dcb70839262d"
)
ACCEPTED_C1_ROOT_PIN_DIGEST = (
    "91cb21f3eb56ab904e70828206367cfc290a937e1b141c46b736e41a8b1464fe"
)

_TEMPORAL_REFUSAL_REASONS = frozenset({
    "schema_mismatch",
    "identity_mismatch",
    "digest_mismatch",
    "record_order_mismatch",
    "transcript_mismatch",
    "source_hash_mismatch",
    "parent_pin_mismatch",
    "temporal_law_mismatch",
    "pulse_type_mismatch",
})

_C1_WIRE_KEYS = (
    "certificate_id",
    "parent_c0",
    "parent_c0_digest",
    "delta",
    "delta_digest",
    "recovery",
    "residuals",
    "identity_schema_version",
    "identity_payloads",
    "identity_binding",
    "identity_binding_digest",
    "schema_version",
    "certificate_digest",
)

_P7_EXACT_HEADER = (
    "START=2026-07-16T06:30:56.9582070-04:00 "
    "HEAD=6d7c7b9bf76d20895b7ebc7df75383181288ca60 "
    "CHECKER_SHA256=C54245A6C678B71AFA4850C6724C8CF5F2CC6DC61CF1FE8AD04652520D6C0A9E "
    "INTERACTION_SHA256=67085E337EFA68031454A6E67AD4911E0615A1F7C6D6C1EA5914EFF92400E626 "
    "SCHEMA_SHA256=FDEB2AD7557A3548ECE0F582E597542DF05C7026CAAD18DA1739081C428DA511 "
    "PLANTS_SHA256=5AC59CFA79CF1614425AEF9BF6F1808FB8A7CFD0C9499836FDF0A442E8BCCEF8 "
    "COMPILER_SHA256=623C25A1BA78DED7AB428DB565D85BDBC9E897B6820F5B0533BCC226F6617612\r\n"
)
_P7_EXACT_TRAILER = (
    "EXIT_CODE=0\r\nEND=2026-07-16T09:44:47.2160864-04:00\r\n"
)
_P7_EXACT_PASS_LINES = (
    "  PASS  1. computed M10 Path A [33.717s]: M10=disable_write_to_m10; "
    "roots=1+2+2+2+1+16+3; C0 calls A/B=1/1; cache epochs={'A': 1, 'B': 2}; topology=exact",
    "  PASS  2. independent Path B and final C1 attach [2034.000s]: "
    "pins/records=28/35; digests=42177/1816 total/unique; record-wire=357607/357607 B; "
    "C1-wire=6701451 B; validation=exact",
    "  PASS  3. recovery topology and poison controls [8761.372s]: "
    "member-drop/refusal+twin=ConstructedAtlasC1Refusal/ConstructedClassPathAComputation; "
    "wrong-pin/refusal+twin=ConstructedAtlasC1Refusal/ConstructedClassPathAComputation; "
    "harness=10/10; recovery-poison/trace-clones=True/True; meta-compile-free=True; "
    "attach-map/twin=ConstructedAtlasC1Refusal/ConstructedAtlasC1Certificate; "
    "retained-parent/proof-aware=True/True; proof-compile-free=True; "
    "cell-C0 calls poison/twins=0+1+0+1; fresh-owners=True; "
    "warm-cache=hit/miss/admit=130/0/0; merkle=keys:130,nodes:366484,memo:710578; "
    "full-wire-key=0",
    "  -> constructed-class-lift-check: PASS (3/3 cells, 11626.009s)",
)


__all__ = [
    "CONSTRUCTED_CLASS_EXTENSION_V2_SCHEMA_VERSION",
    "TEMPORAL_SCHEMA_VERSION",
    "P7_PROOF_ATTESTATION_SCHEMA_VERSION",
    "ACCEPTED_C1_PIN_SCHEMA_VERSION",
    "TEMPORAL_CONTROL_AXIS",
    "TEMPORAL_CONTROL_REDUCTION",
    "TEMPORAL_EXTENSION_ID",
    "TEMPORAL_EXTENSION_MEMBER_ORDER",
    "TEMPORAL_CHILD_TO_PARENT",
    "TEMPORAL_STATE_COORDINATE_ORDER",
    "TEMPORAL_TAPE_COORDINATE_ORDER",
    "TEMPORAL_NEUTRAL_PROGRAM",
    "TEMPORAL_EXTENSION_IDENTITY_PAYLOADS",
    "TEMPORAL_EXTENSION_IDENTITY_BINDING_DIGEST",
    "TEMPORAL_EXTENSION_SPEC_DIGEST",
    "P7_PROOF_ATTESTATION_DIGEST",
    "ACCEPTED_C1_MATERIALIZATION_PIN_DIGEST",
    "ACCEPTED_C1_ROOT_PIN_DIGEST",
    "P7ProofCellResult",
    "P7TestedSourceHash",
    "P7ProofAttestation",
    "AcceptedC1MaterializationPin",
    "AcceptedC1RootPin",
    "AcceptedConstructedAtlasC1AttestedAuthority",
    "ConstructedClassExtensionSpecV2",
    "TemporalSchemaRefusal",
    "p7_proof_cell_result_from_mapping",
    "p7_tested_source_hash_from_mapping",
    "p7_proof_attestation_from_mapping",
    "accepted_c1_materialization_pin_from_mapping",
    "accepted_c1_root_pin_from_mapping",
    "accepted_constructed_atlas_c1_attested_authority_from_mapping",
    "constructed_class_extension_spec_v2_from_mapping",
    "temporal_schema_refusal_from_mapping",
    "banked_p7_proof_attestation",
    "accepted_c1_materialization_pin",
    "accepted_c1_root_pin",
    "constructed_class_extension_spec_v2",
    "verify_p7_proof_evidence_bytes",
    "verify_p7_tested_source_hashes",
    "verify_banked_p7_proof_evidence",
    "validate_p7_proof_attestation",
    "validate_accepted_c1_materialization_pin",
    "validate_accepted_c1_root_pin",
    "validate_accepted_constructed_atlas_c1_attested_authority",
    "validate_constructed_class_extension_spec_v2",
    "validate_temporal_schema_refusal",
]


def _exact_mapping(value: Any, keys: tuple[str, ...], *, name: str) -> dict[str, Any]:
    if type(value) is not dict or tuple(value) != keys:
        raise ValueError(f"{name} exact field/order mismatch")
    return dict(value)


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


def _hex(value: Any) -> bool:
    return type(value) is str and HASH_RE.fullmatch(value) is not None


def _commit(value: Any) -> bool:
    return (
        type(value) is str
        and len(value) == 40
        and all(character in "0123456789abcdef" for character in value)
    )


def _strict_dict(name: str, value: Any) -> dict[str, Any]:
    if type(value) is not dict:
        raise ValueError(f"{name} requires an exact built-in dict")
    return strict_json_snapshot(value, path=name)


def _strict_wire_snapshot(value: Any, *, path: str = "$") -> Any:
    """Strict-JSON deep copy for accepted-C1 wires, which admit a typed-VOID None.

    Mirrors :func:`policy.schema.strict_json_snapshot` exactly (recursing into
    itself so the allowance holds at every depth), but keeps a ``None`` leaf:
    the accepted-C1 wire contract admits ``str | None`` (e.g. ``tv_void_reason``
    per ``lifts/schema.py:190``), the policy typed-NA convention does not apply
    to wire snapshots, and the P7-accepted wires carry ``None`` here.
    """
    if value is None:
        return None
    if type(value) is dict:
        if any(type(key) is not str for key in value):
            raise ValueError(f"{path}: mapping keys must be built-in strings")
        if set(value) == {"NA"}:
            reason = value["NA"]
            if type(reason) is not str or not reason.strip():
                raise ValueError(f"{path}: typed NA requires a nonempty built-in string")
            return {"NA": reason}
        return {key: _strict_wire_snapshot(item, path=f"{path}.{key}") for key, item in value.items()}
    if type(value) is list:
        return [_strict_wire_snapshot(item, path=f"{path}[{index}]") for index, item in enumerate(value)]
    if type(value) is str or type(value) is bool:
        return value
    if type(value) is int:
        return value
    if type(value) is float:
        if not math.isfinite(value):
            raise ValueError(f"{path}: nonfinite floats are not policy JSON")
        return value
    raise ValueError(f"{path}: unsupported strict JSON type {type(value).__name__}")


def _contains_numerical_leaf(value: Any) -> bool:
    if type(value) in (int, float):
        return True
    if isinstance(value, Mapping):
        return any(_contains_numerical_leaf(item) for item in value.values())
    if type(value) in (list, tuple):
        return any(_contains_numerical_leaf(item) for item in value)
    return False


def _ordered_identity(
    payloads_value: Any,
    binding_value: Any,
    *,
    path: str,
    identity_schema_version: Any,
) -> tuple[Mapping[str, Any], Mapping[str, Any], str]:
    if identity_schema_version != IDENTITY_SCHEMA_VERSION or type(identity_schema_version) is not str:
        raise ValueError(f"{path} identity schema mismatch")
    payloads = _strict_dict(f"{path}.identity_payloads", payloads_value)
    binding = _strict_dict(f"{path}.identity_binding", binding_value)
    if tuple(payloads) != IDENTITY_MEMBERS or tuple(binding) != IDENTITY_MEMBERS:
        raise ValueError(f"{path} identity member/order mismatch")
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
    digest = identity_binding_digest(binding)
    return _freeze_json(payloads), _freeze_json(binding), digest


def _refusal_identity(
    *,
    identity_status: Any,
    attempted_identity_binding: Any,
    validated_identity_binding: Any,
    identity_schema_version: Any,
) -> tuple[Mapping[str, Any] | None, Mapping[str, Any] | None]:
    if (
        type(identity_schema_version) is not str
        or identity_schema_version != IDENTITY_SCHEMA_VERSION
        or type(identity_status) is not str
        or identity_status not in {"UNBOUND", "BOUND"}
    ):
        raise ValueError("temporal refusal identity status/schema mismatch")
    attempted: Mapping[str, Any] | None = None
    validated: Mapping[str, Any] | None = None
    if identity_status == "UNBOUND":
        if validated_identity_binding is not None:
            raise ValueError("unbound temporal refusal cannot carry validated identity")
        if attempted_identity_binding is not None:
            wire = _strict_dict(
                "temporal_refusal.attempted_identity_binding",
                attempted_identity_binding,
            )
            if tuple(wire) != IDENTITY_MEMBERS or identity_binding_issues(
                wire,
                identity_schema_version=identity_schema_version,
            ):
                raise ValueError("temporal refusal attempted identity mismatch")
            attempted = _freeze_json(wire)
    else:
        if attempted_identity_binding is not None or type(validated_identity_binding) is not dict:
            raise ValueError("bound temporal refusal requires only validated identity")
        wire = _strict_dict(
            "temporal_refusal.validated_identity_binding",
            validated_identity_binding,
        )
        if tuple(wire) != IDENTITY_MEMBERS or identity_binding_issues(
            wire,
            identity_schema_version=identity_schema_version,
        ):
            raise ValueError("temporal refusal validated identity mismatch")
        validated = _freeze_json(wire)
    return attempted, validated


@dataclass(frozen=True)
class P7ProofCellResult:
    cell_id: str
    status: str
    seconds: str

    def __post_init__(self) -> None:
        _identifier("p7_cell.cell_id", self.cell_id)
        if (self.cell_id, self.status, self.seconds) not in P7_PROOF_CELL_VALUES:
            raise ValueError("P7 proof cell result mismatch")

    def as_dict(self) -> dict[str, Any]:
        return {
            "cell_id": self.cell_id,
            "status": self.status,
            "seconds": self.seconds,
        }

    @classmethod
    def from_mapping(cls, value: Any) -> "P7ProofCellResult":
        return p7_proof_cell_result_from_mapping(value)


def p7_proof_cell_result_from_mapping(value: Any) -> P7ProofCellResult:
    wire = _exact_mapping(value, ("cell_id", "status", "seconds"), name="P7ProofCellResult")
    record = P7ProofCellResult(wire["cell_id"], wire["status"], wire["seconds"])
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("P7ProofCellResult wire mismatch")
    return record


@dataclass(frozen=True)
class P7TestedSourceHash:
    path: str
    sha256: str

    def __post_init__(self) -> None:
        _identifier("p7_source.path", self.path)
        if (self.path, self.sha256) not in P7_TESTED_SOURCE_HASH_VALUES:
            raise ValueError("P7 tested-source hash mismatch")

    def as_dict(self) -> dict[str, Any]:
        return {"path": self.path, "sha256": self.sha256}

    @classmethod
    def from_mapping(cls, value: Any) -> "P7TestedSourceHash":
        return p7_tested_source_hash_from_mapping(value)


def p7_tested_source_hash_from_mapping(value: Any) -> P7TestedSourceHash:
    wire = _exact_mapping(value, ("path", "sha256"), name="P7TestedSourceHash")
    record = P7TestedSourceHash(wire["path"], wire["sha256"])
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("P7TestedSourceHash wire mismatch")
    return record


@dataclass(frozen=True)
class P7ProofAttestation:
    schema_version: int
    proof_id: str
    status: str
    evidence_encoding: str
    evidence_path: str
    decoded_size: int
    transcript_sha256: str
    exit_code: int
    cell_results: tuple[P7ProofCellResult, ...]
    total_seconds: str
    launch_base_commit: str
    admitted_p7_commit: str
    tested_source_hashes: tuple[P7TestedSourceHash, ...]
    accepted_c0_digest: str
    c1_schema_version: int
    extension_id: str
    c0_pin_id_order: tuple[str, ...]
    c0_pin_kind_order: tuple[str, ...]
    c0_pin_record_type_order: tuple[str, ...]
    attestation_digest: str = field(init=False)

    def __post_init__(self) -> None:
        exact_scalars = (
            self.schema_version == P7_PROOF_ATTESTATION_SCHEMA_VERSION
            and type(self.schema_version) is int
            and self.proof_id == P7_PROOF_ID
            and self.status == P7_PROOF_STATUS
            and self.evidence_encoding == P7_EVIDENCE_ENCODING
            and self.evidence_path == P7_EVIDENCE_PATH
            and self.decoded_size == P7_TRANSCRIPT_DECODED_SIZE
            and type(self.decoded_size) is int
            and self.transcript_sha256 == P7_TRANSCRIPT_SHA256
            and self.exit_code == 0
            and type(self.exit_code) is int
            and self.total_seconds == P7_TOTAL_SECONDS
            and self.launch_base_commit == P7_LAUNCH_BASE_COMMIT
            and self.admitted_p7_commit == P7_ADMITTED_COMMIT
            and self.accepted_c0_digest == P7_ACCEPTED_C0_DIGEST
            and self.c1_schema_version == CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION
            and type(self.c1_schema_version) is int
            and self.extension_id == P7_EXTENSION_ID
        )
        if not exact_scalars:
            raise ValueError("P7 proof attestation scalar mismatch")
        if not _hex(self.transcript_sha256) or not _hex(self.accepted_c0_digest):
            raise ValueError("P7 proof attestation digest mismatch")
        if not _commit(self.launch_base_commit) or not _commit(self.admitted_p7_commit):
            raise ValueError("P7 proof attestation commit mismatch")

        if type(self.cell_results) is not tuple or len(self.cell_results) != len(P7_PROOF_CELL_VALUES):
            raise ValueError("P7 proof attestation cell order mismatch")
        cells = tuple(
            p7_proof_cell_result_from_mapping(cell.as_dict())
            if type(cell) is P7ProofCellResult
            else (_ for _ in ()).throw(ValueError("P7 proof cell type mismatch"))
            for cell in self.cell_results
        )
        if tuple((cell.cell_id, cell.status, cell.seconds) for cell in cells) != P7_PROOF_CELL_VALUES:
            raise ValueError("P7 proof attestation cell value/order mismatch")

        if (
            type(self.tested_source_hashes) is not tuple
            or len(self.tested_source_hashes) != len(P7_TESTED_SOURCE_HASH_VALUES)
        ):
            raise ValueError("P7 tested-source order mismatch")
        sources = tuple(
            p7_tested_source_hash_from_mapping(source.as_dict())
            if type(source) is P7TestedSourceHash
            else (_ for _ in ()).throw(ValueError("P7 tested-source type mismatch"))
            for source in self.tested_source_hashes
        )
        if tuple((source.path, source.sha256) for source in sources) != P7_TESTED_SOURCE_HASH_VALUES:
            raise ValueError("P7 tested-source value/order mismatch")

        # The exact typed pin roster intentionally repeats row0/row4: first as
        # ROW authorities, then again inside the direct ROOT roster.
        pin_ids = _string_tuple(
            "p7_attestation.c0_pin_id_order",
            self.c0_pin_id_order,
            unique=False,
        )
        pin_kinds = _string_tuple(
            "p7_attestation.c0_pin_kind_order",
            self.c0_pin_kind_order,
            unique=False,
        )
        pin_types = _string_tuple(
            "p7_attestation.c0_pin_record_type_order",
            self.c0_pin_record_type_order,
            unique=False,
        )
        if (
            pin_ids != C0_PIN_ID_ORDER
            or pin_kinds != C0_PIN_KIND_ORDER
            or pin_types != C0_PIN_RECORD_TYPE_ORDER
        ):
            raise ValueError("P7 proof attestation C0 pin order mismatch")

        object.__setattr__(self, "cell_results", cells)
        object.__setattr__(self, "tested_source_hashes", sources)
        object.__setattr__(self, "c0_pin_id_order", pin_ids)
        object.__setattr__(self, "c0_pin_kind_order", pin_kinds)
        object.__setattr__(self, "c0_pin_record_type_order", pin_types)
        digest = manifest_digest({
            "p7_proof_attestation": self.semantic_dict(),
            "schema_version": P7_PROOF_ATTESTATION_SCHEMA_VERSION,
        })
        if digest != P7_PROOF_ATTESTATION_DIGEST:
            raise ValueError("P7 proof attestation frozen digest mismatch")
        object.__setattr__(self, "attestation_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "proof_id": self.proof_id,
            "status": self.status,
            "evidence_encoding": self.evidence_encoding,
            "evidence_path": self.evidence_path,
            "decoded_size": self.decoded_size,
            "transcript_sha256": self.transcript_sha256,
            "exit_code": self.exit_code,
            "cell_results": [cell.as_dict() for cell in self.cell_results],
            "total_seconds": self.total_seconds,
            "launch_base_commit": self.launch_base_commit,
            "admitted_p7_commit": self.admitted_p7_commit,
            "tested_source_hashes": [source.as_dict() for source in self.tested_source_hashes],
            "accepted_c0_digest": self.accepted_c0_digest,
            "c1_schema_version": self.c1_schema_version,
            "extension_id": self.extension_id,
            "c0_pin_id_order": list(self.c0_pin_id_order),
            "c0_pin_kind_order": list(self.c0_pin_kind_order),
            "c0_pin_record_type_order": list(self.c0_pin_record_type_order),
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "attestation_digest": self.attestation_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "P7ProofAttestation":
        return p7_proof_attestation_from_mapping(value)


def banked_p7_proof_attestation() -> P7ProofAttestation:
    return P7ProofAttestation(
        schema_version=P7_PROOF_ATTESTATION_SCHEMA_VERSION,
        proof_id=P7_PROOF_ID,
        status=P7_PROOF_STATUS,
        evidence_encoding=P7_EVIDENCE_ENCODING,
        evidence_path=P7_EVIDENCE_PATH,
        decoded_size=P7_TRANSCRIPT_DECODED_SIZE,
        transcript_sha256=P7_TRANSCRIPT_SHA256,
        exit_code=0,
        cell_results=tuple(P7ProofCellResult(*values) for values in P7_PROOF_CELL_VALUES),
        total_seconds=P7_TOTAL_SECONDS,
        launch_base_commit=P7_LAUNCH_BASE_COMMIT,
        admitted_p7_commit=P7_ADMITTED_COMMIT,
        tested_source_hashes=tuple(
            P7TestedSourceHash(*values) for values in P7_TESTED_SOURCE_HASH_VALUES
        ),
        accepted_c0_digest=P7_ACCEPTED_C0_DIGEST,
        c1_schema_version=CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION,
        extension_id=P7_EXTENSION_ID,
        c0_pin_id_order=tuple(C0_PIN_ID_ORDER),
        c0_pin_kind_order=tuple(C0_PIN_KIND_ORDER),
        c0_pin_record_type_order=tuple(C0_PIN_RECORD_TYPE_ORDER),
    )


def p7_proof_attestation_from_mapping(value: Any) -> P7ProofAttestation:
    keys = (
        "schema_version",
        "proof_id",
        "status",
        "evidence_encoding",
        "evidence_path",
        "decoded_size",
        "transcript_sha256",
        "exit_code",
        "cell_results",
        "total_seconds",
        "launch_base_commit",
        "admitted_p7_commit",
        "tested_source_hashes",
        "accepted_c0_digest",
        "c1_schema_version",
        "extension_id",
        "c0_pin_id_order",
        "c0_pin_kind_order",
        "c0_pin_record_type_order",
        "attestation_digest",
    )
    wire = _exact_mapping(value, keys, name="P7ProofAttestation")
    for name in (
        "cell_results",
        "tested_source_hashes",
        "c0_pin_id_order",
        "c0_pin_kind_order",
        "c0_pin_record_type_order",
    ):
        if type(wire[name]) is not list:
            raise ValueError(f"P7ProofAttestation {name} wire mismatch")
    record = P7ProofAttestation(
        schema_version=wire["schema_version"],
        proof_id=wire["proof_id"],
        status=wire["status"],
        evidence_encoding=wire["evidence_encoding"],
        evidence_path=wire["evidence_path"],
        decoded_size=wire["decoded_size"],
        transcript_sha256=wire["transcript_sha256"],
        exit_code=wire["exit_code"],
        cell_results=tuple(p7_proof_cell_result_from_mapping(item) for item in wire["cell_results"]),
        total_seconds=wire["total_seconds"],
        launch_base_commit=wire["launch_base_commit"],
        admitted_p7_commit=wire["admitted_p7_commit"],
        tested_source_hashes=tuple(
            p7_tested_source_hash_from_mapping(item) for item in wire["tested_source_hashes"]
        ),
        accepted_c0_digest=wire["accepted_c0_digest"],
        c1_schema_version=wire["c1_schema_version"],
        extension_id=wire["extension_id"],
        c0_pin_id_order=tuple(wire["c0_pin_id_order"]),
        c0_pin_kind_order=tuple(wire["c0_pin_kind_order"]),
        c0_pin_record_type_order=tuple(wire["c0_pin_record_type_order"]),
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("P7ProofAttestation digest/wire mismatch")
    return record


@dataclass(frozen=True)
class AcceptedC1MaterializationPin:
    schema_version: int
    attestation_digest: str
    parent_c0_digest: str
    c1_delta_digest: str
    extension_spec_digest: str
    recovery_comparison_digest: str
    identity_binding_digest: str
    c1_certificate_digest: str
    member_order: tuple[str, ...]
    pin_digest: str = field(init=False)

    def __post_init__(self) -> None:
        expected = (
            self.schema_version == ACCEPTED_C1_PIN_SCHEMA_VERSION
            and type(self.schema_version) is int
            and self.attestation_digest == P7_PROOF_ATTESTATION_DIGEST
            and self.parent_c0_digest == P7_ACCEPTED_C0_DIGEST
            and self.c1_delta_digest == ACCEPTED_C1_DELTA_DIGEST
            and self.extension_spec_digest == ACCEPTED_C1_EXTENSION_SPEC_DIGEST
            and self.recovery_comparison_digest == ACCEPTED_C1_RECOVERY_COMPARISON_DIGEST
            and self.identity_binding_digest == ACCEPTED_C1_IDENTITY_BINDING_DIGEST
            and self.c1_certificate_digest == ACCEPTED_C1_CERTIFICATE_DIGEST
        )
        if not expected or any(
            not _hex(value)
            for value in (
                self.attestation_digest,
                self.parent_c0_digest,
                self.c1_delta_digest,
                self.extension_spec_digest,
                self.recovery_comparison_digest,
                self.identity_binding_digest,
                self.c1_certificate_digest,
            )
        ):
            raise ValueError("accepted C1 materialization pin mismatch")
        members = _string_tuple("accepted_c1_materialization.member_order", self.member_order)
        if members != C1_MEMBER_ORDER:
            raise ValueError("accepted C1 materialization member order mismatch")
        object.__setattr__(self, "member_order", members)
        digest = manifest_digest({
            "accepted_c1_materialization_pin": self.semantic_dict(),
            "schema_version": ACCEPTED_C1_PIN_SCHEMA_VERSION,
        })
        if digest != ACCEPTED_C1_MATERIALIZATION_PIN_DIGEST:
            raise ValueError("accepted C1 materialization frozen digest mismatch")
        object.__setattr__(self, "pin_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "attestation_digest": self.attestation_digest,
            "parent_c0_digest": self.parent_c0_digest,
            "c1_delta_digest": self.c1_delta_digest,
            "extension_spec_digest": self.extension_spec_digest,
            "recovery_comparison_digest": self.recovery_comparison_digest,
            "identity_binding_digest": self.identity_binding_digest,
            "c1_certificate_digest": self.c1_certificate_digest,
            "member_order": list(self.member_order),
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "pin_digest": self.pin_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "AcceptedC1MaterializationPin":
        return accepted_c1_materialization_pin_from_mapping(value)


def accepted_c1_materialization_pin() -> AcceptedC1MaterializationPin:
    return AcceptedC1MaterializationPin(
        schema_version=ACCEPTED_C1_PIN_SCHEMA_VERSION,
        attestation_digest=P7_PROOF_ATTESTATION_DIGEST,
        parent_c0_digest=P7_ACCEPTED_C0_DIGEST,
        c1_delta_digest=ACCEPTED_C1_DELTA_DIGEST,
        extension_spec_digest=ACCEPTED_C1_EXTENSION_SPEC_DIGEST,
        recovery_comparison_digest=ACCEPTED_C1_RECOVERY_COMPARISON_DIGEST,
        identity_binding_digest=ACCEPTED_C1_IDENTITY_BINDING_DIGEST,
        c1_certificate_digest=ACCEPTED_C1_CERTIFICATE_DIGEST,
        member_order=tuple(C1_MEMBER_ORDER),
    )


def accepted_c1_materialization_pin_from_mapping(value: Any) -> AcceptedC1MaterializationPin:
    keys = (
        "schema_version",
        "attestation_digest",
        "parent_c0_digest",
        "c1_delta_digest",
        "extension_spec_digest",
        "recovery_comparison_digest",
        "identity_binding_digest",
        "c1_certificate_digest",
        "member_order",
        "pin_digest",
    )
    wire = _exact_mapping(value, keys, name="AcceptedC1MaterializationPin")
    if type(wire["member_order"]) is not list:
        raise ValueError("AcceptedC1MaterializationPin member-order wire mismatch")
    record = AcceptedC1MaterializationPin(
        schema_version=wire["schema_version"],
        attestation_digest=wire["attestation_digest"],
        parent_c0_digest=wire["parent_c0_digest"],
        c1_delta_digest=wire["c1_delta_digest"],
        extension_spec_digest=wire["extension_spec_digest"],
        recovery_comparison_digest=wire["recovery_comparison_digest"],
        identity_binding_digest=wire["identity_binding_digest"],
        c1_certificate_digest=wire["c1_certificate_digest"],
        member_order=tuple(wire["member_order"]),
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("AcceptedC1MaterializationPin digest/wire mismatch")
    return record


@dataclass(frozen=True)
class AcceptedC1RootPin:
    schema_version: int
    parent_class_id: str
    attestation_digest: str
    materialization_pin_digest: str
    c1_certificate_digest: str
    identity_binding_digest: str
    member_order: tuple[str, ...]
    c1_schema_version: int
    pin_digest: str = field(init=False)

    def __post_init__(self) -> None:
        expected = (
            self.schema_version == ACCEPTED_C1_PIN_SCHEMA_VERSION
            and type(self.schema_version) is int
            and self.parent_class_id == "C1"
            and self.attestation_digest == P7_PROOF_ATTESTATION_DIGEST
            and self.materialization_pin_digest == ACCEPTED_C1_MATERIALIZATION_PIN_DIGEST
            and self.c1_certificate_digest == ACCEPTED_C1_CERTIFICATE_DIGEST
            and self.identity_binding_digest == ACCEPTED_C1_IDENTITY_BINDING_DIGEST
            and self.c1_schema_version == CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION
            and type(self.c1_schema_version) is int
        )
        if not expected or any(
            not _hex(value)
            for value in (
                self.attestation_digest,
                self.materialization_pin_digest,
                self.c1_certificate_digest,
                self.identity_binding_digest,
            )
        ):
            raise ValueError("accepted C1 root pin mismatch")
        members = _string_tuple("accepted_c1_root.member_order", self.member_order)
        if members != C1_MEMBER_ORDER:
            raise ValueError("accepted C1 root member order mismatch")
        object.__setattr__(self, "member_order", members)
        digest = manifest_digest({
            "accepted_c1_root_pin": self.semantic_dict(),
            "schema_version": ACCEPTED_C1_PIN_SCHEMA_VERSION,
        })
        if digest != ACCEPTED_C1_ROOT_PIN_DIGEST:
            raise ValueError("accepted C1 root frozen digest mismatch")
        object.__setattr__(self, "pin_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "parent_class_id": self.parent_class_id,
            "attestation_digest": self.attestation_digest,
            "materialization_pin_digest": self.materialization_pin_digest,
            "c1_certificate_digest": self.c1_certificate_digest,
            "identity_binding_digest": self.identity_binding_digest,
            "member_order": list(self.member_order),
            "c1_schema_version": self.c1_schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "pin_digest": self.pin_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "AcceptedC1RootPin":
        return accepted_c1_root_pin_from_mapping(value)


def accepted_c1_root_pin() -> AcceptedC1RootPin:
    return AcceptedC1RootPin(
        schema_version=ACCEPTED_C1_PIN_SCHEMA_VERSION,
        parent_class_id="C1",
        attestation_digest=P7_PROOF_ATTESTATION_DIGEST,
        materialization_pin_digest=ACCEPTED_C1_MATERIALIZATION_PIN_DIGEST,
        c1_certificate_digest=ACCEPTED_C1_CERTIFICATE_DIGEST,
        identity_binding_digest=ACCEPTED_C1_IDENTITY_BINDING_DIGEST,
        member_order=tuple(C1_MEMBER_ORDER),
        c1_schema_version=CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION,
    )


def accepted_c1_root_pin_from_mapping(value: Any) -> AcceptedC1RootPin:
    keys = (
        "schema_version",
        "parent_class_id",
        "attestation_digest",
        "materialization_pin_digest",
        "c1_certificate_digest",
        "identity_binding_digest",
        "member_order",
        "c1_schema_version",
        "pin_digest",
    )
    wire = _exact_mapping(value, keys, name="AcceptedC1RootPin")
    if type(wire["member_order"]) is not list:
        raise ValueError("AcceptedC1RootPin member-order wire mismatch")
    record = AcceptedC1RootPin(
        schema_version=wire["schema_version"],
        parent_class_id=wire["parent_class_id"],
        attestation_digest=wire["attestation_digest"],
        materialization_pin_digest=wire["materialization_pin_digest"],
        c1_certificate_digest=wire["c1_certificate_digest"],
        identity_binding_digest=wire["identity_binding_digest"],
        member_order=tuple(wire["member_order"]),
        c1_schema_version=wire["c1_schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("AcceptedC1RootPin digest/wire mismatch")
    return record


@dataclass(frozen=True)
class AcceptedConstructedAtlasC1AttestedAuthority:
    """Transient authority over one already-validated exact C1 certificate.

    This record is intentionally not rehydratable from a raw mapping.  P8-C's
    attested materializer must first produce the exact live certificate through
    its separately frozen authority route; only that value can enter here.
    """

    attestation: P7ProofAttestation
    materialization_pin: AcceptedC1MaterializationPin
    accepted_c1: Any

    def __post_init__(self) -> None:
        if type(self.attestation) is not P7ProofAttestation:
            raise ValueError("attested C1 authority requires exact P7 attestation")
        attestation = p7_proof_attestation_from_mapping(self.attestation.as_dict())
        if type(self.materialization_pin) is not AcceptedC1MaterializationPin:
            raise ValueError("attested C1 authority requires exact materialization pin")
        pin = accepted_c1_materialization_pin_from_mapping(self.materialization_pin.as_dict())
        if type(self.accepted_c1) is not ConstructedAtlasC1Certificate:
            raise ValueError("attested C1 authority requires an exact live C1 certificate")
        wire = _exact_mapping(
            ConstructedAtlasC1Certificate.as_dict(self.accepted_c1),
            _C1_WIRE_KEYS,
            name="accepted_c1",
        )
        wire = _strict_wire_snapshot(wire, path="accepted_c1")
        accepted_c1 = constructed_atlas_c1_certificate_from_mapping(wire)
        if not type_exact_equal(accepted_c1.as_dict(), wire):
            raise ValueError("attested C1 authority structural wire mismatch")
        delta = wire["delta"]
        if type(delta) is not dict:
            raise ValueError("attested C1 authority delta wire mismatch")
        crosslinks = (
            attestation.attestation_digest == pin.attestation_digest
            and wire["parent_c0_digest"] == pin.parent_c0_digest
            and wire["delta_digest"] == pin.c1_delta_digest
            and wire["identity_binding_digest"] == pin.identity_binding_digest
            and wire["certificate_digest"] == pin.c1_certificate_digest
            and wire["schema_version"] == CONSTRUCTED_ATLAS_C1_SCHEMA_VERSION
            and type(wire["schema_version"]) is int
            and delta.get("extension_spec_digest") == pin.extension_spec_digest
            and delta.get("member_order") == list(pin.member_order)
        )
        if not crosslinks:
            raise ValueError("attested C1 authority wire/pin mismatch")
        object.__setattr__(self, "attestation", attestation)
        object.__setattr__(self, "materialization_pin", pin)
        object.__setattr__(self, "accepted_c1", accepted_c1)

    def as_dict(self) -> dict[str, Any]:
        return {
            "attestation": self.attestation.as_dict(),
            "materialization_pin": self.materialization_pin.as_dict(),
            "accepted_c1": self.accepted_c1.as_dict(),
        }

    def root_pin(self) -> AcceptedC1RootPin:
        return accepted_c1_root_pin()

    @classmethod
    def from_mapping(cls, value: Any) -> "AcceptedConstructedAtlasC1AttestedAuthority":
        return accepted_constructed_atlas_c1_attested_authority_from_mapping(value)


def accepted_constructed_atlas_c1_attested_authority_from_mapping(
    value: Any,
) -> AcceptedConstructedAtlasC1AttestedAuthority:
    _exact_mapping(
        value,
        ("attestation", "materialization_pin", "accepted_c1"),
        name="AcceptedConstructedAtlasC1AttestedAuthority",
    )
    raise ValueError(
        "AcceptedConstructedAtlasC1AttestedAuthority cannot be authorized from a raw mapping"
    )


@dataclass(frozen=True)
class ConstructedClassExtensionSpecV2:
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
            self.extension_id != TEMPORAL_EXTENSION_ID
            or self.parent_class_id != "C1"
            or self.child_class_id != "C2"
            or self.axis != TEMPORAL_CONTROL_AXIS
            or self.reduction_name != TEMPORAL_CONTROL_REDUCTION
            or type(self.schema_version) is not int
            or self.schema_version != CONSTRUCTED_CLASS_EXTENSION_V2_SCHEMA_VERSION
        ):
            raise ValueError("extension-v2 scalar mismatch")
        parent_order = _string_tuple("extension_v2.parent_member_order", self.parent_member_order)
        extension_order = _string_tuple(
            "extension_v2.extension_member_order",
            self.extension_member_order,
        )
        state_order = _string_tuple(
            "extension_v2.state_coordinate_order",
            self.state_coordinate_order,
        )
        tape_order = _string_tuple(
            "extension_v2.tape_coordinate_order",
            self.tape_coordinate_order,
        )
        if (
            parent_order != C1_MEMBER_ORDER
            or extension_order != TEMPORAL_EXTENSION_MEMBER_ORDER
            or state_order != TEMPORAL_STATE_COORDINATE_ORDER
            or tape_order != TEMPORAL_TAPE_COORDINATE_ORDER
        ):
            raise ValueError("extension-v2 order mismatch")
        mapping = _strict_dict(
            "extension_v2.child_to_parent_mapping",
            self.child_to_parent_mapping,
        )
        neutral = _strict_dict("extension_v2.neutral_program", self.neutral_program)
        if (
            tuple(mapping) != TEMPORAL_EXTENSION_MEMBER_ORDER
            or not type_exact_equal(mapping, _thaw_json(TEMPORAL_CHILD_TO_PARENT))
            or tuple(neutral) != tuple(TEMPORAL_NEUTRAL_PROGRAM)
            or not type_exact_equal(neutral, _thaw_json(TEMPORAL_NEUTRAL_PROGRAM))
        ):
            raise ValueError("extension-v2 mapping/neutral-program mismatch")
        payloads, binding, binding_digest = _ordered_identity(
            self.identity_payloads,
            self.identity_binding,
            path="extension_v2",
            identity_schema_version=self.identity_schema_version,
        )
        if not type_exact_equal(
            _thaw_json(payloads),
            _thaw_json(TEMPORAL_EXTENSION_IDENTITY_PAYLOADS),
        ):
            raise ValueError("extension-v2 frozen identity payload mismatch")
        if binding_digest != TEMPORAL_EXTENSION_IDENTITY_BINDING_DIGEST:
            raise ValueError("extension-v2 frozen identity digest mismatch")
        object.__setattr__(self, "parent_member_order", parent_order)
        object.__setattr__(self, "extension_member_order", extension_order)
        object.__setattr__(self, "child_to_parent_mapping", _freeze_json(mapping))
        object.__setattr__(self, "state_coordinate_order", state_order)
        object.__setattr__(self, "tape_coordinate_order", tape_order)
        object.__setattr__(self, "neutral_program", _freeze_json(neutral))
        object.__setattr__(self, "identity_payloads", payloads)
        object.__setattr__(self, "identity_binding", binding)
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        digest = manifest_digest({
            "constructed_class_extension_spec_v2": self.digest_dict(),
            "schema_version": CONSTRUCTED_CLASS_EXTENSION_V2_SCHEMA_VERSION,
        })
        if digest != TEMPORAL_EXTENSION_SPEC_DIGEST:
            raise ValueError("extension-v2 frozen spec digest mismatch")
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
    def from_mapping(cls, value: Any) -> "ConstructedClassExtensionSpecV2":
        return constructed_class_extension_spec_v2_from_mapping(value)


def constructed_class_extension_spec_v2() -> ConstructedClassExtensionSpecV2:
    payloads = strict_json_snapshot(
        _thaw_json(TEMPORAL_EXTENSION_IDENTITY_PAYLOADS),
        path="extension_v2.identity_payloads",
    )
    binding = canonical_identity_binding(payloads)
    return ConstructedClassExtensionSpecV2(
        extension_id=TEMPORAL_EXTENSION_ID,
        parent_class_id="C1",
        child_class_id="C2",
        axis=TEMPORAL_CONTROL_AXIS,
        parent_member_order=tuple(C1_MEMBER_ORDER),
        extension_member_order=TEMPORAL_EXTENSION_MEMBER_ORDER,
        child_to_parent_mapping=_thaw_json(TEMPORAL_CHILD_TO_PARENT),
        state_coordinate_order=TEMPORAL_STATE_COORDINATE_ORDER,
        tape_coordinate_order=TEMPORAL_TAPE_COORDINATE_ORDER,
        neutral_program=strict_json_snapshot(
            _thaw_json(TEMPORAL_NEUTRAL_PROGRAM),
            path="extension_v2.neutral_program",
        ),
        reduction_name=TEMPORAL_CONTROL_REDUCTION,
        identity_payloads=payloads,
        identity_binding=binding,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        schema_version=CONSTRUCTED_CLASS_EXTENSION_V2_SCHEMA_VERSION,
    )


def constructed_class_extension_spec_v2_from_mapping(
    value: Any,
) -> ConstructedClassExtensionSpecV2:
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
    wire = _exact_mapping(value, keys, name="ConstructedClassExtensionSpecV2")
    for name in (
        "parent_member_order",
        "extension_member_order",
        "state_coordinate_order",
        "tape_coordinate_order",
    ):
        if type(wire[name]) is not list:
            raise ValueError(f"ConstructedClassExtensionSpecV2 {name} wire mismatch")
    record = ConstructedClassExtensionSpecV2(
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
        raise ValueError("ConstructedClassExtensionSpecV2 digest/wire mismatch")
    return record


@dataclass(frozen=True)
class TemporalSchemaRefusal:
    reason: str
    stage: str
    detail: Mapping[str, Any]
    identity_status: str = "UNBOUND"
    attempted_identity_binding: Mapping[str, Any] | None = None
    validated_identity_binding: Mapping[str, Any] | None = None
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = TEMPORAL_SCHEMA_VERSION
    refusal_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.reason) is not str or self.reason not in _TEMPORAL_REFUSAL_REASONS:
            raise ValueError("temporal schema refusal reason mismatch")
        _identifier("temporal_refusal.stage", self.stage)
        detail = _strict_dict("temporal_refusal.detail", self.detail)
        if _contains_numerical_leaf(detail):
            raise ValueError("temporal schema refusal cannot carry a numerical finding")
        attempted, validated = _refusal_identity(
            identity_status=self.identity_status,
            attempted_identity_binding=self.attempted_identity_binding,
            validated_identity_binding=self.validated_identity_binding,
            identity_schema_version=self.identity_schema_version,
        )
        if type(self.schema_version) is not int or self.schema_version != TEMPORAL_SCHEMA_VERSION:
            raise ValueError("temporal schema refusal schema mismatch")
        object.__setattr__(self, "detail", _freeze_json(detail))
        object.__setattr__(self, "attempted_identity_binding", attempted)
        object.__setattr__(self, "validated_identity_binding", validated)
        object.__setattr__(
            self,
            "refusal_digest",
            manifest_digest({
                "temporal_schema_refusal": self.semantic_dict(),
                "schema_version": TEMPORAL_SCHEMA_VERSION,
            }),
        )

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "reason": self.reason,
            "stage": self.stage,
            "detail": _thaw_json(self.detail),
            "identity_status": self.identity_status,
            "attempted_identity_binding": (
                None
                if self.attempted_identity_binding is None
                else _thaw_json(self.attempted_identity_binding)
            ),
            "validated_identity_binding": (
                None
                if self.validated_identity_binding is None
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
    def from_mapping(cls, value: Any) -> "TemporalSchemaRefusal":
        return temporal_schema_refusal_from_mapping(value)


def temporal_schema_refusal_from_mapping(value: Any) -> TemporalSchemaRefusal:
    keys = (
        "reason",
        "stage",
        "detail",
        "identity_status",
        "attempted_identity_binding",
        "validated_identity_binding",
        "identity_schema_version",
        "schema_version",
        "refusal_digest",
    )
    wire = _exact_mapping(value, keys, name="TemporalSchemaRefusal")
    record = TemporalSchemaRefusal(
        reason=wire["reason"],
        stage=wire["stage"],
        detail=wire["detail"],
        identity_status=wire["identity_status"],
        attempted_identity_binding=wire["attempted_identity_binding"],
        validated_identity_binding=wire["validated_identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("TemporalSchemaRefusal digest/wire mismatch")
    return record


def verify_p7_proof_evidence_bytes(
    attestation: P7ProofAttestation,
    encoded_evidence: bytes,
) -> tuple[str, ...]:
    """Verify exact banked base64/transcript bytes; return typed issue codes."""
    if type(attestation) is not P7ProofAttestation:
        return ("TYPE",)
    issues = list(validate_p7_proof_attestation(attestation))
    if type(encoded_evidence) is not bytes:
        return tuple(dict.fromkeys((*issues, "EVIDENCE_TYPE")))
    line = encoded_evidence
    if line.endswith(b"\r\n"):
        line = line[:-2]
    elif line.endswith(b"\n"):
        line = line[:-1]
    if not line or any(byte in b" \t\r\n" for byte in line):
        return tuple(dict.fromkeys((*issues, "EVIDENCE_ENCODING")))
    try:
        decoded = b64decode(line, validate=True)
    except (BinasciiError, ValueError):
        return tuple(dict.fromkeys((*issues, "EVIDENCE_ENCODING")))
    if len(decoded) != attestation.decoded_size:
        issues.append("DECODED_SIZE")
    if sha256(decoded).hexdigest() != attestation.transcript_sha256:
        issues.append("TRANSCRIPT_SHA256")
    if issues:
        return tuple(dict.fromkeys(issues))

    header_end = decoded.find(b"\r\n")
    trailer_start = decoded.find(b"EXIT_CODE=0\r\nEND=")
    if header_end < 0 or trailer_start < 0 or header_end + 2 >= trailer_start:
        return ("TRANSCRIPT_STRUCTURE",)
    try:
        header = decoded[: header_end + 2].decode("utf-8-sig")
        body = decoded[header_end + 2 : trailer_start].decode("utf-16le")
        trailer = decoded[trailer_start:].decode("ascii")
    except UnicodeError:
        return ("TRANSCRIPT_ENCODING",)
    if header != _P7_EXACT_HEADER:
        issues.append("LAUNCH_HEADER")
    if trailer != _P7_EXACT_TRAILER:
        issues.append("EXIT_TRAILER")
    lines = body.splitlines()
    positions: list[int] = []
    for expected in _P7_EXACT_PASS_LINES:
        found = [index for index, line_value in enumerate(lines) if line_value == expected]
        if len(found) != 1:
            issues.append("PASS_LINE")
        else:
            positions.append(found[0])
    if len(positions) != len(_P7_EXACT_PASS_LINES) or positions != sorted(positions):
        issues.append("PASS_ORDER")
    return tuple(dict.fromkeys(issues))


def verify_p7_tested_source_hashes(
    attestation: P7ProofAttestation,
    repository_root: str | Path,
) -> tuple[str, ...]:
    """Verify the five current P7 source bytes without importing or executing them."""
    if type(attestation) is not P7ProofAttestation:
        return ("TYPE",)
    root = Path(repository_root)
    issues: list[str] = []
    for record in attestation.tested_source_hashes:
        path = root.joinpath(*record.path.split("/"))
        try:
            raw = path.read_bytes()
        except OSError:
            issues.append("SOURCE_MISSING")
            continue
        if sha256(raw).hexdigest() != record.sha256:
            issues.append("SOURCE_SHA256")
    return tuple(dict.fromkeys(issues))


def verify_banked_p7_proof_evidence(
    attestation: P7ProofAttestation,
    repository_root: str | Path,
) -> tuple[str, ...]:
    """Verify the banked transcript and current tested-source bytes, without C0/C1 work."""
    if type(attestation) is not P7ProofAttestation:
        return ("TYPE",)
    root = Path(repository_root)
    evidence_path = root.joinpath(*attestation.evidence_path.split("/"))
    try:
        encoded = evidence_path.read_bytes()
    except OSError:
        return ("EVIDENCE_MISSING",)
    return tuple(dict.fromkeys((
        *verify_p7_proof_evidence_bytes(attestation, encoded),
        *verify_p7_tested_source_hashes(attestation, root),
    )))


def _validate_round_trip(
    value: Any,
    expected_type: type[Any],
    loader: Any,
    *,
    expected_digest: tuple[str, str] | None = None,
) -> tuple[str, ...]:
    if type(value) is not expected_type:
        return ("TYPE",)
    issues: list[str] = []
    try:
        wire = value.as_dict()
        rebuilt = loader(wire)
        if not type_exact_equal(rebuilt.as_dict(), wire):
            issues.append("WIRE")
    except Exception:
        issues.append("WIRE")
    if expected_digest is not None:
        field_name, digest = expected_digest
        if getattr(value, field_name, None) != digest:
            issues.append("EXPECTED_DIGEST")
    return tuple(dict.fromkeys(issues))


def validate_p7_proof_attestation(value: Any) -> tuple[str, ...]:
    return _validate_round_trip(
        value,
        P7ProofAttestation,
        p7_proof_attestation_from_mapping,
        expected_digest=("attestation_digest", P7_PROOF_ATTESTATION_DIGEST),
    )


def validate_accepted_c1_materialization_pin(value: Any) -> tuple[str, ...]:
    return _validate_round_trip(
        value,
        AcceptedC1MaterializationPin,
        accepted_c1_materialization_pin_from_mapping,
        expected_digest=("pin_digest", ACCEPTED_C1_MATERIALIZATION_PIN_DIGEST),
    )


def validate_accepted_c1_root_pin(value: Any) -> tuple[str, ...]:
    return _validate_round_trip(
        value,
        AcceptedC1RootPin,
        accepted_c1_root_pin_from_mapping,
        expected_digest=("pin_digest", ACCEPTED_C1_ROOT_PIN_DIGEST),
    )


def validate_accepted_constructed_atlas_c1_attested_authority(value: Any) -> tuple[str, ...]:
    if type(value) is not AcceptedConstructedAtlasC1AttestedAuthority:
        return ("TYPE",)
    if type(value.accepted_c1) is not ConstructedAtlasC1Certificate:
        return ("ACCEPTED_C1_TYPE",)
    try:
        rebuilt = AcceptedConstructedAtlasC1AttestedAuthority(
            attestation=value.attestation,
            materialization_pin=value.materialization_pin,
            accepted_c1=value.accepted_c1,
        )
        wire = value.as_dict()
        _exact_mapping(
            wire,
            ("attestation", "materialization_pin", "accepted_c1"),
            name="AcceptedConstructedAtlasC1AttestedAuthority",
        )
        if (
            rebuilt.attestation.attestation_digest
            != rebuilt.materialization_pin.attestation_digest
            or rebuilt.root_pin().pin_digest != ACCEPTED_C1_ROOT_PIN_DIGEST
            or not type_exact_equal(rebuilt.as_dict(), wire)
        ):
            return ("EXPECTED_DIGEST",)
    except Exception:
        return ("WIRE",)
    return ()


def validate_constructed_class_extension_spec_v2(value: Any) -> tuple[str, ...]:
    return _validate_round_trip(
        value,
        ConstructedClassExtensionSpecV2,
        constructed_class_extension_spec_v2_from_mapping,
        expected_digest=("spec_digest", TEMPORAL_EXTENSION_SPEC_DIGEST),
    )


def validate_temporal_schema_refusal(value: Any) -> tuple[str, ...]:
    return _validate_round_trip(
        value,
        TemporalSchemaRefusal,
        temporal_schema_refusal_from_mapping,
    )

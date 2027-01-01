"""OA-03b: exact resultant fibers and current-score residuals on the FP-10 plant.

This module keeps two operations deliberately separate.  :func:`exact_resultant_quotient` forms
the exact preimage classes of complete, ordered OA-03a resultant row objects.  Equality is the
tuple ``(dtype, shape, C order, declared atom order, bytes)`` after the finite population and its
state-independent identity have been bound.  :func:`resultant_score_fiber_residual` then tests the
already-read current centered score on those integer keys through
``sufficiency.fiber.fiber_residual``.

The adapter consumes only OA-04 records and caller-supplied arrays.  It has no model, backend,
forward, hook, future, transition, or natural-population route, and it never returns a sufficiency
verdict.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, replace
from typing import Any, Mapping, Sequence

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..protocol.manifest import HASH_RE
from ..protocol.schema import ProtocolIssue, ValidationReport
from ..sufficiency.fiber import FiberResidual, fiber_residual
from ..sufficiency.void import Void
from .assembly import _exact_json_equal
from .delivery import (
    HiddenDeliveryCertificate,
    _BASE_PROCESSOR,
    _BYPASS_PROCESSOR,
    _BYPASS_PROGRAM,
    _certificate_payload as _delivery_certificate_payload,
    validate_hidden_delivery_certificate,
)
from .organ import (
    _OA01_ATOM_ORDER,
    _OA01_SUPPORT_ORDER,
    _byte_residual,
    _json_array_leaf_contract,
    _manifest_array,
)
from .resultant import (
    HiddenResultantCertificate,
    _canonical_json_wire,
    validate_hidden_resultant_certificate,
)
from .schema import (
    TERMINAL_SCHEMA_VERSION,
    TerminalRefusal,
    array_descriptor,
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
    payload_digest,
)

__all__ = [
    "ResultantFiberQuotient",
    "ResultantScoreFiberCertificate",
    "exact_resultant_quotient",
    "resultant_score_fiber_residual",
    "resultant_score_fiber_certificate",
    "validate_resultant_fiber_quotient",
    "validate_resultant_score_fiber_certificate",
]


_RECOVERY_MAP = {
    "kind": "exact_resultant_descriptor_equivalence",
    "coordinates": ["dtype", "shape", "order", "atom_order", "bytes_hex"],
    "key_assignment": "first_seen",
    "tolerance": {"NA": "exact quotient; no approximate binning is admitted"},
}
_COMMON_IDENTITY_FIELDS = (
    "frame",
    "consumer",
    "branch",
    "metric",
    "artifact",
    "reference",
)
_POLICY_FIELDS = (
    "support_order",
    "processor",
    "tie_rule",
    "branch_rule",
    "weights",
)
_BYPASS_RESIDUALS = {
    "delivery": 0.0,
    "logits": 1.0,
    "centered_score": 1.0,
    "no_bypass": 1.0,
}
_NONFINITE_DELIVERY_CASCADE = frozenset({
    "UPSTREAM_HIDDEN_RESULTANT_INVALID",
    "DELIVERY_VALUE_MISMATCH",
    "RESIDUAL_MISMATCH",
    "RESIDUAL_NONZERO",
    "DESCRIPTOR_MISMATCH",
})
_NONFINITE_RESULTANT_CASCADE = frozenset({
    "NON_FINITE_INPUT",
    "RESULTANT_BYTE_MISMATCH",
    "RESULTANT_DESCRIPTOR_MISMATCH",
    "RESIDUAL_MISMATCH",
    "RESIDUAL_NONZERO",
    "DESCRIPTOR_MISMATCH",
})
_FROZEN_POPULATION_ORDER = (
    "factor_0",
    "factor_1",
    "factor_2",
    "factor_3",
)
_FROZEN_BRANCH = {
    "native_branch": 1,
    "margin_sign_rule": "0 if margin>0 else 1",
}
_FACTORIZATION_COMMITTEE_NA = {
    "NA": "OA-03b factorization has no committee conditioning",
}
_FIBER_FIELDS = (
    "within",
    "between",
    "total",
    "residual_share",
    "max_within_fiber_spread",
)


def _exact_resultant_equivalence_descriptor(
    rows: np.ndarray,
    atom_order: Sequence[Sequence[str]],
) -> dict[str, Any]:
    """Return the exact quotient descriptor without state or digest surrogates.

    This helper is intentionally separate from the public producer so the signed-zero adversary can
    demonstrate that equal numerical values with different bytes remain in different fibers.  Live
    OA-03b production still requires a fully valid OA-04 predecessor.
    """
    if type(rows) is not np.ndarray:
        raise ValueError("resultant rows must be an exact numpy.ndarray")
    if rows.dtype != np.dtype(np.float64) or rows.shape != (4, 2):
        raise ValueError("resultant rows must be exact fp64 shape (4, 2)")
    if not rows.flags.c_contiguous:
        raise ValueError("resultant rows must be C-contiguous")
    if not np.all(np.isfinite(rows)):
        raise ValueError("resultant rows must be finite")
    if type(atom_order) not in (list, tuple):
        raise ValueError("atom order must be a declared list or tuple")
    ordered = tuple(tuple(atom) for atom in atom_order)
    if (
        ordered != _OA01_ATOM_ORDER
        or any(type(part) is not str for atom in ordered for part in atom)
    ):
        raise ValueError("resultant atom order differs from the frozen Omega order")
    return {
        "array": array_descriptor(rows),
        "atom_order": [list(atom) for atom in ordered],
    }


def _descriptor_key(descriptor: Mapping[str, Any]) -> tuple[Any, ...]:
    if type(descriptor) is not dict or set(descriptor) != {"array", "atom_order"}:
        raise ValueError("resultant equivalence descriptor field mismatch")
    array = descriptor["array"]
    if type(array) is not dict or set(array) != {"dtype", "shape", "order", "bytes_hex"}:
        raise ValueError("resultant array descriptor field mismatch")
    shape = array["shape"]
    atom_order = descriptor["atom_order"]
    if (
        type(array["dtype"]) is not str
        or type(shape) is not list
        or any(type(size) is not int for size in shape)
        or array["order"] != "C"
        or type(array["bytes_hex"]) is not str
        or type(atom_order) is not list
        or any(type(atom) is not list for atom in atom_order)
        or any(type(part) is not str for atom in atom_order for part in atom)
    ):
        raise ValueError("resultant equivalence descriptor wire mismatch")
    return (
        array["dtype"],
        tuple(shape),
        array["order"],
        tuple(tuple(atom) for atom in atom_order),
        array["bytes_hex"],
    )


def _first_seen_resultant_membership(
    descriptors: Sequence[Mapping[str, Any]],
) -> tuple[tuple[int, ...], tuple[tuple[int, ...], ...]]:
    """Assign deterministic first-seen keys and exact memberships from descriptors."""
    key_by_descriptor: dict[tuple[Any, ...], int] = {}
    keys: list[int] = []
    members: list[list[int]] = []
    for row_index, descriptor in enumerate(descriptors):
        exact_key = _descriptor_key(descriptor)
        if exact_key not in key_by_descriptor:
            key_by_descriptor[exact_key] = len(members)
            members.append([])
        fiber_key = key_by_descriptor[exact_key]
        keys.append(fiber_key)
        members[fiber_key].append(row_index)
    return tuple(keys), tuple(tuple(group) for group in members)


def _membership_parent_residual(
    descriptors: Sequence[Mapping[str, Any]],
    keys: Sequence[int],
) -> float:
    """Independently compare the declared key relation with pairwise descriptor equality."""
    if len(descriptors) != len(keys):
        return 1.0
    exact = [_descriptor_key(descriptor) for descriptor in descriptors]
    residual = 0.0
    for left in range(len(exact)):
        for right in range(len(exact)):
            same_descriptor = exact[left] == exact[right]
            same_key = type(keys[left]) is int and type(keys[right]) is int and keys[left] == keys[right]
            if same_descriptor != same_key:
                residual = 1.0
    return residual


def _encode(value: Any) -> Any:
    if isinstance(value, TerminalRefusal):
        return value.as_dict()
    if isinstance(value, Void):
        return {"__void__": value.reason, "detail": _encode(value.detail)}
    if type(value) is FiberResidual:
        return _fiber_residual_payload(value)
    if isinstance(value, FiberResidual):
        raise ValueError("OA-03b requires the exact FiberResidual record type")
    if isinstance(value, np.ndarray):
        return value.tolist()
    if isinstance(value, np.generic):
        return value.item()
    if isinstance(value, Mapping):
        if type(value) is not dict:
            raise ValueError("OA-03b JSON mappings must be exact built-in dict objects")
        if any(type(key) is not str for key in value):
            raise ValueError("OA-03b JSON mapping keys must be built-in strings")
        return {key: _encode(item) for key, item in value.items()}
    if isinstance(value, list):
        if type(value) is not list:
            raise ValueError("OA-03b JSON sequences must be exact built-in list objects")
        return [_encode(item) for item in value]
    if isinstance(value, tuple):
        raise ValueError("OA-03b JSON wire does not admit tuple sequences")
    return value


def _decode(value: Any) -> Any:
    if isinstance(value, Mapping):
        if type(value) is not dict:
            raise ValueError("OA-03b JSON mappings must be exact built-in dict objects")
        if "__terminal_refusal__" in value:
            if (
                set(value) != {"__terminal_refusal__", "detail"}
                or type(value["__terminal_refusal__"]) is not str
            ):
                raise ValueError("malformed OA-03b terminal-refusal wire")
            detail = _decode(value["detail"])
            if type(detail) is not dict:
                raise ValueError("OA-03b terminal-refusal detail must be an exact dict")
            return TerminalRefusal(value["__terminal_refusal__"], detail)
        if "__void__" in value:
            if set(value) != {"__void__", "detail"} or type(value["__void__"]) is not str:
                raise ValueError("malformed OA-03b VOID wire")
            detail = _decode(value["detail"])
            if type(detail) is not dict:
                raise ValueError("OA-03b VOID detail must be an exact dict")
            return Void(value["__void__"], detail)
        if any(type(key) is not str for key in value):
            raise ValueError("OA-03b JSON mapping keys must be built-in strings")
        return {key: _decode(item) for key, item in value.items()}
    if isinstance(value, list):
        if type(value) is not list:
            raise ValueError("OA-03b JSON sequences must be exact built-in list objects")
        return [_decode(item) for item in value]
    if isinstance(value, tuple):
        raise ValueError("OA-03b JSON wire does not admit tuple sequences")
    return value


def _fiber_residual_payload(record: FiberResidual) -> dict[str, Any]:
    singleton: object = record.singleton_share
    if isinstance(singleton, (float, np.floating)) and not np.isfinite(singleton):
        singleton = record.void
    return {
        "within": _encode(record.within),
        "between": _encode(record.between),
        "total": _encode(record.total),
        "residual_share": _encode(record.residual_share),
        "n_fibers": int(record.n_fibers),
        "fiber_sizes": _encode(record.fiber_sizes),
        "singleton_share": _encode(singleton),
        "max_within_fiber_spread": _encode(record.max_within_fiber_spread),
        "r_alg": _encode(record.r_alg),
        "binning_spec": record.binning_spec,
        "n": int(record.n),
        "n_outputs": int(record.n_outputs),
        "void": _encode(record.void),
    }


def _fiber_residual_from_mapping(value: Mapping[str, Any]) -> FiberResidual:
    expected = {
        "within", "between", "total", "residual_share", "n_fibers", "fiber_sizes",
        "singleton_share", "max_within_fiber_spread", "r_alg", "binning_spec", "n",
        "n_outputs", "void",
    }
    if type(value) is not dict or set(value) != expected:
        raise ValueError("FiberResidual field mismatch")
    decoded = {key: _decode(item) for key, item in value.items()}

    def vector(name: str) -> object:
        item = decoded[name]
        if isinstance(item, (Void, TerminalRefusal)):
            return item
        if type(item) is not list or any(type(entry) not in (int, float) for entry in item):
            raise ValueError(f"FiberResidual {name} wire mismatch")
        return np.asarray(item, np.float64)

    sizes = decoded["fiber_sizes"]
    if type(sizes) is not list or any(type(entry) is not int for entry in sizes):
        raise ValueError("FiberResidual fiber_sizes wire mismatch")
    r_alg = decoded["r_alg"]
    if not isinstance(r_alg, (Void, TerminalRefusal)) and type(r_alg) not in (int, float):
        raise ValueError("FiberResidual r_alg wire mismatch")
    singleton = decoded["singleton_share"]
    if not isinstance(singleton, (Void, TerminalRefusal)) and type(singleton) not in (int, float):
        raise ValueError("FiberResidual singleton_share wire mismatch")
    for name in ("n_fibers", "n", "n_outputs"):
        if type(decoded[name]) is not int:
            raise ValueError(f"FiberResidual {name} must be an integer")
    if type(decoded["binning_spec"]) is not str:
        raise ValueError("FiberResidual binning_spec must be text")
    return FiberResidual(
        within=vector("within"),
        between=vector("between"),
        total=vector("total"),
        residual_share=vector("residual_share"),
        n_fibers=decoded["n_fibers"],
        fiber_sizes=np.asarray(sizes, np.int64),
        singleton_share=singleton,
        max_within_fiber_spread=vector("max_within_fiber_spread"),
        r_alg=r_alg,
        binning_spec=decoded["binning_spec"],
        n=decoded["n"],
        n_outputs=decoded["n_outputs"],
        void=decoded["void"],
    )


@dataclass(frozen=True)
class ResultantFiberQuotient:
    """Frozen exact quotient of validated complete-resultant descriptors."""

    schema_version: int
    certificate_id: str
    population_order: object
    current_state_digests: object
    upstream_state_digests: object
    atom_order: object
    resultant_descriptors: object
    descriptor_ordering_digest: object
    fiber_keys: object
    exact_fiber_membership: object
    descriptor_closure_residual: object
    recovery_map: object
    r_parent: object
    identity_schema_version: str
    identity_bindings: object
    common_identity: object
    common_identity_digest: object
    factorization_identity_binding: object
    factorization_identity_binding_digest: object
    delivery_certificates: object
    upstream_delivery_digests: object
    quotient_digest: object
    void: object = None

    def as_dict(self) -> dict[str, Any]:
        return _quotient_payload(self, include_digest=True)

    @classmethod
    def from_mapping(cls, value: Mapping[str, Any]) -> "ResultantFiberQuotient":
        if type(value) is not dict or any(type(key) is not str for key in value):
            raise ValueError("ResultantFiberQuotient requires an exact built-in mapping")
        expected = set(cls.__dataclass_fields__)
        missing = sorted(expected - set(value))
        extra = sorted(set(value) - expected)
        if missing or extra:
            raise ValueError(
                f"ResultantFiberQuotient field mismatch: missing={missing}, extra={extra}"
            )
        data = {key: _decode(item) for key, item in value.items()}
        if type(data["schema_version"]) is not int:
            raise ValueError("ResultantFiberQuotient schema_version must be an integer")
        if type(data["certificate_id"]) is not str:
            raise ValueError("ResultantFiberQuotient certificate_id must be text")
        if type(data["identity_schema_version"]) is not str:
            raise ValueError("ResultantFiberQuotient identity schema must be text")
        return cls(**data)


@dataclass(frozen=True)
class ResultantScoreFiberCertificate:
    """Frozen current-score FiberResidual bound to one exact resultant quotient."""

    schema_version: int
    certificate_id: str
    quotient_certificate: object
    quotient_digest: object
    factorization_identity_binding: object
    factorization_identity_binding_digest: object
    centered_scores: object
    centered_score_descriptor: object
    score_residual: object
    identity_schema_version: str
    certificate_digest: object
    void: object = None

    def as_dict(self) -> dict[str, Any]:
        return _score_certificate_payload(self, include_digest=True)

    @classmethod
    def from_mapping(cls, value: Mapping[str, Any]) -> "ResultantScoreFiberCertificate":
        if type(value) is not dict or any(type(key) is not str for key in value):
            raise ValueError("ResultantScoreFiberCertificate requires an exact built-in mapping")
        expected = set(cls.__dataclass_fields__)
        missing = sorted(expected - set(value))
        extra = sorted(set(value) - expected)
        if missing or extra:
            raise ValueError(
                f"ResultantScoreFiberCertificate field mismatch: missing={missing}, extra={extra}"
            )
        data = {key: _decode(item) for key, item in value.items()}
        if type(data["schema_version"]) is not int:
            raise ValueError("ResultantScoreFiberCertificate schema_version must be an integer")
        if type(data["certificate_id"]) is not str:
            raise ValueError("ResultantScoreFiberCertificate certificate_id must be text")
        if type(data["identity_schema_version"]) is not str:
            raise ValueError("ResultantScoreFiberCertificate identity schema must be text")
        residual = data["score_residual"]
        if isinstance(residual, Mapping):
            residual = _fiber_residual_from_mapping(residual)
        data["score_residual"] = residual
        return cls(**data)


def _quotient_payload(
    record: ResultantFiberQuotient,
    *,
    include_digest: bool,
) -> dict[str, Any]:
    payload = {
        "schema_version": record.schema_version,
        "certificate_id": record.certificate_id,
        "population_order": _encode(record.population_order),
        "current_state_digests": _encode(record.current_state_digests),
        "upstream_state_digests": _encode(record.upstream_state_digests),
        "atom_order": _encode(record.atom_order),
        "resultant_descriptors": _encode(record.resultant_descriptors),
        "descriptor_ordering_digest": _encode(record.descriptor_ordering_digest),
        "fiber_keys": _encode(record.fiber_keys),
        "exact_fiber_membership": _encode(record.exact_fiber_membership),
        "descriptor_closure_residual": _encode(record.descriptor_closure_residual),
        "recovery_map": _encode(record.recovery_map),
        "r_parent": _encode(record.r_parent),
        "identity_schema_version": record.identity_schema_version,
        "identity_bindings": _encode(record.identity_bindings),
        "common_identity": _encode(record.common_identity),
        "common_identity_digest": _encode(record.common_identity_digest),
        "factorization_identity_binding": _encode(record.factorization_identity_binding),
        "factorization_identity_binding_digest": _encode(
            record.factorization_identity_binding_digest
        ),
        "delivery_certificates": _encode(record.delivery_certificates),
        "upstream_delivery_digests": _encode(record.upstream_delivery_digests),
        "void": _encode(record.void),
    }
    if include_digest:
        payload["quotient_digest"] = _encode(record.quotient_digest)
    return payload


def _score_certificate_payload(
    record: ResultantScoreFiberCertificate,
    *,
    include_digest: bool,
) -> dict[str, Any]:
    payload = {
        "schema_version": record.schema_version,
        "certificate_id": record.certificate_id,
        "quotient_certificate": _encode(record.quotient_certificate),
        "quotient_digest": _encode(record.quotient_digest),
        "factorization_identity_binding": _encode(record.factorization_identity_binding),
        "factorization_identity_binding_digest": _encode(
            record.factorization_identity_binding_digest
        ),
        "centered_scores": _encode(record.centered_scores),
        "centered_score_descriptor": _encode(record.centered_score_descriptor),
        "score_residual": _encode(record.score_residual),
        "identity_schema_version": record.identity_schema_version,
        "void": _encode(record.void),
    }
    if include_digest:
        payload["certificate_digest"] = _encode(record.certificate_digest)
    return payload


def _terminal_refused_quotient(
    refusal: TerminalRefusal,
    *,
    certificate_id: Any,
) -> ResultantFiberQuotient:
    safe_id = certificate_id if type(certificate_id) is str else ""
    return ResultantFiberQuotient(
        schema_version=TERMINAL_SCHEMA_VERSION,
        certificate_id=safe_id,
        population_order=refusal,
        current_state_digests=refusal,
        upstream_state_digests=refusal,
        atom_order=refusal,
        resultant_descriptors=refusal,
        descriptor_ordering_digest=refusal,
        fiber_keys=refusal,
        exact_fiber_membership=refusal,
        descriptor_closure_residual=refusal,
        recovery_map=refusal,
        r_parent=refusal,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        identity_bindings=refusal,
        common_identity=refusal,
        common_identity_digest=refusal,
        factorization_identity_binding=refusal,
        factorization_identity_binding_digest=refusal,
        delivery_certificates=refusal,
        upstream_delivery_digests=refusal,
        quotient_digest=refusal,
        void=refusal,
    )


def _void_quotient(
    reason: Void,
    *,
    certificate_id: str,
    population_order: Sequence[str],
) -> ResultantFiberQuotient:
    empty = reason.reason == "empty_input"
    provisional = ResultantFiberQuotient(
        schema_version=TERMINAL_SCHEMA_VERSION,
        certificate_id=certificate_id,
        population_order=list(population_order),
        current_state_digests=[] if empty else reason,
        upstream_state_digests=[] if empty else reason,
        atom_order=[list(atom) for atom in _OA01_ATOM_ORDER] if empty else reason,
        resultant_descriptors=[] if empty else reason,
        descriptor_ordering_digest=reason,
        fiber_keys=[] if empty else reason,
        exact_fiber_membership=[] if empty else reason,
        descriptor_closure_residual=reason,
        recovery_map=deepcopy(_RECOVERY_MAP),
        r_parent=reason,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        identity_bindings=[] if empty else reason,
        common_identity=reason,
        common_identity_digest=reason,
        factorization_identity_binding=reason,
        factorization_identity_binding_digest=reason,
        delivery_certificates=[] if empty else reason,
        upstream_delivery_digests=[] if empty else reason,
        quotient_digest="",
        void=reason,
    )
    return replace(
        provisional,
        quotient_digest=payload_digest(_quotient_payload(provisional, include_digest=False)),
    )


def _resultant_rows_from_delivery(record: HiddenDeliveryCertificate) -> np.ndarray:
    upstream = HiddenResultantCertificate.from_mapping(record.hidden_resultant_certificate)
    if not _json_array_leaf_contract(upstream.resultant_rows, (4, 2), float):
        raise ValueError("embedded resultant rows do not have strict fp64 JSON leaves")
    return np.ascontiguousarray(np.asarray(upstream.resultant_rows, np.float64))


def _raw_resultant_is_nonfinite(record: HiddenDeliveryCertificate) -> bool:
    try:
        if not isinstance(record.hidden_resultant_certificate, Mapping):
            return False
        rows = record.hidden_resultant_certificate.get("resultant_rows")
        array = np.asarray(rows, np.float64)
        return array.shape == (4, 2) and not np.all(np.isfinite(array))
    except (TypeError, ValueError):
        return False


def _nonfinite_resultant_structural_issues(
    record: HiddenDeliveryCertificate,
) -> tuple[str, ...]:
    """Separate a lone nonfinite row defect from stronger schema/identity corruption.

    The ordinary predecessor validators necessarily emit several numerical cascade diagnostics once
    NaN enters the OA-03a rows.  Only that closed cascade is compatible with the typed nonfinite
    VOID.  Any additional issue keeps structural refusal precedence.
    """
    issues: list[str] = []
    with np.errstate(all="ignore"):
        delivery_report = validate_hidden_delivery_certificate(record)
    issues.extend(
        f"delivery:{issue.code}"
        for issue in delivery_report.issues
        if issue.code not in _NONFINITE_DELIVERY_CASCADE
    )
    try:
        upstream = HiddenResultantCertificate.from_mapping(
            record.hidden_resultant_certificate
        )
        with np.errstate(all="ignore"):
            resultant_report = validate_hidden_resultant_certificate(upstream)
        resultant_codes = {issue.code for issue in resultant_report.issues}
        if "NON_FINITE_INPUT" not in resultant_codes:
            issues.append("resultant:NONFINITE_DIAGNOSTIC_MISSING")
        issues.extend(
            f"resultant:{issue.code}"
            for issue in resultant_report.issues
            if issue.code not in _NONFINITE_RESULTANT_CASCADE
        )
    except (KeyError, TypeError, ValueError, IndexError) as exc:
        issues.append(f"resultant:STRUCTURE:{type(exc).__name__}:{exc}")
    return tuple(dict.fromkeys(issues))


def _state_independent_identity(
    payloads: Mapping[str, Any],
    *,
    population_order: Sequence[str],
) -> dict[str, Any]:
    if type(payloads) is not dict:
        raise ValueError("identity payloads must use the canonical built-in mapping wire")
    common = {field: deepcopy(payloads[field]) for field in _COMMON_IDENTITY_FIELDS}
    policy = payloads["policy"]
    if type(policy) is not dict or any(field not in policy for field in _POLICY_FIELDS):
        raise ValueError("policy payload is incomplete")
    common["policy"] = {field: deepcopy(policy[field]) for field in _POLICY_FIELDS}
    common["population_order"] = list(population_order)
    common["support_order"] = list(_OA01_SUPPORT_ORDER)
    common["processor"] = payloads["consumer"]["processor"]
    return common


def _factorization_identity_payloads(
    *,
    source_rows: Sequence[Any],
    common_identity: Mapping[str, Any],
    population_order: Sequence[str],
) -> dict[str, Any]:
    """Build the singular FM.767 identity family for the OA-03b population object."""
    policy = deepcopy(common_identity["policy"])
    policy["population_order"] = list(population_order)
    return {
        "source": {
            "kind": "fp10_oa03b_declared_source_population",
            "population_order": list(population_order),
            "source_rows": deepcopy(list(source_rows)),
        },
        "frame": deepcopy(common_identity["frame"]),
        "consumer": deepcopy(common_identity["consumer"]),
        "committee": deepcopy(_FACTORIZATION_COMMITTEE_NA),
        "branch": deepcopy(common_identity["branch"]),
        "metric": deepcopy(common_identity["metric"]),
        "artifact": deepcopy(common_identity["artifact"]),
        "reference": deepcopy(common_identity["reference"]),
        "policy": policy,
    }


def _bypass_negative_is_exact(
    record: HiddenDeliveryCertificate,
    report: ValidationReport,
    *,
    population_order: Sequence[str],
) -> bool:
    """Admit only FP-10's one structurally valid, numerically red bypass row."""
    if tuple(issue.code for issue in report.issues) != ("RESIDUAL_NONZERO",):
        return False
    if not _exact_json_equal(record.residuals, _BYPASS_RESIDUALS):
        return False
    try:
        payloads = record.identity_payloads
        if (
            payloads["consumer"]["processor"] != _BYPASS_PROCESSOR
            or payloads["policy"]["processor"] != _BYPASS_PROCESSOR
            or not _exact_json_equal(payloads["artifact"].get("bypass_program"), _BYPASS_PROGRAM)
            or not _exact_json_equal(payloads["policy"]["population_order"], list(population_order))
            or payloads["source"]["state_id"] != "factor_1"
        ):
            return False
        source = _manifest_array(
            payloads["source"]["source"],
            dtype=np.dtype(np.float64),
            shape=(2,),
        )
        expected_source = np.array([1.0, 0.25], np.float64)
        expected_score = np.array([-0.25, 0.25], np.float64)
        score = np.asarray(record.declared_centered_score, np.float64)
        return (
            _byte_residual(source, expected_source) == 0.0
            and _byte_residual(score, expected_score) == 0.0
        )
    except (KeyError, TypeError, ValueError):
        return False


def _analyze_deliveries(
    deliveries: Sequence[HiddenDeliveryCertificate],
    population_order: Sequence[str],
) -> tuple[dict[str, Any] | None, TerminalRefusal | Void | None]:
    if len(deliveries) == 0:
        if len(population_order) == 0:
            return None, Void("empty_input", {"n": 0})
        return None, TerminalRefusal(
            "identity_binding_mismatch",
            {"field": "population_order", "issue": "empty input requires empty population order"},
        )
    if tuple(population_order) != _FROZEN_POPULATION_ORDER or len(deliveries) != len(
        _FROZEN_POPULATION_ORDER
    ):
        return None, TerminalRefusal(
            "identity_binding_mismatch",
            {
                "field": "population_order",
                "deliveries": len(deliveries),
                "population": list(population_order),
                "expected": list(_FROZEN_POPULATION_ORDER),
            },
        )

    descriptors: list[dict[str, Any]] = []
    current_state_digests: list[str] = []
    upstream_state_digests: list[str] = []
    identity_bindings: list[dict[str, Any]] = []
    snapshots: list[dict[str, Any]] = []
    delivery_digests: list[str] = []
    common_identity: dict[str, Any] | None = None
    processors: list[str] = []
    nonfinite_rows: list[int] = []
    source_population: list[Any] = []

    for row_index, (delivery, population_id) in enumerate(zip(deliveries, population_order)):
        if type(delivery) is not HiddenDeliveryCertificate:
            return None, TerminalRefusal(
                "upstream_refusal",
                {"row": row_index, "field": "delivery", "actual_type": type(delivery).__name__},
            )
        raw_nonfinite = _raw_resultant_is_nonfinite(delivery)
        if raw_nonfinite:
            structural_issues = _nonfinite_resultant_structural_issues(delivery)
            if structural_issues:
                return None, TerminalRefusal(
                    "upstream_refusal",
                    {"row": row_index, "issues": list(structural_issues)},
                )
        else:
            report = validate_hidden_delivery_certificate(delivery)
            bypass_negative = _bypass_negative_is_exact(
                delivery,
                report,
                population_order=population_order,
            )
            if not report.ok and not bypass_negative:
                return None, TerminalRefusal(
                    "upstream_refusal",
                    {"row": row_index, "issues": [issue.code for issue in report.issues]},
                )
        if not _canonical_json_wire(delivery.identity_payloads):
            return None, TerminalRefusal(
                "upstream_refusal",
                {"row": row_index, "issue": "IDENTITY_PAYLOAD_WIRE_MISMATCH"},
            )
        try:
            payloads = delivery.identity_payloads
            if payloads["source"]["state_id"] != population_id:
                raise ValueError("source.state_id does not match quotient population order")
            if not _exact_json_equal(payloads["branch"], _FROZEN_BRANCH):
                raise ValueError("OA-03b requires the frozen all-branch-1 population")
            support = tuple(delivery.support_order)
            if support != _OA01_SUPPORT_ORDER:
                raise ValueError("support order drift")
            processor = payloads["consumer"]["processor"]
            if processor not in (_BASE_PROCESSOR, _BYPASS_PROCESSOR):
                raise ValueError("undeclared processor")
            if payloads["policy"]["processor"] != processor:
                raise ValueError("consumer/policy processor mismatch")
            if processor == _BASE_PROCESSOR:
                if not _exact_json_equal(payloads["policy"]["population_order"], [population_id]):
                    raise ValueError("base row policy population order drift")
            elif not _exact_json_equal(payloads["policy"]["population_order"], list(population_order)):
                raise ValueError("bypass policy population order drift")
            row_common = _state_independent_identity(
                payloads,
                population_order=population_order,
            )
            if common_identity is None:
                common_identity = row_common
            elif not _exact_json_equal(common_identity, row_common):
                raise ValueError("state-independent identity drift")
            if type(delivery.state_digest) is not str or HASH_RE.fullmatch(delivery.state_digest) is None:
                raise ValueError("state digest wire mismatch")
            if type(delivery.identity_binding) is not dict:
                raise ValueError("identity binding wire mismatch")
            binding_issues = identity_binding_issues(
                delivery.identity_binding,
                identity_schema_version=delivery.identity_schema_version,
            )
            if binding_issues or delivery.identity_schema_version != IDENTITY_SCHEMA_VERSION:
                raise ValueError(f"identity binding drift: {list(binding_issues)}")
            if delivery.identity_binding_digest != identity_binding_digest(delivery.identity_binding):
                raise ValueError("identity binding digest drift")
            if not raw_nonfinite:
                rows = _resultant_rows_from_delivery(delivery)
                descriptor = _exact_resultant_equivalence_descriptor(rows, delivery.atom_order)
                upstream = HiddenResultantCertificate.from_mapping(delivery.hidden_resultant_certificate)
                expected_array_descriptor = upstream.resultant_descriptor["array"]
                if not _exact_json_equal(descriptor["array"], expected_array_descriptor):
                    raise ValueError("resultant descriptor does not close to embedded rows")
                snapshot = _delivery_certificate_payload(delivery, include_digest=True)
                replayed = HiddenDeliveryCertificate.from_mapping(snapshot)
                replay_report = validate_hidden_delivery_certificate(replayed)
                replay_bypass = _bypass_negative_is_exact(
                    replayed,
                    replay_report,
                    population_order=population_order,
                )
                if not replay_report.ok and not replay_bypass:
                    raise ValueError(
                        "snapshotted delivery replay failed: "
                        + ",".join(issue.code for issue in replay_report.issues)
                    )
        except (KeyError, TypeError, ValueError, IndexError) as exc:
            return None, TerminalRefusal(
                "identity_binding_mismatch",
                {"row": row_index, "error": str(exc)},
            )

        current_state_digests.append(delivery.state_digest)
        upstream_state_digests.append(delivery.upstream_state_digest)
        identity_bindings.append({member: deepcopy(delivery.identity_binding[member]) for member in IDENTITY_MEMBERS})
        delivery_digests.append(delivery.certificate_digest)
        processors.append(processor)
        source_population.append(deepcopy(payloads["source"]["source"]))
        if raw_nonfinite:
            nonfinite_rows.append(row_index)
        else:
            descriptors.append(descriptor)
            snapshots.append(snapshot)

    if len(set(current_state_digests)) != len(current_state_digests):
        return None, TerminalRefusal(
            "identity_binding_mismatch",
            {"field": "current_state_digests", "issue": "row-aligned state digests must be unique"},
        )
    if len(set(upstream_state_digests)) != len(upstream_state_digests):
        return None, TerminalRefusal(
            "identity_binding_mismatch",
            {"field": "upstream_state_digests", "issue": "row-aligned state digests must be unique"},
        )
    if len(set(processors)) != 1:
        return None, TerminalRefusal(
            "identity_binding_mismatch",
            {"field": "processor", "issue": "population mixes downstream programs"},
        )
    if nonfinite_rows:
        return None, Void(
            "non_finite_input",
            {"row": nonfinite_rows[0], "where": "resultant"},
        )

    keys, membership = _first_seen_resultant_membership(descriptors)
    descriptor_closure = 0.0
    parent_residual = _membership_parent_residual(descriptors, keys)
    if not (common_identity is not None):
        raise AssertionError('common_identity is not None')
    factorization_payloads = _factorization_identity_payloads(
        source_rows=source_population,
        common_identity=common_identity,
        population_order=population_order,
    )
    factorization_binding = canonical_identity_binding(factorization_payloads)
    factorization_binding_digest = identity_binding_digest(factorization_binding)
    return {
        "current_state_digests": current_state_digests,
        "upstream_state_digests": upstream_state_digests,
        "descriptors": descriptors,
        "keys": list(keys),
        "membership": [list(group) for group in membership],
        "descriptor_closure": descriptor_closure,
        "r_parent": parent_residual,
        "identity_bindings": identity_bindings,
        "common_identity": common_identity,
        "factorization_identity_binding": factorization_binding,
        "factorization_identity_binding_digest": factorization_binding_digest,
        "delivery_snapshots": snapshots,
        "delivery_digests": delivery_digests,
    }, None


def exact_resultant_quotient(
    certificate_id: str,
    deliveries: Sequence[HiddenDeliveryCertificate],
    *,
    population_order: Sequence[str],
) -> ResultantFiberQuotient:
    """Form exact first-seen resultant fibers from already-read OA-04 population rows."""
    if type(certificate_id) is not str or not certificate_id.strip():
        return _terminal_refused_quotient(
            TerminalRefusal(
                "descriptor_mismatch",
                {"field": "certificate_id", "actual_type": type(certificate_id).__name__},
            ),
            certificate_id=certificate_id,
        )
    if type(deliveries) not in (list, tuple):
        return _terminal_refused_quotient(
            TerminalRefusal(
                "descriptor_mismatch",
                {"field": "deliveries", "actual_type": type(deliveries).__name__},
            ),
            certificate_id=certificate_id,
        )
    if type(population_order) not in (list, tuple):
        return _terminal_refused_quotient(
            TerminalRefusal(
                "identity_binding_mismatch",
                {"field": "population_order", "actual_type": type(population_order).__name__},
            ),
            certificate_id=certificate_id,
        )
    population = tuple(population_order)
    if (
        any(type(item) is not str or not item for item in population)
        or len(set(population)) != len(population)
    ):
        return _terminal_refused_quotient(
            TerminalRefusal(
                "identity_binding_mismatch",
                {"field": "population_order", "issue": "ids must be unique non-empty built-in text"},
            ),
            certificate_id=certificate_id,
        )

    analysis, refusal = _analyze_deliveries(tuple(deliveries), population)
    if isinstance(refusal, Void):
        return _void_quotient(
            refusal,
            certificate_id=certificate_id,
            population_order=population,
        )
    if isinstance(refusal, TerminalRefusal):
        return _terminal_refused_quotient(refusal, certificate_id=certificate_id)
    if not (analysis is not None):
        raise AssertionError('analysis is not None')
    ordering_digest = payload_digest(
        {
            "population_order": list(population),
            "current_state_digests": analysis["current_state_digests"],
            "upstream_state_digests": analysis["upstream_state_digests"],
            "atom_order": [list(atom) for atom in _OA01_ATOM_ORDER],
            "resultant_descriptors": analysis["descriptors"],
        }
    )
    common_digest = payload_digest({"common_identity": analysis["common_identity"]})
    provisional = ResultantFiberQuotient(
        schema_version=TERMINAL_SCHEMA_VERSION,
        certificate_id=certificate_id,
        population_order=list(population),
        current_state_digests=analysis["current_state_digests"],
        upstream_state_digests=analysis["upstream_state_digests"],
        atom_order=[list(atom) for atom in _OA01_ATOM_ORDER],
        resultant_descriptors=analysis["descriptors"],
        descriptor_ordering_digest=ordering_digest,
        fiber_keys=analysis["keys"],
        exact_fiber_membership=analysis["membership"],
        descriptor_closure_residual=analysis["descriptor_closure"],
        recovery_map=deepcopy(_RECOVERY_MAP),
        r_parent=analysis["r_parent"],
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        identity_bindings=analysis["identity_bindings"],
        common_identity=analysis["common_identity"],
        common_identity_digest=common_digest,
        factorization_identity_binding=analysis["factorization_identity_binding"],
        factorization_identity_binding_digest=analysis[
            "factorization_identity_binding_digest"
        ],
        delivery_certificates=analysis["delivery_snapshots"],
        upstream_delivery_digests=analysis["delivery_digests"],
        quotient_digest="",
        void=None,
    )
    return replace(
        provisional,
        quotient_digest=payload_digest(_quotient_payload(provisional, include_digest=False)),
    )


def _score_array(value: Any, *, n: int) -> tuple[np.ndarray | None, TerminalRefusal | Void | None]:
    if type(value) is not np.ndarray:
        return None, TerminalRefusal(
            "array_contract_mismatch",
            {"field": "centered_scores", "actual_type": type(value).__name__},
        )
    if value.dtype != np.dtype(np.float64) or value.ndim != 2 or value.shape != (n, 2):
        return None, TerminalRefusal(
            "array_contract_mismatch",
            {"field": "centered_scores", "dtype": value.dtype.str, "shape": list(value.shape)},
        )
    if not value.flags.c_contiguous:
        return None, TerminalRefusal(
            "array_contract_mismatch",
            {"field": "centered_scores", "issue": "array must be C-contiguous"},
        )
    if not np.all(np.isfinite(value)):
        return None, Void("non_finite_input", {"where": "centered_scores", "n": n})
    return np.ascontiguousarray(value), None


def _void_fiber(reason: Void, *, n: int, n_outputs: int = 2) -> FiberResidual:
    return FiberResidual(
        within=reason,
        between=reason,
        total=reason,
        residual_share=reason,
        n_fibers=0,
        fiber_sizes=np.zeros(0, np.int64),
        singleton_share=float("nan"),
        max_within_fiber_spread=reason,
        r_alg=reason,
        binning_spec="exact",
        n=n,
        n_outputs=n_outputs,
        void=reason,
    )


def _terminal_refused_score_certificate(
    refusal: TerminalRefusal,
    *,
    certificate_id: Any,
    quotient: ResultantFiberQuotient | None,
) -> ResultantScoreFiberCertificate:
    safe_id = certificate_id if type(certificate_id) is str else ""
    quotient_payload: object = refusal
    quotient_digest: object = refusal
    factorization_binding: object = refusal
    factorization_binding_digest: object = refusal
    if type(quotient) is ResultantFiberQuotient:
        quotient_payload = quotient.as_dict()
        quotient_digest = quotient.quotient_digest
        factorization_binding = quotient.factorization_identity_binding
        factorization_binding_digest = quotient.factorization_identity_binding_digest
    return ResultantScoreFiberCertificate(
        schema_version=TERMINAL_SCHEMA_VERSION,
        certificate_id=safe_id,
        quotient_certificate=quotient_payload,
        quotient_digest=quotient_digest,
        factorization_identity_binding=factorization_binding,
        factorization_identity_binding_digest=factorization_binding_digest,
        centered_scores=refusal,
        centered_score_descriptor=refusal,
        score_residual=refusal,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        certificate_digest=refusal,
        void=refusal,
    )


def _score_certificate_from_parts(
    *,
    certificate_id: str,
    quotient: ResultantFiberQuotient,
    centered_scores: object,
    centered_score_descriptor: object,
    residual: object,
    void: object,
) -> ResultantScoreFiberCertificate:
    provisional = ResultantScoreFiberCertificate(
        schema_version=TERMINAL_SCHEMA_VERSION,
        certificate_id=certificate_id,
        quotient_certificate=quotient.as_dict(),
        quotient_digest=quotient.quotient_digest,
        factorization_identity_binding=quotient.factorization_identity_binding,
        factorization_identity_binding_digest=quotient.factorization_identity_binding_digest,
        centered_scores=centered_scores,
        centered_score_descriptor=centered_score_descriptor,
        score_residual=residual,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        certificate_digest="",
        void=void,
    )
    return replace(
        provisional,
        certificate_digest=payload_digest(
            _score_certificate_payload(provisional, include_digest=False)
        ),
    )


def resultant_score_fiber_residual(
    certificate_id: str,
    quotient: ResultantFiberQuotient,
    centered_scores: np.ndarray,
) -> ResultantScoreFiberCertificate:
    """Test current centered scores on exact resultant keys through ``fiber_residual``."""
    if type(certificate_id) is not str or not certificate_id.strip():
        return _terminal_refused_score_certificate(
            TerminalRefusal(
                "descriptor_mismatch",
                {"field": "certificate_id", "actual_type": type(certificate_id).__name__},
            ),
            certificate_id=certificate_id,
            quotient=quotient if type(quotient) is ResultantFiberQuotient else None,
        )
    if type(quotient) is not ResultantFiberQuotient:
        return _terminal_refused_score_certificate(
            TerminalRefusal(
                "upstream_refusal",
                {"field": "quotient", "actual_type": type(quotient).__name__},
            ),
            certificate_id=certificate_id,
            quotient=None,
        )
    quotient_report = validate_resultant_fiber_quotient(quotient)
    if not quotient_report.ok:
        propagated = quotient.void if isinstance(quotient.void, TerminalRefusal) else TerminalRefusal(
            "upstream_refusal", {"issues": [issue.code for issue in quotient_report.issues]}
        )
        return _terminal_refused_score_certificate(
            propagated,
            certificate_id=certificate_id,
            quotient=quotient,
        )

    n = len(quotient.population_order)
    if isinstance(quotient.void, Void) and quotient.void.reason == "non_finite_input":
        result = _void_fiber(quotient.void, n=n)
        return _score_certificate_from_parts(
            certificate_id=certificate_id,
            quotient=quotient,
            centered_scores=quotient.void,
            centered_score_descriptor=quotient.void,
            residual=result,
            void=quotient.void,
        )
    scores, refusal = _score_array(centered_scores, n=n)
    if isinstance(refusal, TerminalRefusal):
        return _terminal_refused_score_certificate(
            refusal,
            certificate_id=certificate_id,
            quotient=quotient,
        )
    if isinstance(refusal, Void):
        result = _void_fiber(refusal, n=n)
        return _score_certificate_from_parts(
            certificate_id=certificate_id,
            quotient=quotient,
            centered_scores=refusal,
            centered_score_descriptor=refusal,
            residual=result,
            void=refusal,
        )
    if not (scores is not None):
        raise AssertionError('scores is not None')

    try:
        deliveries = [
            HiddenDeliveryCertificate.from_mapping(snapshot)
            for snapshot in quotient.delivery_certificates
        ]
        for row_index, (delivery, score_row) in enumerate(zip(deliveries, scores)):
            declared = np.ascontiguousarray(
                np.asarray(delivery.declared_centered_score, np.float64)
            )
            if _byte_residual(score_row, declared) != 0.0:
                raise ValueError(f"centered score row {row_index} differs in dtype/shape/order/bytes")
    except (KeyError, TypeError, ValueError, IndexError) as exc:
        return _terminal_refused_score_certificate(
            TerminalRefusal(
                "identity_binding_mismatch",
                {"field": "centered_scores", "error": str(exc)},
            ),
            certificate_id=certificate_id,
            quotient=quotient,
        )

    integer_keys = np.asarray(quotient.fiber_keys, np.int64)
    result = fiber_residual(integer_keys, scores)
    for field in ("fiber_sizes",) + _FIBER_FIELDS:
        value = getattr(result, field)
        if isinstance(value, np.ndarray):
            value.setflags(write=False)
    score_descriptor = array_descriptor(scores)
    return _score_certificate_from_parts(
        certificate_id=certificate_id,
        quotient=quotient,
        centered_scores=scores.tolist(),
        centered_score_descriptor=score_descriptor,
        residual=result,
        void=result.void,
    )


def resultant_score_fiber_certificate(
    certificate_id: str,
    deliveries: Sequence[HiddenDeliveryCertificate],
    centered_scores: np.ndarray,
    *,
    population_order: Sequence[str],
) -> ResultantScoreFiberCertificate:
    """Compose the exact quotient and the separately typed current-score test."""
    quotient = exact_resultant_quotient(
        f"{certificate_id}:quotient" if type(certificate_id) is str else certificate_id,
        deliveries,
        population_order=population_order,
    )
    return resultant_score_fiber_residual(certificate_id, quotient, centered_scores)


def _issue(
    issues: list[ProtocolIssue],
    code: str,
    path: str,
    message: str,
) -> None:
    issues.append(ProtocolIssue(code=code, path=path, message=message))


def validate_resultant_fiber_quotient(
    record: ResultantFiberQuotient,
) -> ValidationReport:
    """Replay every OA-04 row, exact descriptor class, identity bind, and quotient digest."""
    issues: list[ProtocolIssue] = []
    if type(record) is not ResultantFiberQuotient:
        _issue(issues, "RECORD_TYPE_MISMATCH", "record", "exact ResultantFiberQuotient required")
        return ValidationReport(issues=tuple(issues))
    try:
        if type(record.schema_version) is not int or record.schema_version != TERMINAL_SCHEMA_VERSION:
            _issue(issues, "SCHEMA_VERSION_MISMATCH", "schema_version", "terminal schema drift")
        if type(record.certificate_id) is not str or not record.certificate_id.strip():
            _issue(issues, "DESCRIPTOR_MISMATCH", "certificate_id", "certificate id must be text")
        if type(record.identity_schema_version) is not str or record.identity_schema_version != IDENTITY_SCHEMA_VERSION:
            _issue(issues, "IDENTITY_SCHEMA_MISMATCH", "identity_schema_version", "identity schema drift")
        if type(record.quotient_digest) is not str or HASH_RE.fullmatch(record.quotient_digest) is None:
            _issue(issues, "DIGEST_CONTRACT_MISMATCH", "quotient_digest", "digest wire mismatch")

        if isinstance(record.void, TerminalRefusal):
            _issue(issues, "TERMINAL_REFUSAL", "void", repr(record.void))
            return ValidationReport(issues=tuple(issues))
        if isinstance(record.void, Void):
            if record.void.reason == "empty_input":
                if not (
                    type(record.void.detail) is dict
                    and set(record.void.detail) == {"n"}
                    and type(record.void.detail["n"]) is int
                    and record.void.detail["n"] == 0
                ):
                    _issue(
                        issues,
                        "VOID_DETAIL_MISMATCH",
                        "void.detail",
                        "empty quotient requires exact built-in {'n': 0} metadata",
                    )
                for field in (
                    "population_order", "current_state_digests", "upstream_state_digests",
                    "resultant_descriptors", "fiber_keys", "exact_fiber_membership",
                    "identity_bindings", "delivery_certificates", "upstream_delivery_digests",
                ):
                    if getattr(record, field) != []:
                        _issue(issues, "VOID_PAYLOAD_MISMATCH", field, "empty quotient leaked data")
                if not _exact_json_equal(
                    record.atom_order,
                    [list(atom) for atom in _OA01_ATOM_ORDER],
                ):
                    _issue(issues, "ATOM_ROSTER_MISMATCH", "atom_order", "empty quotient order drift")
                for field in (
                    "descriptor_ordering_digest", "descriptor_closure_residual", "r_parent",
                    "common_identity", "common_identity_digest",
                    "factorization_identity_binding",
                    "factorization_identity_binding_digest",
                ):
                    if not _exact_json_equal(_encode(getattr(record, field)), _encode(record.void)):
                        _issue(
                            issues,
                            "VOID_PAYLOAD_MISMATCH",
                            field,
                            "empty quotient refusal metadata drift",
                        )
            elif record.void.reason != "non_finite_input":
                _issue(issues, "VOID_REASON_MISMATCH", "void", "unsupported quotient VOID")
            else:
                if not (
                    type(record.population_order) is list
                    and tuple(record.population_order) == _FROZEN_POPULATION_ORDER
                ):
                    _issue(
                        issues,
                        "POPULATION_ORDER_MISMATCH",
                        "population_order",
                        "nonfinite quotient population order drift",
                    )
                detail = record.void.detail
                row = detail.get("row") if type(detail) is dict else None
                if not (
                    type(detail) is dict
                    and set(detail) == {"row", "where"}
                    and type(row) is int
                    and 0 <= row < len(record.population_order)
                    and detail["where"] == "resultant"
                ):
                    _issue(
                        issues,
                        "VOID_DETAIL_MISMATCH",
                        "void.detail",
                        "nonfinite resultant VOID requires exact {'row': i, 'where': 'resultant'} metadata",
                    )
                for field in (
                    "current_state_digests", "upstream_state_digests", "atom_order",
                    "resultant_descriptors", "descriptor_ordering_digest", "fiber_keys",
                    "exact_fiber_membership", "descriptor_closure_residual", "r_parent",
                    "identity_bindings", "common_identity", "common_identity_digest",
                    "factorization_identity_binding",
                    "factorization_identity_binding_digest",
                    "delivery_certificates", "upstream_delivery_digests",
                ):
                    if not _exact_json_equal(_encode(getattr(record, field)), _encode(record.void)):
                        _issue(
                            issues,
                            "VOID_PAYLOAD_MISMATCH",
                            field,
                            "nonfinite quotient leaked or forged metadata",
                        )
            if not _exact_json_equal(record.recovery_map, _RECOVERY_MAP):
                _issue(issues, "RECOVERY_MAP_MISMATCH", "recovery_map", "quotient recovery map drift")
            expected_digest = payload_digest(_quotient_payload(record, include_digest=False))
            if record.quotient_digest != expected_digest:
                _issue(issues, "QUOTIENT_DIGEST_MISMATCH", "quotient_digest", "VOID digest drift")
            return ValidationReport(issues=tuple(issues), digest=record.quotient_digest)
        if record.void is not None:
            _issue(issues, "VOID_STATE_MISMATCH", "void", "live quotient requires void=None")

        if type(record.population_order) is not list or any(
            type(item) is not str for item in record.population_order
        ):
            raise ValueError("population_order wire mismatch")
        deliveries = [
            HiddenDeliveryCertificate.from_mapping(snapshot)
            for snapshot in record.delivery_certificates
        ]
        for row_index, (snapshot, delivery) in enumerate(zip(record.delivery_certificates, deliveries)):
            canonical = _delivery_certificate_payload(delivery, include_digest=True)
            if not _exact_json_equal(snapshot, canonical):
                _issue(
                    issues,
                    "UPSTREAM_SNAPSHOT_MISMATCH",
                    f"delivery_certificates[{row_index}]",
                    "OA-04 snapshot wire drift",
                )
        if len(deliveries) != len(record.delivery_certificates):
            raise ValueError("delivery snapshot count drift")
        analysis, refusal = _analyze_deliveries(deliveries, tuple(record.population_order))
        if refusal is not None or analysis is None:
            reason = repr(refusal) if refusal is not None else "unknown replay refusal"
            _issue(issues, "UPSTREAM_DELIVERY_INVALID", "delivery_certificates", reason)
            return ValidationReport(issues=tuple(issues))

        expected = {
            "current_state_digests": analysis["current_state_digests"],
            "upstream_state_digests": analysis["upstream_state_digests"],
            "atom_order": [list(atom) for atom in _OA01_ATOM_ORDER],
            "resultant_descriptors": analysis["descriptors"],
            "fiber_keys": analysis["keys"],
            "exact_fiber_membership": analysis["membership"],
            "descriptor_closure_residual": analysis["descriptor_closure"],
            "recovery_map": _RECOVERY_MAP,
            "r_parent": analysis["r_parent"],
            "identity_bindings": analysis["identity_bindings"],
            "common_identity": analysis["common_identity"],
            "factorization_identity_binding": analysis[
                "factorization_identity_binding"
            ],
            "factorization_identity_binding_digest": analysis[
                "factorization_identity_binding_digest"
            ],
            "upstream_delivery_digests": analysis["delivery_digests"],
        }
        for field, value in expected.items():
            if not _exact_json_equal(getattr(record, field), value):
                _issue(issues, f"{field.upper()}_MISMATCH", field, "field does not replay")
        ordering_digest = payload_digest(
            {
                "population_order": record.population_order,
                "current_state_digests": analysis["current_state_digests"],
                "upstream_state_digests": analysis["upstream_state_digests"],
                "atom_order": [list(atom) for atom in _OA01_ATOM_ORDER],
                "resultant_descriptors": analysis["descriptors"],
            }
        )
        if record.descriptor_ordering_digest != ordering_digest:
            _issue(issues, "DESCRIPTOR_ORDERING_DIGEST_MISMATCH", "descriptor_ordering_digest", "digest drift")
        common_digest = payload_digest({"common_identity": analysis["common_identity"]})
        if record.common_identity_digest != common_digest:
            _issue(issues, "COMMON_IDENTITY_DIGEST_MISMATCH", "common_identity_digest", "digest drift")
        expected_digest = payload_digest(_quotient_payload(record, include_digest=False))
        if record.quotient_digest != expected_digest:
            _issue(issues, "QUOTIENT_DIGEST_MISMATCH", "quotient_digest", "digest drift")
    except (KeyError, TypeError, ValueError, IndexError) as exc:
        _issue(issues, "DESCRIPTOR_MISMATCH", "record", str(exc))
    return ValidationReport(issues=tuple(issues), digest=(record.quotient_digest if type(record.quotient_digest) is str else None))


def _scores_from_certificate(record: ResultantScoreFiberCertificate, n: int) -> np.ndarray:
    if n == 0 and record.centered_scores == []:
        return np.empty((0, 2), np.float64)
    if not _json_array_leaf_contract(record.centered_scores, (n, 2), float):
        raise ValueError("centered score wire mismatch")
    return np.ascontiguousarray(np.asarray(record.centered_scores, np.float64))


def validate_resultant_score_fiber_certificate(
    record: ResultantScoreFiberCertificate,
) -> ValidationReport:
    """Replay quotient integrity, exact score binding, FiberResidual, and certificate digest."""
    issues: list[ProtocolIssue] = []
    if type(record) is not ResultantScoreFiberCertificate:
        _issue(issues, "RECORD_TYPE_MISMATCH", "record", "exact score-fiber certificate required")
        return ValidationReport(issues=tuple(issues))
    try:
        if type(record.schema_version) is not int or record.schema_version != TERMINAL_SCHEMA_VERSION:
            _issue(issues, "SCHEMA_VERSION_MISMATCH", "schema_version", "terminal schema drift")
        if type(record.certificate_id) is not str or not record.certificate_id.strip():
            _issue(issues, "DESCRIPTOR_MISMATCH", "certificate_id", "certificate id must be text")
        if type(record.identity_schema_version) is not str or record.identity_schema_version != IDENTITY_SCHEMA_VERSION:
            _issue(issues, "IDENTITY_SCHEMA_MISMATCH", "identity_schema_version", "identity schema drift")
        if type(record.certificate_digest) is not str or HASH_RE.fullmatch(record.certificate_digest) is None:
            _issue(issues, "DIGEST_CONTRACT_MISMATCH", "certificate_digest", "digest wire mismatch")
        if isinstance(record.void, TerminalRefusal):
            if type(record.quotient_certificate) is dict:
                refused_quotient = ResultantFiberQuotient.from_mapping(
                    record.quotient_certificate
                )
                if not _exact_json_equal(
                    record.factorization_identity_binding,
                    refused_quotient.factorization_identity_binding,
                ):
                    _issue(
                        issues,
                        "FACTORIZATION_IDENTITY_BINDING_MISMATCH",
                        "factorization_identity_binding",
                        "score refusal did not preserve quotient factorization identity",
                    )
                if (
                    record.factorization_identity_binding_digest
                    != refused_quotient.factorization_identity_binding_digest
                ):
                    _issue(
                        issues,
                        "FACTORIZATION_IDENTITY_DIGEST_MISMATCH",
                        "factorization_identity_binding_digest",
                        "score refusal did not preserve quotient factorization identity digest",
                    )
            elif not (
                _exact_json_equal(
                    _encode(record.factorization_identity_binding),
                    _encode(record.void),
                )
                and _exact_json_equal(
                    _encode(record.factorization_identity_binding_digest),
                    _encode(record.void),
                )
            ):
                _issue(
                    issues,
                    "FACTORIZATION_IDENTITY_REFUSAL_MISMATCH",
                    "factorization_identity_binding",
                    "unbound score refusal must carry the same typed refusal",
                )
            _issue(issues, "TERMINAL_REFUSAL", "void", repr(record.void))
            return ValidationReport(issues=tuple(issues))

        quotient = ResultantFiberQuotient.from_mapping(record.quotient_certificate)
        canonical_quotient = quotient.as_dict()
        if not _exact_json_equal(_encode(record.quotient_certificate), canonical_quotient):
            _issue(issues, "QUOTIENT_SNAPSHOT_MISMATCH", "quotient_certificate", "quotient wire drift")
        quotient_report = validate_resultant_fiber_quotient(quotient)
        if not quotient_report.ok:
            _issue(
                issues,
                "UPSTREAM_QUOTIENT_INVALID",
                "quotient_certificate",
                ",".join(issue.code for issue in quotient_report.issues),
            )
        if record.quotient_digest != quotient.quotient_digest:
            _issue(issues, "QUOTIENT_DIGEST_MISMATCH", "quotient_digest", "quotient digest drift")
        if not _exact_json_equal(
            record.factorization_identity_binding,
            quotient.factorization_identity_binding,
        ):
            _issue(
                issues,
                "FACTORIZATION_IDENTITY_BINDING_MISMATCH",
                "factorization_identity_binding",
                "score certificate did not preserve quotient factorization identity",
            )
        if (
            record.factorization_identity_binding_digest
            != quotient.factorization_identity_binding_digest
        ):
            _issue(
                issues,
                "FACTORIZATION_IDENTITY_DIGEST_MISMATCH",
                "factorization_identity_binding_digest",
                "score certificate did not preserve quotient factorization identity digest",
            )

        n = len(quotient.population_order) if isinstance(quotient.population_order, list) else 0
        if isinstance(record.void, Void) and record.void.reason == "non_finite_input":
            if quotient.void is None:
                expected_void = Void(
                    "non_finite_input",
                    {"where": "centered_scores", "n": n},
                )
                if not _exact_json_equal(_encode(record.void), _encode(expected_void)):
                    _issue(
                        issues,
                        "VOID_DETAIL_MISMATCH",
                        "void.detail",
                        "live quotient requires the canonical centered-score nonfinite diagnostic",
                    )
            elif isinstance(quotient.void, Void) and quotient.void.reason == "non_finite_input":
                if not _exact_json_equal(_encode(quotient.void), _encode(record.void)):
                    _issue(
                        issues,
                        "VOID_PROPAGATION_MISMATCH",
                        "void",
                        "nonfinite quotient reason/detail did not propagate exactly",
                    )
            else:
                _issue(
                    issues,
                    "VOID_SOURCE_MISMATCH",
                    "void",
                    "nonfinite score VOID has neither a live nor a nonfinite quotient source",
                )
            if not (
                isinstance(record.centered_scores, Void)
                and isinstance(record.centered_score_descriptor, Void)
                and _exact_json_equal(_encode(record.centered_scores), _encode(record.void))
                and _exact_json_equal(_encode(record.centered_score_descriptor), _encode(record.void))
            ):
                _issue(issues, "VOID_PAYLOAD_MISMATCH", "centered_scores", "nonfinite input leaked a number")
            expected_residual = _void_fiber(record.void, n=n)
            if type(record.score_residual) is not FiberResidual:
                _issue(issues, "FIBER_RESIDUAL_TYPE_MISMATCH", "score_residual", "FiberResidual required")
            elif not _exact_json_equal(
                _fiber_residual_payload(record.score_residual),
                _fiber_residual_payload(expected_residual),
            ):
                _issue(
                    issues,
                    "FIBER_RESIDUAL_MISMATCH",
                    "score_residual",
                    "nonfinite VOID residual does not replay",
                )
            expected_digest = payload_digest(_score_certificate_payload(record, include_digest=False))
            if record.certificate_digest != expected_digest:
                _issue(issues, "CERTIFICATE_DIGEST_MISMATCH", "certificate_digest", "digest drift")
            return ValidationReport(issues=tuple(issues), digest=record.certificate_digest)

        scores = _scores_from_certificate(record, n)
        expected_score_descriptor = array_descriptor(scores)
        if not _exact_json_equal(record.centered_score_descriptor, expected_score_descriptor):
            _issue(issues, "SCORE_DESCRIPTOR_MISMATCH", "centered_score_descriptor", "descriptor drift")

        if quotient.void is None:
            deliveries = [
                HiddenDeliveryCertificate.from_mapping(snapshot)
                for snapshot in quotient.delivery_certificates
            ]
            for row_index, (delivery, score_row) in enumerate(zip(deliveries, scores)):
                declared = np.ascontiguousarray(np.asarray(delivery.declared_centered_score, np.float64))
                if _byte_residual(score_row, declared) != 0.0:
                    _issue(
                        issues,
                        "SCORE_BINDING_MISMATCH",
                        f"centered_scores[{row_index}]",
                        "score differs from OA-04 declared centered score",
                    )
            expected_residual = fiber_residual(np.asarray(quotient.fiber_keys, np.int64), scores)
        else:
            expected_residual = fiber_residual(np.empty(0, np.int64), scores)
        if type(record.score_residual) is not FiberResidual:
            _issue(issues, "FIBER_RESIDUAL_TYPE_MISMATCH", "score_residual", "FiberResidual required")
        elif not _exact_json_equal(
            _fiber_residual_payload(record.score_residual),
            _fiber_residual_payload(expected_residual),
        ):
            _issue(issues, "FIBER_RESIDUAL_MISMATCH", "score_residual", "residual does not replay")
        expected_void = expected_residual.void
        if not _exact_json_equal(_encode(record.void), _encode(expected_void)):
            _issue(issues, "VOID_STATE_MISMATCH", "void", "residual VOID does not replay")

        expected_digest = payload_digest(_score_certificate_payload(record, include_digest=False))
        if record.certificate_digest != expected_digest:
            _issue(issues, "CERTIFICATE_DIGEST_MISMATCH", "certificate_digest", "digest drift")
    except (KeyError, TypeError, ValueError, IndexError) as exc:
        _issue(issues, "DESCRIPTOR_MISMATCH", "record", str(exc))
    return ValidationReport(issues=tuple(issues), digest=(record.certificate_digest if type(record.certificate_digest) is str else None))

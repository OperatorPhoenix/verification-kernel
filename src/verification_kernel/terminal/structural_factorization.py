"""Exact structural-resultant quotient and separately typed factorization diagnostics.

This FP-11 adapter consumes only validated :class:`FiniteTerminalCertificate` records and NumPy
arrays.  Exact resultant membership is byte/dtype/shape/order equality after the common structural
program, frame, support, branch, policy, and identity contract has been bound.  State and identity
digests remain authenticated row provenance but are not quotient coordinates.

Current centered score and a caller-declared finite future are deliberately different diagnostic
types.  Both delegate the law-of-total-variance arithmetic to ``sufficiency.fiber_residual`` and
neither returns a sufficiency verdict.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, fields, replace
import math
from typing import Any, Mapping, Sequence

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..sufficiency import FiberResidual, Void, fiber_residual
from .schema import (
    TerminalRefusal,
    array_descriptor,
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
    payload_digest,
)
from .structural import (
    FiniteTerminalCertificate,
    validate_finite_terminal_certificate,
)

__all__ = [
    "STRUCTURAL_FACTORIZATION_SCHEMA_VERSION",
    "StructuralResultantQuotient",
    "StructuralResultantFiberCertificate",
    "exact_structural_resultant_quotient",
    "structural_resultant_fiber_certificate",
    "validate_structural_resultant_quotient",
    "validate_structural_resultant_fiber_certificate",
]


STRUCTURAL_FACTORIZATION_SCHEMA_VERSION = 1
_QUANTITY_TYPES = frozenset({"score.centered", "future.declared"})
_EXACT_RULE = "dtype_shape_c_order_atom_order_bytes_exact"
_RECOVERY_MAP = {
    "name": "rho_resultant_exact",
    "coordinates": [
        "dtype", "shape", "order", "atom_order", "structured_order", "bytes_hex",
    ],
    "excluded": ["state_digest", "identity_digest", "score", "selector", "tolerance"],
}


def _strict_json(value: Any) -> bool:
    if value is None or type(value) in (bool, int, str):
        return True
    if type(value) is float:
        return math.isfinite(value)
    if type(value) is list:
        return all(_strict_json(item) for item in value)
    if type(value) is dict:
        return all(type(key) is str and _strict_json(item) for key, item in value.items())
    return False


def _exact_json_equal(left: Any, right: Any) -> bool:
    if type(left) is not type(right):
        return False
    if type(right) is dict:
        return set(left) == set(right) and all(
            _exact_json_equal(left[key], right[key]) for key in right
        )
    if type(right) is list:
        return len(left) == len(right) and all(
            _exact_json_equal(a, b) for a, b in zip(left, right, strict=True)
        )
    if type(right) is float:
        return np.float64(left).tobytes() == np.float64(right).tobytes()
    return left == right


def _digest_contract(value: Any) -> bool:
    return (
        type(value) is str
        and len(value) == 64
        and value == value.lower()
        and all(character in "0123456789abcdef" for character in value)
    )


def _strict_terminal_refusal(value: Any) -> bool:
    return (
        type(value) is TerminalRefusal
        and type(value.reason) is str
        and type(value.detail) is dict
        and _strict_json(value.detail)
    )


def _same_terminal_refusal(left: Any, right: Any) -> bool:
    return (
        _strict_terminal_refusal(left)
        and _strict_terminal_refusal(right)
        and left.reason == right.reason
        and _exact_json_equal(left.detail, right.detail)
    )


def _positive_zero(value: Any) -> bool:
    return type(value) is float and np.float64(value).tobytes() == np.float64(0.0).tobytes()


def _strict_string_list(value: Any, *, allow_empty: bool = False) -> bool:
    return (
        type(value) is list
        and (allow_empty or bool(value))
        and all(type(item) is str and bool(item) for item in value)
    )


def _strict_array_descriptor(value: Any, *, rank: int | None = None) -> bool:
    if (
        type(value) is not dict
        or set(value) != {"dtype", "shape", "order", "bytes_hex"}
        or value.get("dtype") != np.dtype(np.float64).str
        or value.get("order") != "C"
        or type(value.get("shape")) is not list
        or (rank is not None and len(value["shape"]) != rank)
        or any(type(size) is not int or size < 0 for size in value["shape"])
        or type(value.get("bytes_hex")) is not str
    ):
        return False
    expected_hex = int(np.prod(value["shape"], dtype=np.int64)) * 16
    return (
        len(value["bytes_hex"]) == expected_hex
        and value["bytes_hex"] == value["bytes_hex"].lower()
        and all(character in "0123456789abcdef" for character in value["bytes_hex"])
    )


def _strict_resultant_descriptor(value: Any) -> bool:
    return (
        type(value) is dict
        and set(value) == {"array", "atom_order", "structured_order"}
        and _strict_array_descriptor(value["array"], rank=2)
        and _strict_string_list(value["atom_order"])
        and _strict_string_list(value["structured_order"])
        and value["array"]["shape"]
        == [len(value["atom_order"]), len(value["structured_order"])]
    )


def _strict_identity_binding(value: Any) -> bool:
    if (
        type(value) is not dict
        or tuple(value) != IDENTITY_MEMBERS
        or not _strict_json(value)
    ):
        return False
    for member in IDENTITY_MEMBERS:
        item = value[member]
        if _digest_contract(item):
            continue
        if (
            type(item) is not dict
            or set(item) != {"NA"}
            or type(item["NA"]) is not str
            or not item["NA"]
        ):
            return False
    return True


def _strict_void(value: Any) -> bool:
    return (
        type(value) is Void
        and type(value.reason) is str
        and type(value.detail) is dict
        and _strict_json(value.detail)
    )


def _same_void(left: Any, right: Any) -> bool:
    return (
        _strict_void(left)
        and _strict_void(right)
        and left.reason == right.reason
        and _exact_json_equal(left.detail, right.detail)
    )


def _strict_fiber_residual(value: Any) -> bool:
    if (
        type(value) is not FiberResidual
        or type(value.n_fibers) is not int
        or value.n_fibers < 0
        or type(value.n) is not int
        or value.n < 0
        or type(value.n_outputs) is not int
        or value.n_outputs < 0
        or type(value.binning_spec) is not str
        or value.binning_spec != "exact"
        or type(value.fiber_sizes) is not np.ndarray
        or value.fiber_sizes.dtype != np.dtype(np.int64)
        or value.fiber_sizes.ndim != 1
        or not value.fiber_sizes.flags.c_contiguous
    ):
        return False
    if value.void is not None:
        if not _strict_void(value.void):
            return False
        for name in (
            "within", "between", "total", "residual_share",
            "max_within_fiber_spread", "r_alg",
        ):
            if not _same_void(getattr(value, name), value.void):
                return False
        return type(value.singleton_share) is float or _same_void(
            value.singleton_share, value.void
        )
    for name in ("within", "between", "total", "max_within_fiber_spread"):
        array = getattr(value, name)
        if (
            type(array) is not np.ndarray
            or array.dtype != np.dtype(np.float64)
            or array.shape != (value.n_outputs,)
            or not array.flags.c_contiguous
            or not np.all(np.isfinite(array))
        ):
            return False
    share = value.residual_share
    if type(share) is Void:
        if not _strict_void(share):
            return False
    elif (
        type(share) is not np.ndarray
        or share.dtype != np.dtype(np.float64)
        or share.shape != (value.n_outputs,)
        or not share.flags.c_contiguous
        or not np.all(np.isfinite(share))
    ):
        return False
    return (
        type(value.singleton_share) is float
        and math.isfinite(value.singleton_share)
        and type(value.r_alg) is float
        and math.isfinite(value.r_alg)
    )


def _encode(value: Any) -> Any:
    if type(value) is TerminalRefusal:
        return {
            "__terminal_refusal__": value.reason,
            "detail": _encode(dict(value.detail)),
        }
    if type(value) is Void:
        return {"__void__": value.reason, "detail": _encode(dict(value.detail))}
    if type(value) is FiberResidual:
        return {"__fiber_residual__": _fiber_payload(value)}
    if isinstance(value, np.ndarray):
        return value.tolist()
    if isinstance(value, np.generic):
        return value.item()
    if type(value) is dict:
        if any(type(key) is not str for key in value):
            raise ValueError("factorization JSON mappings require built-in string keys")
        return {key: _encode(item) for key, item in value.items()}
    if type(value) in (list, tuple):
        return [_encode(item) for item in value]
    return value


def _decode(value: Any) -> Any:
    if type(value) is dict:
        if set(value) == {"__terminal_refusal__", "detail"}:
            if (
                type(value["__terminal_refusal__"]) is not str
                or type(value["detail"]) is not dict
            ):
                raise ValueError("TerminalRefusal tag requires built-in string reason and dict detail")
            return TerminalRefusal(
                value["__terminal_refusal__"],
                _decode(value["detail"]),
            )
        if set(value) == {"__void__", "detail"}:
            if type(value["__void__"]) is not str or type(value["detail"]) is not dict:
                raise ValueError("Void tag requires built-in string reason and dict detail")
            return Void(value["__void__"], _decode(value["detail"]))
        if set(value) == {"__fiber_residual__"}:
            return _fiber_from_payload(value["__fiber_residual__"])
        return {key: _decode(item) for key, item in value.items()}
    if type(value) is list:
        return [_decode(item) for item in value]
    return value


def _fiber_payload(record: FiberResidual) -> dict[str, Any]:
    singleton: Any = record.singleton_share
    if type(record.void) is Void and (
        type(singleton) is not float or not math.isfinite(singleton)
    ):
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


def _fiber_from_payload(value: Any) -> FiberResidual:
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
        if type(item) is Void:
            return item
        if type(item) is not list or any(type(entry) is not float for entry in item):
            raise ValueError(f"FiberResidual {name} wire mismatch")
        return np.asarray(item, dtype=np.float64)

    sizes = decoded["fiber_sizes"]
    if type(sizes) is not list or any(type(entry) is not int for entry in sizes):
        raise ValueError("FiberResidual fiber_sizes wire mismatch")
    singleton = decoded["singleton_share"]
    if type(singleton) not in (float, Void):
        raise ValueError("FiberResidual singleton_share wire mismatch")
    r_alg = decoded["r_alg"]
    if type(r_alg) not in (float, Void):
        raise ValueError("FiberResidual r_alg wire mismatch")
    for name in ("n_fibers", "n", "n_outputs"):
        if type(decoded[name]) is not int:
            raise ValueError(f"FiberResidual {name} must be an integer")
    if type(decoded["binning_spec"]) is not str:
        raise ValueError("FiberResidual binning_spec must be text")
    void = decoded["void"]
    if void is not None and type(void) is not Void:
        raise ValueError("FiberResidual void wire mismatch")
    return FiberResidual(
        within=vector("within"),
        between=vector("between"),
        total=vector("total"),
        residual_share=vector("residual_share"),
        n_fibers=decoded["n_fibers"],
        fiber_sizes=np.asarray(sizes, dtype=np.int64),
        singleton_share=singleton,
        max_within_fiber_spread=vector("max_within_fiber_spread"),
        r_alg=r_alg,
        binning_spec=decoded["binning_spec"],
        n=decoded["n"],
        n_outputs=decoded["n_outputs"],
        void=void,
    )


@dataclass(frozen=True)
class StructuralResultantQuotient:
    schema_version: int
    certificate_id: object
    population_order: object
    state_digests: object
    program_digest: object
    atom_order: object
    structured_order: object
    support_order: object
    processor_identity: object
    resultant_descriptors: object
    descriptor_ordering_digest: object
    fiber_keys: object
    exact_fiber_membership: object
    descriptor_closure_residual: object
    recovery_map: object
    r_parent: object
    identity_schema_version: str
    factorization_identity_payloads: object
    factorization_identity_binding: object
    factorization_identity_binding_digest: object
    terminal_certificates: object
    upstream_certificate_digests: object
    quotient_digest: object
    void: object = None

    def as_dict(self) -> dict[str, Any]:
        return _quotient_payload(self, include_digest=True)

    @classmethod
    def from_mapping(cls, value: Mapping[str, Any]) -> "StructuralResultantQuotient":
        if type(value) is not dict or not _strict_json(value):
            raise ValueError("StructuralResultantQuotient requires strict JSON mapping input")
        expected = {item.name for item in fields(cls)}
        if set(value) != expected:
            raise ValueError(
                "StructuralResultantQuotient field mismatch: "
                f"missing={sorted(expected - set(value))}, extra={sorted(set(value) - expected)}"
            )
        decoded = {key: _decode(item) for key, item in value.items()}
        if type(decoded["schema_version"]) is not int:
            raise ValueError("schema_version must be an integer")
        if type(decoded["identity_schema_version"]) is not str:
            raise ValueError("identity_schema_version must be text")
        return cls(**decoded)


@dataclass(frozen=True)
class StructuralResultantFiberCertificate:
    schema_version: int
    certificate_id: object
    quantity_type: object
    quantity_id: object
    quotient_certificate: object
    quotient_digest: object
    factorization_identity_binding: object
    factorization_identity_binding_digest: object
    quantity_values: object
    quantity_descriptor: object
    quantity_digest: object
    fiber_residual: object
    identity_schema_version: str
    certificate_digest: object
    void: object = None

    def as_dict(self) -> dict[str, Any]:
        return _fiber_certificate_payload(self, include_digest=True)

    @classmethod
    def from_mapping(cls, value: Mapping[str, Any]) -> "StructuralResultantFiberCertificate":
        if type(value) is not dict or not _strict_json(value):
            raise ValueError("StructuralResultantFiberCertificate requires strict JSON mapping input")
        expected = {item.name for item in fields(cls)}
        if set(value) != expected:
            raise ValueError(
                "StructuralResultantFiberCertificate field mismatch: "
                f"missing={sorted(expected - set(value))}, extra={sorted(set(value) - expected)}"
            )
        decoded = {
            key: (deepcopy(item) if key == "quotient_certificate" else _decode(item))
            for key, item in value.items()
        }
        if type(decoded["schema_version"]) is not int:
            raise ValueError("schema_version must be an integer")
        if type(decoded["identity_schema_version"]) is not str:
            raise ValueError("identity_schema_version must be text")
        return cls(**decoded)


def _quotient_payload(
    record: StructuralResultantQuotient,
    *,
    include_digest: bool,
) -> dict[str, Any]:
    payload = {
        item.name: _encode(getattr(record, item.name))
        for item in fields(record)
        if item.name != "quotient_digest"
    }
    if include_digest:
        payload["quotient_digest"] = _encode(record.quotient_digest)
    return payload


def _fiber_certificate_payload(
    record: StructuralResultantFiberCertificate,
    *,
    include_digest: bool,
) -> dict[str, Any]:
    payload = {
        item.name: _encode(getattr(record, item.name))
        for item in fields(record)
        if item.name != "certificate_digest"
    }
    if include_digest:
        payload["certificate_digest"] = _encode(record.certificate_digest)
    return payload


def _refused_quotient(
    refusal: TerminalRefusal,
    *,
    certificate_id: Any,
) -> StructuralResultantQuotient:
    return StructuralResultantQuotient(
        schema_version=STRUCTURAL_FACTORIZATION_SCHEMA_VERSION,
        certificate_id=certificate_id if type(certificate_id) is str else refusal,
        population_order=refusal,
        state_digests=refusal,
        program_digest=refusal,
        atom_order=refusal,
        structured_order=refusal,
        support_order=refusal,
        processor_identity=refusal,
        resultant_descriptors=refusal,
        descriptor_ordering_digest=refusal,
        fiber_keys=refusal,
        exact_fiber_membership=refusal,
        descriptor_closure_residual=refusal,
        recovery_map=refusal,
        r_parent=refusal,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        factorization_identity_payloads=refusal,
        factorization_identity_binding=refusal,
        factorization_identity_binding_digest=refusal,
        terminal_certificates=refusal,
        upstream_certificate_digests=refusal,
        quotient_digest=refusal,
        void=refusal,
    )


def _void_quotient(certificate_id: str, reason: Void) -> StructuralResultantQuotient:
    provisional = StructuralResultantQuotient(
        schema_version=STRUCTURAL_FACTORIZATION_SCHEMA_VERSION,
        certificate_id=certificate_id,
        population_order=[],
        state_digests=[],
        program_digest=reason,
        atom_order=[],
        structured_order=[],
        support_order=[],
        processor_identity=reason,
        resultant_descriptors=[],
        descriptor_ordering_digest=reason,
        fiber_keys=[],
        exact_fiber_membership=[],
        descriptor_closure_residual=reason,
        recovery_map=reason,
        r_parent=reason,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        factorization_identity_payloads=reason,
        factorization_identity_binding=reason,
        factorization_identity_binding_digest=reason,
        terminal_certificates=[],
        upstream_certificate_digests=[],
        quotient_digest="",
        void=reason,
    )
    return replace(
        provisional,
        quotient_digest=payload_digest(
            {"structural_resultant_quotient": _quotient_payload(provisional, include_digest=False)}
        ),
    )


def _refused_fiber_certificate(
    refusal: TerminalRefusal,
    *,
    certificate_id: Any,
    quotient: StructuralResultantQuotient | None,
) -> StructuralResultantFiberCertificate:
    return StructuralResultantFiberCertificate(
        schema_version=STRUCTURAL_FACTORIZATION_SCHEMA_VERSION,
        certificate_id=certificate_id if type(certificate_id) is str else refusal,
        quantity_type=refusal,
        quantity_id=refusal,
        quotient_certificate=refusal,
        quotient_digest=refusal,
        factorization_identity_binding=refusal,
        factorization_identity_binding_digest=refusal,
        quantity_values=refusal,
        quantity_descriptor=refusal,
        quantity_digest=refusal,
        fiber_residual=refusal,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        certificate_digest=refusal,
        void=refusal,
    )


def _descriptor_key(descriptor: Mapping[str, Any]) -> tuple[Any, ...]:
    array = descriptor["array"]
    return (
        array["dtype"],
        tuple(array["shape"]),
        array["order"],
        tuple(descriptor["atom_order"]),
        tuple(descriptor["structured_order"]),
        array["bytes_hex"],
    )


def _population_analysis(
    certificates: Sequence[FiniteTerminalCertificate],
    population_order: Sequence[str],
) -> tuple[dict[str, Any] | None, TerminalRefusal | Void | None]:
    if type(certificates) not in (list, tuple):
        return None, TerminalRefusal(
            "array_contract_mismatch",
            {"field": "certificates", "actual_type": type(certificates).__name__},
        )
    if type(population_order) not in (list, tuple):
        return None, TerminalRefusal(
            "member_order_mismatch",
            {"field": "population_order", "actual_type": type(population_order).__name__},
        )
    population = tuple(population_order)
    if not certificates and not population:
        return None, Void("empty_input", {"n": 0})
    if (
        len(certificates) != len(population)
        or any(type(item) is not str or not item for item in population)
        or len(set(population)) != len(population)
    ):
        return None, TerminalRefusal(
            "member_order_mismatch",
            {"field": "population_order", "certificates": len(certificates), "members": len(population)},
        )

    snapshots: list[dict[str, Any]] = []
    state_digests: list[str] = []
    certificate_digests: list[str] = []
    descriptors: list[dict[str, Any]] = []
    row_bindings: list[dict[str, Any]] = []
    common: dict[str, Any] | None = None
    program = None
    for row, certificate in enumerate(certificates):
        if type(certificate) is not FiniteTerminalCertificate:
            return None, TerminalRefusal(
                "upstream_refusal",
                {"row": row, "actual_type": type(certificate).__name__},
            )
        issues = validate_finite_terminal_certificate(certificate)
        if certificate.void is not None or issues:
            return None, TerminalRefusal(
                "upstream_refusal",
                {"row": row, "issues": list(issues)},
            )
        try:
            snapshot = certificate.as_dict()
            if not _strict_json(snapshot):
                raise ValueError("certificate snapshot is not strict JSON")
            replay = FiniteTerminalCertificate.from_mapping(deepcopy(snapshot))
            replay_issues = validate_finite_terminal_certificate(replay)
            if replay.void is not None or replay_issues:
                raise ValueError(f"certificate replay issues={replay_issues}")
        except (TypeError, ValueError, KeyError) as exc:
            return None, TerminalRefusal(
                "upstream_refusal",
                {"row": row, "error": str(exc)},
            )
        if not _digest_contract(certificate.certificate_digest):
            return None, TerminalRefusal(
                "descriptor_mismatch",
                {"row": row, "field": "certificate_digest"},
            )
        if program is None:
            program = certificate.program
        elif certificate.program.as_dict() != program.as_dict():
            return None, TerminalRefusal(
                "identity_binding_mismatch",
                {"row": row, "field": "program"},
            )

        state_payload = certificate.source_record["state_payload"]
        identity_payloads = certificate.identity_payloads
        if type(identity_payloads) is not dict or tuple(identity_payloads) != IDENTITY_MEMBERS:
            return None, TerminalRefusal(
                "identity_binding_mismatch",
                {"row": row, "field": "identity_payloads"},
            )
        row_common = {
            "frame": deepcopy(identity_payloads["frame"]),
            "consumer": deepcopy(identity_payloads["consumer"]),
            "committee": deepcopy(identity_payloads["committee"]),
            "branch": {
                "activity_rule": certificate.program.activity_rule,
                "state_branch": deepcopy(state_payload["branch"]),
            },
            "metric": deepcopy(identity_payloads["metric"]),
            "artifact": deepcopy(identity_payloads["artifact"]),
            "reference": deepcopy(identity_payloads["reference"]),
            "policy": deepcopy(identity_payloads["policy"]),
        }
        if common is None:
            common = row_common
        elif not _exact_json_equal(common, row_common):
            return None, TerminalRefusal(
                "identity_binding_mismatch",
                {"row": row, "field": "common_structural_identity"},
            )
        array = certificate.resultant.descriptor["array"]
        descriptor = {
            "array": deepcopy(array),
            "atom_order": list(certificate.program.atom_order),
            "structured_order": list(certificate.program.structured_order),
        }
        if (
            type(array) is not dict
            or set(array) != {"dtype", "shape", "order", "bytes_hex"}
            or array["dtype"] != np.dtype(np.float64).str
            or array["order"] != "C"
            or array["shape"] != [len(certificate.program.atom_order), len(certificate.program.structured_order)]
        ):
            return None, TerminalRefusal(
                "descriptor_mismatch",
                {"row": row, "field": "resultant_descriptor"},
            )
        binding_issues = identity_binding_issues(
            certificate.identity_binding,
            identity_schema_version=certificate.identity_schema_version,
        )
        if not _strict_identity_binding(certificate.identity_binding) or binding_issues:
            return None, TerminalRefusal(
                "identity_binding_mismatch",
                {"row": row, "issues": list(binding_issues)},
            )
        snapshots.append(snapshot)
        state_digests.append(certificate.state_digest)
        certificate_digests.append(certificate.certificate_digest)
        descriptors.append(descriptor)
        row_bindings.append(deepcopy(certificate.identity_binding))

    if not (program is not None and common is not None):
        raise AssertionError('program is not None and common is not None')
    if len(set(state_digests)) != len(state_digests):
        return None, TerminalRefusal(
            "member_order_mismatch",
            {"field": "state_digests", "reason": "duplicate complete state"},
        )
    processor_identity = {
        "name": "support_mean_centering",
        "centering_rule": program.centering_rule,
        "output_order": list(program.output_order),
        "support_order": list(program.support_order),
    }
    return {
        "population_order": list(population),
        "state_digests": state_digests,
        "certificate_digests": certificate_digests,
        "snapshots": snapshots,
        "descriptors": descriptors,
        "row_bindings": row_bindings,
        "program": program,
        "program_digest": program.program_digest,
        "common": common,
        "processor_identity": processor_identity,
    }, None


def _factorization_identity(
    certificate_id: str,
    analysis: Mapping[str, Any],
) -> dict[str, Any]:
    program = analysis["program"]
    common = analysis["common"]
    first_array = analysis["descriptors"][0]["array"]
    payloads = {
        "source": {
            "certificate_id": certificate_id,
            "population_order": deepcopy(analysis["population_order"]),
            "state_digests": deepcopy(analysis["state_digests"]),
            "upstream_certificate_digests": deepcopy(analysis["certificate_digests"]),
            "program_digest": analysis["program_digest"],
        },
        "frame": {
            "atom_order": list(program.atom_order),
            "structured_order": list(program.structured_order),
            "resultant_dtype": first_array["dtype"],
            "resultant_shape": deepcopy(first_array["shape"]),
            "resultant_order": first_array["order"],
            "structural_frame": deepcopy(common["frame"]),
        },
        "consumer": deepcopy(common["consumer"]),
        "committee": {"NA": "structural-resultant factorization has no committee"},
        "branch": deepcopy(common["branch"]),
        "metric": {
            "dtype": np.dtype(np.float64).str,
            "equality": _EXACT_RULE,
        },
        "artifact": {
            "program_digest": analysis["program_digest"],
            "resultant_descriptors": deepcopy(analysis["descriptors"]),
            "upstream_certificate_digests": deepcopy(analysis["certificate_digests"]),
        },
        "reference": deepcopy(common["reference"]),
        "policy": {
            "processor_identity": deepcopy(analysis["processor_identity"]),
            "population_order": deepcopy(analysis["population_order"]),
            "quotient_rule": _EXACT_RULE,
            "structural_policy": deepcopy(common["policy"]),
        },
    }
    if tuple(payloads) != IDENTITY_MEMBERS or not _strict_json(payloads):
        raise ValueError("factorization identity construction drifted from FM.767")
    return payloads


def _exact_membership(
    descriptors: Sequence[Mapping[str, Any]],
    population_order: Sequence[str],
) -> tuple[list[int], list[list[str]]]:
    representatives: list[tuple[Any, ...]] = []
    keys: list[int] = []
    membership: list[list[str]] = []
    for descriptor, member in zip(descriptors, population_order, strict=True):
        key = _descriptor_key(descriptor)
        try:
            index = representatives.index(key)
        except ValueError:
            index = len(representatives)
            representatives.append(key)
            membership.append([])
        keys.append(index)
        membership[index].append(member)
    return keys, membership


def exact_structural_resultant_quotient(
    certificates: Sequence[FiniteTerminalCertificate],
    *,
    certificate_id: str,
    population_order: Sequence[str],
) -> StructuralResultantQuotient:
    """Form first-seen exact resultant fibers from validated structural certificates."""
    if type(certificate_id) is not str or not certificate_id or certificate_id.strip() != certificate_id:
        return _refused_quotient(
            TerminalRefusal(
                "descriptor_mismatch",
                {"field": "certificate_id", "actual_type": type(certificate_id).__name__},
            ),
            certificate_id=certificate_id,
        )
    analysis, refusal = _population_analysis(certificates, population_order)
    if type(refusal) is TerminalRefusal:
        return _refused_quotient(refusal, certificate_id=certificate_id)
    if type(refusal) is Void:
        return _void_quotient(certificate_id, refusal)
    if not (analysis is not None):
        raise AssertionError('analysis is not None')
    try:
        identity_payloads = _factorization_identity(certificate_id, analysis)
        binding = canonical_identity_binding(identity_payloads)
        binding_digest = identity_binding_digest(binding)
    except (TypeError, ValueError, KeyError) as exc:
        return _refused_quotient(
            TerminalRefusal("identity_binding_mismatch", {"error": str(exc)}),
            certificate_id=certificate_id,
        )
    keys, membership = _exact_membership(
        analysis["descriptors"], analysis["population_order"]
    )
    descriptor_ordering_digest = payload_digest({
        "population_order": analysis["population_order"],
        "state_digests": analysis["state_digests"],
        "resultant_descriptors": analysis["descriptors"],
    })
    provisional = StructuralResultantQuotient(
        schema_version=STRUCTURAL_FACTORIZATION_SCHEMA_VERSION,
        certificate_id=certificate_id,
        population_order=analysis["population_order"],
        state_digests=analysis["state_digests"],
        program_digest=analysis["program_digest"],
        atom_order=list(analysis["program"].atom_order),
        structured_order=list(analysis["program"].structured_order),
        support_order=list(analysis["program"].support_order),
        processor_identity=analysis["processor_identity"],
        resultant_descriptors=analysis["descriptors"],
        descriptor_ordering_digest=descriptor_ordering_digest,
        fiber_keys=keys,
        exact_fiber_membership=membership,
        descriptor_closure_residual=0.0,
        recovery_map=deepcopy(_RECOVERY_MAP),
        r_parent=0.0,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        factorization_identity_payloads=identity_payloads,
        factorization_identity_binding=binding,
        factorization_identity_binding_digest=binding_digest,
        terminal_certificates=analysis["snapshots"],
        upstream_certificate_digests=analysis["certificate_digests"],
        quotient_digest="",
        void=None,
    )
    return replace(
        provisional,
        quotient_digest=payload_digest(
            {"structural_resultant_quotient": _quotient_payload(provisional, include_digest=False)}
        ),
    )


def _array_from_descriptor(descriptor: Any) -> np.ndarray:
    if (
        type(descriptor) is not dict
        or set(descriptor) != {"dtype", "shape", "order", "bytes_hex"}
        or descriptor["dtype"] != np.dtype(np.float64).str
        or descriptor["order"] != "C"
        or type(descriptor["shape"]) is not list
        or any(type(size) is not int or size < 0 for size in descriptor["shape"])
        or type(descriptor["bytes_hex"]) is not str
    ):
        raise ValueError("array descriptor contract mismatch")
    raw = bytes.fromhex(descriptor["bytes_hex"])
    expected = int(np.prod(descriptor["shape"], dtype=np.int64)) * 8
    if len(raw) != expected:
        raise ValueError("array descriptor byte count mismatch")
    return np.frombuffer(raw, dtype=np.float64).copy().reshape(tuple(descriptor["shape"]), order="C")


def _quantity_array(
    quantity: Any,
    *,
    n: int,
) -> tuple[np.ndarray | None, TerminalRefusal | None]:
    if type(quantity) is not np.ndarray:
        return None, TerminalRefusal(
            "array_contract_mismatch",
            {"field": "quantity", "actual_type": type(quantity).__name__},
        )
    if (
        quantity.dtype != np.dtype(np.float64)
        or quantity.ndim != 2
        or quantity.shape[0] != n
        or quantity.shape[1] < 1
        or not quantity.flags.c_contiguous
    ):
        return None, TerminalRefusal(
            "array_contract_mismatch",
            {
                "field": "quantity",
                "dtype": quantity.dtype.str,
                "shape": list(quantity.shape),
                "c_contiguous": bool(quantity.flags.c_contiguous),
            },
        )
    return np.ascontiguousarray(quantity), None


def _current_scores(quotient: StructuralResultantQuotient) -> np.ndarray:
    rows: list[np.ndarray] = []
    for snapshot in quotient.terminal_certificates:
        certificate = FiniteTerminalCertificate.from_mapping(deepcopy(snapshot))
        descriptor = certificate.delivery.centered_score["descriptor"]
        values = certificate.delivery.centered_score["values"]
        row = np.ascontiguousarray(np.asarray(values, dtype=np.float64))
        if array_descriptor(row) != descriptor:
            raise ValueError("upstream current-score descriptor drift")
        rows.append(row)
    return np.ascontiguousarray(np.stack(rows), dtype=np.float64)


def _fiber_certificate_from_parts(
    *,
    certificate_id: str,
    quotient: StructuralResultantQuotient,
    quantity_type: str,
    quantity_id: str,
    quantity_values: object,
    quantity_descriptor: object,
    quantity_digest: object,
    residual: FiberResidual,
) -> StructuralResultantFiberCertificate:
    provisional = StructuralResultantFiberCertificate(
        schema_version=STRUCTURAL_FACTORIZATION_SCHEMA_VERSION,
        certificate_id=certificate_id,
        quantity_type=quantity_type,
        quantity_id=quantity_id,
        quotient_certificate=quotient.as_dict(),
        quotient_digest=quotient.quotient_digest,
        factorization_identity_binding=quotient.factorization_identity_binding,
        factorization_identity_binding_digest=quotient.factorization_identity_binding_digest,
        quantity_values=quantity_values,
        quantity_descriptor=quantity_descriptor,
        quantity_digest=quantity_digest,
        fiber_residual=residual,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        certificate_digest="",
        void=residual.void,
    )
    return replace(
        provisional,
        certificate_digest=payload_digest(
            {
                "structural_resultant_fiber_certificate": _fiber_certificate_payload(
                    provisional, include_digest=False
                )
            }
        ),
    )


def structural_resultant_fiber_certificate(
    quotient: StructuralResultantQuotient,
    quantity: np.ndarray,
    *,
    certificate_id: str,
    quantity_type: str,
    quantity_id: str,
) -> StructuralResultantFiberCertificate:
    """Compute one typed current-score or declared-future residual on exact resultant fibers."""
    if type(certificate_id) is not str or not certificate_id or certificate_id.strip() != certificate_id:
        return _refused_fiber_certificate(
            TerminalRefusal("descriptor_mismatch", {"field": "certificate_id"}),
            certificate_id=certificate_id,
            quotient=quotient if type(quotient) is StructuralResultantQuotient else None,
        )
    if type(quantity_type) is not str or quantity_type not in _QUANTITY_TYPES:
        return _refused_fiber_certificate(
            TerminalRefusal("descriptor_mismatch", {"field": "quantity_type"}),
            certificate_id=certificate_id,
            quotient=quotient if type(quotient) is StructuralResultantQuotient else None,
        )
    if type(quantity_id) is not str or not quantity_id or quantity_id.strip() != quantity_id:
        return _refused_fiber_certificate(
            TerminalRefusal("descriptor_mismatch", {"field": "quantity_id"}),
            certificate_id=certificate_id,
            quotient=quotient if type(quotient) is StructuralResultantQuotient else None,
        )
    if (
        (quantity_type == "score.centered" and quantity_id != "score.centered")
        or (quantity_type == "future.declared" and quantity_id == "score.centered")
    ):
        return _refused_fiber_certificate(
            TerminalRefusal("identity_binding_mismatch", {"field": "quantity_id"}),
            certificate_id=certificate_id,
            quotient=quotient if type(quotient) is StructuralResultantQuotient else None,
        )
    if type(quotient) is not StructuralResultantQuotient:
        return _refused_fiber_certificate(
            TerminalRefusal("upstream_refusal", {"field": "quotient"}),
            certificate_id=certificate_id,
            quotient=None,
        )
    quotient_issues = validate_structural_resultant_quotient(quotient)
    if quotient_issues or type(quotient.void) is TerminalRefusal:
        refusal = quotient.void if type(quotient.void) is TerminalRefusal else TerminalRefusal(
            "upstream_refusal", {"issues": list(quotient_issues)}
        )
        return _refused_fiber_certificate(
            refusal,
            certificate_id=certificate_id,
            quotient=quotient,
        )
    n = len(quotient.population_order)
    array, refusal = _quantity_array(quantity, n=n)
    if refusal is not None:
        return _refused_fiber_certificate(
            refusal,
            certificate_id=certificate_id,
            quotient=quotient,
        )
    if not (array is not None):
        raise AssertionError('array is not None')
    descriptor = array_descriptor(array)
    if quantity_type == "score.centered" and quotient.void is None:
        try:
            expected_scores = _current_scores(quotient)
        except (TypeError, ValueError, KeyError) as exc:
            return _refused_fiber_certificate(
                TerminalRefusal("upstream_refusal", {"error": str(exc)}),
                certificate_id=certificate_id,
                quotient=quotient,
            )
        if (
            array.shape != expected_scores.shape
            or array_descriptor(array) != array_descriptor(expected_scores)
        ):
            return _refused_fiber_certificate(
                TerminalRefusal("identity_binding_mismatch", {"field": "score.centered"}),
                certificate_id=certificate_id,
                quotient=quotient,
            )
    keys = np.asarray(quotient.fiber_keys, dtype=np.int64)
    residual = fiber_residual(keys, array)
    for name in ("within", "between", "total", "residual_share", "fiber_sizes", "max_within_fiber_spread"):
        value = getattr(residual, name)
        if isinstance(value, np.ndarray):
            value.setflags(write=False)
    quantity_digest = payload_digest({
        "quantity_type": quantity_type,
        "quantity_id": quantity_id,
        "population_order": quotient.population_order,
        "quantity_descriptor": descriptor,
    })
    if not np.all(np.isfinite(array)):
        values: object = residual.void
    else:
        values = array.tolist()
    return _fiber_certificate_from_parts(
        certificate_id=certificate_id,
        quotient=quotient,
        quantity_type=quantity_type,
        quantity_id=quantity_id,
        quantity_values=values,
        quantity_descriptor=descriptor,
        quantity_digest=quantity_digest,
        residual=residual,
    )


def _refusal_fields(record: Any, names: Sequence[str]) -> bool:
    return _strict_terminal_refusal(record.void) and all(
        _same_terminal_refusal(getattr(record, name), record.void) for name in names
    )


def validate_structural_resultant_quotient(
    record: StructuralResultantQuotient,
) -> tuple[str, ...]:
    """Deeply replay exact structural-resultant membership, identity, recovery, and digests."""
    if type(record) is not StructuralResultantQuotient:
        return ("QUOTIENT_TYPE",)
    issues: list[str] = []
    if type(record.schema_version) is not int or record.schema_version != STRUCTURAL_FACTORIZATION_SCHEMA_VERSION:
        issues.append("SCHEMA_VERSION")
    if type(record.identity_schema_version) is not str or record.identity_schema_version != IDENTITY_SCHEMA_VERSION:
        issues.append("IDENTITY_SCHEMA")
    if (
        type(record.certificate_id) is not str
        or not record.certificate_id
        or record.certificate_id.strip() != record.certificate_id
    ):
        issues.append("CERTIFICATE_ID")
    if type(record.void) is TerminalRefusal:
        if not _refusal_fields(
            record,
            (
                "population_order", "state_digests", "program_digest", "atom_order",
                "structured_order", "support_order", "processor_identity",
                "resultant_descriptors", "descriptor_ordering_digest", "fiber_keys",
                "exact_fiber_membership", "descriptor_closure_residual", "recovery_map",
                "r_parent", "factorization_identity_payloads", "factorization_identity_binding",
                "factorization_identity_binding_digest", "terminal_certificates",
                "upstream_certificate_digests", "quotient_digest",
            ),
        ):
            issues.append("REFUSAL_LEAK")
        return tuple(dict.fromkeys(issues))
    if type(record.void) is Void:
        if record.void.reason != "empty_input":
            issues.append("VOID_REASON")
        expected = _void_quotient(record.certificate_id, record.void)
        if not _exact_json_equal(record.as_dict(), expected.as_dict()):
            issues.append("VOID_REPLAY")
        return tuple(dict.fromkeys(issues))
    if record.void is not None:
        return tuple(dict.fromkeys([*issues, "VOID_TYPE"]))
    if (
        not _strict_string_list(record.population_order)
        or len(set(record.population_order)) != len(record.population_order)
    ):
        issues.append("POPULATION_ORDER")
    n = len(record.population_order) if type(record.population_order) is list else -1
    if (
        type(record.state_digests) is not list
        or len(record.state_digests) != n
        or any(not _digest_contract(item) for item in record.state_digests)
    ):
        issues.append("STATE_DIGESTS_WIRE")
    elif len(set(record.state_digests)) != len(record.state_digests):
        issues.append("STATE_DIGEST_DUPLICATE")
    for name in ("atom_order", "structured_order", "support_order"):
        value = getattr(record, name)
        if not _strict_string_list(value) or len(set(value)) != len(value):
            issues.append(f"{name.upper()}_WIRE")
    if (
        type(record.processor_identity) is not dict
        or not record.processor_identity
        or not _strict_json(record.processor_identity)
    ):
        issues.append("PROCESSOR_IDENTITY_WIRE")
    if (
        type(record.resultant_descriptors) is not list
        or len(record.resultant_descriptors) != n
        or any(not _strict_resultant_descriptor(item) for item in record.resultant_descriptors)
    ):
        issues.append("RESULTANT_DESCRIPTORS_WIRE")
        issues.append("RESULTANT_DESCRIPTORS_MISMATCH")
    elif any(
        descriptor["atom_order"] != record.atom_order
        or descriptor["structured_order"] != record.structured_order
        for descriptor in record.resultant_descriptors
    ):
        issues.append("RESULTANT_DESCRIPTOR_ORDER")
    if (
        type(record.fiber_keys) is not list
        or len(record.fiber_keys) != n
        or any(type(item) is not int or item < 0 for item in record.fiber_keys)
    ):
        issues.append("FIBER_KEYS_WIRE")
    if (
        type(record.exact_fiber_membership) is not list
        or any(
            type(group) is not list
            or not group
            or any(type(member) is not str or not member for member in group)
            for group in record.exact_fiber_membership
        )
    ):
        issues.append("EXACT_FIBER_MEMBERSHIP_WIRE")
    if (
        type(record.terminal_certificates) is not list
        or len(record.terminal_certificates) != n
        or any(type(item) is not dict or not _strict_json(item) for item in record.terminal_certificates)
    ):
        issues.append("TERMINAL_CERTIFICATES_WIRE")
    if (
        type(record.upstream_certificate_digests) is not list
        or len(record.upstream_certificate_digests) != n
        or any(not _digest_contract(item) for item in record.upstream_certificate_digests)
    ):
        issues.append("UPSTREAM_CERTIFICATE_DIGESTS_WIRE")
    for name in (
        "program_digest", "descriptor_ordering_digest", "factorization_identity_binding_digest",
        "quotient_digest",
    ):
        if not _digest_contract(getattr(record, name)):
            issues.append(f"{name.upper()}_WIRE")
    if not _positive_zero(record.descriptor_closure_residual):
        issues.append("DESCRIPTOR_CLOSURE")
    if not _positive_zero(record.r_parent):
        issues.append("R_PARENT")
    if (
        type(record.recovery_map) is not dict
        or not _strict_json(record.recovery_map)
        or not _exact_json_equal(record.recovery_map, _RECOVERY_MAP)
    ):
        issues.append("RECOVERY_MAP")
    if (
        type(record.factorization_identity_payloads) is not dict
        or tuple(record.factorization_identity_payloads) != IDENTITY_MEMBERS
        or not _strict_json(record.factorization_identity_payloads)
    ):
        issues.append("IDENTITY_PAYLOADS")
    if not _strict_identity_binding(record.factorization_identity_binding):
        issues.append("IDENTITY_BINDING")
    else:
        binding_issues = identity_binding_issues(
            record.factorization_identity_binding,
            identity_schema_version=record.identity_schema_version,
        )
        if binding_issues:
            issues.append("IDENTITY_BINDING")
    if issues:
        return tuple(dict.fromkeys(issues))
    try:
        certificates = [
            FiniteTerminalCertificate.from_mapping(deepcopy(snapshot))
            for snapshot in record.terminal_certificates
        ]
        replay = exact_structural_resultant_quotient(
            certificates,
            certificate_id=record.certificate_id,
            population_order=record.population_order,
        )
    except (TypeError, ValueError, KeyError) as exc:
        return ("REPLAY_ERROR", type(exc).__name__)
    if replay.void is not None:
        issues.append("REPLAY_REFUSED")
        return tuple(dict.fromkeys(issues))
    expected_keys, expected_membership = _exact_membership(
        replay.resultant_descriptors, replay.population_order
    )
    if record.fiber_keys != expected_keys:
        issues.append("FIBER_KEYS_MISMATCH")
    if record.exact_fiber_membership != expected_membership:
        issues.append("EXACT_FIBER_MEMBERSHIP_MISMATCH")
    if record.resultant_descriptors != replay.resultant_descriptors:
        issues.append("RESULTANT_DESCRIPTORS_MISMATCH")
    if record.factorization_identity_payloads != replay.factorization_identity_payloads:
        issues.append("FACTORIZATION_IDENTITY_MISMATCH")
    if record.factorization_identity_binding != replay.factorization_identity_binding:
        issues.append("FACTORIZATION_BINDING_MISMATCH")
    if record.factorization_identity_binding_digest != identity_binding_digest(record.factorization_identity_binding):
        issues.append("FACTORIZATION_BINDING_DIGEST_MISMATCH")
    expected_digest = payload_digest(
        {"structural_resultant_quotient": _quotient_payload(record, include_digest=False)}
    )
    if record.quotient_digest != expected_digest:
        issues.append("QUOTIENT_DIGEST_MISMATCH")
    if not _exact_json_equal(record.as_dict(), replay.as_dict()):
        issues.append("QUOTIENT_REPLAY")
    return tuple(dict.fromkeys(issues))


def validate_structural_resultant_fiber_certificate(
    record: StructuralResultantFiberCertificate,
) -> tuple[str, ...]:
    """Replay the quotient, typed quantity, shared FiberResidual, and canonical certificate digest."""
    if type(record) is not StructuralResultantFiberCertificate:
        return ("FIBER_CERTIFICATE_TYPE",)
    issues: list[str] = []
    if type(record.schema_version) is not int or record.schema_version != STRUCTURAL_FACTORIZATION_SCHEMA_VERSION:
        issues.append("SCHEMA_VERSION")
    if type(record.identity_schema_version) is not str or record.identity_schema_version != IDENTITY_SCHEMA_VERSION:
        issues.append("IDENTITY_SCHEMA")
    if (
        type(record.certificate_id) is not str
        or not record.certificate_id
        or record.certificate_id.strip() != record.certificate_id
    ):
        issues.append("CERTIFICATE_ID")
    if type(record.void) is TerminalRefusal:
        if not _refusal_fields(
            record,
            (
                "quantity_type", "quantity_id", "quotient_certificate", "quantity_values",
                "quotient_digest", "factorization_identity_binding",
                "factorization_identity_binding_digest", "quantity_descriptor", "quantity_digest",
                "fiber_residual", "certificate_digest",
            ),
        ):
            issues.append("REFUSAL_LEAK")
        return tuple(dict.fromkeys(issues))
    if record.void is not None and not _strict_void(record.void):
        issues.append("VOID_TYPE")
    if type(record.quantity_type) is not str or record.quantity_type not in _QUANTITY_TYPES:
        issues.append("QUANTITY_TYPE")
    if (
        type(record.quantity_id) is not str
        or not record.quantity_id
        or record.quantity_id.strip() != record.quantity_id
        or (record.quantity_type == "score.centered" and record.quantity_id != "score.centered")
        or (record.quantity_type == "future.declared" and record.quantity_id == "score.centered")
    ):
        issues.append("QUANTITY_ID")
    if type(record.quotient_certificate) is not dict or not _strict_json(record.quotient_certificate):
        issues.append("QUOTIENT_CERTIFICATE_WIRE")
    if not _strict_array_descriptor(record.quantity_descriptor, rank=2):
        issues.append("QUANTITY_DESCRIPTOR_WIRE")
    if type(record.quantity_values) is list:
        shape = (
            record.quantity_descriptor.get("shape")
            if type(record.quantity_descriptor) is dict
            else None
        )
        if (
            type(shape) is not list
            or len(shape) != 2
            or len(record.quantity_values) != shape[0]
            or any(
                type(row) is not list
                or len(row) != shape[1]
                or any(type(item) is not float or not math.isfinite(item) for item in row)
                for row in record.quantity_values
            )
        ):
            issues.append("QUANTITY_VALUES_WIRE")
    elif not _strict_void(record.quantity_values):
        issues.append("QUANTITY_VALUES_WIRE")
    if not _strict_fiber_residual(record.fiber_residual):
        issues.append("FIBER_RESIDUAL_WIRE")
    elif record.void is None:
        if record.fiber_residual.void is not None:
            issues.append("VOID_PROPAGATION")
    elif not _same_void(record.fiber_residual.void, record.void):
        issues.append("VOID_PROPAGATION")
    for name in (
        "quotient_digest", "factorization_identity_binding_digest", "quantity_digest",
        "certificate_digest",
    ):
        if (
            name == "factorization_identity_binding_digest"
            and type(record.void) is Void
            and record.void.reason == "empty_input"
            and type(getattr(record, name)) is Void
        ):
            continue
        if not _digest_contract(getattr(record, name)):
            issues.append(f"{name.upper()}_WIRE")
    if (
        type(record.void) is Void
        and record.void.reason == "empty_input"
        and _same_void(record.factorization_identity_binding, record.void)
    ):
        pass
    elif not _strict_identity_binding(record.factorization_identity_binding):
        issues.append("FACTORIZATION_IDENTITY_BINDING_WIRE")
    if issues:
        return tuple(dict.fromkeys(issues))
    try:
        quotient = StructuralResultantQuotient.from_mapping(
            _encode(deepcopy(record.quotient_certificate))
        )
        quotient_issues = validate_structural_resultant_quotient(quotient)
        if quotient_issues:
            issues.append("QUOTIENT_REPLAY")
        if quotient.quotient_digest != record.quotient_digest:
            issues.append("QUOTIENT_DIGEST_MISMATCH")
        quantity = _array_from_descriptor(record.quantity_descriptor)
        if type(record.quantity_values) is list:
            values = np.ascontiguousarray(np.asarray(record.quantity_values, dtype=np.float64))
            if quantity.size == 0 and record.quantity_values == []:
                values = values.reshape(quantity.shape)
            if values.shape != quantity.shape or array_descriptor(values) != record.quantity_descriptor:
                issues.append("QUANTITY_VALUES_MISMATCH")
        elif type(record.quantity_values) is not Void:
            issues.append("QUANTITY_VALUES_WIRE")
        replay = structural_resultant_fiber_certificate(
            quotient,
            quantity,
            certificate_id=record.certificate_id,
            quantity_type=record.quantity_type,
            quantity_id=record.quantity_id,
        )
    except (TypeError, ValueError, KeyError) as exc:
        return tuple(dict.fromkeys([*issues, "REPLAY_ERROR", type(exc).__name__]))
    if type(replay.void) is TerminalRefusal:
        issues.append("REPLAY_REFUSED")
    if not _exact_json_equal(
        _fiber_payload(record.fiber_residual),
        _fiber_payload(replay.fiber_residual),
    ):
        issues.append("FIBER_RESIDUAL_MISMATCH")
    expected_quantity_digest = payload_digest({
        "quantity_type": record.quantity_type,
        "quantity_id": record.quantity_id,
        "population_order": quotient.population_order,
        "quantity_descriptor": record.quantity_descriptor,
    })
    if record.quantity_digest != expected_quantity_digest:
        issues.append("QUANTITY_DIGEST_MISMATCH")
    expected_certificate_digest = payload_digest(
        {
            "structural_resultant_fiber_certificate": _fiber_certificate_payload(
                record, include_digest=False
            )
        }
    )
    if record.certificate_digest != expected_certificate_digest:
        issues.append("CERTIFICATE_DIGEST_MISMATCH")
    if not _exact_json_equal(record.as_dict(), replay.as_dict()):
        issues.append("CERTIFICATE_REPLAY")
    return tuple(dict.fromkeys(issues))

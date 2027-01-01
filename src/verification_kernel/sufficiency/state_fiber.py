"""Exact score quotients and finite-plant future-fiber residuals (FM.242--FM.243).

This adapter deliberately separates two operations that are easy to conflate:

* :func:`exact_score_quotient` forms the exact equivalence classes of already-read centered-score
  rows.  Equality is byte-, dtype-, and declared-support-order exact after support, processor, and
  FM.767 identity binding.  It has no tolerance and it never uses selector equality as a proxy.
* :func:`future_fiber_residual` tests a separately declared finite-plant future quantity on those
  classes by delegating the law-of-total-variance arithmetic to :func:`fiber_residual`.

The result is evidence only for the supplied finite population.  In particular, a zero within-fiber
residual is not a natural complete-state or Markov-sufficiency claim.  This module accepts only
banked arrays and tape metadata; it has no model/backend argument and performs no forward pass.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass, field
from typing import Any, Mapping, Sequence

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..protocol.manifest import manifest_digest
from .fiber import FiberResidual, fiber_residual
from .void import Void

__all__ = [
    "SCORE_FIBER_QUOTIENT_SCHEMA_VERSION",
    "SCORE_FIBER_CERTIFICATE_SCHEMA_VERSION",
    "STATE_FIBER_SCHEMA_VERSION",
    "ScoreFiberVoid",
    "ScoreFiberQuotient",
    "ScoreFiberCertificate",
    "exact_score_quotient",
    "future_fiber_residual",
    "score_state_fiber_certificate",
    "validate_score_fiber_quotient",
    "validate_score_fiber_certificate",
]


SCORE_FIBER_QUOTIENT_SCHEMA_VERSION = 1
SCORE_FIBER_CERTIFICATE_SCHEMA_VERSION = 2
# Compatibility alias for the already-closed exact quotient wire.  Future certificates have their
# own schema version and must never migrate this value or its canonical quotient digest.
STATE_FIBER_SCHEMA_VERSION = SCORE_FIBER_QUOTIENT_SCHEMA_VERSION

_SCORE_FIBER_VOID_REASONS = frozenset({
    "invalid_score_shape",
    "unsupported_score_dtype",
    "state_count_mismatch",
    "invalid_state_digest",
    "duplicate_state_digest",
    "support_count_mismatch",
    "invalid_support_order",
    "support_score_shape_mismatch",
    "support_order_mismatch",
    "processor_count_mismatch",
    "invalid_processor_identity",
    "processor_identity_mismatch",
    "identity_count_mismatch",
    "identity_schema_mismatch",
    "identity_member_set_mismatch",
    "invalid_identity_binding",
    "identity_binding_mismatch",
    "manifest_unserializable",
    "invalid_future_shape",
    "unsupported_future_dtype",
    "future_row_mismatch",
    "invalid_weights",
})


@dataclass(frozen=True)
class ScoreFiberVoid:
    """A typed refusal owned by the score-state-fiber adapter.

    Numerical degeneracies already named by :mod:`sufficiency.void` keep using that shared ``Void``
    vocabulary.  This sibling type is reserved for binding/schema/shape refusals specific to the
    exact quotient adapter.
    """

    reason: str
    detail: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if self.reason not in _SCORE_FIBER_VOID_REASONS:
            raise ValueError(
                f"ScoreFiberVoid: unknown reason {self.reason!r} "
                "(the vocabulary is the contract)"
            )

    def __bool__(self) -> bool:
        return False

    def __repr__(self) -> str:
        if not self.detail:
            return f"SCORE_FIBER_VOID({self.reason})"
        bits = ", ".join(f"{key}={value!r}" for key, value in sorted(self.detail.items()))
        return f"SCORE_FIBER_VOID({self.reason}; {bits})"

    __str__ = __repr__

    def _no_arith(self, *_args, **_kwargs):
        raise TypeError(f"arithmetic on {self!r}: this quantity has no value")

    __add__ = __radd__ = __sub__ = __rsub__ = _no_arith
    __mul__ = __rmul__ = __truediv__ = __rtruediv__ = __float__ = _no_arith

    def as_dict(self) -> dict[str, Any]:
        return {"__score_fiber_void__": self.reason, "detail": _encode(self.detail)}


@dataclass(frozen=True)
class ScoreFiberQuotient:
    """The exact same-centered-score quotient on one identity-bound finite population."""

    schema_version: int
    state_digests: tuple[str, ...]
    support_order: object
    processor_identity: object
    score_dtype: object
    score_shape: object
    score_rows: object
    support_score_ordering_digest: object
    fiber_keys: object
    exact_fiber_membership: object
    score_closure_residual: object
    identity_schema_version: str
    identity_binding: Mapping[str, Any]
    identity_binding_digest: object
    quotient_digest: object
    void: object = None

    def as_dict(self) -> dict[str, Any]:
        return _quotient_payload(self, include_digest=True)


@dataclass(frozen=True)
class ScoreFiberCertificate:
    """Frozen, JSON-round-trippable certificate for the two deliberately separate operations.

    ``future_residual`` is the actual :class:`FiberResidual` returned by ``fiber_residual`` on a live
    quotient.  :meth:`as_dict` serializes it losslessly to JSON-native lists and tagged VOIDs.  No
    verdict field exists: thresholds and claims remain the caller's responsibility.
    """

    schema_version: int
    state_digests: tuple[str, ...]
    support_order: object
    processor_identity: object
    score_dtype: object
    score_shape: object
    score_rows: object
    support_score_ordering_digest: object
    fiber_keys: object
    exact_fiber_membership: object
    score_closure_residual: object
    identity_schema_version: str
    identity_binding: Mapping[str, Any]
    identity_binding_digest: object
    quotient_digest: object
    quotient_void: object
    future_quantity_descriptor: object
    weights_descriptor: object
    future_quantity_digest: object
    future_residual: object
    certificate_digest: object
    void: object = None

    def as_dict(self) -> dict[str, Any]:
        return _certificate_payload(self, include_digest=True)


def _encode(value: Any) -> Any:
    """Convert record values to JSON-native values without changing their numerical content."""
    if isinstance(value, ScoreFiberVoid):
        return value.as_dict()
    if isinstance(value, Void):
        return {"__void__": value.reason, "detail": _encode(value.detail)}
    if isinstance(value, FiberResidual):
        return _fiber_residual_dict(value)
    if isinstance(value, np.ndarray):
        return value.tolist()
    if isinstance(value, np.generic):
        return value.item()
    if isinstance(value, Mapping):
        return {str(key): _encode(item) for key, item in value.items()}
    if isinstance(value, (tuple, list)):
        return [_encode(item) for item in value]
    return value


def _fiber_residual_dict(record: FiberResidual) -> dict[str, Any]:
    singleton = record.singleton_share
    if isinstance(singleton, float) and not np.isfinite(singleton):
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


def _quotient_payload(record: ScoreFiberQuotient, *, include_digest: bool) -> dict[str, Any]:
    payload = {
        "schema_version": int(record.schema_version),
        "state_digests": _encode(record.state_digests),
        "support_order": _encode(record.support_order),
        "processor_identity": _encode(record.processor_identity),
        "score_dtype": _encode(record.score_dtype),
        "score_shape": _encode(record.score_shape),
        "score_rows": _encode(record.score_rows),
        "support_score_ordering_digest": _encode(record.support_score_ordering_digest),
        "fiber_keys": _encode(record.fiber_keys),
        "exact_fiber_membership": _encode(record.exact_fiber_membership),
        "score_closure_residual": _encode(record.score_closure_residual),
        "identity_schema_version": record.identity_schema_version,
        "identity_binding": _encode(record.identity_binding),
        "identity_binding_digest": _encode(record.identity_binding_digest),
        "void": _encode(record.void),
    }
    if include_digest:
        payload["quotient_digest"] = _encode(record.quotient_digest)
    return payload


def _certificate_payload(record: ScoreFiberCertificate, *, include_digest: bool) -> dict[str, Any]:
    payload = {
        "schema_version": int(record.schema_version),
        "state_digests": _encode(record.state_digests),
        "support_order": _encode(record.support_order),
        "processor_identity": _encode(record.processor_identity),
        "score_dtype": _encode(record.score_dtype),
        "score_shape": _encode(record.score_shape),
        "score_rows": _encode(record.score_rows),
        "support_score_ordering_digest": _encode(record.support_score_ordering_digest),
        "fiber_keys": _encode(record.fiber_keys),
        "exact_fiber_membership": _encode(record.exact_fiber_membership),
        "score_closure_residual": _encode(record.score_closure_residual),
        "identity_schema_version": record.identity_schema_version,
        "identity_binding": _encode(record.identity_binding),
        "identity_binding_digest": _encode(record.identity_binding_digest),
        "quotient_digest": _encode(record.quotient_digest),
        "quotient_void": _encode(record.quotient_void),
        "future_quantity_descriptor": _encode(record.future_quantity_descriptor),
        "weights_descriptor": _encode(record.weights_descriptor),
        "future_quantity_digest": _encode(record.future_quantity_digest),
        "future_residual": _encode(record.future_residual),
        "void": _encode(record.void),
    }
    if include_digest:
        payload["certificate_digest"] = _encode(record.certificate_digest)
    return payload


def _refused_quotient(
    refusal: object,
    *,
    state_digests: Sequence[str] = (),
    identity_binding: Mapping[str, Any] | None = None,
) -> ScoreFiberQuotient:
    binding = {} if identity_binding is None else deepcopy(dict(identity_binding))
    return ScoreFiberQuotient(
        schema_version=SCORE_FIBER_QUOTIENT_SCHEMA_VERSION,
        state_digests=tuple(state_digests),
        support_order=refusal,
        processor_identity=refusal,
        score_dtype=refusal,
        score_shape=refusal,
        score_rows=refusal,
        support_score_ordering_digest=refusal,
        fiber_keys=refusal,
        exact_fiber_membership=refusal,
        score_closure_residual=refusal,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        identity_binding=binding,
        identity_binding_digest=refusal,
        quotient_digest=refusal,
        void=refusal,
    )


def _manifest(payload: Mapping[str, Any]) -> str:
    """The only canonical hash route used by this adapter."""
    return manifest_digest(payload)


def _validate_identity_binding(binding: Any) -> tuple[str | None, dict[str, Any]]:
    if not isinstance(binding, Mapping):
        return "invalid_identity_binding", {"expected": "mapping"}
    members = tuple(binding.keys())
    missing = [member for member in IDENTITY_MEMBERS if member not in binding]
    extra = [member for member in members if member not in IDENTITY_MEMBERS]
    if missing or extra:
        return "identity_member_set_mismatch", {"missing": missing, "extra": extra}
    for member in IDENTITY_MEMBERS:
        value = binding[member]
        if isinstance(value, str) and value.strip():                 # BOUND digest
            continue
        if (
            isinstance(value, Mapping)
            and set(value) == {"NA"}
            and isinstance(value["NA"], str)
            and value["NA"].strip()
        ):
            continue                                                # explicit typed NA
        return "invalid_identity_binding", {
            "member": member,
            "expected": "non-empty BOUND digest or {'NA': non-empty reason}",
        }
    try:
        _manifest({"identity_schema_version": IDENTITY_SCHEMA_VERSION, "identity": dict(binding)})
    except (TypeError, ValueError) as exc:
        return "manifest_unserializable", {"where": "identity_binding", "error": str(exc)}
    return None, {}


def _row_descriptor(row: np.ndarray, dtype: np.dtype) -> dict[str, Any]:
    packed = np.ascontiguousarray(row)
    return {
        "dtype": dtype.str,
        "shape": [int(value) for value in packed.shape],
        "order": "declared_support",
        "bytes": packed.tobytes(order="C").hex(),
    }


def _ordering_payload(
    *,
    state_digests: Sequence[str],
    support_order: Sequence[str],
    processor_identity: Mapping[str, Any],
    score_dtype: str,
    score_shape: Sequence[int],
    score_rows: Sequence[Mapping[str, Any]],
) -> dict[str, Any]:
    return {
        "state_digests": list(state_digests),
        "support_order": list(support_order),
        "processor_identity": deepcopy(dict(processor_identity)),
        "score_dtype": score_dtype,
        "score_shape": list(score_shape),
        "score_rows": deepcopy(list(score_rows)),
    }


def exact_score_quotient(
    centered_scores: np.ndarray,
    *,
    state_digests: Sequence[str],
    support_orders: Sequence[Sequence[str]],
    processor_identities: Sequence[Mapping[str, Any]],
    identity_bindings: Sequence[Mapping[str, Any]],
    identity_schema_versions: Sequence[str] | None = None,
) -> ScoreFiberQuotient:
    """Form the exact centered-score quotient after all load-bearing bindings agree.

    Every plural metadata argument is row-aligned with ``centered_scores``.  Requiring the repeated
    declarations makes cross-row support/policy/frame/branch drift observable instead of silently
    broadcasting the first row's identity.  A live quotient groups rows only by
    ``(dtype, shape, declared order, bytes)``; no floating tolerance or selector result is consulted.
    """
    scores = np.asarray(centered_scores)
    if scores.ndim != 2:
        return _refused_quotient(ScoreFiberVoid(
            "invalid_score_shape", {"shape": list(scores.shape), "expected": "(N, support)"}
        ))
    n, width = scores.shape
    if n == 0:
        return _refused_quotient(Void("empty_input", {"n": 0}))
    if scores.dtype.kind not in "fiu":
        return _refused_quotient(ScoreFiberVoid(
            "unsupported_score_dtype", {"dtype": scores.dtype.str}
        ))
    if not np.all(np.isfinite(scores)):
        return _refused_quotient(Void("non_finite_input", {"where": "centered_scores"}))

    digests = tuple(state_digests)
    if len(digests) != n:
        return _refused_quotient(ScoreFiberVoid(
            "state_count_mismatch", {"scores": int(n), "state_digests": len(digests)}
        ), state_digests=digests)
    if any(not isinstance(value, str) or not value.strip() for value in digests):
        return _refused_quotient(ScoreFiberVoid(
            "invalid_state_digest", {"expected": "non-empty canonical digest strings"}
        ), state_digests=digests)
    if len(set(digests)) != n:
        return _refused_quotient(ScoreFiberVoid(
            "duplicate_state_digest", {"n": int(n), "unique": len(set(digests))}
        ), state_digests=digests)

    supports = tuple(support_orders)
    if len(supports) != n:
        return _refused_quotient(ScoreFiberVoid(
            "support_count_mismatch", {"scores": int(n), "support_orders": len(supports)}
        ), state_digests=digests)
    normalized_supports: list[tuple[str, ...]] = []
    for row, support in enumerate(supports):
        try:
            normalized = tuple(support)
        except TypeError:
            return _refused_quotient(ScoreFiberVoid(
                "invalid_support_order", {"row": row, "expected": "ordered string sequence"}
            ), state_digests=digests)
        if (
            len(normalized) != width
            or any(not isinstance(member, str) or not member for member in normalized)
            or len(set(normalized)) != len(normalized)
        ):
            reason = "support_score_shape_mismatch" if len(normalized) != width else "invalid_support_order"
            return _refused_quotient(ScoreFiberVoid(reason, {
                "row": row, "support_width": len(normalized), "score_width": int(width)
            }), state_digests=digests)
        normalized_supports.append(normalized)
    if any(support != normalized_supports[0] for support in normalized_supports[1:]):
        return _refused_quotient(ScoreFiberVoid(
            "support_order_mismatch", {"reference": list(normalized_supports[0])}
        ), state_digests=digests)

    processors = tuple(processor_identities)
    if len(processors) != n:
        return _refused_quotient(ScoreFiberVoid(
            "processor_count_mismatch", {"scores": int(n), "processor_identities": len(processors)}
        ), state_digests=digests)
    normalized_processors: list[dict[str, Any]] = []
    processor_digests: list[str] = []
    for row, processor in enumerate(processors):
        if not isinstance(processor, Mapping) or not processor:
            return _refused_quotient(ScoreFiberVoid(
                "invalid_processor_identity", {"row": row, "expected": "non-empty mapping"}
            ), state_digests=digests)
        normalized = deepcopy(dict(processor))
        try:
            digest = _manifest({"processor_identity": normalized})
        except (TypeError, ValueError) as exc:
            return _refused_quotient(ScoreFiberVoid(
                "manifest_unserializable", {"where": "processor_identity", "row": row, "error": str(exc)}
            ), state_digests=digests)
        normalized_processors.append(normalized)
        processor_digests.append(digest)
    if any(digest != processor_digests[0] for digest in processor_digests[1:]):
        return _refused_quotient(ScoreFiberVoid(
            "processor_identity_mismatch", {"reference_digest": processor_digests[0]}
        ), state_digests=digests)

    bindings = tuple(identity_bindings)
    if len(bindings) != n:
        return _refused_quotient(ScoreFiberVoid(
            "identity_count_mismatch", {"scores": int(n), "identity_bindings": len(bindings)}
        ), state_digests=digests)
    versions = (
        tuple(identity_schema_versions)
        if identity_schema_versions is not None
        else (IDENTITY_SCHEMA_VERSION,) * n
    )
    if len(versions) != n or any(version != IDENTITY_SCHEMA_VERSION for version in versions):
        return _refused_quotient(ScoreFiberVoid(
            "identity_schema_mismatch",
            {"expected": IDENTITY_SCHEMA_VERSION, "received": list(versions)},
        ), state_digests=digests)

    normalized_bindings: list[dict[str, Any]] = []
    binding_digests: list[str] = []
    for row, binding in enumerate(bindings):
        reason, detail = _validate_identity_binding(binding)
        if reason is not None:
            detail = dict(detail)
            detail["row"] = row
            return _refused_quotient(
                ScoreFiberVoid(reason, detail), state_digests=digests
            )
        normalized = deepcopy(dict(binding))
        digest = _manifest({
            "identity_schema_version": IDENTITY_SCHEMA_VERSION,
            "identity": normalized,
        })
        normalized_bindings.append(normalized)
        binding_digests.append(digest)
    if any(digest != binding_digests[0] for digest in binding_digests[1:]):
        changed = [
            member
            for member in IDENTITY_MEMBERS
            if any(binding[member] != normalized_bindings[0][member]
                   for binding in normalized_bindings[1:])
        ]
        return _refused_quotient(ScoreFiberVoid(
            "identity_binding_mismatch", {"members": changed}
        ), state_digests=digests, identity_binding=normalized_bindings[0])

    score_rows = tuple(_row_descriptor(scores[row], scores.dtype) for row in range(n))
    groups: dict[tuple[Any, ...], list[str]] = {}
    row_keys: list[int] = []
    group_index: dict[tuple[Any, ...], int] = {}
    for state_digest, descriptor in zip(digests, score_rows):
        exact_key = (
            descriptor["dtype"],
            tuple(descriptor["shape"]),
            descriptor["order"],
            descriptor["bytes"],
        )
        if exact_key not in group_index:
            group_index[exact_key] = len(group_index)
            groups[exact_key] = []
        groups[exact_key].append(state_digest)
        row_keys.append(group_index[exact_key])

    membership = tuple(tuple(group) for group in groups.values())
    support_order = normalized_supports[0]
    processor_identity = normalized_processors[0]
    identity_binding = normalized_bindings[0]
    score_shape = (int(n), int(width))
    ordering_digest = _manifest(_ordering_payload(
        state_digests=digests,
        support_order=support_order,
        processor_identity=processor_identity,
        score_dtype=scores.dtype.str,
        score_shape=score_shape,
        score_rows=score_rows,
    ))
    quotient = ScoreFiberQuotient(
        schema_version=SCORE_FIBER_QUOTIENT_SCHEMA_VERSION,
        state_digests=digests,
        support_order=support_order,
        processor_identity=processor_identity,
        score_dtype=scores.dtype.str,
        score_shape=score_shape,
        score_rows=score_rows,
        support_score_ordering_digest=ordering_digest,
        fiber_keys=tuple(row_keys),
        exact_fiber_membership=membership,
        score_closure_residual=0.0,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        identity_binding=identity_binding,
        identity_binding_digest=binding_digests[0],
        quotient_digest="",
        void=None,
    )
    digest = _manifest(_quotient_payload(quotient, include_digest=False))
    return ScoreFiberQuotient(**{**quotient.__dict__, "quotient_digest": digest})


def _future_descriptor(future: np.ndarray) -> dict[str, Any]:
    packed = np.ascontiguousarray(future)
    return {
        "dtype": future.dtype.str,
        "shape": [int(value) for value in future.shape],
        "order": "row_major",
        "bytes": packed.tobytes(order="C").hex(),
    }


def _weights_descriptor(weights: np.ndarray | None, n: int) -> tuple[object, np.ndarray | None]:
    """Freeze the exact population-law input that :func:`fiber_residual` will replay."""
    if weights is None:
        return {"kind": "implicit_unit", "n": int(n)}, None
    try:
        array = np.asarray(weights)
    except (TypeError, ValueError) as exc:
        refusal = ScoreFiberVoid("invalid_weights", {"error": str(exc)})
        return refusal, None
    if array.dtype.kind not in "fiu":
        refusal = ScoreFiberVoid("invalid_weights", {
            "dtype": array.dtype.str, "expected": "numeric weights",
        })
        return refusal, None
    if array.size != n:
        refusal = ScoreFiberVoid("invalid_weights", {
            "weights": int(array.size), "states": int(n),
        })
        return refusal, None
    packed = np.ascontiguousarray(array)
    return {
        "kind": "explicit",
        "dtype": array.dtype.str,
        "shape": [int(value) for value in array.shape],
        "order": "row_major",
        "bytes": packed.tobytes(order="C").hex(),
    }, array


def future_fiber_residual(
    quotient: ScoreFiberQuotient,
    future: np.ndarray,
    *,
    weights: np.ndarray | None = None,
) -> ScoreFiberCertificate:
    """Evaluate a declared future quantity on an exact score quotient.

    The decomposition is delegated verbatim to :func:`fiber_residual`; this adapter only supplies
    the already-certified exact fiber keys and binds the resulting record to the quotient.
    """
    if quotient.void is not None:
        return _certificate_from_parts(
            quotient,
            future_quantity_descriptor=quotient.void,
            weights_descriptor=quotient.void,
            future_quantity_digest=quotient.void,
            future_result=quotient.void,
            void=quotient.void,
        )

    F = np.asarray(future)
    if F.ndim not in (1, 2) or (F.ndim == 2 and F.shape[1] == 0):
        refusal = ScoreFiberVoid(
            "invalid_future_shape", {"shape": list(F.shape), "expected": "(N,) or (N,m)"}
        )
        return _certificate_from_parts(
            quotient,
            future_quantity_descriptor=refusal,
            weights_descriptor=refusal,
            future_quantity_digest=refusal,
            future_result=refusal,
            void=refusal,
        )
    if F.dtype.kind not in "fiu":
        refusal = ScoreFiberVoid("unsupported_future_dtype", {"dtype": F.dtype.str})
        return _certificate_from_parts(
            quotient,
            future_quantity_descriptor=refusal,
            weights_descriptor=refusal,
            future_quantity_digest=refusal,
            future_result=refusal,
            void=refusal,
        )
    if F.shape[0] != len(quotient.state_digests):
        refusal = ScoreFiberVoid("future_row_mismatch", {
            "states": len(quotient.state_digests), "future": int(F.shape[0])
        })
        return _certificate_from_parts(
            quotient,
            future_quantity_descriptor=refusal,
            weights_descriptor=refusal,
            future_quantity_digest=refusal,
            future_result=refusal,
            void=refusal,
        )
    future_descriptor = _future_descriptor(F)
    future_digest = _manifest({"future_quantity": future_descriptor})
    weights_descriptor, replay_weights = _weights_descriptor(
        weights, len(quotient.state_digests)
    )
    if isinstance(weights_descriptor, ScoreFiberVoid):
        return _certificate_from_parts(
            quotient,
            future_quantity_descriptor=future_descriptor,
            weights_descriptor=weights_descriptor,
            future_quantity_digest=future_digest,
            future_result=weights_descriptor,
            void=weights_descriptor,
        )
    try:
        result = fiber_residual(
            np.asarray(quotient.fiber_keys, dtype=np.int64),
            F,
            binning=None,
            weights=replay_weights,
        )
    except ValueError as exc:
        refusal = ScoreFiberVoid("invalid_weights", {"error": str(exc)})
        return _certificate_from_parts(
            quotient,
            future_quantity_descriptor=future_descriptor,
            weights_descriptor=weights_descriptor,
            future_quantity_digest=future_digest,
            future_result=refusal,
            void=refusal,
        )
    for field_name in ("fiber_sizes", "within", "between", "total", "residual_share",
                       "max_within_fiber_spread"):
        value = getattr(result, field_name)
        if isinstance(value, np.ndarray):
            value.setflags(write=False)
    return _certificate_from_parts(
        quotient,
        future_quantity_descriptor=future_descriptor,
        weights_descriptor=weights_descriptor,
        future_quantity_digest=future_digest,
        future_result=result,
        void=result.void,
    )


def _certificate_from_parts(
    quotient: ScoreFiberQuotient,
    *,
    future_quantity_descriptor: object,
    weights_descriptor: object,
    future_quantity_digest: object,
    future_result: object,
    void: object,
) -> ScoreFiberCertificate:
    certificate = ScoreFiberCertificate(
        schema_version=SCORE_FIBER_CERTIFICATE_SCHEMA_VERSION,
        state_digests=quotient.state_digests,
        support_order=quotient.support_order,
        processor_identity=quotient.processor_identity,
        score_dtype=quotient.score_dtype,
        score_shape=quotient.score_shape,
        score_rows=quotient.score_rows,
        support_score_ordering_digest=quotient.support_score_ordering_digest,
        fiber_keys=quotient.fiber_keys,
        exact_fiber_membership=quotient.exact_fiber_membership,
        score_closure_residual=quotient.score_closure_residual,
        identity_schema_version=quotient.identity_schema_version,
        identity_binding=quotient.identity_binding,
        identity_binding_digest=quotient.identity_binding_digest,
        quotient_digest=quotient.quotient_digest,
        quotient_void=quotient.void,
        future_quantity_descriptor=future_quantity_descriptor,
        weights_descriptor=weights_descriptor,
        future_quantity_digest=future_quantity_digest,
        future_residual=future_result,
        certificate_digest="",
        void=void,
    )
    digest = _manifest(_certificate_payload(certificate, include_digest=False))
    return ScoreFiberCertificate(**{**certificate.__dict__, "certificate_digest": digest})


def score_state_fiber_certificate(
    centered_scores: np.ndarray,
    future: np.ndarray,
    *,
    state_digests: Sequence[str],
    support_orders: Sequence[Sequence[str]],
    processor_identities: Sequence[Mapping[str, Any]],
    identity_bindings: Sequence[Mapping[str, Any]],
    identity_schema_versions: Sequence[str] | None = None,
    weights: np.ndarray | None = None,
) -> ScoreFiberCertificate:
    """Convenience composition of the exact quotient and the distinct future-fiber test."""
    quotient = exact_score_quotient(
        centered_scores,
        state_digests=state_digests,
        support_orders=support_orders,
        processor_identities=processor_identities,
        identity_bindings=identity_bindings,
        identity_schema_versions=identity_schema_versions,
    )
    return future_fiber_residual(quotient, future, weights=weights)


def _mapping_quotient_payload(record: Mapping[str, Any]) -> dict[str, Any]:
    fields = (
        "schema_version", "state_digests", "support_order", "processor_identity", "score_dtype",
        "score_shape", "score_rows", "support_score_ordering_digest", "fiber_keys",
        "exact_fiber_membership", "score_closure_residual", "identity_schema_version",
        "identity_binding", "identity_binding_digest", "void",
    )
    return {field: deepcopy(record.get(field)) for field in fields}


def _certificate_quotient_record(record: Mapping[str, Any]) -> dict[str, Any]:
    """Recover the frozen quotient-v1 wire embedded in a certificate-v2 mapping."""
    quotient = _mapping_quotient_payload(record)
    quotient["schema_version"] = SCORE_FIBER_QUOTIENT_SCHEMA_VERSION
    quotient["void"] = deepcopy(record.get("quotient_void"))
    quotient["quotient_digest"] = deepcopy(record.get("quotient_digest"))
    return quotient


def _validate_score_fiber_quotient_record(record: Mapping[str, Any]) -> tuple[str, ...]:
    """Validate the exact quotient portion shared by quotient and future certificates."""
    errors: list[str] = []

    if record.get("schema_version") != SCORE_FIBER_QUOTIENT_SCHEMA_VERSION:
        errors.append("SCHEMA_VERSION")
    if record.get("void") is not None:
        errors.append("QUOTIENT_VOID")
    if record.get("identity_schema_version") != IDENTITY_SCHEMA_VERSION:
        errors.append("IDENTITY_SCHEMA_VERSION")
    identity = record.get("identity_binding")
    reason, _detail = _validate_identity_binding(identity)
    if reason is not None:
        errors.append("IDENTITY_BINDING")
    else:
        expected_identity_digest = _manifest({
            "identity_schema_version": IDENTITY_SCHEMA_VERSION,
            "identity": dict(identity),
        })
        if record.get("identity_binding_digest") != expected_identity_digest:
            errors.append("IDENTITY_DIGEST")

    # Replay the producer's structural schema before trusting a coherently resealed mapping.  Digest
    # agreement alone is not evidence that the stored fields could have come from
    # ``exact_score_quotient``.
    states = record.get("state_digests")
    states_valid = (
        isinstance(states, list)
        and bool(states)
        and all(isinstance(state, str) and state.strip() for state in states)
    )
    if not states_valid or len(set(states)) != len(states):
        errors.append("STATE_DIGESTS")
        states_valid = False

    score_shape = record.get("score_shape")
    shape_valid = (
        isinstance(score_shape, list)
        and len(score_shape) == 2
        and all(isinstance(value, int) and not isinstance(value, bool) for value in score_shape)
        and score_shape[0] > 0
        and score_shape[1] >= 0
    )
    if not shape_valid or (states_valid and score_shape[0] != len(states)):
        errors.append("SCORE_SHAPE")
        shape_valid = False
    n_rows = score_shape[0] if shape_valid else 0
    width = score_shape[1] if shape_valid else 0

    score_dtype = record.get("score_dtype")
    dtype = None
    if isinstance(score_dtype, str):
        try:
            candidate_dtype = np.dtype(score_dtype)
            if candidate_dtype.str == score_dtype and candidate_dtype.kind in "fiu":
                dtype = candidate_dtype
        except TypeError:
            pass
    if dtype is None:
        errors.append("SCORE_DTYPE")

    support_order = record.get("support_order")
    support_valid = (
        isinstance(support_order, list)
        and all(isinstance(member, str) and bool(member) for member in support_order)
        and len(set(support_order)) == len(support_order)
        and (not shape_valid or len(support_order) == width)
    )
    if not support_valid:
        errors.append("SUPPORT_ORDER")

    processor_identity = record.get("processor_identity")
    processor_valid = isinstance(processor_identity, Mapping) and bool(processor_identity)
    if processor_valid:
        try:
            _manifest({"processor_identity": dict(processor_identity)})
        except (TypeError, ValueError, OverflowError):
            processor_valid = False
    if not processor_valid:
        errors.append("PROCESSOR_IDENTITY")

    score_rows = record.get("score_rows")
    rows_valid = (
        isinstance(score_rows, list)
        and shape_valid
        and len(score_rows) == n_rows
    )
    if not rows_valid:
        errors.append("SCORE_ROWS")
    else:
        descriptor_fields = {"dtype", "shape", "order", "bytes"}
        for row in score_rows:
            descriptor_valid = isinstance(row, Mapping) and set(row) == descriptor_fields
            raw_bytes = None
            if descriptor_valid:
                row_shape = row["shape"]
                descriptor_valid = (
                    row["dtype"] == score_dtype
                    and isinstance(row_shape, list)
                    and row_shape == [width]
                    and all(isinstance(value, int) and not isinstance(value, bool) for value in row_shape)
                    and row["order"] == "declared_support"
                    and isinstance(row["bytes"], str)
                )
            if descriptor_valid:
                try:
                    raw_bytes = bytes.fromhex(row["bytes"])
                    descriptor_valid = (
                        raw_bytes.hex() == row["bytes"]
                        and dtype is not None
                        and len(raw_bytes) == width * dtype.itemsize
                        and bool(np.all(np.isfinite(np.frombuffer(raw_bytes, dtype=dtype))))
                    )
                except (TypeError, ValueError):
                    descriptor_valid = False
            if not descriptor_valid:
                errors.append("SCORE_ROW_DESCRIPTOR")
                rows_valid = False
                break

    fiber_keys = record.get("fiber_keys")
    fiber_keys_valid = (
        isinstance(fiber_keys, list)
        and shape_valid
        and len(fiber_keys) == n_rows
        and all(isinstance(key, int) and not isinstance(key, bool) and key >= 0 for key in fiber_keys)
    )
    if not fiber_keys_valid:
        errors.append("FIBER_KEYS")

    membership = record.get("exact_fiber_membership")
    membership_valid = (
        isinstance(membership, list)
        and all(
            isinstance(group, list)
            and all(isinstance(state, str) and state.strip() for state in group)
            for group in membership
        )
    )
    if not membership_valid:
        errors.append("EXACT_MEMBERSHIP")

    expected_membership: list[list[str]] = []
    expected_keys: list[int] = []
    can_reconstruct = states_valid and rows_valid and shape_valid
    if can_reconstruct:
        group_index: dict[tuple[Any, ...], int] = {}
        for state, row in zip(states, score_rows):
            exact_key = (
                row["dtype"], tuple(row["shape"]), row["order"], row["bytes"]
            )
            if exact_key not in group_index:
                group_index[exact_key] = len(group_index)
                expected_membership.append([])
            key = group_index[exact_key]
            expected_keys.append(key)
            expected_membership[key].append(state)
        if membership != expected_membership:
            errors.append("EXACT_MEMBERSHIP")
        if fiber_keys != expected_keys:
            errors.append("FIBER_KEY_MEMBERSHIP")

    score_closure = record.get("score_closure_residual")
    if (
        isinstance(score_closure, bool)
        or not isinstance(score_closure, (int, float, np.integer, np.floating))
        or not bool(np.isfinite(score_closure))
        or float(score_closure) != 0.0
    ):
        errors.append("SCORE_CLOSURE")

    try:
        ordering_payload = _ordering_payload(
            state_digests=states,
            support_order=record.get("support_order", []),
            processor_identity=record.get("processor_identity", {}),
            score_dtype=record.get("score_dtype"),
            score_shape=record.get("score_shape", []),
            score_rows=score_rows,
        )
        expected_ordering_digest = _manifest(ordering_payload)
        if record.get("support_score_ordering_digest") != expected_ordering_digest:
            errors.append("SUPPORT_SCORE_ORDERING_DIGEST")
    except (TypeError, ValueError, OverflowError):
        errors.append("SUPPORT_SCORE_ORDERING")

    try:
        quotient_payload = _mapping_quotient_payload(record)
        expected_quotient_digest = _manifest(quotient_payload)
        if record.get("quotient_digest") != expected_quotient_digest:
            errors.append("QUOTIENT_DIGEST")
    except (TypeError, ValueError, OverflowError):
        errors.append("QUOTIENT_SERIALIZATION")

    return tuple(dict.fromkeys(errors))


def validate_score_fiber_quotient(
    quotient: ScoreFiberQuotient | Mapping[str, Any],
) -> tuple[str, ...]:
    """Return deterministic integrity error codes for a serialized/live exact quotient.

    The validator independently rebuilds first-seen exact score classes from the stored
    ``(dtype, shape, declared-support-order, bytes)`` descriptors and checks both parent membership
    and canonical digests.  It has no future quantity and emits no sufficiency verdict.
    """
    record = (
        quotient.as_dict()
        if isinstance(quotient, ScoreFiberQuotient)
        else deepcopy(dict(quotient))
    )
    return _validate_score_fiber_quotient_record(record)


_CERTIFICATE_FIELDS = frozenset({
    "schema_version",
    "state_digests",
    "support_order",
    "processor_identity",
    "score_dtype",
    "score_shape",
    "score_rows",
    "support_score_ordering_digest",
    "fiber_keys",
    "exact_fiber_membership",
    "score_closure_residual",
    "identity_schema_version",
    "identity_binding",
    "identity_binding_digest",
    "quotient_digest",
    "quotient_void",
    "future_quantity_descriptor",
    "weights_descriptor",
    "future_quantity_digest",
    "future_residual",
    "certificate_digest",
    "void",
})


def _descriptor_array(
    descriptor: Any,
    *,
    expected_n: int,
    future: bool,
) -> np.ndarray | None:
    expected_fields = {"dtype", "shape", "order", "bytes"}
    if not isinstance(descriptor, Mapping) or set(descriptor) != expected_fields:
        return None
    dtype_text = descriptor.get("dtype")
    try:
        dtype = np.dtype(dtype_text) if isinstance(dtype_text, str) else None
    except TypeError:
        dtype = None
    if dtype is None or dtype.str != dtype_text or dtype.kind not in "fiu":
        return None
    shape = descriptor.get("shape")
    if not isinstance(shape, list) or any(
        not isinstance(value, int) or isinstance(value, bool) or value < 0 for value in shape
    ):
        return None
    if future:
        if len(shape) not in (1, 2) or not shape or shape[0] != expected_n:
            return None
        if len(shape) == 2 and shape[1] == 0:
            return None
    else:
        size = 1
        for value in shape:
            size *= value
        if size != expected_n:
            return None
    if descriptor.get("order") != "row_major":
        return None
    byte_text = descriptor.get("bytes")
    if not isinstance(byte_text, str):
        return None
    try:
        raw = bytes.fromhex(byte_text)
    except ValueError:
        return None
    size = 1
    for value in shape:
        size *= value
    if raw.hex() != byte_text or len(raw) != size * dtype.itemsize:
        return None
    try:
        return np.frombuffer(raw, dtype=dtype).reshape(tuple(shape), order="C")
    except ValueError:
        return None


def _replay_weights(descriptor: Any, *, expected_n: int) -> tuple[bool, np.ndarray | None]:
    if not isinstance(descriptor, Mapping):
        return False, None
    if set(descriptor) == {"kind", "n"}:
        n = descriptor.get("n")
        valid = (
            descriptor.get("kind") == "implicit_unit"
            and isinstance(n, int)
            and not isinstance(n, bool)
            and n == expected_n
        )
        return valid, None
    if descriptor.get("kind") != "explicit" or set(descriptor) != {
        "kind", "dtype", "shape", "order", "bytes",
    }:
        return False, None
    array = _descriptor_array(
        {key: descriptor[key] for key in ("dtype", "shape", "order", "bytes")},
        expected_n=expected_n,
        future=False,
    )
    return array is not None, array


def _canonically_equal(left: Any, right: Any) -> bool:
    try:
        return _manifest({"value": left}) == _manifest({"value": right})
    except (TypeError, ValueError, OverflowError):
        return False


def validate_score_fiber_certificate(
    certificate: ScoreFiberCertificate | Mapping[str, Any],
) -> tuple[str, ...]:
    """Return deterministic integrity error codes for a serialized/live certificate.

    This validates binding, exact membership, and canonical digests.  It does not threshold the
    future residual and therefore cannot turn a finite-plant result into a sufficiency verdict.
    """
    record = (
        certificate.as_dict()
        if isinstance(certificate, ScoreFiberCertificate)
        else deepcopy(dict(certificate))
    )
    errors: list[str] = []
    if set(record) != _CERTIFICATE_FIELDS:
        errors.append("CERTIFICATE_FIELDS")
    if record.get("schema_version") != SCORE_FIBER_CERTIFICATE_SCHEMA_VERSION:
        errors.append("SCHEMA_VERSION")

    quotient_record = _certificate_quotient_record(record)
    quotient_errors = _validate_score_fiber_quotient_record(quotient_record)
    errors.extend(quotient_errors)

    # The future branch is independently replayable whenever the embedded quotient is live.  Its
    # typed VOID never enters the quotient-v1 payload or quotient digest.
    if record.get("quotient_void") is None:
        states = record.get("state_digests")
        expected_n = len(states) if isinstance(states, list) else -1
        future_descriptor = record.get("future_quantity_descriptor")
        future = _descriptor_array(
            future_descriptor, expected_n=expected_n, future=True
        )
        if future is None:
            errors.append("FUTURE_DESCRIPTOR")
        else:
            try:
                expected_future_digest = _manifest({
                    "future_quantity": deepcopy(dict(future_descriptor)),
                })
                if record.get("future_quantity_digest") != expected_future_digest:
                    errors.append("FUTURE_DIGEST")
            except (TypeError, ValueError, OverflowError):
                errors.append("FUTURE_DIGEST")

        weights_valid, weights = _replay_weights(
            record.get("weights_descriptor"), expected_n=expected_n
        )
        if not weights_valid:
            errors.append("WEIGHTS_DESCRIPTOR")

        fiber_keys = record.get("fiber_keys")
        keys_valid = (
            isinstance(fiber_keys, list)
            and len(fiber_keys) == expected_n
            and all(
                isinstance(key, int) and not isinstance(key, bool) and key >= 0
                for key in fiber_keys
            )
        )
        if future is not None and weights_valid and keys_valid:
            try:
                expected_residual = fiber_residual(
                    np.asarray(fiber_keys, dtype=np.int64),
                    future,
                    binning=None,
                    weights=weights,
                )
                expected_residual_payload = _fiber_residual_dict(expected_residual)
                if not _canonically_equal(
                    record.get("future_residual"), expected_residual_payload
                ):
                    errors.append("FUTURE_RESIDUAL")
                if not _canonically_equal(record.get("void"), _encode(expected_residual.void)):
                    errors.append("FUTURE_VOID")
            except (TypeError, ValueError, OverflowError):
                errors.append("FUTURE_REPLAY")

    try:
        certificate_payload = deepcopy(record)
        certificate_digest = certificate_payload.pop("certificate_digest", None)
        expected_certificate_digest = _manifest(certificate_payload)
        if certificate_digest != expected_certificate_digest:
            errors.append("CERTIFICATE_DIGEST")
    except (TypeError, ValueError):
        errors.append("CERTIFICATE_SERIALIZATION")

    # Stable order with no duplicate diagnostics.
    return tuple(dict.fromkeys(errors))

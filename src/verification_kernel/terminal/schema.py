"""Shared value/identity primitives for deterministic terminal-mechanics certificates.

The terminal adapters are pure-array readers.  They reuse the FM.767 member universe from
``identity.record`` and the canonical JSON hash from ``protocol.manifest``; this module deliberately
does not define a second identity family or serializer.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import math
from typing import Any, Mapping

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..protocol.manifest import manifest_digest

__all__ = [
    "TERMINAL_SCHEMA_VERSION",
    "TerminalRefusal",
    "array_descriptor",
    "canonical_identity_binding",
    "encode_terminal",
    "decode_terminal",
    "identity_binding_digest",
    "identity_binding_issues",
    "manifest_payload",
    "payload_digest",
]


TERMINAL_SCHEMA_VERSION = 1

_TERMINAL_REFUSAL_REASONS = frozenset({
    "schema_version_mismatch",
    "identity_schema_mismatch",
    "identity_member_set_mismatch",
    "invalid_identity_binding",
    "identity_binding_mismatch",
    "manifest_unserializable",
    "array_contract_mismatch",
    "non_finite_input",
    "state_equation_mismatch",
    "active_mask_mismatch",
    "atom_roster_mismatch",
    "member_order_mismatch",
    "descriptor_mismatch",
    "upstream_refusal",
})


@dataclass(frozen=True)
class TerminalRefusal:
    """Typed refusal for terminal binding/schema failures.

    Numerical degeneracies in the later quotient stage continue to use ``sufficiency.Void``.  This
    sibling type is for failures that prevent a terminal certificate from having a numerical value.
    """

    reason: str
    detail: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        if self.reason not in _TERMINAL_REFUSAL_REASONS:
            raise ValueError(
                f"TerminalRefusal: unknown reason {self.reason!r} "
                "(the reason vocabulary is part of the schema)"
            )

    def __bool__(self) -> bool:
        return False

    def __repr__(self) -> str:
        if not self.detail:
            return f"TERMINAL_REFUSAL({self.reason})"
        bits = ", ".join(f"{key}={value!r}" for key, value in sorted(self.detail.items()))
        return f"TERMINAL_REFUSAL({self.reason}; {bits})"

    __str__ = __repr__

    def _no_arith(self, *_args, **_kwargs):
        raise TypeError(f"arithmetic on {self!r}: this certificate has no numerical value")

    __add__ = __radd__ = __sub__ = __rsub__ = _no_arith
    __mul__ = __rmul__ = __truediv__ = __rtruediv__ = __float__ = _no_arith

    def as_dict(self) -> dict[str, Any]:
        return {"__terminal_refusal__": self.reason, "detail": encode_terminal(self.detail)}


def encode_terminal(value: Any) -> Any:
    """Convert terminal records to strict JSON-native values without rounding fp64 data."""
    if isinstance(value, TerminalRefusal):
        return value.as_dict()
    if isinstance(value, np.ndarray):
        return value.tolist()
    if isinstance(value, np.generic):
        return value.item()
    if isinstance(value, Mapping):
        if any(not isinstance(key, str) for key in value):
            raise ValueError("terminal JSON mapping keys must be strings")
        return {key: encode_terminal(item) for key, item in value.items()}
    if isinstance(value, (tuple, list)):
        return [encode_terminal(item) for item in value]
    return value


def decode_terminal(value: Any) -> Any:
    """Inverse of :func:`encode_terminal` for tagged terminal refusals."""
    if type(value) is dict:
        if "__terminal_refusal__" in value:
            if set(value) != {"__terminal_refusal__", "detail"}:
                raise ValueError("terminal refusal tag has missing or extra fields")
            if type(value["__terminal_refusal__"]) is not str or type(value["detail"]) is not dict:
                raise ValueError("terminal refusal tag requires built-in string reason and dict detail")
            detail = decode_terminal(value["detail"])
            if type(detail) is not dict:
                raise ValueError("terminal refusal detail must decode to a built-in dict")
            return TerminalRefusal(value["__terminal_refusal__"], detail)
        if any(type(key) is not str for key in value):
            raise ValueError("terminal JSON mapping keys must be strings")
        return {key: decode_terminal(item) for key, item in value.items()}
    if type(value) is list:
        return [decode_terminal(item) for item in value]
    return value


def array_descriptor(value: Any) -> dict[str, Any]:
    """Return the byte/dtype/shape/order descriptor used by every exact terminal object."""
    array = np.asarray(value)
    contiguous = np.ascontiguousarray(array)
    return {
        "dtype": contiguous.dtype.str,
        "shape": [int(size) for size in contiguous.shape],
        "order": "C",
        "bytes_hex": contiguous.tobytes(order="C").hex(),
    }


def _manifest_value(value: Any) -> Any:
    """Make a payload canonical-JSON compatible while preserving array bytes and dtype."""
    if isinstance(value, np.ndarray):
        if value.dtype.hasobject or value.dtype.fields is not None:
            raise ValueError("terminal manifest arrays require primitive non-object dtypes")
        if value.dtype.kind in "fc" and not np.all(np.isfinite(value)):
            raise ValueError("terminal manifest arrays must be finite")
        return {"__array__": array_descriptor(value)}
    if isinstance(value, np.generic):
        value = value.item()
    if isinstance(value, float) and not math.isfinite(value):
        raise ValueError("terminal manifest scalars must be finite")
    if isinstance(value, Mapping):
        if any(not isinstance(key, str) for key in value):
            raise ValueError("terminal manifest mapping keys must be strings")
        return {key: _manifest_value(item) for key, item in value.items()}
    if isinstance(value, (tuple, list)):
        return [_manifest_value(item) for item in value]
    return value


def manifest_payload(payload: Any) -> Any:
    """Return the dtype/shape/bytes-preserving JSON form hashed by :func:`payload_digest`."""
    return _manifest_value(payload)


def payload_digest(payload: Any) -> str:
    """Hash one typed payload through the repository's canonical manifest digest."""
    return manifest_digest({"terminal_payload": _manifest_value(payload)})


def _typed_na(value: Any) -> dict[str, str] | None:
    if (
        isinstance(value, Mapping)
        and set(value) == {"NA"}
        and isinstance(value["NA"], str)
        and value["NA"].strip()
    ):
        return {"NA": value["NA"].strip()}
    return None


def canonical_identity_binding(payloads: Mapping[str, Any]) -> dict[str, Any]:
    """Bind all nine FM.767 members, preserving explicit typed NA values."""
    if not isinstance(payloads, Mapping):
        raise ValueError("identity payloads must be a mapping")
    missing = [member for member in IDENTITY_MEMBERS if member not in payloads]
    extra = [member for member in payloads if member not in IDENTITY_MEMBERS]
    if missing or extra:
        raise ValueError(f"identity payload member mismatch: missing={missing}, extra={extra}")
    binding: dict[str, Any] = {}
    for member in IDENTITY_MEMBERS:
        payload = payloads[member]
        na = _typed_na(payload)
        if na is not None:
            binding[member] = na
        else:
            binding[member] = payload_digest({"member": member, "value": payload})
    return binding


def identity_binding_digest(binding: Mapping[str, Any]) -> str:
    """Digest a nine-member identity binding in authoritative member order."""
    ordered = {member: binding[member] for member in IDENTITY_MEMBERS}
    return manifest_digest({"identity_schema_version": IDENTITY_SCHEMA_VERSION, "identity": ordered})


def identity_binding_issues(
    binding: Any,
    *,
    expected: Mapping[str, Any] | None = None,
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION,
) -> tuple[str, ...]:
    """Return machine-readable identity failures; an empty tuple is a live binding."""
    issues: list[str] = []
    if identity_schema_version != IDENTITY_SCHEMA_VERSION:
        issues.append("identity_schema_mismatch")
    if not isinstance(binding, Mapping):
        return tuple(issues + ["invalid_identity_binding"])
    missing = [member for member in IDENTITY_MEMBERS if member not in binding]
    extra = [member for member in binding if member not in IDENTITY_MEMBERS]
    if missing or extra:
        issues.append("identity_member_set_mismatch")
    for member in IDENTITY_MEMBERS:
        if member not in binding:
            continue
        value = binding[member]
        if isinstance(value, str) and value.strip():
            continue
        if _typed_na(value) is not None:
            continue
        issues.append("invalid_identity_binding")
        break
    if expected is not None and dict(binding) != dict(expected):
        issues.append("identity_binding_mismatch")
    return tuple(dict.fromkeys(issues))

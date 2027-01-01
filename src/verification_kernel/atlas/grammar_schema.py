"""Strict schema for the constructed-transformer operator-grammar ``FP-11 -> T0`` class lift (P10-A).

This module owns the frozen P10-A wire surface: the additive extension-v-``T0`` record, the seven-component
operator plant record type, the >=2-block stack member and the degenerate-grammar (embedded FP-11) member
record types, the accepted-FP-11-parent pins, the all-nine FM.767 identity (committee typed-NA for the
operator grammar, grammar STATE excluded), and typed schema refusals.  Routine P10-A paths never construct,
compile, load, or validate a live FP-10/FP-11 owner: the accepted FP-11 parent is consumed by pins only
(Run Queue section 28.5 / 28.6).

Record dataclasses are frozen, field- and order-strict, strict-JSON round-trippable, C-order float64 with
canonical positive-zero bytes, and identity-bound in the canonical nine-member order.  The plant GENERATORS
and the operator math live in ``grammar_plants`` / ``grammar_operator``; this module is types + pins +
identity only.  All digests use :func:`protocol.manifest.manifest_digest`.
"""
from __future__ import annotations

import math

from dataclasses import dataclass, field, fields, replace
from typing import Any, Mapping

import numpy as np

from ..identity.record import IDENTITY_MEMBERS, IDENTITY_SCHEMA_VERSION
from ..policy.schema import (
    _freeze_json,
    _thaw_json,
    strict_json_snapshot,
    type_exact_equal,
)
from ..protocol.manifest import HASH_RE, manifest_digest
from ..terminal.schema import (
    array_descriptor,
    canonical_identity_binding,
    identity_binding_digest,
    identity_binding_issues,
)


# --------------------------------------------------------------------------- schema versions
GRAMMAR_SCHEMA_VERSION = 1
CONSTRUCTED_CLASS_EXTENSION_T0_SCHEMA_VERSION = 1
ACCEPTED_FP11_PIN_SCHEMA_VERSION = 1

# The class symbol is T0 everywhere (Run Queue section 28 ruling #1).
GRAMMAR_AXIS = "operator_grammar"
GRAMMAR_REDUCTION = "degenerate_grammar_to_fp11"
GRAMMAR_EXTENSION_ID = "constructed.class_extension.FP11_to_T0.operator_grammar"

CONSTRUCTED_ATLAS_T0_REDUCTION_ID = "constructed_atlas.T0.reduction.degenerate_grammar_to_fp11"
CONSTRUCTED_ATLAS_T0_CERTIFICATE_ID = "constructed_atlas.T0.operator_grammar"

# --------------------------------------------------------------------------- rosters and orders
# The embedded FP-11 parent (a single accepted finite additive-residual terminal member).
FP11_PARENT_MEMBER_ORDER = ("fp11.degenerate_additive.accepted",)

# The seven W2 operator components, in W2 section 2 / Run Queue section 28.3 order (the G1..G7 targets).
GRAMMAR_COMPONENT_ORDER = (
    "all_key_score",        # G1  FM.72 / FM.155
    "bilateral_qk",         # G2  FM.74-76
    "softmax_response",     # G3  FM.77-79
    "vo_differentials",     # G4  FM.80-83 / FM.156-158
    "same_block",           # G5  FM.84 / FM.159-161
    "suffix_transport",     # G6  FM.162
    "terminal_consequence",  # G7  FM.163-166
)
GRAMMAR_COMPONENT_FM_PRIMARY = _freeze_json({
    "all_key_score": "FM.72;FM.155",
    "bilateral_qk": "FM.74-76",
    "softmax_response": "FM.77-79",
    "vo_differentials": "FM.80-83;FM.156-158",
    "same_block": "FM.84;FM.159-161",
    "suffix_transport": "FM.162",
    "terminal_consequence": "FM.163-166",
})
# Exactness type per FM section 1.3 (each component's dominant face).
GRAMMAR_COMPONENT_EXACTNESS = _freeze_json({
    "all_key_score": "algebraic_identity+local_differential",
    "bilateral_qk": "algebraic_identity_finite",
    "softmax_response": "algebraic_identity_finite_tilt+local_differential",
    "vo_differentials": "local_differential+algebraic_identity",
    "same_block": "conditional_nonlinear_recomputation+local_differential",
    "suffix_transport": "local_differential+algebraic_identity_causal_zero",
    "terminal_consequence": "local_differential+algebraic_identity_off_subspace",
})

# The three fan-grain crossings, typed (Run Queue section 28.8).
GRAMMAR_CROSSING_ORDER = ("softmax_tilt", "activation_gate", "selector_boundary")
GRAMMAR_CROSSING_TYPE = _freeze_json({
    "softmax_tilt": "IN_SCOPE_TYPED_COMPONENT",
    "activation_gate": "IN_SCOPE_TYPED_COMPONENT",
    "selector_boundary": "OUT_OF_SCOPE_NAMED_SUCCESSOR",
})

RESIDUAL_KIND_ORDER = ("EXACT_ZERO", "FP64_FLOOR")

# The declared STATE coordinates forbidden as identity keys (Run Queue section 28.6).
GRAMMAR_STATE_COORDINATES_FORBIDDEN_AS_IDENTITY = (
    "grammar_weights",
    "biases",
    "support_E_q",
    "rotary_tables",
    "score_scale",
    "softmax_pattern",
    "mlp_preactivation",
)

# --------------------------------------------------------------------------- identity payloads
GRAMMAR_EXTENSION_IDENTITY_PAYLOADS = _freeze_json({
    "source": {"source_id": "constructed.grammar.T0"},
    "frame": {
        "frame_id": (
            "T0.operator_grammar.fixed_smooth_branch"
            "[weights,support,rotary,score_scale,softmax_pattern,mlp_preactivation,eval_mode]"
        )
    },
    "consumer": {"consumer_id": "constructed_atlas.T0"},
    "committee": {"NA": "operator-grammar components are not committee membership"},
    "branch": {"branch_id": GRAMMAR_AXIS},
    "metric": {"metric_id": "exact.dtype_shape_order_bytes"},
    "artifact": {"artifact_id": GRAMMAR_EXTENSION_ID},
    "reference": {"reference_id": "FORWARD_MECHANICS_RUN_QUEUE.FP21"},
    "policy": {"policy_id": GRAMMAR_REDUCTION},
})


# --------------------------------------------------------------------------- accepted-FP-11 pins
# The accepted FP-11 parent digests, consumed by pins only (Run Queue section 28.5 / 28.6).  Banked from
# the P10-A accepted-parent build: a canonical finite additive-residual terminal certificate built through
# ``terminal.structural.finite_terminal_certificate`` with independently declared truths and validated
# clean by ``validate_finite_terminal_certificate``.  The degenerate-grammar T0 member reduces (P10-C's
# full two-path recovery) to exactly this program field-for-field; P10-A pins the accepted parent and
# demonstrates the reduction at plant grade.  Every value below is JSON/build-confirmed.
ACCEPTED_FP11_PARENT_MEMBER_ID = "fp11.degenerate_additive.accepted"
ACCEPTED_FP11_PROGRAM_ID = "grammar.degenerate_additive.v1"
ACCEPTED_FP11_DELIVERY_RULE = "ordered_additive_linear"
ACCEPTED_FP11_CENTERING_RULE = "support_mean"
ACCEPTED_FP11_PROGRAM_DIGEST = (
    "ad4917b4db4a6e6156844bb482fdd3d3114800eafca5e580be8dab08d929e079"
)
ACCEPTED_FP11_CERTIFICATE_DIGEST = (
    "578dca28049ba30d5a8019c062e0f43fe9e06289affb0f4f71dd913410ba79df"
)
ACCEPTED_FP11_IDENTITY_BINDING_DIGEST = (
    "6709a1bcbbe08ab990dc63a62df8b9fe4f6595544ea481811967bf09025c5a90"
)
ACCEPTED_FP11_STATE_DIGEST = (
    "d8e1da12636d7c1c27d2dc17a5abedc059dc4d351872b618fde9cfd568ea5e34"
)
TERMINAL_STRUCTURAL_SCHEMA_VERSION = 1
# The two accepted-FP-11 pin self-digests (manifest_digest over the pin semantic dict, computed once at
# P10-A when the component digests above are first bound).
ACCEPTED_FP11_MATERIALIZATION_PIN_DIGEST = ""  # bound below after the first canonical construction
ACCEPTED_FP11_ROOT_PIN_DIGEST = ""             # bound below after the first canonical construction


__all__ = [
    "GRAMMAR_SCHEMA_VERSION",
    "CONSTRUCTED_CLASS_EXTENSION_T0_SCHEMA_VERSION",
    "ACCEPTED_FP11_PIN_SCHEMA_VERSION",
    "GRAMMAR_AXIS",
    "GRAMMAR_REDUCTION",
    "GRAMMAR_EXTENSION_ID",
    "CONSTRUCTED_ATLAS_T0_REDUCTION_ID",
    "CONSTRUCTED_ATLAS_T0_CERTIFICATE_ID",
    "FP11_PARENT_MEMBER_ORDER",
    "GRAMMAR_COMPONENT_ORDER",
    "GRAMMAR_COMPONENT_FM_PRIMARY",
    "GRAMMAR_COMPONENT_EXACTNESS",
    "GRAMMAR_CROSSING_ORDER",
    "GRAMMAR_CROSSING_TYPE",
    "RESIDUAL_KIND_ORDER",
    "GRAMMAR_STATE_COORDINATES_FORBIDDEN_AS_IDENTITY",
    "GRAMMAR_EXTENSION_IDENTITY_PAYLOADS",
    "ACCEPTED_FP11_PARENT_MEMBER_ID",
    "ACCEPTED_FP11_PROGRAM_ID",
    "ACCEPTED_FP11_DELIVERY_RULE",
    "ACCEPTED_FP11_CENTERING_RULE",
    "ACCEPTED_FP11_PROGRAM_DIGEST",
    "ACCEPTED_FP11_CERTIFICATE_DIGEST",
    "ACCEPTED_FP11_IDENTITY_BINDING_DIGEST",
    "ACCEPTED_FP11_STATE_DIGEST",
    "GrammarComponentRecord",
    "GrammarStackMemberRecord",
    "DegenerateGrammarMemberRecord",
    "ConstructedClassExtensionSpecT0",
    "AcceptedFP11MaterializationPin",
    "AcceptedFP11RootPin",
    "GrammarSchemaRefusal",
    "grammar_extension_identity_binding",
    "grammar_extension_identity_binding_digest",
    "constructed_class_extension_spec_t0",
    "accepted_fp11_materialization_pin",
    "accepted_fp11_root_pin",
    "seal_grammar_record",
    "grammar_component_record_from_mapping",
    "grammar_stack_member_record_from_mapping",
    "degenerate_grammar_member_record_from_mapping",
    "constructed_class_extension_spec_t0_from_mapping",
    "accepted_fp11_materialization_pin_from_mapping",
    "accepted_fp11_root_pin_from_mapping",
    "grammar_schema_refusal_from_mapping",
    "validate_grammar_component_record",
    "validate_grammar_stack_member_record",
    "validate_degenerate_grammar_member_record",
    "validate_constructed_class_extension_spec_t0",
    "validate_accepted_fp11_materialization_pin",
    "validate_accepted_fp11_root_pin",
    "validate_grammar_schema_refusal",
]


# =========================================================================== JSON / array wire
_ARRAY_WIRE_KEYS = ("descriptor", "values")
_ARRAY_DESCRIPTOR_KEYS = ("dtype", "shape", "order", "bytes_hex")


def _identity_payloads_plain() -> dict[str, Any]:
    return strict_json_snapshot(
        _thaw_json(GRAMMAR_EXTENSION_IDENTITY_PAYLOADS),
        path="grammar.identity_payloads",
    )


def grammar_extension_identity_binding() -> dict[str, Any]:
    return canonical_identity_binding(_identity_payloads_plain())


def grammar_extension_identity_binding_digest() -> str:
    return identity_binding_digest(grammar_extension_identity_binding())


_GRAMMAR_IDENTITY_BINDING_PLAIN = grammar_extension_identity_binding()
_GRAMMAR_IDENTITY_BINDING = _freeze_json(_GRAMMAR_IDENTITY_BINDING_PLAIN)
_GRAMMAR_IDENTITY_DIGEST = grammar_extension_identity_binding_digest()


def _array_wire(value: np.ndarray) -> dict[str, Any]:
    return {"descriptor": array_descriptor(value), "values": value.tolist()}


def _strict_numeric_json(value: Any, *, name: str) -> None:
    if type(value) is list:
        for index, item in enumerate(value):
            _strict_numeric_json(item, name=f"{name}[{index}]")
        return
    if type(value) is not float or not math.isfinite(value):
        raise ValueError(f"{name} must contain only finite built-in JSON floats")


def _new_array(value: Any) -> np.ndarray:
    array = np.ascontiguousarray(value, dtype=np.float64)
    if not np.all(np.isfinite(array)):
        raise ValueError("array must be finite")
    frozen = np.frombuffer(array.tobytes(order="C"), dtype=np.float64).reshape(array.shape)
    frozen.setflags(write=False)
    return frozen


def _encode(value: Any) -> Any:
    if isinstance(value, _WireRecord):
        return value.as_dict()
    if isinstance(value, np.ndarray):
        return _array_wire(value)
    if isinstance(value, np.generic):
        return value.item()
    if isinstance(value, Mapping):
        if any(type(key) is not str for key in value):
            raise ValueError("grammar JSON mappings require built-in string keys")
        return {key: _encode(item) for key, item in value.items()}
    if type(value) in (tuple, list):
        return [_encode(item) for item in value]
    if value is None or type(value) in (str, int, float, bool):
        if type(value) is float and not math.isfinite(value):
            raise ValueError("grammar JSON contains a non-finite float")
        return value
    raise ValueError(f"grammar JSON contains unsupported type {type(value).__name__}")


def _decode_array(value: Any, *, name: str, shape: tuple[int, ...] | None = None) -> np.ndarray:
    if type(value) is not dict or tuple(value) != _ARRAY_WIRE_KEYS:
        raise ValueError(f"{name} must be the strict descriptor/values array wire")
    descriptor = value["descriptor"]
    values = value["values"]
    if type(descriptor) is not dict or tuple(descriptor) != _ARRAY_DESCRIPTOR_KEYS:
        raise ValueError(f"{name}.descriptor has wrong field order")
    if descriptor["dtype"] != np.dtype(np.float64).str:
        raise ValueError(f"{name} must have native float64 dtype")
    if descriptor["order"] != "C":
        raise ValueError(f"{name} must have C order")
    shape_wire = descriptor["shape"]
    if type(shape_wire) is not list or any(
        type(item) is not int or item < 0 for item in shape_wire
    ):
        raise ValueError(f"{name}.shape must be a built-in nonnegative integer list")
    admitted_shape = tuple(shape_wire)
    if shape is not None and admitted_shape != shape:
        raise ValueError(f"{name} shape mismatch: {admitted_shape} != {shape}")
    bytes_hex = descriptor["bytes_hex"]
    if type(bytes_hex) is not str:
        raise ValueError(f"{name}.bytes_hex must be a string")
    try:
        raw = bytes.fromhex(bytes_hex)
    except ValueError as exc:
        raise ValueError(f"{name}.bytes_hex is invalid") from exc
    expected_size = int(np.prod(admitted_shape, dtype=np.int64)) * 8
    if len(raw) != expected_size:
        raise ValueError(f"{name}.bytes_hex length does not match shape")
    array = np.frombuffer(raw, dtype=np.float64).reshape(admitted_shape)
    if not np.all(np.isfinite(array)):
        raise ValueError(f"{name} must be finite")
    _strict_numeric_json(values, name=f"{name}.values")
    values_array = np.ascontiguousarray(values, dtype=np.float64).reshape(admitted_shape)
    if values_array.tobytes(order="C") != raw:
        raise ValueError(f"{name}.values do not byte-match its descriptor")
    return _new_array(array)


# =========================================================================== leaf validators
def _identifier(name: str, value: Any) -> str:
    if type(value) is not str or not value or value.strip() != value:
        raise ValueError(f"{name} must be a nonempty canonical built-in string")
    return value


def _built_in_int(name: str, value: Any, *, minimum: int | None = None) -> int:
    if type(value) is not int or (minimum is not None and value < minimum):
        raise ValueError(f"{name} must be a built-in integer")
    return value


def _built_in_float(name: str, value: Any) -> float:
    if type(value) is not float or not math.isfinite(value):
        raise ValueError(f"{name} must be a finite built-in float")
    return value


def _bool(name: str, value: Any) -> bool:
    if type(value) is not bool:
        raise ValueError(f"{name} must be a built-in bool")
    return value


def _enum(name: str, value: Any, allowed: tuple[str, ...]) -> str:
    if type(value) is not str or value not in allowed:
        raise ValueError(f"{name} must be one of {allowed}")
    return value


def _string_tuple(name: str, value: Any, *, allow_empty: bool = False) -> tuple[str, ...]:
    if type(value) not in (tuple, list):
        raise ValueError(f"{name} must be a built-in string sequence")
    admitted = tuple(value)
    if (not allow_empty and not admitted) or any(
        type(item) is not str or not item for item in admitted
    ):
        raise ValueError(f"{name} must contain nonempty built-in strings")
    return admitted


def _float_tuple(name: str, value: Any) -> tuple[float, ...]:
    if type(value) not in (tuple, list):
        raise ValueError(f"{name} must be a built-in float sequence")
    admitted = tuple(value)
    for index, item in enumerate(admitted):
        if type(item) is not float or not math.isfinite(item):
            raise ValueError(f"{name}[{index}] must be a finite built-in float")
    return admitted


def _hex(value: Any) -> bool:
    return type(value) is str and HASH_RE.fullmatch(value) is not None


def _strict_dict(name: str, value: Any) -> dict[str, Any]:
    if type(value) is not dict:
        raise ValueError(f"{name} requires an exact built-in dict")
    return strict_json_snapshot(value, path=name)


def _identity_from_wire(value: Any, *, name: str) -> Mapping[str, Any]:
    if type(value) is not dict or tuple(value) != IDENTITY_MEMBERS:
        raise ValueError(f"{name} must carry all nine identity members in FM.767 order")
    if not type_exact_equal(value, _GRAMMAR_IDENTITY_BINDING_PLAIN):
        raise ValueError(f"{name} must be the exact frozen grammar identity wire")
    if identity_binding_issues(value, expected=_GRAMMAR_IDENTITY_BINDING_PLAIN):
        raise ValueError(f"{name} identity binding issues")
    return _freeze_json(value)


def _array_tuple(name: str, value: Any) -> tuple[np.ndarray, ...]:
    if type(value) is not list:
        raise ValueError(f"{name} must be a built-in array-wire list")
    return tuple(_decode_array(item, name=f"{name}[{index}]") for index, item in enumerate(value))


# =========================================================================== record base
class _WireRecord:
    def as_dict(self) -> dict[str, Any]:
        return {f.name: _encode(getattr(self, f.name)) for f in fields(self)}


@dataclass(frozen=True, eq=False)
class GrammarComponentRecord(_WireRecord):
    """One W2 operator component's plant: named planted arrays + the operator + its independent truth.

    ``array_names``/``arrays`` and ``scalar_names``/``scalars`` are parallel; the gate reads a quantity by
    name.  ``r_operator`` is the operator-vs-independent-truth residual; ``residual_kind`` is EXACT_ZERO
    (byte-identical / structural causal zero) or FP64_FLOOR (a cross-path fp64 tie, napkin 10), and
    ``floor`` is that tie's stated reachable bar.
    """

    schema_version: int
    component_id: str
    component_index: int
    fm_primary: str
    exactness_type: str
    array_names: tuple[str, ...]
    arrays: tuple[np.ndarray, ...]
    scalar_names: tuple[str, ...]
    scalars: tuple[float, ...]
    r_operator: float
    residual_kind: str
    floor: float
    adversary_kind: str
    control_kind: str
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    identity_binding_digest: str
    component_digest: str

    def array(self, name: str) -> np.ndarray:
        return self.arrays[self.array_names.index(name)]

    def scalar(self, name: str) -> float:
        return self.scalars[self.scalar_names.index(name)]


@dataclass(frozen=True, eq=False)
class GrammarStackMemberRecord(_WireRecord):
    """The mandatory >=2-block stack member: suffix transport K_qp + terminal L_qp/G_qp (G6/G7).

    ``block_operators`` are the per-layer block-lower-triangular operators; ``k_stack`` is the FM.162
    recurrence result; ``causal_zero_max`` is the exact q<p zero.  The terminal fields carry the
    single-block-diagonal L_qp/G_qp gauges and the off-subspace residual.
    """

    schema_version: int
    member_id: str
    positions: int
    block_count: int
    dim: int
    block_operators: tuple[np.ndarray, ...]
    k_stack: np.ndarray
    k_direct: np.ndarray
    causal_zero_max: float
    recurrence_residual: float
    secant_causal_max: float
    l_qp: np.ndarray
    g_qp: np.ndarray
    gauge_k1: np.ndarray
    gauge_l1: np.ndarray
    r_s_partial: float
    r_s_full: float
    fan_residual: float
    left_sufficiency_gap: float
    single_tuple_zero: float
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    identity_binding_digest: str
    member_digest: str


@dataclass(frozen=True, eq=False)
class DegenerateGrammarMemberRecord(_WireRecord):
    """The degenerate-grammar (embedded FP-11) member: a T0 member whose grammar collapses to a fixed
    additive write, plus its coarsening ``pi`` to the accepted FP-11 parent program (demonstrated at
    plant grade; the full two-path r_parent=+0.0 recovery is P10-C)."""

    schema_version: int
    member_id: str
    coarsening_name: str
    identical_payload_delta_w: np.ndarray   # FM.82 head-output-null under a pattern swing
    frozen_activation_gain: np.ndarray      # M a fixed covector on the linear/frozen branch
    singleton_softmax_delta_p: np.ndarray   # FM.77 softmax null on a frozen/singleton support
    carriers: np.ndarray                    # the n x k additive carrier rows
    delivery: np.ndarray                    # the k x d ordered additive delivery
    reduced_program_digest: str             # digest of the reduced FiniteTerminalProgram fields
    accepted_program_digest: str            # the pinned accepted FP-11 program digest
    accepted_certificate_digest: str
    parent_member_id: str
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    identity_binding_digest: str
    member_digest: str


_DIGEST_SPECS: dict[type, tuple[str, str]] = {
    GrammarComponentRecord: ("grammar_component_record", "component_digest"),
    GrammarStackMemberRecord: ("grammar_stack_member_record", "member_digest"),
    DegenerateGrammarMemberRecord: ("degenerate_grammar_member_record", "member_digest"),
}


def _record_digest_payload(record: _WireRecord) -> dict[str, Any]:
    record_type = type(record)
    if record_type not in _DIGEST_SPECS:
        raise TypeError(f"unsupported grammar record {record_type.__name__}")
    _, digest_field = _DIGEST_SPECS[record_type]
    payload = record.as_dict()
    if tuple(payload)[-1] != digest_field:
        raise AssertionError(f"{record_type.__name__} digest is not the final field")
    payload.pop(digest_field)
    return payload


def _expected_record_digest(record: _WireRecord) -> str:
    tag, _ = _DIGEST_SPECS[type(record)]
    return manifest_digest(
        {tag: _record_digest_payload(record), "schema_version": GRAMMAR_SCHEMA_VERSION}
    )


def seal_grammar_record(record: _WireRecord) -> _WireRecord:
    _, digest_field = _DIGEST_SPECS[type(record)]
    sealed = replace(record, **{digest_field: _expected_record_digest(record)})
    _assert_record(sealed)
    return sealed


# =========================================================================== record asserts
def _assert_identity(record: _WireRecord) -> None:
    if tuple(record.identity_binding) != IDENTITY_MEMBERS:
        raise ValueError("grammar record identity member/order mismatch")
    if not type_exact_equal(_thaw_json(record.identity_binding), _GRAMMAR_IDENTITY_BINDING_PLAIN):
        raise ValueError("grammar record identity binding mismatch")
    if record.identity_schema_version != IDENTITY_SCHEMA_VERSION:
        raise ValueError("grammar record identity schema mismatch")
    if record.identity_binding_digest != _GRAMMAR_IDENTITY_DIGEST:
        raise ValueError("grammar record identity digest mismatch")


def _assert_record(record: _WireRecord) -> None:
    _, digest_field = _DIGEST_SPECS[type(record)]
    if record.schema_version != GRAMMAR_SCHEMA_VERSION or type(record.schema_version) is not int:
        raise ValueError("grammar record schema version mismatch")
    _assert_identity(record)
    if getattr(record, digest_field) != _expected_record_digest(record):
        raise ValueError(f"{type(record).__name__} digest mismatch")


# =========================================================================== loaders
def _record_identity_wire(mapping: Mapping[str, Any], *, digest_field: str) -> dict[str, Any]:
    return {
        "identity_binding": _identity_from_wire(
            mapping["identity_binding"], name="identity_binding"
        ),
        "identity_schema_version": _identifier(
            "identity_schema_version", mapping["identity_schema_version"]
        ),
        "identity_binding_digest": _identifier(
            "identity_binding_digest", mapping["identity_binding_digest"]
        ),
        digest_field: _identifier(digest_field, mapping[digest_field]),
    }


def _exact_wire(value: Any, keys: tuple[str, ...], *, name: str) -> dict[str, Any]:
    if type(value) is not dict or tuple(value) != keys:
        raise ValueError(f"{name} exact field/order mismatch")
    return dict(value)


def _finish(record: _WireRecord, wire: dict[str, Any], *, name: str) -> _WireRecord:
    _assert_record(record)
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError(f"{name} wire changed scalar or container types/bytes")
    return record


def _keys(record_type: type) -> tuple[str, ...]:
    return tuple(f.name for f in fields(record_type))


def grammar_component_record_from_mapping(value: Any) -> GrammarComponentRecord:
    wire = _exact_wire(value, _keys(GrammarComponentRecord), name="GrammarComponentRecord")
    for name in ("arrays",):
        if type(wire[name]) is not list:
            raise ValueError("GrammarComponentRecord arrays wire mismatch")
    array_names = _string_tuple("array_names", wire["array_names"])
    arrays = _array_tuple("arrays", wire["arrays"])
    scalar_names = _string_tuple("scalar_names", wire["scalar_names"], allow_empty=True)
    scalars = _float_tuple("scalars", wire["scalars"])
    if len(array_names) != len(arrays) or len(set(array_names)) != len(array_names):
        raise ValueError("GrammarComponentRecord array_names/arrays mismatch")
    if len(scalar_names) != len(scalars) or len(set(scalar_names)) != len(scalar_names):
        raise ValueError("GrammarComponentRecord scalar_names/scalars mismatch")
    record = GrammarComponentRecord(
        schema_version=_built_in_int("schema_version", wire["schema_version"]),
        component_id=_enum("component_id", wire["component_id"], GRAMMAR_COMPONENT_ORDER),
        component_index=_built_in_int("component_index", wire["component_index"], minimum=0),
        fm_primary=_identifier("fm_primary", wire["fm_primary"]),
        exactness_type=_identifier("exactness_type", wire["exactness_type"]),
        array_names=array_names,
        arrays=arrays,
        scalar_names=scalar_names,
        scalars=scalars,
        r_operator=_built_in_float("r_operator", wire["r_operator"]),
        residual_kind=_enum("residual_kind", wire["residual_kind"], RESIDUAL_KIND_ORDER),
        floor=_built_in_float("floor", wire["floor"]),
        adversary_kind=_identifier("adversary_kind", wire["adversary_kind"]),
        control_kind=_identifier("control_kind", wire["control_kind"]),
        **_record_identity_wire(wire, digest_field="component_digest"),
    )
    return _finish(record, wire, name="GrammarComponentRecord")


def grammar_stack_member_record_from_mapping(value: Any) -> GrammarStackMemberRecord:
    wire = _exact_wire(value, _keys(GrammarStackMemberRecord), name="GrammarStackMemberRecord")
    if type(wire["block_operators"]) is not list:
        raise ValueError("GrammarStackMemberRecord block_operators wire mismatch")
    record = GrammarStackMemberRecord(
        schema_version=_built_in_int("schema_version", wire["schema_version"]),
        member_id=_identifier("member_id", wire["member_id"]),
        positions=_built_in_int("positions", wire["positions"], minimum=2),
        block_count=_built_in_int("block_count", wire["block_count"], minimum=2),
        dim=_built_in_int("dim", wire["dim"], minimum=1),
        block_operators=_array_tuple("block_operators", wire["block_operators"]),
        k_stack=_decode_array(wire["k_stack"], name="k_stack"),
        k_direct=_decode_array(wire["k_direct"], name="k_direct"),
        causal_zero_max=_built_in_float("causal_zero_max", wire["causal_zero_max"]),
        recurrence_residual=_built_in_float("recurrence_residual", wire["recurrence_residual"]),
        secant_causal_max=_built_in_float("secant_causal_max", wire["secant_causal_max"]),
        l_qp=_decode_array(wire["l_qp"], name="l_qp"),
        g_qp=_decode_array(wire["g_qp"], name="g_qp"),
        gauge_k1=_decode_array(wire["gauge_k1"], name="gauge_k1"),
        gauge_l1=_decode_array(wire["gauge_l1"], name="gauge_l1"),
        r_s_partial=_built_in_float("r_s_partial", wire["r_s_partial"]),
        r_s_full=_built_in_float("r_s_full", wire["r_s_full"]),
        fan_residual=_built_in_float("fan_residual", wire["fan_residual"]),
        left_sufficiency_gap=_built_in_float("left_sufficiency_gap", wire["left_sufficiency_gap"]),
        single_tuple_zero=_built_in_float("single_tuple_zero", wire["single_tuple_zero"]),
        **_record_identity_wire(wire, digest_field="member_digest"),
    )
    return _finish(record, wire, name="GrammarStackMemberRecord")


def degenerate_grammar_member_record_from_mapping(value: Any) -> DegenerateGrammarMemberRecord:
    wire = _exact_wire(
        value, _keys(DegenerateGrammarMemberRecord), name="DegenerateGrammarMemberRecord"
    )
    record = DegenerateGrammarMemberRecord(
        schema_version=_built_in_int("schema_version", wire["schema_version"]),
        member_id=_identifier("member_id", wire["member_id"]),
        coarsening_name=_identifier("coarsening_name", wire["coarsening_name"]),
        identical_payload_delta_w=_decode_array(
            wire["identical_payload_delta_w"], name="identical_payload_delta_w"
        ),
        frozen_activation_gain=_decode_array(
            wire["frozen_activation_gain"], name="frozen_activation_gain"
        ),
        singleton_softmax_delta_p=_decode_array(
            wire["singleton_softmax_delta_p"], name="singleton_softmax_delta_p"
        ),
        carriers=_decode_array(wire["carriers"], name="carriers"),
        delivery=_decode_array(wire["delivery"], name="delivery"),
        reduced_program_digest=_identifier("reduced_program_digest", wire["reduced_program_digest"]),
        accepted_program_digest=_identifier(
            "accepted_program_digest", wire["accepted_program_digest"]
        ),
        accepted_certificate_digest=_identifier(
            "accepted_certificate_digest", wire["accepted_certificate_digest"]
        ),
        parent_member_id=_identifier("parent_member_id", wire["parent_member_id"]),
        **_record_identity_wire(wire, digest_field="member_digest"),
    )
    return _finish(record, wire, name="DegenerateGrammarMemberRecord")


# =========================================================================== validators
def _validate(value: Any, expected_type: type, loader: Any) -> tuple[str, ...]:
    if type(value) is not expected_type:
        return ("TYPE",)
    try:
        wire = value.as_dict()
        rebuilt = loader(wire)
    except (TypeError, ValueError):
        return ("WIRE",)
    if rebuilt is value or not type_exact_equal(rebuilt.as_dict(), wire):
        return ("WIRE",)
    return ()


def validate_grammar_component_record(value: Any) -> tuple[str, ...]:
    return _validate(value, GrammarComponentRecord, grammar_component_record_from_mapping)


def validate_grammar_stack_member_record(value: Any) -> tuple[str, ...]:
    return _validate(value, GrammarStackMemberRecord, grammar_stack_member_record_from_mapping)


def validate_degenerate_grammar_member_record(value: Any) -> tuple[str, ...]:
    return _validate(value, DegenerateGrammarMemberRecord, degenerate_grammar_member_record_from_mapping)


# =========================================================================== extension-v-T0 spec
_GRAMMAR_EXTENSION_SPEC_DIGEST = ""  # bound below after the first canonical construction


@dataclass(frozen=True)
class ConstructedClassExtensionSpecT0:
    extension_id: str
    parent_class_id: str
    child_class_id: str
    axis: str
    parent_member_order: tuple[str, ...]
    component_order: tuple[str, ...]
    crossing_order: tuple[str, ...]
    crossing_type: Mapping[str, Any]
    component_fm_primary: Mapping[str, Any]
    forbidden_identity_coordinates: tuple[str, ...]
    reduction_name: str
    identity_payloads: Mapping[str, Any]
    identity_binding: Mapping[str, Any]
    identity_schema_version: str
    schema_version: int
    identity_binding_digest: str = field(init=False)
    spec_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if (
            self.extension_id != GRAMMAR_EXTENSION_ID
            or self.parent_class_id != "FP-11"
            or self.child_class_id != "T0"
            or self.axis != GRAMMAR_AXIS
            or self.reduction_name != GRAMMAR_REDUCTION
            or type(self.schema_version) is not int
            or self.schema_version != CONSTRUCTED_CLASS_EXTENSION_T0_SCHEMA_VERSION
        ):
            raise ValueError("extension-v-T0 scalar mismatch")
        parent_order = _string_tuple("extension_t0.parent_member_order", self.parent_member_order)
        component_order = _string_tuple("extension_t0.component_order", self.component_order)
        crossing_order = _string_tuple("extension_t0.crossing_order", self.crossing_order)
        forbidden = _string_tuple(
            "extension_t0.forbidden_identity_coordinates", self.forbidden_identity_coordinates
        )
        if (
            parent_order != FP11_PARENT_MEMBER_ORDER
            or component_order != GRAMMAR_COMPONENT_ORDER
            or crossing_order != GRAMMAR_CROSSING_ORDER
            or forbidden != GRAMMAR_STATE_COORDINATES_FORBIDDEN_AS_IDENTITY
        ):
            raise ValueError("extension-v-T0 order mismatch")
        crossing_type = _strict_dict("extension_t0.crossing_type", self.crossing_type)
        fm_primary = _strict_dict("extension_t0.component_fm_primary", self.component_fm_primary)
        if (
            tuple(crossing_type) != GRAMMAR_CROSSING_ORDER
            or not type_exact_equal(crossing_type, _thaw_json(GRAMMAR_CROSSING_TYPE))
            or tuple(fm_primary) != GRAMMAR_COMPONENT_ORDER
            or not type_exact_equal(fm_primary, _thaw_json(GRAMMAR_COMPONENT_FM_PRIMARY))
        ):
            raise ValueError("extension-v-T0 crossing/fm-primary mismatch")
        if self.identity_schema_version != IDENTITY_SCHEMA_VERSION or type(self.identity_schema_version) is not str:
            raise ValueError("extension-v-T0 identity schema mismatch")
        payloads = _strict_dict("extension_t0.identity_payloads", self.identity_payloads)
        binding = _strict_dict("extension_t0.identity_binding", self.identity_binding)
        if tuple(payloads) != IDENTITY_MEMBERS or tuple(binding) != IDENTITY_MEMBERS:
            raise ValueError("extension-v-T0 identity member/order mismatch")
        if not type_exact_equal(payloads, _identity_payloads_plain()):
            raise ValueError("extension-v-T0 frozen identity payload mismatch")
        canonical = canonical_identity_binding(payloads)
        if identity_binding_issues(binding, expected=canonical) or not type_exact_equal(binding, canonical):
            raise ValueError("extension-v-T0 identity binding mismatch")
        binding_digest = identity_binding_digest(binding)
        if binding_digest != _GRAMMAR_IDENTITY_DIGEST:
            raise ValueError("extension-v-T0 frozen identity digest mismatch")
        object.__setattr__(self, "parent_member_order", parent_order)
        object.__setattr__(self, "component_order", component_order)
        object.__setattr__(self, "crossing_order", crossing_order)
        object.__setattr__(self, "forbidden_identity_coordinates", forbidden)
        object.__setattr__(self, "crossing_type", _freeze_json(crossing_type))
        object.__setattr__(self, "component_fm_primary", _freeze_json(fm_primary))
        object.__setattr__(self, "identity_payloads", _freeze_json(payloads))
        object.__setattr__(self, "identity_binding", _freeze_json(binding))
        object.__setattr__(self, "identity_binding_digest", binding_digest)
        digest = manifest_digest({
            "constructed_class_extension_spec_t0": self.digest_dict(),
            "schema_version": CONSTRUCTED_CLASS_EXTENSION_T0_SCHEMA_VERSION,
        })
        if _GRAMMAR_EXTENSION_SPEC_DIGEST and digest != _GRAMMAR_EXTENSION_SPEC_DIGEST:
            raise ValueError("extension-v-T0 frozen spec digest mismatch")
        object.__setattr__(self, "spec_digest", digest)

    def digest_dict(self) -> dict[str, Any]:
        return {
            "extension_id": self.extension_id,
            "parent_class_id": self.parent_class_id,
            "child_class_id": self.child_class_id,
            "axis": self.axis,
            "parent_member_order": list(self.parent_member_order),
            "component_order": list(self.component_order),
            "crossing_order": list(self.crossing_order),
            "crossing_type": _thaw_json(self.crossing_type),
            "component_fm_primary": _thaw_json(self.component_fm_primary),
            "forbidden_identity_coordinates": list(self.forbidden_identity_coordinates),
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
    def from_mapping(cls, value: Any) -> "ConstructedClassExtensionSpecT0":
        return constructed_class_extension_spec_t0_from_mapping(value)


def constructed_class_extension_spec_t0() -> ConstructedClassExtensionSpecT0:
    payloads = _identity_payloads_plain()
    binding = canonical_identity_binding(payloads)
    return ConstructedClassExtensionSpecT0(
        extension_id=GRAMMAR_EXTENSION_ID,
        parent_class_id="FP-11",
        child_class_id="T0",
        axis=GRAMMAR_AXIS,
        parent_member_order=tuple(FP11_PARENT_MEMBER_ORDER),
        component_order=GRAMMAR_COMPONENT_ORDER,
        crossing_order=GRAMMAR_CROSSING_ORDER,
        crossing_type=_thaw_json(GRAMMAR_CROSSING_TYPE),
        component_fm_primary=_thaw_json(GRAMMAR_COMPONENT_FM_PRIMARY),
        forbidden_identity_coordinates=GRAMMAR_STATE_COORDINATES_FORBIDDEN_AS_IDENTITY,
        reduction_name=GRAMMAR_REDUCTION,
        identity_payloads=payloads,
        identity_binding=binding,
        identity_schema_version=IDENTITY_SCHEMA_VERSION,
        schema_version=CONSTRUCTED_CLASS_EXTENSION_T0_SCHEMA_VERSION,
    )


_GRAMMAR_EXTENSION_SPEC_DIGEST = constructed_class_extension_spec_t0().spec_digest


def constructed_class_extension_spec_t0_from_mapping(value: Any) -> ConstructedClassExtensionSpecT0:
    keys = (
        "extension_id", "parent_class_id", "child_class_id", "axis", "parent_member_order",
        "component_order", "crossing_order", "crossing_type", "component_fm_primary",
        "forbidden_identity_coordinates", "reduction_name", "identity_payloads", "identity_binding",
        "identity_schema_version", "schema_version", "identity_binding_digest", "spec_digest",
    )
    wire = _exact_wire(value, keys, name="ConstructedClassExtensionSpecT0")
    for name in (
        "parent_member_order", "component_order", "crossing_order", "forbidden_identity_coordinates",
    ):
        if type(wire[name]) is not list:
            raise ValueError(f"ConstructedClassExtensionSpecT0 {name} wire mismatch")
    record = ConstructedClassExtensionSpecT0(
        extension_id=wire["extension_id"],
        parent_class_id=wire["parent_class_id"],
        child_class_id=wire["child_class_id"],
        axis=wire["axis"],
        parent_member_order=tuple(wire["parent_member_order"]),
        component_order=tuple(wire["component_order"]),
        crossing_order=tuple(wire["crossing_order"]),
        crossing_type=wire["crossing_type"],
        component_fm_primary=wire["component_fm_primary"],
        forbidden_identity_coordinates=tuple(wire["forbidden_identity_coordinates"]),
        reduction_name=wire["reduction_name"],
        identity_payloads=wire["identity_payloads"],
        identity_binding=wire["identity_binding"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("ConstructedClassExtensionSpecT0 digest/wire mismatch")
    return record


def validate_constructed_class_extension_spec_t0(value: Any) -> tuple[str, ...]:
    issues = _validate(
        value, ConstructedClassExtensionSpecT0, constructed_class_extension_spec_t0_from_mapping
    )
    if issues:
        return issues
    if value.spec_digest != _GRAMMAR_EXTENSION_SPEC_DIGEST:
        return ("EXPECTED_DIGEST",)
    return ()


# =========================================================================== accepted-FP-11 pins
@dataclass(frozen=True)
class AcceptedFP11MaterializationPin:
    schema_version: int
    parent_class_id: str
    program_id: str
    program_digest: str
    certificate_digest: str
    identity_binding_digest: str
    state_digest: str
    delivery_rule: str
    centering_rule: str
    member_order: tuple[str, ...]
    pin_digest: str = field(init=False)

    def __post_init__(self) -> None:
        expected = (
            self.schema_version == ACCEPTED_FP11_PIN_SCHEMA_VERSION
            and type(self.schema_version) is int
            and self.parent_class_id == "FP-11"
            and self.program_id == ACCEPTED_FP11_PROGRAM_ID
            and self.program_digest == ACCEPTED_FP11_PROGRAM_DIGEST
            and self.certificate_digest == ACCEPTED_FP11_CERTIFICATE_DIGEST
            and self.identity_binding_digest == ACCEPTED_FP11_IDENTITY_BINDING_DIGEST
            and self.state_digest == ACCEPTED_FP11_STATE_DIGEST
            and self.delivery_rule == ACCEPTED_FP11_DELIVERY_RULE
            and self.centering_rule == ACCEPTED_FP11_CENTERING_RULE
        )
        if not expected or any(
            not _hex(value)
            for value in (
                self.program_digest,
                self.certificate_digest,
                self.identity_binding_digest,
                self.state_digest,
            )
        ):
            raise ValueError("accepted FP-11 materialization pin mismatch")
        members = _string_tuple("accepted_fp11_materialization.member_order", self.member_order)
        if members != FP11_PARENT_MEMBER_ORDER:
            raise ValueError("accepted FP-11 materialization member order mismatch")
        object.__setattr__(self, "member_order", members)
        digest = manifest_digest({
            "accepted_fp11_materialization_pin": self.semantic_dict(),
            "schema_version": ACCEPTED_FP11_PIN_SCHEMA_VERSION,
        })
        if _hex(ACCEPTED_FP11_MATERIALIZATION_PIN_DIGEST) and digest != ACCEPTED_FP11_MATERIALIZATION_PIN_DIGEST:
            raise ValueError("accepted FP-11 materialization frozen digest mismatch")
        object.__setattr__(self, "pin_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "parent_class_id": self.parent_class_id,
            "program_id": self.program_id,
            "program_digest": self.program_digest,
            "certificate_digest": self.certificate_digest,
            "identity_binding_digest": self.identity_binding_digest,
            "state_digest": self.state_digest,
            "delivery_rule": self.delivery_rule,
            "centering_rule": self.centering_rule,
            "member_order": list(self.member_order),
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "pin_digest": self.pin_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "AcceptedFP11MaterializationPin":
        return accepted_fp11_materialization_pin_from_mapping(value)


def accepted_fp11_materialization_pin() -> AcceptedFP11MaterializationPin:
    return AcceptedFP11MaterializationPin(
        schema_version=ACCEPTED_FP11_PIN_SCHEMA_VERSION,
        parent_class_id="FP-11",
        program_id=ACCEPTED_FP11_PROGRAM_ID,
        program_digest=ACCEPTED_FP11_PROGRAM_DIGEST,
        certificate_digest=ACCEPTED_FP11_CERTIFICATE_DIGEST,
        identity_binding_digest=ACCEPTED_FP11_IDENTITY_BINDING_DIGEST,
        state_digest=ACCEPTED_FP11_STATE_DIGEST,
        delivery_rule=ACCEPTED_FP11_DELIVERY_RULE,
        centering_rule=ACCEPTED_FP11_CENTERING_RULE,
        member_order=tuple(FP11_PARENT_MEMBER_ORDER),
    )


def accepted_fp11_materialization_pin_from_mapping(value: Any) -> AcceptedFP11MaterializationPin:
    keys = (
        "schema_version", "parent_class_id", "program_id", "program_digest", "certificate_digest",
        "identity_binding_digest", "state_digest", "delivery_rule", "centering_rule", "member_order",
        "pin_digest",
    )
    wire = _exact_wire(value, keys, name="AcceptedFP11MaterializationPin")
    if type(wire["member_order"]) is not list:
        raise ValueError("AcceptedFP11MaterializationPin member-order wire mismatch")
    record = AcceptedFP11MaterializationPin(
        schema_version=wire["schema_version"],
        parent_class_id=wire["parent_class_id"],
        program_id=wire["program_id"],
        program_digest=wire["program_digest"],
        certificate_digest=wire["certificate_digest"],
        identity_binding_digest=wire["identity_binding_digest"],
        state_digest=wire["state_digest"],
        delivery_rule=wire["delivery_rule"],
        centering_rule=wire["centering_rule"],
        member_order=tuple(wire["member_order"]),
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("AcceptedFP11MaterializationPin digest/wire mismatch")
    return record


@dataclass(frozen=True)
class AcceptedFP11RootPin:
    schema_version: int
    parent_class_id: str
    certificate_digest: str
    materialization_pin_digest: str
    identity_binding_digest: str
    member_order: tuple[str, ...]
    terminal_schema_version: int
    pin_digest: str = field(init=False)

    def __post_init__(self) -> None:
        expected = (
            self.schema_version == ACCEPTED_FP11_PIN_SCHEMA_VERSION
            and type(self.schema_version) is int
            and self.parent_class_id == "FP-11"
            and self.certificate_digest == ACCEPTED_FP11_CERTIFICATE_DIGEST
            and self.materialization_pin_digest == accepted_fp11_materialization_pin().pin_digest
            and self.identity_binding_digest == ACCEPTED_FP11_IDENTITY_BINDING_DIGEST
            and self.terminal_schema_version == TERMINAL_STRUCTURAL_SCHEMA_VERSION
            and type(self.terminal_schema_version) is int
        )
        if not expected or any(
            not _hex(value)
            for value in (
                self.certificate_digest,
                self.materialization_pin_digest,
                self.identity_binding_digest,
            )
        ):
            raise ValueError("accepted FP-11 root pin mismatch")
        members = _string_tuple("accepted_fp11_root.member_order", self.member_order)
        if members != FP11_PARENT_MEMBER_ORDER:
            raise ValueError("accepted FP-11 root member order mismatch")
        object.__setattr__(self, "member_order", members)
        digest = manifest_digest({
            "accepted_fp11_root_pin": self.semantic_dict(),
            "schema_version": ACCEPTED_FP11_PIN_SCHEMA_VERSION,
        })
        if _hex(ACCEPTED_FP11_ROOT_PIN_DIGEST) and digest != ACCEPTED_FP11_ROOT_PIN_DIGEST:
            raise ValueError("accepted FP-11 root frozen digest mismatch")
        object.__setattr__(self, "pin_digest", digest)

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "parent_class_id": self.parent_class_id,
            "certificate_digest": self.certificate_digest,
            "materialization_pin_digest": self.materialization_pin_digest,
            "identity_binding_digest": self.identity_binding_digest,
            "member_order": list(self.member_order),
            "terminal_schema_version": self.terminal_schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "pin_digest": self.pin_digest}

    @classmethod
    def from_mapping(cls, value: Any) -> "AcceptedFP11RootPin":
        return accepted_fp11_root_pin_from_mapping(value)


def accepted_fp11_root_pin() -> AcceptedFP11RootPin:
    return AcceptedFP11RootPin(
        schema_version=ACCEPTED_FP11_PIN_SCHEMA_VERSION,
        parent_class_id="FP-11",
        certificate_digest=ACCEPTED_FP11_CERTIFICATE_DIGEST,
        materialization_pin_digest=accepted_fp11_materialization_pin().pin_digest,
        identity_binding_digest=ACCEPTED_FP11_IDENTITY_BINDING_DIGEST,
        member_order=tuple(FP11_PARENT_MEMBER_ORDER),
        terminal_schema_version=TERMINAL_STRUCTURAL_SCHEMA_VERSION,
    )


def accepted_fp11_root_pin_from_mapping(value: Any) -> AcceptedFP11RootPin:
    keys = (
        "schema_version", "parent_class_id", "certificate_digest", "materialization_pin_digest",
        "identity_binding_digest", "member_order", "terminal_schema_version", "pin_digest",
    )
    wire = _exact_wire(value, keys, name="AcceptedFP11RootPin")
    if type(wire["member_order"]) is not list:
        raise ValueError("AcceptedFP11RootPin member-order wire mismatch")
    record = AcceptedFP11RootPin(
        schema_version=wire["schema_version"],
        parent_class_id=wire["parent_class_id"],
        certificate_digest=wire["certificate_digest"],
        materialization_pin_digest=wire["materialization_pin_digest"],
        identity_binding_digest=wire["identity_binding_digest"],
        member_order=tuple(wire["member_order"]),
        terminal_schema_version=wire["terminal_schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("AcceptedFP11RootPin digest/wire mismatch")
    return record


def validate_accepted_fp11_materialization_pin(value: Any) -> tuple[str, ...]:
    issues = _validate(
        value, AcceptedFP11MaterializationPin, accepted_fp11_materialization_pin_from_mapping
    )
    if issues:
        return issues
    if value.pin_digest != accepted_fp11_materialization_pin().pin_digest:
        return ("EXPECTED_DIGEST",)
    return ()


def validate_accepted_fp11_root_pin(value: Any) -> tuple[str, ...]:
    issues = _validate(value, AcceptedFP11RootPin, accepted_fp11_root_pin_from_mapping)
    if issues:
        return issues
    if value.pin_digest != accepted_fp11_root_pin().pin_digest:
        return ("EXPECTED_DIGEST",)
    return ()


# =========================================================================== schema refusal
_GRAMMAR_REFUSAL_REASONS = frozenset({
    "schema_mismatch",
    "identity_mismatch",
    "digest_mismatch",
    "record_order_mismatch",
    "parent_pin_mismatch",
    "component_type_mismatch",
    "additive_fan_across_crossing",
    "jacobian_for_finite_tilt",
    "parallel_for_serial",
    "secant_for_structural_zero",
    "selector_for_operator",
    "multilayer_no_bypass_split_refused",
    "grammar_state_in_identity",
})


def _contains_numerical_leaf(value: Any) -> bool:
    if type(value) in (int, float):
        return True
    if isinstance(value, Mapping):
        return any(_contains_numerical_leaf(item) for item in value.values())
    if type(value) in (list, tuple):
        return any(_contains_numerical_leaf(item) for item in value)
    return False


@dataclass(frozen=True)
class GrammarSchemaRefusal:
    reason: str
    stage: str
    detail: Mapping[str, Any]
    identity_status: str = "UNBOUND"
    identity_schema_version: str = IDENTITY_SCHEMA_VERSION
    schema_version: int = GRAMMAR_SCHEMA_VERSION
    refusal_digest: str = field(init=False)

    def __post_init__(self) -> None:
        if type(self.reason) is not str or self.reason not in _GRAMMAR_REFUSAL_REASONS:
            raise ValueError("grammar schema refusal reason mismatch")
        _identifier("grammar_refusal.stage", self.stage)
        detail = _strict_dict("grammar_refusal.detail", self.detail)
        if _contains_numerical_leaf(detail):
            raise ValueError("grammar schema refusal cannot carry a numerical finding")
        if type(self.identity_status) is not str or self.identity_status not in {"UNBOUND", "BOUND"}:
            raise ValueError("grammar schema refusal identity status mismatch")
        if self.identity_schema_version != IDENTITY_SCHEMA_VERSION:
            raise ValueError("grammar schema refusal identity schema mismatch")
        if type(self.schema_version) is not int or self.schema_version != GRAMMAR_SCHEMA_VERSION:
            raise ValueError("grammar schema refusal schema mismatch")
        object.__setattr__(self, "detail", _freeze_json(detail))
        object.__setattr__(
            self,
            "refusal_digest",
            manifest_digest({
                "grammar_schema_refusal": self.semantic_dict(),
                "schema_version": GRAMMAR_SCHEMA_VERSION,
            }),
        )

    def semantic_dict(self) -> dict[str, Any]:
        return {
            "reason": self.reason,
            "stage": self.stage,
            "detail": _thaw_json(self.detail),
            "identity_status": self.identity_status,
            "identity_schema_version": self.identity_schema_version,
            "schema_version": self.schema_version,
        }

    def as_dict(self) -> dict[str, Any]:
        return {**self.semantic_dict(), "refusal_digest": self.refusal_digest}

    def __bool__(self) -> bool:
        return False

    @classmethod
    def from_mapping(cls, value: Any) -> "GrammarSchemaRefusal":
        return grammar_schema_refusal_from_mapping(value)


def grammar_schema_refusal_from_mapping(value: Any) -> GrammarSchemaRefusal:
    keys = ("reason", "stage", "detail", "identity_status", "identity_schema_version",
            "schema_version", "refusal_digest")
    wire = _exact_wire(value, keys, name="GrammarSchemaRefusal")
    record = GrammarSchemaRefusal(
        reason=wire["reason"],
        stage=wire["stage"],
        detail=wire["detail"],
        identity_status=wire["identity_status"],
        identity_schema_version=wire["identity_schema_version"],
        schema_version=wire["schema_version"],
    )
    if not type_exact_equal(record.as_dict(), wire):
        raise ValueError("GrammarSchemaRefusal digest/wire mismatch")
    return record


def validate_grammar_schema_refusal(value: Any) -> tuple[str, ...]:
    return _validate(value, GrammarSchemaRefusal, grammar_schema_refusal_from_mapping)

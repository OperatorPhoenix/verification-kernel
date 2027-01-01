"""Semantic C14 v3 Applicability, Exact Dimensional Admission, Evidence Fidelity,
and Exact Rational Linear Algebra (`verification-kernel` v0.1.1).

Backward-compatible additive module providing shared scientific hardening hooks
for `verification-kernel` and all downstream Open Research Library packages:
  - Strict exact dyadic coercion (`exact_dyadic`: rejects `bool`, `NaN`, `Inf`).
  - Strict 1D/2D tensor dimensional admission (`validate_vector_1d`,
    `validate_matrix_2d`: rejects ragged rows, empty shapes, broadcasting traps,
    `bool`, and non-finite entries with `Refusal("dimension-mismatch", ...)`).
  - Exact `Fraction` Gauss-Jordan linear & normal-equation solver
    (`exact_fraction_gauss_jordan_solve`, `exact_fraction_least_squares`).
  - Semantic `C14` v3 receipt builder & fail-closed integrity verifier
    (`build_semantic_c14_v3_envelope`, `verify_semantic_c14_v3_envelope`),
    enforcing unmodified numerical evidence, explicit premise provenance,
    algebraic-identity overclaim refusal, and `Verdict.emitted` <-> `summary`
    bit-exact agreement.

Zero external dependencies beyond Python 3.10+ stdlib.
"""
from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from fractions import Fraction
import hashlib
import json
import math
import re
from typing import Any

from .core import Predicate, Refusal, Verdict, q, verify_verdict

SEMANTIC_C14_V3_SCHEMA = "open-library-semantic-c14/v3"

VALID_PROVENANCE_CLASSES: frozenset[str] = frozenset({
    "verified",
    "inherited",
    "assumed",
    "unresolved",
})

VALID_INTERPRETATION_TIERS: frozenset[str] = frozenset({
    "algebraic_identity",
    "structural_invariance_law",
    "compositional_algebra_law",
    "geometric_radius_bound",
    "probabilistic_law",
    "filtrated_martingale_law",
    "domain_risk_bound",
    "empirical_statistical_claim",
})

ALGEBRAIC_OVERCLAIM_PATTERNS: tuple[re.Pattern[str], ...] = (
    re.compile(r"\bprobabilistic\s+variance\b", re.I),
    re.compile(r"\bdoob\s+martingale\b", re.I),
    re.compile(r"\bgeneralization\s+bound\b", re.I),
    re.compile(r"\bempirical\s+accuracy\b", re.I),
    re.compile(r"\bstatistical\s+significance\b", re.I),
    re.compile(r"\bmodel[- ]wide\s+safety\b", re.I),
    re.compile(r"\bVar\s*\("),
)

ALGEBRAIC_FORBIDDEN_SUMMARY_KEYS: frozenset[str] = frozenset({
    "var_total",
    "centered_var_total",
    "p_value",
    "generalization_error_bound",
})


def exact_dyadic(x: Any, *, field_name: str = "value") -> Fraction:
    """Convert an exact rational, int, finite float, or rational string to `Fraction` with ZERO rounding.

    Refuses `bool`, `NaN`, `Inf`, `None`, complex, and non-scalar containers with `Refusal`.
    """
    if isinstance(x, bool):
        raise Refusal("bool-input", f"{field_name}: bool {x!r} is not a numeric scalar")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    # Handle numpy scalar types without importing numpy at module top-level
    type_mod = type(x).__module__
    if type_mod == "numpy":
        if type(x).__name__ == "bool_":
            raise Refusal("bool-input", f"{field_name}: numpy.bool_ is not a numeric scalar")
        if hasattr(x, "ndim") and getattr(x, "ndim") != 0:
            raise Refusal("dimension-mismatch", f"{field_name}: expected scalar, got ndim={getattr(x, 'ndim')}")
        x = x.item()
        return exact_dyadic(x, field_name=field_name)
    if isinstance(x, float):
        if not math.isfinite(x):
            raise Refusal("non-finite-input", f"{field_name}: non-finite float {x!r}")
        return Fraction(*x.as_integer_ratio())
    if isinstance(x, str):
        s = x.strip()
        if not s:
            raise Refusal("non-exact-input", f"{field_name}: empty string")
        try:
            return Fraction(s)
        except (ValueError, ZeroDivisionError) as exc:
            raise Refusal("non-exact-input", f"{field_name}: invalid rational string {x!r}") from exc
    raise Refusal("non-exact-input", f"{field_name}: unsupported type {type(x).__name__}")


def validate_vector_1d(
    vec: Any,
    *,
    name: str = "vec",
    expected_len: int | None = None,
    min_len: int = 1,
) -> tuple[Fraction, ...]:
    """Validate a strict 1D numeric sequence (rejects 2D, ragged, empty, bool, NaN/Inf)."""
    if isinstance(vec, (str, bytes, Mapping)):
        raise Refusal("dimension-mismatch", f"{name}: expected 1D sequence, got {type(vec).__name__}")
    if hasattr(vec, "ndim"):
        if int(getattr(vec, "ndim")) != 1:
            raise Refusal("dimension-mismatch", f"{name}: expected 1D array, got ndim={getattr(vec, 'ndim')}")
        items = list(vec)
    else:
        if not isinstance(vec, Sequence):
            raise Refusal("dimension-mismatch", f"{name}: expected sequence, got {type(vec).__name__}")
        items = list(vec)
    if len(items) < min_len:
        raise Refusal("dimension-mismatch", f"{name}: length {len(items)} < minimum {min_len}")
    if expected_len is not None and len(items) != expected_len:
        raise Refusal("dimension-mismatch", f"{name}: expected length {expected_len}, got {len(items)}")
    out: list[Fraction] = []
    for idx, el in enumerate(items):
        if isinstance(el, (list, tuple, Mapping)) or (hasattr(el, "ndim") and int(getattr(el, "ndim")) > 0):
            raise Refusal("dimension-mismatch", f"{name}[{idx}]: nested container inside 1D vector")
        out.append(exact_dyadic(el, field_name=f"{name}[{idx}]"))
    return tuple(out)


def validate_matrix_2d(
    mat: Any,
    *,
    name: str = "mat",
    expected_rows: int | None = None,
    expected_cols: int | None = None,
    min_rows: int = 1,
    min_cols: int = 1,
) -> tuple[tuple[Fraction, ...], ...]:
    """Validate a strict rectangular 2D numeric matrix (rejects 1D, ragged, empty, bool, NaN/Inf)."""
    if isinstance(mat, (str, bytes, Mapping)):
        raise Refusal("dimension-mismatch", f"{name}: expected 2D matrix, got {type(mat).__name__}")
    if hasattr(mat, "ndim"):
        if int(getattr(mat, "ndim")) != 2:
            raise Refusal("dimension-mismatch", f"{name}: expected 2D array, got ndim={getattr(mat, 'ndim')}")
        rows_raw = [list(r) for r in mat]
    else:
        if not isinstance(mat, Sequence):
            raise Refusal("dimension-mismatch", f"{name}: expected sequence of rows, got {type(mat).__name__}")
        rows_raw = list(mat)
    if len(rows_raw) < min_rows:
        raise Refusal("dimension-mismatch", f"{name}: row count {len(rows_raw)} < minimum {min_rows}")
    if expected_rows is not None and len(rows_raw) != expected_rows:
        raise Refusal("dimension-mismatch", f"{name}: expected {expected_rows} rows, got {len(rows_raw)}")
    out_rows: list[tuple[Fraction, ...]] = []
    width: int | None = expected_cols
    for r_idx, row in enumerate(rows_raw):
        if isinstance(row, (str, bytes, Mapping)) or not isinstance(row, Sequence):
            raise Refusal("dimension-mismatch", f"{name}[{r_idx}]: row must be a 1D sequence")
        row_q = validate_vector_1d(row, name=f"{name}[{r_idx}]", expected_len=width, min_len=min_cols)
        if width is None:
            width = len(row_q)
        out_rows.append(row_q)
    return tuple(out_rows)


def exact_fraction_gauss_jordan_solve(
    A: Sequence[Sequence[Any]],
    b: Sequence[Any],
    *,
    name: str = "linear_system",
) -> tuple[tuple[Fraction, ...], int]:
    """Exact Gauss-Jordan elimination over Q for `A x = b` returning `(x_particular, rank)`.

    Raises `Refusal("dimension-mismatch", ...)` on incompatible shapes and
    `Refusal("inconsistent-system", ...)` if `b` is not in the column space of `A`.
    Free variables (if `A` has nontrivial nullspace) are set to `Fraction(0)`, yielding
    an exact particular solution satisfying `A x == b` with zero rounding error.
    """
    A_q = validate_matrix_2d(A, name=f"{name}.A")
    m = len(A_q)
    n = len(A_q[0])
    b_q = validate_vector_1d(b, name=f"{name}.b", expected_len=m)

    aug = [list(A_q[i]) + [b_q[i]] for i in range(m)]
    pivot_cols: list[int] = []
    row = 0
    for col in range(n):
        piv = None
        for r in range(row, m):
            if aug[r][col] != Fraction(0):
                piv = r
                break
        if piv is None:
            continue
        if piv != row:
            aug[row], aug[piv] = aug[piv], aug[row]
        pv = aug[row][col]
        aug[row] = [v / pv for v in aug[row]]
        for r in range(m):
            if r != row and aug[r][col] != Fraction(0):
                factor = aug[r][col]
                aug[r] = [aug[r][c] - factor * aug[row][c] for c in range(n + 1)]
        pivot_cols.append(col)
        row += 1
        if row == m:
            break

    for r in range(row, m):
        if aug[r][n] != Fraction(0):
            raise Refusal("inconsistent-system", f"{name}: no exact rational solution exists (row {r} residual {aug[r][n]})")

    x = [Fraction(0)] * n
    for r_idx, col in enumerate(pivot_cols):
        x[col] = aug[r_idx][n]
    return tuple(x), len(pivot_cols)


def exact_fraction_least_squares(
    A: Sequence[Sequence[Any]],
    b: Sequence[Any],
    *,
    weights: Sequence[Any] | None = None,
    name: str = "normal_equations",
) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...], int]:
    """Exact rational weighted least-squares via normal equations `(A^T W A) x = A^T W b`.

    Returns `(x_star, residual_vec, rank)` where `residual_vec = b - A x_star` satisfies
    `A^T W residual_vec == 0` identically in exact `Fraction` arithmetic (ZERO float `lstsq` error).
    """
    A_q = validate_matrix_2d(A, name=f"{name}.A")
    m = len(A_q)
    n = len(A_q[0])
    b_q = validate_vector_1d(b, name=f"{name}.b", expected_len=m)
    if weights is None:
        w_q = tuple(Fraction(1) for _ in range(m))
    else:
        w_q = validate_vector_1d(weights, name=f"{name}.weights", expected_len=m)
        if any(w < Fraction(0) for w in w_q):
            raise Refusal("negative-weight", f"{name}: weights must be nonnegative")

    # Build G = A^T W A (n x n) and rhs = A^T W b (n)
    G: list[list[Fraction]] = [[Fraction(0)] * n for _ in range(n)]
    rhs: list[Fraction] = [Fraction(0)] * n
    for i in range(m):
        wi = w_q[i]
        if wi == Fraction(0):
            continue
        ai = A_q[i]
        bi = b_q[i]
        for j in range(n):
            wj_a = wi * ai[j]
            rhs[j] += wj_a * bi
            for k in range(j, n):
                G[j][k] += wj_a * ai[k]
    for j in range(n):
        for k in range(j + 1, n):
            G[k][j] = G[j][k]

    x_star, rank = exact_fraction_gauss_jordan_solve(G, rhs, name=f"{name}.normal_eq")
    res = tuple(
        b_q[i] - sum((A_q[i][j] * x_star[j] for j in range(n)), Fraction(0))
        for i in range(m)
    )
    return x_star, res, rank


def _iter_keys_and_strings(obj: Any) -> tuple[list[str], list[str]]:
    keys: list[str] = []
    strings: list[str] = []
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            keys.append(str(k))
            ck, cs = _iter_keys_and_strings(v)
            keys.extend(ck)
            strings.extend(cs)
    elif isinstance(obj, str):
        strings.append(obj)
    elif isinstance(obj, Sequence) and not isinstance(obj, (bytes, bytearray)):
        for el in obj:
            ck, cs = _iter_keys_and_strings(el)
            keys.extend(ck)
            strings.extend(cs)
    return keys, strings


def _check_algebraic_tier_guard(interpretation_tier: str, summary: Mapping[str, Any], notes: Any) -> None:
    if interpretation_tier != "algebraic_identity":
        return
    all_keys, all_strings = _iter_keys_and_strings(summary)
    for raw_k in all_keys:
        if raw_k.lower() in ALGEBRAIC_FORBIDDEN_SUMMARY_KEYS:
            raise Refusal("semantic-overclaim", f"algebraic_identity receipt cannot emit {raw_k!r}")
    all_strings.append(str(notes))
    for txt in all_strings:
        for rx in ALGEBRAIC_OVERCLAIM_PATTERNS:
            if rx.search(txt):
                raise Refusal("semantic-overclaim", f"algebraic_identity text matched overclaim pattern {rx.pattern!r}")


def _expected_certificate_status(
    *,
    all_prem_ok: bool,
    has_assumed: bool,
    has_unresolved_or_failed: bool,
    meas_avail: bool,
    concl_ok: bool,
) -> str:
    if all_prem_ok and meas_avail and concl_ok:
        return "exact"
    if all_prem_ok and meas_avail and not concl_ok:
        return "refuted"
    if (not has_unresolved_or_failed) and has_assumed and meas_avail and concl_ok:
        return "conditional"
    return "bounded_incomplete"


def _canonical_receipt_sha256(payload: Mapping[str, Any]) -> str:
    body = {k: v for k, v in payload.items() if k != "receipt_sha256"}
    raw = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def build_semantic_c14_v3_envelope(
    *,
    package: str,
    callable_name: str,
    theorem_fqn: str,
    interpretation_tier: str,
    verdict_kind: str,
    emitted: Mapping[str, Fraction],
    predicates: Sequence[Predicate],
    premise_discharge: Mapping[str, Mapping[str, Any]],
    summary: Mapping[str, Any],
    formal_constants: Mapping[str, str] | None = None,
    required_interpretation_obligations: Sequence[str] = (),
    measurement_available: bool = True,
    measured_conclusion_holds: bool | None = None,
    notes: str = "",
) -> dict[str, Any]:
    """Construct and seal a Semantic `C14` v3 receipt with fail-closed evidence fidelity."""
    if interpretation_tier not in VALID_INTERPRETATION_TIERS:
        raise Refusal("invalid-interpretation-tier", f"unknown tier {interpretation_tier!r}")
    if not isinstance(theorem_fqn, str) or "." not in theorem_fqn:
        raise Refusal("invalid-theorem-fqn", f"theorem_fqn must be qualified FQN, got {theorem_fqn!r}")

    if not isinstance(premise_discharge, Mapping) or len(premise_discharge) == 0:
        raise Refusal("empty-premises", "premise_discharge must be a non-empty mapping")
    if type(measurement_available) is not bool:
        raise Refusal("invalid-receipt", "measurement_available must be strict bool")
    if measured_conclusion_holds is not None and type(measured_conclusion_holds) is not bool:
        raise Refusal("invalid-receipt", "measured_conclusion_holds must be strict bool or None")
    _check_algebraic_tier_guard(interpretation_tier, summary, notes)

    norm_premises: dict[str, dict[str, Any]] = {}
    all_premises_verified = True
    has_assumed = False
    has_unresolved_or_failed = False
    for pname, pmeta in sorted(premise_discharge.items()):
        if not isinstance(pmeta, Mapping):
            raise Refusal("invalid-receipt", f"malformed premise {pname!r}")
        prov = str(pmeta.get("provenance", "unresolved"))
        if prov not in VALID_PROVENANCE_CLASSES:
            raise Refusal("invalid-provenance", f"premise {pname!r}: invalid provenance {prov!r}")
        discharged_raw = pmeta.get("discharged", False)
        if type(discharged_raw) is not bool:
            raise Refusal("invalid-receipt", f"premise {pname!r}.discharged must be strict bool")
        discharged = discharged_raw
        if prov == "assumed":
            has_assumed = True
            all_premises_verified = False
        elif prov != "verified" or not discharged:
            all_premises_verified = False
            has_unresolved_or_failed = True
        norm_premises[str(pname)] = {
            "provenance": prov,
            "discharged": discharged,
            "detail": str(pmeta.get("detail", "")),
        }

    verdict = Verdict(
        kind=verdict_kind,
        theorem=theorem_fqn,
        predicates=tuple(predicates),
        emitted=dict(emitted),
        notes=notes,
    )
    verdict.verify_consistency()
    v_dict = verdict.to_dict()

    concl_ok = bool(verdict.holds if measured_conclusion_holds is None else measured_conclusion_holds)
    effective_concl = bool(concl_ok and verdict.holds)
    applicable = bool(all_premises_verified and measurement_available and effective_concl)
    cert_status = _expected_certificate_status(
        all_prem_ok=all_premises_verified,
        has_assumed=has_assumed,
        has_unresolved_or_failed=has_unresolved_or_failed,
        meas_avail=measurement_available,
        concl_ok=effective_concl,
    )

    # Convert Fraction values in summary to exact rational strings for deterministic JSON
    norm_summary: dict[str, Any] = {}
    for sk, sv in sorted(summary.items()):
        if isinstance(sv, Fraction):
            norm_summary[str(sk)] = str(sv)
        else:
            norm_summary[str(sk)] = sv

    # Cross-check shared keys between summary and verdict.emitted (exact equality, zero drift)
    em_str = v_dict["emitted"]
    for sk, sv in norm_summary.items():
        if sk in em_str and isinstance(sv, str):
            try:
                if q(sv) != q(em_str[sk]):
                    raise Refusal("evidence-contradiction", f"summary[{sk!r}]={sv!r} != verdict.emitted[{sk!r}]={em_str[sk]!r}")
            except Refusal as exc:
                if exc.code == "evidence-contradiction":
                    raise

    envelope: dict[str, Any] = {
        "schema_version": SEMANTIC_C14_V3_SCHEMA,
        "package": package,
        "callable": callable_name,
        "theorem_fqn": theorem_fqn,
        "theorem_module": theorem_fqn.rsplit(".", 1)[0],
        "interpretation_tier": interpretation_tier,
        "formal_constants": {str(k): str(v) for k, v in sorted((formal_constants or {}).items())},
        "required_interpretation_obligations": [str(x) for x in required_interpretation_obligations],
        "premise_discharge": norm_premises,
        "premises_verified": all_premises_verified,
        "measurement_available": bool(measurement_available),
        "measured_conclusion_holds": concl_ok,
        "theorem_applicability": applicable,
        "holds": applicable,
        "certificate_status": cert_status,
        "summary": norm_summary,
        "verdict": v_dict,
    }
    envelope["receipt_sha256"] = _canonical_receipt_sha256(envelope)
    return envelope


def verify_semantic_c14_v3_envelope(
    receipt: Mapping[str, Any],
    *,
    expected_emitted_keys: Mapping[str, str] | None = None,
) -> bool:
    """Fail-closed verifier for Semantic `C14` v3 envelopes. Returns `True` or raises `Refusal`."""
    if not isinstance(receipt, Mapping):
        raise Refusal("invalid-receipt", "receipt must be a mapping")
    if receipt.get("schema_version") != SEMANTIC_C14_V3_SCHEMA:
        raise Refusal("invalid-receipt", f"unexpected schema_version {receipt.get('schema_version')!r}")
    if receipt.get("interpretation_tier") not in VALID_INTERPRETATION_TIERS:
        raise Refusal("invalid-interpretation-tier", repr(receipt.get("interpretation_tier")))
    expected_sha = _canonical_receipt_sha256(receipt)
    if receipt.get("receipt_sha256") != expected_sha:
        raise Refusal("tampered-receipt", f"receipt_sha256 mismatch: {receipt.get('receipt_sha256')!r} != {expected_sha!r}")

    v_raw = receipt.get("verdict")
    if not isinstance(v_raw, Mapping):
        raise Refusal("invalid-receipt", "missing verdict mapping")
    v = verify_verdict(v_raw)

    for bfield in ("premises_verified", "measurement_available", "measured_conclusion_holds", "theorem_applicability", "holds"):
        if type(receipt.get(bfield)) is not bool:
            raise Refusal("invalid-receipt", f"field {bfield!r} must be strict bool")

    summary = receipt.get("summary")
    if not isinstance(summary, Mapping):
        raise Refusal("invalid-receipt", "missing summary mapping")
    _check_algebraic_tier_guard(str(receipt.get("interpretation_tier")), summary, v.notes)

    premises = receipt.get("premise_discharge")
    if not isinstance(premises, Mapping) or len(premises) == 0:
        raise Refusal("empty-premises", "premise_discharge must be a non-empty mapping")
    all_prem_ok = True
    has_assumed = False
    has_unresolved_or_failed = False
    for pname, pmeta in premises.items():
        if not isinstance(pmeta, Mapping):
            raise Refusal("invalid-receipt", f"malformed premise entry {pname!r}")
        prov = pmeta.get("provenance")
        if prov not in VALID_PROVENANCE_CLASSES:
            raise Refusal("invalid-provenance", f"premise {pname!r}: {prov!r}")
        discharged_raw = pmeta.get("discharged")
        if type(discharged_raw) is not bool:
            raise Refusal("invalid-receipt", f"premise {pname!r}.discharged must be strict bool")
        if prov == "assumed":
            has_assumed = True
            all_prem_ok = False
        elif prov != "verified" or discharged_raw is not True:
            all_prem_ok = False
            has_unresolved_or_failed = True
    if receipt["premises_verified"] != all_prem_ok:
        raise Refusal("evidence-contradiction", "premises_verified contradicts premise_discharge")

    meas_avail: bool = receipt["measurement_available"]
    concl_ok: bool = receipt["measured_conclusion_holds"]
    effective_concl = bool(concl_ok and v.holds)
    expected_app = bool(all_prem_ok and meas_avail and effective_concl)
    if receipt["theorem_applicability"] != expected_app or receipt["holds"] != expected_app:
        raise Refusal("evidence-contradiction", "holds/theorem_applicability contradicts premises & verdict")
    expected_status = _expected_certificate_status(
        all_prem_ok=all_prem_ok,
        has_assumed=has_assumed,
        has_unresolved_or_failed=has_unresolved_or_failed,
        meas_avail=meas_avail,
        concl_ok=effective_concl,
    )
    if receipt.get("certificate_status") != expected_status:
        raise Refusal("evidence-contradiction", f"certificate_status {receipt.get('certificate_status')!r} != expected {expected_status!r}")
    for em_key, sum_key in (expected_emitted_keys or {}).items():
        if em_key in v.emitted and sum_key in summary and summary[sum_key] is not None:
            if v.emitted[em_key] != q(summary[sum_key]):
                raise Refusal(
                    "evidence-contradiction",
                    f"verdict.emitted[{em_key!r}]={v.emitted[em_key]} != summary[{sum_key!r}]={summary[sum_key]!r}",
                )
    for sk, sv in summary.items():
        if sk in v.emitted and isinstance(sv, str):
            try:
                if q(sv) != v.emitted[sk]:
                    raise Refusal("evidence-contradiction", f"summary[{sk!r}]={sv!r} != verdict.emitted[{sk!r}]={v.emitted[sk]}")
            except Refusal as exc:
                if exc.code == "evidence-contradiction":
                    raise
    return True


__all__ = [
    "SEMANTIC_C14_V3_SCHEMA",
    "VALID_PROVENANCE_CLASSES",
    "VALID_INTERPRETATION_TIERS",
    "ALGEBRAIC_OVERCLAIM_PATTERNS",
    "ALGEBRAIC_FORBIDDEN_SUMMARY_KEYS",
    "exact_dyadic",
    "validate_vector_1d",
    "validate_matrix_2d",
    "exact_fraction_gauss_jordan_solve",
    "exact_fraction_least_squares",
    "build_semantic_c14_v3_envelope",
    "verify_semantic_c14_v3_envelope",
]

"""Verify exact rational certificates for two quadratic responses on an edit subspace."""
from __future__ import annotations

from fractions import Fraction
from operator import index


def _scalar_rational(value) -> Fraction:
    if isinstance(value, bool):
        raise ValueError("Expected exact rational entries")
    is_rat = getattr(value, "is_Rational", None)
    if is_rat is True and hasattr(value, "p") and hasattr(value, "q"):
        return Fraction(int(value.p), int(value.q))
    if is_rat is False:
        raise ValueError("Expected exact rational entries")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, str):
        try:
            return Fraction(value)
        except (ValueError, ZeroDivisionError) as error:
            raise ValueError("Expected exact rational entries") from error
    try:
        return Fraction(index(value))
    except (TypeError, ValueError) as error:
        raise ValueError("Expected exact rational entries") from error


def _matrix_2d(values) -> list[list[Fraction]]:
    if hasattr(values, "tolist"):
        values = values.tolist()
    if not isinstance(values, (list, tuple)) or len(values) == 0:
        raise ValueError("Expected a nonempty matrix of exact rational entries")
    rows: list[list[Fraction]] = []
    width: int | None = None
    for row in values:
        if hasattr(row, "tolist"):
            row = row.tolist()
        if not isinstance(row, (list, tuple)) or len(row) == 0:
            raise ValueError("Expected a 2D matrix of exact rational entries")
        parsed = [_scalar_rational(v) for v in row]
        if width is None:
            width = len(parsed)
        elif len(parsed) != width:
            raise ValueError("Expected rectangular matrix rows")
        rows.append(parsed)
    return rows


def _vector_1d(values) -> list[Fraction]:
    if hasattr(values, "tolist"):
        raw = values.tolist()
        if isinstance(raw, list) and raw and isinstance(raw[0], list):
            if all(len(r) == 1 for r in raw):
                raw = [r[0] for r in raw]
            elif len(raw) == 1:
                raw = raw[0]
            else:
                raise ValueError("Expected one exact rational coordinate per allowed direction")
        values = raw
    if not isinstance(values, (list, tuple)) or len(values) == 0:
        raise ValueError("Expected one exact rational coordinate per allowed direction")
    return [_scalar_rational(v) for v in values]


def _is_symmetric(mat: list[list[Fraction]]) -> bool:
    n = len(mat)
    if any(len(row) != n for row in mat):
        return False
    for i in range(n):
        for j in range(i + 1, n):
            if mat[i][j] != mat[j][i]:
                return False
    return True


def _forms(first, second) -> tuple[list[list[Fraction]], list[list[Fraction]]]:
    f1 = _matrix_2d(first)
    f2 = _matrix_2d(second)
    n = len(f1)
    if n == 0 or len(f2) != n or not _is_symmetric(f1) or not _is_symmetric(f2):
        raise ValueError("Expected two symmetric matrices of the same positive dimension")
    return f1, f2


def _quad_eval(form: list[list[Fraction]], vec: list[Fraction]) -> Fraction:
    n = len(vec)
    total = Fraction(0)
    for i in range(n):
        vi = vec[i]
        if vi != 0:
            row = form[i]
            row_dot = sum((row[j] * vec[j] for j in range(n)), Fraction(0))
            total += vi * row_dot
    return total


def _is_positive_definite_ldlt(sym_mat: list[list[Fraction]]) -> bool:
    """Exact rational Cholesky-free LDL^T pivot test: A = A^T > 0 iff all sequential Schur pivots d_k > 0."""
    n = len(sym_mat)
    work = [list(row) for row in sym_mat]
    for k in range(n):
        pivot = work[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, n):
            lik = work[i][k]
            if lik != 0:
                factor = lik / pivot
                for j in range(k + 1, n):
                    work[i][j] -= factor * work[k][j]
    return True


def rational_matrix_rank(mat: list[list[Fraction]]) -> int:
    """Exact Gaussian elimination rank over Q (`fractions.Fraction`)."""
    if not mat or not mat[0]:
        return 0
    m = len(mat)
    n = len(mat[0])
    work = [list(row) for row in mat]
    rank = 0
    for col in range(n):
        pivot_row = next((r for r in range(rank, m) if work[r][col] != 0), None)
        if pivot_row is None:
            continue
        if pivot_row != rank:
            work[rank], work[pivot_row] = work[pivot_row], work[rank]
        piv = work[rank][col]
        for r in range(rank + 1, m):
            if work[r][col] != 0:
                fac = work[r][col] / piv
                for c in range(col, n):
                    work[r][c] -= fac * work[rank][c]
        rank += 1
        if rank == m:
            break
    return rank


def common_null_direction(first, second, direction) -> bool:
    """Check a proposed nonzero direction on which both restricted responses vanish.

    The matrices are expressed on a basis of the allowed subspace. For preservation
    at every edit strength, this subspace must also kill both linear cross terms at
    the base point, as in two_contrast_all_alpha_steering_iff.
    """
    forms = _forms(first, second)
    vec = _vector_1d(direction)
    if len(vec) != len(forms[0]):
        raise ValueError("Expected one exact rational coordinate per allowed direction")
    return any(x != 0 for x in vec) and all(_quad_eval(form, vec) == 0 for form in forms)


def definite_pencil_obstruction(first, second, coefficients) -> bool:
    """Check whether a supplied linear combination rules out every nonzero common null.

    With at least three allowed dimensions the Lean converse guarantees a real
    definite combination whenever the common null cone has no nonzero direction.
    A failed check of an individual pair of coefficients is inconclusive.
    """
    f1, f2 = _forms(first, second)
    if hasattr(coefficients, "tolist"):
        coefficients = coefficients.tolist()
    if not isinstance(coefficients, (list, tuple)) or len(coefficients) != 2:
        raise ValueError("Expected two exact rational pencil coefficients")
    w0, w1 = _scalar_rational(coefficients[0]), _scalar_rational(coefficients[1])
    n = len(f1)
    pencil = [[w0 * f1[i][j] + w1 * f2[i][j] for j in range(n)] for i in range(n)]
    if _is_positive_definite_ldlt(pencil):
        return True
    neg_pencil = [[-pencil[i][j] for j in range(n)] for i in range(n)]
    return _is_positive_definite_ldlt(neg_pencil)

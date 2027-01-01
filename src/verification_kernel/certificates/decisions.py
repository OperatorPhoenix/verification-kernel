"""Certificates for projected decisions, rounded trees, finite channels and quadratic edits."""

from fractions import Fraction
from math import isqrt

from .causal_score_modulus import causal_score_modulus_interval


def _rational(value):
    if type(value) not in (int, str):
        raise ValueError("Supply an integer or an exact rational string")
    try:
        return Fraction(value)
    except (ZeroDivisionError, ValueError) as error:
        raise ValueError("Invalid rational number") from error


def _fields(request, required, optional=()):
    if set(request) - {"mode", *required, *optional} or not set(required) <= set(request):
        raise ValueError("Required request fields are " + ", ".join(required))


def _vector(values, length):
    if not isinstance(values, list) or len(values) != length or length == 0:
        raise ValueError("Supply a vector of the declared dimension")
    return [_rational(value) for value in values]


def _dot(first, second):
    return sum(x * y for x, y in zip(first, second, strict=True))


def _sign(value):
    return (value > 0) - (value < 0)


def _margin(direction, residual, bias, denom, epsilon):
    projection = _dot(direction, residual)
    scale_sq = epsilon + _dot(residual, residual) / denom
    # The sign is the sign of projection + bias * sqrt(scale_sq).
    if projection * bias < 0:
        sign = _sign(projection) * _sign(projection**2 - bias**2 * scale_sq)
    else:
        sign = _sign(projection) or _sign(bias)
    num, den = isqrt(scale_sq.numerator), isqrt(scale_sq.denominator)
    exact = None
    if num**2 == scale_sq.numerator and den**2 == scale_sq.denominator:
        exact = str(projection / Fraction(num, den) + bias)
    return {"projection": str(projection), "scale_squared": str(scale_sq),
            "bias_gap": str(bias), "margin": exact, "sign": sign}


def normalized_radius(q):
    """The budget bounds each writer's change along the readout difference separately."""
    _fields(q, ("direction", "writes", "bias_gap", "D", "epsilon", "budget"), ("changes",))
    if not isinstance(q["direction"], list) or not isinstance(q["writes"], list) or not q["writes"]:
        raise ValueError("Supply one readout direction and a nonempty list of writer vectors")
    dimension = len(q["direction"])
    direction = _vector(q["direction"], dimension)
    writes = [_vector(row, dimension) for row in q["writes"]]
    bias, denom, epsilon, budget = map(_rational, (q["bias_gap"], q["D"], q["epsilon"], q["budget"]))
    if denom <= 0 or epsilon <= 0 or budget < 0:
        raise ValueError("D and epsilon must be positive, and the projected budget nonnegative")
    projections = [_dot(direction, row) for row in writes]
    margin, gross = sum(projections), sum(map(abs, projections))
    if margin <= 0:
        raise ValueError("The starting summed projection must be strictly positive")
    radius = margin / gross
    residual = [sum(column) for column in zip(*writes)]
    if bias == 0:
        verdict = "guaranteed" if budget < radius else "counterexample_exists"
    elif bias > 0 and budget <= radius:
        verdict = "guaranteed"
    elif bias < 0 and dimension >= 2:
        verdict = "counterexample_exists"
    else:
        verdict = "undetermined"
    result = {"mode": q["mode"], "projected_radius": str(radius), "budget": str(budget),
              "sharp_for_equal_bias": bias == 0, "nonzero_orthogonal_direction_exists": dimension >= 2,
              "strict_positive_for_all_admitted_changes": verdict,
              "baseline": _margin(direction, residual, bias, denom, epsilon)}
    if "changes" in q:
        if not isinstance(q["changes"], list) or len(q["changes"]) != len(writes):
            raise ValueError("Supply one change per writer")
        changes = [_vector(row, dimension) for row in q["changes"]]
        result["changes_within_budget"] = all(
            abs(_dot(direction, row)) <= budget * abs(p) for row, p in zip(changes, projections))
        changed = [x + sum(column) for x, column in zip(residual, zip(*changes))]
        result["changed"] = _margin(direction, changed, bias, denom, epsilon)
    return result


def _round_ticks(value, bits):
    magnitude = abs(value)
    shift = max(0, magnitude.bit_length() - bits - 1)
    step = 1 << shift
    quotient, remainder = divmod(magnitude, step)
    if 2 * remainder > step or (2 * remainder == step and quotient % 2):
        quotient += 1
    return _sign(value) * quotient * step


def rounded_tree(q):
    """A nested pair is an addition. An integer leaf is an exact signed tick value."""
    _fields(q, ("tree", "mantissa_bits"), ("binary32",))
    bits = q["mantissa_bits"]
    finite = q.get("binary32", False)
    if type(bits) is not int or bits <= 0 or type(finite) is not bool or (finite and bits != 23):
        raise ValueError("Declare a positive mantissa width. Binary32 requires 23 fraction bits")
    max_ticks = ((1 << 24) - 1) << 253

    def evaluate(tree):
        if type(tree) is int:
            if finite and (abs(tree) > max_ticks or _round_ticks(tree, bits) != tree):
                raise ValueError("A binary32 leaf must be a finite representable number of ticks")
            return tree, tree, abs(tree), 0
        if not isinstance(tree, list) or len(tree) != 2:
            raise ValueError("A tree is an integer leaf or a pair of subtrees")
        left, right = (evaluate(child) for child in tree)
        rounded = _round_ticks(left[0] + right[0], bits)
        if finite and abs(rounded) > max_ticks:
            raise ValueError("A rounded intermediate exceeds the finite binary32 range")
        return rounded, left[1] + right[1], left[2] + right[2], 1 + max(left[3], right[3])

    value, exact, gross, depth = evaluate(q["tree"])
    rate = Fraction(1, (1 << (bits + 1)) + 1)
    du = depth * rate
    bound = du * gross / (1 - du) if du < 1 else None
    return {"mode": q["mode"], "arithmetic": "finite_binary32_ticks" if finite else "unbounded_exponent_ticks",
            "rounded_ticks": value, "exact_ticks": exact, "gross_ticks": gross, "depth": depth,
            "relative_node_error": str(rate), "absolute_error_bound_ticks": str(bound) if bound is not None else None,
            "strict_positive_certified": bound is not None and exact > bound}


def channel_modulus(q):
    _fields(q, ("alphabet_size", "row_tv"))
    if type(q["alphabet_size"]) is not int:
        raise ValueError("The alphabet size must be an integer")
    return {"mode": q["mode"], "ideal_normalized_score_change":
            causal_score_modulus_interval(q["alphabet_size"], _rational(q["row_tv"]))}


def two_quadratics(q):
    """Check exact forms and base-point cross terms on the span of the supplied basis rows."""
    from .two_contrast_steering import common_null_direction, definite_pencil_obstruction, rational_matrix_rank

    _fields(q, ("first", "second", "base", "basis"), ("direction", "pencil"))
    if ("direction" in q) == ("pencil" in q):
        raise ValueError("Supply exactly one certificate, a direction or a pencil")
    if not isinstance(q["base"], list) or not q["base"]:
        raise ValueError("Supply a base point of positive dimension")
    n = len(q["base"])
    base = _vector(q["base"], n)
    forms: list[list[list[Fraction]]] = []
    for key in ("first", "second"):
        if not isinstance(q[key], list) or len(q[key]) != n:
            raise ValueError("Supply two square symmetric forms matching the base point")
        form = [_vector(row, n) for row in q[key]]
        if any(form[i][j] != form[j][i] for i in range(n) for j in range(i + 1, n)):
            raise ValueError("Both response matrices must be symmetric")
        forms.append(form)
    if not isinstance(q["basis"], list) or not q["basis"]:
        raise ValueError("Supply a nonempty list of allowed basis vectors")
    basis = [_vector(row, n) for row in q["basis"]]
    d = len(basis)
    if rational_matrix_rank(basis) != d:
        raise ValueError("Allowed basis vectors must be linearly independent")
    for form in forms:
        form_base = [sum((form[i][j] * base[j] for j in range(n)), Fraction(0)) for i in range(n)]
        if any(_dot(brow, form_base) != 0 for brow in basis):
            raise ValueError("The allowed subspace must annihilate both base-point cross terms")
    restricted_forms: list[list[list[Fraction]]] = []
    for form in forms:
        # B * F * B^T (d x d)
        fb_t = [[_dot(form[i], basis[r]) for r in range(d)] for i in range(n)]
        restricted = [[sum((basis[l][i] * fb_t[i][r] for i in range(n)), Fraction(0)) for r in range(d)] for l in range(d)]
        restricted_forms.append(restricted)
    first_r, second_r = restricted_forms
    if "direction" in q:
        valid = common_null_direction(first_r, second_r, _vector(q["direction"], d))
        conclusion = "all_strength_direction" if valid else "inconclusive"
    else:
        valid = definite_pencil_obstruction(first_r, second_r, _vector(q["pencil"], 2))
        conclusion = "no_nonzero_direction" if valid else "inconclusive"
    return {"mode": q["mode"], "allowed_dimension": d, "real_alternative_complete": d >= 3,
            "valid_certificate": bool(valid), "conclusion": conclusion}


CHECKS = {"normalized-radius": normalized_radius, "rounded-tree": rounded_tree,
          "channel-modulus": channel_modulus, "two-quadratics": two_quadratics}


def certify(request):
    mode = request.get("mode")
    if not isinstance(mode, str) or mode not in CHECKS:
        raise ValueError("Choose one of " + ", ".join(CHECKS))
    return CHECKS[mode](request)


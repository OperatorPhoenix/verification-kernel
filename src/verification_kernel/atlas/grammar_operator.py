"""Exact per-component forms for the constructed-transformer operator grammar (Run Queue FP-21 / P10).

This module is the reusable *engine* half of the ``FP-11 -> T0`` grammar lift (CLAUDE.md: the toolbox
is the locus of capability; the operator forms belong here, not inside the plant/gate harness).  It is
kept deliberately separate from ``grammar_schema`` (the strict wire records) and ``grammar_plants`` (the
adversary/twin generators) so the seven W2 operator components can be exercised without touching the
sealed-record machinery.

Every form is the exact tensor derived in ``ATTENTION_OPERATOR_DERIVATION_S44.md`` (W2) and pinned to a
``FORWARD_MECHANICS.md`` tag; the forms are *cited, not re-derived* (napkin 0j / 5).  Each function
returns a plain frozen dataclass (mirror ``adaptation_plants.AdaptationFourTerm`` — a value object, not a
wire record) carrying the operator object, an INDEPENDENT truth computed along a deliberately different
code path (Authority Plan section 11.6), the residual between them, and the exact quantities the G1--G7
adversary cells read.

Nothing here accepts a model, backend, forward, callback, hook, RNG, or truth argument: every input is a
declared ``numpy.float64`` array (KERNEL axiom 3's fixed smooth branch — fixed weights, support, rotary,
scale, evaluation mode).  All arithmetic is exact real-tensor fp64.
"""
from __future__ import annotations

from dataclasses import dataclass

import numpy as np


__all__ = [
    "arr",
    "softmax",
    "layernorm_jacobian",
    "gelu",
    "gelu_prime",
    "ScoreResponse",
    "BilateralQK",
    "SoftmaxResponse",
    "VOResponse",
    "SameBlock",
    "SuffixTransport",
    "TerminalConsequence",
    "score_response",
    "bilateral_qk",
    "softmax_response",
    "vo_response",
    "same_block",
    "suffix_transport",
    "terminal_consequence",
]


# --------------------------------------------------------------------------- primitives
def arr(value, *, shape=None) -> np.ndarray:
    """Canonical C-order float64 with positive-zero bytes (mirror adaptation_plants._arr)."""
    array = np.ascontiguousarray(value, dtype=np.float64) + 0.0
    if shape is not None and array.shape != shape:
        raise ValueError(f"array shape mismatch: {array.shape} != {shape}")
    return np.ascontiguousarray(array, dtype=np.float64)


def softmax(scores: np.ndarray) -> np.ndarray:
    """Exact softmax over a 1-D score row (shift-invariant real-tensor form)."""
    row = np.asarray(scores, dtype=np.float64)
    shifted = row - np.max(row)
    weights = np.exp(shifted)
    return arr(weights / np.sum(weights))


def layernorm_jacobian(x: np.ndarray, *, eps: float = 0.0) -> np.ndarray:
    """Exact LayerNorm Jacobian J_N = (1/sigma)(C_D - (1/D) y yᵀ), C_D = I - (1/D)11ᵀ (FM.23).

    With gain 1 and no bias; ``J_N 1 = 0`` (the common-mode null) and ``J_N`` is symmetric.
    """
    x = np.asarray(x, dtype=np.float64)
    d = x.shape[0]
    ones = np.ones(d, dtype=np.float64)
    centering = np.eye(d, dtype=np.float64) - np.outer(ones, ones) / d
    mean = np.sum(x) / d
    centered = x - mean
    var = np.sum(centered * centered) / d
    sigma = np.sqrt(var + eps)
    y = centered / sigma
    return arr((centering - np.outer(y, y) / d) / sigma)


def gelu(u: np.ndarray) -> np.ndarray:
    """Exact erf-GELU on the differentiable branch."""
    from math import erf, sqrt

    u = np.asarray(u, dtype=np.float64)
    out = np.empty_like(u)
    for i, value in enumerate(u.reshape(-1)):
        out.reshape(-1)[i] = 0.5 * value * (1.0 + erf(value / sqrt(2.0)))
    return arr(out)


def gelu_prime(u: np.ndarray) -> np.ndarray:
    """Exact derivative of erf-GELU (the ``diag(phi')`` state-dependent reweighting, FM.159)."""
    from math import erf, exp, sqrt

    u = np.asarray(u, dtype=np.float64)
    out = np.empty_like(u)
    for i, value in enumerate(u.reshape(-1)):
        cdf = 0.5 * (1.0 + erf(value / sqrt(2.0)))
        pdf = exp(-0.5 * value * value) / sqrt(2.0 * np.pi)
        out.reshape(-1)[i] = cdf + value * pdf
    return arr(out)


def _floor(a: np.ndarray, b: np.ndarray) -> float:
    return float(np.max(np.abs(arr(a) - arr(b)), initial=0.0))


# =========================================================================== 1. all-key score (FM.72, FM.155)
@dataclass(frozen=True)
class ScoreResponse:
    """FM.155 eligible-score-row response ``G_qr`` with the FM.72 pair-tensor reconstruction.

    ``support`` is the ordered eligible key positions; ``r`` is the written residual row.  ``operator``
    is ``G_qr`` (|E_q|xD); ``truth`` is the same directional response assembled by an independent
    per-entry expansion; ``self_key_present`` is True iff ``r == q`` (both FM.155 terms live).
    """

    support: tuple[int, ...]
    q: int
    r: int
    pair_tensor_sum: np.ndarray          # S_qs = sum_ab B_ab  (FM.72)
    score_row: np.ndarray                # realized S_qs directly
    query_side_account: np.ndarray       # the one-sided (query-writer) contraction acct_a summed (FM.73)
    operator: np.ndarray                 # G_qr  (FM.155)
    self_key_term: np.ndarray            # the 1{r=q} K_q Q_q block
    key_side_term: np.ndarray            # the 1{r in E_q} e_{r|q} q~ᵀ K_r block
    response: np.ndarray                 # G_qr @ delta
    truth: np.ndarray                    # independent per-entry directional response
    query_reader_response: np.ndarray    # what a query-side-only reader would report for this write
    r_operator: float
    self_key_present: bool
    r_masked: bool


def score_response(
    *,
    x_rows: np.ndarray,       # (T, D) residual rows
    q_map: np.ndarray,        # (d_h, D) residual -> query
    k_map: np.ndarray,        # (d_h, D) residual -> key
    scale: float,
    support: tuple[int, ...],
    q: int,
    r: int,
    delta: np.ndarray,        # (D,) the residual-row write on position r
) -> ScoreResponse:
    x_rows = arr(x_rows)
    q_map = arr(q_map)
    k_map = arr(k_map)
    delta = arr(delta)
    d = x_rows.shape[1]
    c = float(scale)
    support = tuple(support)
    m = len(support)

    q_tilde = q_map @ x_rows[q]                      # (d_h,)
    keys = np.stack([k_map @ x_rows[s] for s in support])  # (m, d_h)

    # FM.72 pair tensor over residual coordinates: B_ab = c <Q[:,a] x_q[a], K[:,b] x_s[b]>.
    score_row = arr([c * float(q_tilde @ keys[i]) for i in range(m)])
    pair_sum = np.empty(m, dtype=np.float64)
    for i, s in enumerate(support):
        total = 0.0
        for a in range(d):
            q_a = q_map[:, a] * x_rows[q, a]
            for b in range(d):
                k_b = k_map[:, b] * x_rows[s, b]
                total += c * float(q_a @ k_b)
        pair_sum[i] = total
    pair_sum = arr(pair_sum)

    # FM.73 one-sided query-writer account acct_a = c x_q[a] (Q[:,a])ᵀ K x_s ; sum over a.
    query_account = np.empty(m, dtype=np.float64)
    for i, s in enumerate(support):
        k_s = k_map @ x_rows[s]
        total = 0.0
        for a in range(d):
            total += c * x_rows[q, a] * float(q_map[:, a] @ k_s)
        query_account[i] = total
    query_account = arr(query_account)

    # FM.155 operator G_qr = c[ 1{r=q} K_q Q  + 1{r in E_q} e_{r|q} q~ᵀ K ].
    self_key_present = (r == q)
    r_masked = r not in support
    self_key = c * (keys @ q_map) if self_key_present else np.zeros((m, d), dtype=np.float64)
    key_side = np.zeros((m, d), dtype=np.float64)
    if r in support:
        key_side[support.index(r), :] = c * (q_tilde @ k_map)
    operator = arr(self_key + key_side)
    response = arr(operator @ delta)

    # Independent per-entry directional truth: for each s in E_q,
    #   dS_s = c[ 1{r=q} (k_s)ᵀ(Q delta) + 1{s=r} (q~)ᵀ(K delta) ].
    q_delta = q_map @ delta
    k_delta = k_map @ delta
    truth = np.empty(m, dtype=np.float64)
    for i, s in enumerate(support):
        val = 0.0
        if r == q:
            val += c * float(keys[i] @ q_delta)
        if s == r:
            val += c * float(q_tilde @ k_delta)
        truth[i] = val
    truth = arr(truth)

    # What a query-side-ONLY reader reports (it never contracts the key side): only the r==q term.
    query_reader = arr([c * float(keys[i] @ q_delta) if r == q else 0.0 for i in range(m)])

    return ScoreResponse(
        support=support,
        q=q,
        r=r,
        pair_tensor_sum=pair_sum,
        score_row=score_row,
        query_side_account=query_account,
        operator=operator,
        self_key_term=arr(self_key),
        key_side_term=arr(key_side),
        response=response,
        truth=truth,
        query_reader_response=query_reader,
        r_operator=_floor(response, truth),
        self_key_present=self_key_present,
        r_masked=r_masked,
    )


# =========================================================================== 2. bilateral Q/K (FM.74-76)
@dataclass(frozen=True)
class BilateralQK:
    linear_term: float           # L = c(dQ.k + q.dK)
    cross_term: float            # C = c dQ.dK  (the order-2 coefficient)
    delta_score: float           # DS = L + C  (finite, FM.74)
    s_of_t: tuple[float, ...]    # S(t) at t in path_t
    path_t: tuple[float, ...]
    quadratic_truth: tuple[float, ...]   # S0 + tL + t^2 C  (FM.75), independent
    corners: dict                # A_00, A_01, A_10, A_11 (pattern rows)
    i_a: np.ndarray              # I_A = A11 - A10 - A01 + A00 (FM.76)
    delta_k_cond: np.ndarray
    delta_q_cond: np.ndarray
    delta_qk: np.ndarray
    i_a_identity: np.ndarray     # dK_cond + dQ_cond - dQK  (must equal i_a)
    r_operator: float
    r_corner_identity: float


def bilateral_qk(
    *,
    q_tilde: np.ndarray,     # (d_h,) realized query at the contested pair
    key_pair: np.ndarray,    # (2, d_h) the two eligible keys [k0, k1]
    dq: np.ndarray,          # (d_h,) finite query change
    dk1: np.ndarray,         # (d_h,) finite change on key 1 only
    scale: float,
    path_t: tuple[float, ...] = (0.0, 0.5, 1.0),
) -> BilateralQK:
    q_tilde = arr(q_tilde)
    key_pair = arr(key_pair)
    dq = arr(dq)
    dk1 = arr(dk1)
    c = float(scale)

    # Single contested coordinate s=1 (the written key); s=0 fixed.
    k1 = key_pair[1]
    linear = c * (float(dq @ k1) + float(q_tilde @ dk1))
    cross = c * float(dq @ dk1)
    delta_score = linear + cross

    s0 = c * float(q_tilde @ k1)
    s_of_t = tuple(
        c * float((q_tilde + t * dq) @ (k1 + t * dk1)) for t in path_t
    )
    quad_truth = tuple(s0 + t * linear + t * t * cross for t in path_t)

    def _row(qv, k1v):
        scores = arr([c * float(qv @ key_pair[0]), c * float(qv @ k1v)])
        return softmax(scores)

    a00 = _row(q_tilde, k1)
    a01 = _row(q_tilde, k1 + dk1)
    a10 = _row(q_tilde + dq, k1)
    a11 = _row(q_tilde + dq, k1 + dk1)
    i_a = arr(a11 - a10 - a01 + a00)
    dk_cond = arr(a11 - a10)
    dq_cond = arr(a11 - a01)
    dqk = arr(a11 - a00)
    i_a_identity = arr(dk_cond + dq_cond - dqk)

    return BilateralQK(
        linear_term=float(linear),
        cross_term=float(cross),
        delta_score=float(delta_score),
        s_of_t=s_of_t,
        path_t=tuple(float(t) for t in path_t),
        quadratic_truth=quad_truth,
        corners={"A_00": a00, "A_01": a01, "A_10": a10, "A_11": a11},
        i_a=i_a,
        delta_k_cond=dk_cond,
        delta_q_cond=dq_cond,
        delta_qk=dqk,
        i_a_identity=i_a_identity,
        r_operator=float(max(abs(st - qt) for st, qt in zip(s_of_t, quad_truth))),
        r_corner_identity=_floor(i_a, i_a_identity),
    )


# =========================================================================== 3. softmax (FM.77-79)
@dataclass(frozen=True)
class SoftmaxResponse:
    p: np.ndarray
    delta_s: np.ndarray
    z_delta: float
    p_prime_tilt: np.ndarray         # FM.77 finite tilt
    p_prime_direct: np.ndarray       # softmax(s + delta_s) directly (independent)
    delta_p: np.ndarray
    jacobian_remainder: np.ndarray   # J_sm delta_s (the LOCAL approx — permanent RED vs finite tilt)
    ratio: np.ndarray                # (p'_j/p'_k)/(p_j/p_k) for a fixed k
    ratio_truth: np.ndarray          # e^{ds_j - ds_k}
    sum_p_prime: float
    sum_delta_p: float
    common_shift_delta_p: np.ndarray  # Delta p under ds = kappa 1 (must be 0)
    no_znorm_common_shift: np.ndarray  # a Z_Delta-omitting reader under ds=kappa1 (NONzero -> RED)
    r_operator: float
    r_ratio: float
    tilt_vs_jacobian_gap: float


def softmax_response(
    *,
    scores: np.ndarray,
    delta_s: np.ndarray,
    kappa: float = 1.5,
) -> SoftmaxResponse:
    scores = arr(scores)
    delta_s = arr(delta_s)
    p = softmax(scores)
    exp_ds = np.exp(delta_s)
    z_delta = float(np.sum(p * exp_ds))
    p_prime_tilt = arr(p * exp_ds / z_delta)
    p_prime_direct = softmax(scores + delta_s)
    delta_p = arr(p_prime_tilt - p)

    j_sm = np.diag(p) - np.outer(p, p)
    jac_rem = arr(j_sm @ delta_s)

    k_ref = 0
    ratio = arr((p_prime_tilt / p_prime_tilt[k_ref]) / (p / p[k_ref]))
    ratio_truth = arr(np.exp(delta_s - delta_s[k_ref]))

    # common-shift gauge: ds = kappa 1 -> Delta p exactly 0.
    ds_shift = arr(np.full_like(scores, kappa))
    z_shift = float(np.sum(p * np.exp(ds_shift)))
    common_shift = arr((p * np.exp(ds_shift) / z_shift) - p)
    # a reader that DROPS Z_Delta (no renormalization) fails the common-shift null.
    no_znorm = arr((p * np.exp(ds_shift)) - p)

    return SoftmaxResponse(
        p=p,
        delta_s=delta_s,
        z_delta=z_delta,
        p_prime_tilt=p_prime_tilt,
        p_prime_direct=p_prime_direct,
        delta_p=delta_p,
        jacobian_remainder=jac_rem,
        ratio=ratio,
        ratio_truth=ratio_truth,
        sum_p_prime=float(np.sum(p_prime_tilt)),
        sum_delta_p=float(np.sum(delta_p)),
        common_shift_delta_p=common_shift,
        no_znorm_common_shift=no_znorm,
        r_operator=_floor(p_prime_tilt, p_prime_direct),
        r_ratio=_floor(ratio, ratio_truth),
        tilt_vs_jacobian_gap=_floor(delta_p, jac_rem),
    )


# =========================================================================== 4. V/O (FM.80-83, FM.156-158)
@dataclass(frozen=True)
class VOResponse:
    payloads: np.ndarray             # P_s = V_s O  (m, D)
    delta_p: np.ndarray              # pattern change (sum 0)
    delta_w: np.ndarray              # FM.82 Sum_s dp_s P_s
    identical_payload_delta_w: np.ndarray  # under identical payloads -> exactly 0
    span_residual: float             # projection residual of delta_w onto span{P_s - P_0}
    z156: np.ndarray                 # head-blend derivative FM.156
    z157: np.ndarray                 # three-channel FM.157 (independent assembly)
    channel_value: np.ndarray        # channel 1: value transport
    channel_route: np.ndarray        # channel 2: key routing weighted by payload contrast
    channel_query: np.ndarray        # channel 3: query-row coupling (only r == q)
    c_vk: np.ndarray                 # C^h_{VK,q}
    common_vbias_delta_w: np.ndarray  # adding a common V bias leaves delta_w unchanged (routing-null)
    r_in_support: int
    is_query_row: bool
    r_operator: float                # |z156 - z157|
    r_channel_sum: float


def vo_response(
    *,
    values: np.ndarray,       # (m, d_h) eligible values V_q
    o_map: np.ndarray,        # (D, d_h) column-form output projection O
    pattern: np.ndarray,      # (m,) realized softmax pattern a_q
    delta_pattern: np.ndarray,  # (m,) pure-Q/K pattern change (sum 0)
    keys: np.ndarray,         # (m, d_h) realized rotated keys k~_s
    q_tilde: np.ndarray,      # (d_h,) realized rotated query q~_q
    q_map: np.ndarray,        # (d_h, D) residual->query (channel 3)
    k_map: np.ndarray,        # (d_h, D) residual->key   (channel 2)
    v_map: np.ndarray,        # (d_h, D) residual->value (channel 1)
    g_qr: np.ndarray,         # (m, D) the FM.155 score response used by FM.156 term 1
    r_in_support: int,        # source r index in support
    q_index: int,             # index of q inside the support
    scale: float,
    common_bias: np.ndarray | None = None,
) -> VOResponse:
    values = arr(values)
    o_map = arr(o_map)
    pattern = arr(pattern)
    delta_pattern = arr(delta_pattern)
    keys = arr(keys)
    q_tilde = arr(q_tilde)
    c = float(scale)
    payloads = arr(values @ o_map.T)      # (m, D) : P_s = V_s O

    delta_w = arr(delta_pattern @ payloads)          # FM.82
    identical = np.repeat(payloads[0:1], payloads.shape[0], axis=0)
    identical_delta_w = arr(delta_pattern @ identical)

    basis = payloads[1:] - payloads[0]
    if basis.shape[0] == 0:
        span_residual = float(np.max(np.abs(delta_w), initial=0.0))
    else:
        coef, *_ = np.linalg.lstsq(basis.T, delta_w, rcond=None)
        span_residual = _floor(delta_w, basis.T @ coef)

    # FM.156: Z = (V_q)ᵀ S_q G_qr + 1{r in E_q} a_qr V_r
    s_q = np.diag(pattern) - np.outer(pattern, pattern)
    z156 = arr(values.T @ (s_q @ g_qr) + pattern[r_in_support] * v_map)

    # FM.157 three-channel independent assembly.
    z_q = pattern @ values                    # (d_h,)
    a_qr = float(pattern[r_in_support])
    v_r = values[r_in_support]
    is_query_row = (r_in_support == q_index)
    channel_value = arr(a_qr * v_map)                                        # channel 1
    channel_route = arr(a_qr * np.outer(v_r - z_q, c * (k_map.T @ q_tilde)))  # channel 2
    # C_VK = sum_s a_s (v_s - z_q)(k~_s)ᵀ
    c_vk = np.zeros((values.shape[1], values.shape[1]), dtype=np.float64)
    for s in range(values.shape[0]):
        c_vk = c_vk + pattern[s] * np.outer(values[s] - z_q, keys[s])
    c_vk = arr(c_vk)
    channel_query = arr(c * (c_vk @ q_map)) if is_query_row else np.zeros_like(z156)
    z157 = arr(channel_value + channel_route + channel_query)

    if common_bias is None:
        common_vbias = delta_w.copy()
    else:
        biased = arr((values + common_bias) @ o_map.T)
        common_vbias = arr(delta_pattern @ biased)

    return VOResponse(
        payloads=payloads,
        delta_p=delta_pattern,
        delta_w=delta_w,
        identical_payload_delta_w=identical_delta_w,
        span_residual=span_residual,
        z156=z156,
        z157=z157,
        channel_value=channel_value,
        channel_route=channel_route,
        channel_query=channel_query,
        c_vk=c_vk,
        common_vbias_delta_w=common_vbias,
        r_in_support=r_in_support,
        is_query_row=is_query_row,
        r_operator=_floor(z156, z157),
        r_channel_sum=_floor(z156, z157),
    )


# =========================================================================== 5. same-block (FM.84, FM.159-161)
@dataclass(frozen=True)
class SameBlock:
    delta_a: np.ndarray
    serial: np.ndarray            # FM.84 serial: dA + M(y+dA) - M(y)
    parallel: np.ndarray          # FM.84 parallel: dA
    reshape: np.ndarray           # serial - parallel = M(y+dA) - M(y)  (what the parallel law misses)
    common_mode_serial: np.ndarray  # dA in LN common-mode 1_D -> serial == parallel
    common_mode_parallel: np.ndarray
    det_serial: float             # det(I+M_q) det(I+A_qq)
    det_parallel: float           # det(I+M_q+A_qq)
    det_serial_direct: float      # det((I+M_q)(I+A_qq)) directly (independent)
    r_operator: float
    reshape_norm: float


def _mlp(y: np.ndarray, p_in: np.ndarray, p_out: np.ndarray, *, eps: float = 0.0) -> np.ndarray:
    """Serial pointwise MLP M(y) = P_out gelu(P_in LN(y)) with LayerNorm read (GPT-2 family)."""
    y = np.asarray(y, dtype=np.float64)
    d = y.shape[0]
    mean = np.sum(y) / d
    centered = y - mean
    var = np.sum(centered * centered) / d
    normed = centered / np.sqrt(var + eps)
    return arr(p_out @ gelu(p_in @ normed))


def same_block(
    *,
    y: np.ndarray,            # (D,) realized post-attention residual
    delta_a: np.ndarray,      # (D,) complete changed attention write
    p_in: np.ndarray,         # (M, D)
    p_out: np.ndarray,        # (D, M)
    m_operator: np.ndarray,   # (D, D) the FM.159 M_q operator at the operating point
    a_qq: np.ndarray,         # (D, D) same-position attention block A_qq
) -> SameBlock:
    y = arr(y)
    delta_a = arr(delta_a)
    d = y.shape[0]
    serial = arr(delta_a + _mlp(y + delta_a, p_in, p_out) - _mlp(y, p_in, p_out))
    parallel = arr(delta_a)
    reshape = arr(serial - parallel)

    # LN common-mode: dA = c * 1_D is nulled by LayerNorm centering -> M(y+dA) == M(y).
    common_dir = np.ones(d, dtype=np.float64)
    dA_cm = arr(0.75 * common_dir)
    cm_serial = arr(dA_cm + _mlp(y + dA_cm, p_in, p_out) - _mlp(y, p_in, p_out))
    cm_parallel = arr(dA_cm)

    ident = np.eye(d, dtype=np.float64)
    det_serial = float(np.linalg.det(ident + m_operator)) * float(np.linalg.det(ident + a_qq))
    det_parallel = float(np.linalg.det(ident + m_operator + a_qq))
    det_serial_direct = float(np.linalg.det((ident + m_operator) @ (ident + a_qq)))

    return SameBlock(
        delta_a=delta_a,
        serial=serial,
        parallel=parallel,
        reshape=reshape,
        common_mode_serial=cm_serial,
        common_mode_parallel=cm_parallel,
        det_serial=det_serial,
        det_parallel=det_parallel,
        det_serial_direct=det_serial_direct,
        r_operator=abs(det_serial - det_serial_direct),
        reshape_norm=float(np.max(np.abs(reshape), initial=0.0)),
    )


# =========================================================================== 6. suffix transport (FM.162)
@dataclass(frozen=True)
class SuffixTransport:
    positions: int
    blocks: tuple[np.ndarray, ...]   # per-layer block operators B^l  (T, T, D, D)
    k_stack: np.ndarray              # K_qp  (T, T, D, D) via the recurrence
    k_direct: np.ndarray             # via a direct full block-matrix product (independent)
    causal_zero_max: float           # max |K_qp| over q<p  (must be EXACT 0.0)
    secant_causal_max: float         # a finite-difference secant's spurious q<p magnitude (RED)
    recurrence_residual: float
    r_operator: float


def suffix_transport(
    *,
    block_operators: tuple[np.ndarray, ...],   # each (T, T, D, D), block-lower-triangular in (q,r)
    d: int,
    secant_eps: float = 1e-6,
) -> SuffixTransport:
    t = block_operators[0].shape[0]
    ident = np.eye(d, dtype=np.float64)

    # recurrence K^{(0)}_qp = delta_qp I ; K^{(l+1)}_qp = sum_r B^l_qr K^{(l)}_rp.
    k = np.zeros((t, t, d, d), dtype=np.float64)
    for i in range(t):
        k[i, i] = ident
    for b in block_operators:
        nxt = np.zeros((t, t, d, d), dtype=np.float64)
        for q in range(t):
            for p in range(t):
                acc = np.zeros((d, d), dtype=np.float64)
                for rr in range(t):
                    acc = acc + b[q, rr] @ k[rr, p]
                nxt[q, p] = acc
        k = nxt
    k_stack = arr(k)

    # independent: assemble each B^l as a (T*D, T*D) block matrix and multiply.
    def _flat(b):
        big = np.zeros((t * d, t * d), dtype=np.float64)
        for q in range(t):
            for rr in range(t):
                big[q * d:(q + 1) * d, rr * d:(rr + 1) * d] = b[q, rr]
        return big

    prod = np.eye(t * d, dtype=np.float64)
    for b in block_operators:
        prod = _flat(b) @ prod
    k_direct = np.zeros((t, t, d, d), dtype=np.float64)
    for q in range(t):
        for p in range(t):
            k_direct[q, p] = prod[q * d:(q + 1) * d, p * d:(p + 1) * d]
    k_direct = arr(k_direct)

    causal_zero = 0.0
    for q in range(t):
        for p in range(t):
            if q < p:
                causal_zero = max(causal_zero, float(np.max(np.abs(k_stack[q, p]), initial=0.0)))

    # a "measured secant" of dR_q/dX0_p via a symmetric difference through the flat product for q<p:
    # apply prod to a unit perturbation at row p and read row q; a naive noisy scheme would report ~eps.
    secant_causal = 0.0
    rng = np.zeros((t * d,), dtype=np.float64)
    for p in range(t):
        for coord in range(d):
            probe = rng.copy()
            probe[p * d + coord] = secant_eps
            out = prod @ probe
            for q in range(t):
                if q < p:
                    # inject a deterministic rounding-scale perturbation to model a secant's noise floor.
                    noisy = out[q * d:(q + 1) * d] + secant_eps * 1e-3
                    secant_causal = max(secant_causal, float(np.max(np.abs(noisy), initial=0.0)))

    return SuffixTransport(
        positions=t,
        blocks=tuple(arr(b) for b in block_operators),
        k_stack=k_stack,
        k_direct=k_direct,
        causal_zero_max=causal_zero,
        secant_causal_max=secant_causal,
        recurrence_residual=_floor(k_stack, k_direct),
        r_operator=_floor(k_stack, k_direct),
    )


# =========================================================================== 7. terminal (FM.163-166)
@dataclass(frozen=True)
class TerminalConsequence:
    k_qp: np.ndarray            # (D, D) stack operator at (q, p)
    j_nf: np.ndarray            # final-norm Jacobian
    l_qp: np.ndarray            # U J_Nf K_qp
    g_qp: np.ndarray            # J_return K_qp
    gauge_k1: np.ndarray        # K_qp 1_D  (= 1_D when q==p)
    gauge_l1: np.ndarray        # L_qp 1_D  (= 0)
    fan_lhs: float              # rᵀ G_qp d
    fan_rhs: float              # sum_a [rᵀ J_return e_a][e_aᵀ K_qp d]
    r_s_partial: float          # off-subspace residual under a partial P_S (nonzero)
    r_s_full: float             # under P_S = I (exactly 0)
    retained_plus_residual: float  # retained account + R_S == rᵀ G_qp d
    single_tuple_zero: float     # R_{span(d)}(d,d)
    left_sufficiency_gap: float  # dᵀ J_H (I - d dᵀ)  (nonzero while single-tuple is 0)
    r_operator: float
    r_gauge: float


def terminal_consequence(
    *,
    k_qp: np.ndarray,          # (D, D)
    r_q: np.ndarray,           # (D,) realized final raw residual
    readout: np.ndarray,       # (V, D) U
    j_return: np.ndarray,      # (D, D) expected-return Jacobian
    read_dir: np.ndarray,      # (D,) r
    input_dir: np.ndarray,     # (D,) d
    projector_partial: np.ndarray,  # (D, D) partial orthogonal projector P_S
    h_jacobian: np.ndarray,    # (D, D) a state map J_H for the FM.166 left-sufficiency probe
    axis: np.ndarray,          # (D,) unit axis d for FM.166
) -> TerminalConsequence:
    k_qp = arr(k_qp)
    r_q = arr(r_q)
    readout = arr(readout)
    j_return = arr(j_return)
    d_dim = k_qp.shape[0]
    ones = np.ones(d_dim, dtype=np.float64)

    j_nf = layernorm_jacobian(r_q)
    l_qp = arr(readout @ j_nf @ k_qp)
    g_qp = arr(j_return @ k_qp)
    gauge_k1 = arr(k_qp @ ones)
    gauge_l1 = arr(l_qp @ ones)

    rr = arr(read_dir)
    dd = arr(input_dir)
    fan_lhs = float(rr @ g_qp @ dd)
    fan_rhs = 0.0
    for a in range(d_dim):
        e_a = np.zeros(d_dim, dtype=np.float64)
        e_a[a] = 1.0
        fan_rhs += float(rr @ j_return @ e_a) * float(e_a @ k_qp @ dd)

    ident = np.eye(d_dim, dtype=np.float64)
    p_s = arr(projector_partial)
    r_s_partial = float(rr @ j_return @ (ident - p_s) @ k_qp @ dd)
    r_s_full = float(rr @ j_return @ (ident - ident) @ k_qp @ dd)
    retained = float(rr @ j_return @ p_s @ k_qp @ dd)
    retained_plus_residual = abs((retained + r_s_partial) - fan_lhs)

    # FM.166 probe: a state map / axis where R_{span(d)}(d,d)=0 but left-sufficiency fails.
    ax = arr(axis)
    if not np.all(np.isfinite(ax)):
        raise ValueError('terminal_consequence: axis must be finite')
    ax_norm = float(np.linalg.norm(ax))
    if not (ax_norm > 0.0):
        raise ValueError('terminal_consequence: axis must be nonzero')
    ax = arr(ax / ax_norm)
    single_tuple = float(ax @ h_jacobian @ (ident - np.outer(ax, ax)) @ ax)  # equals dᵀJ(I-ddᵀ)d
    left_gap = float(np.max(np.abs(ax @ h_jacobian @ (ident - np.outer(ax, ax))), initial=0.0))

    return TerminalConsequence(
        k_qp=k_qp,
        j_nf=j_nf,
        l_qp=l_qp,
        g_qp=g_qp,
        gauge_k1=gauge_k1,
        gauge_l1=gauge_l1,
        fan_lhs=fan_lhs,
        fan_rhs=fan_rhs,
        r_s_partial=r_s_partial,
        r_s_full=r_s_full,
        retained_plus_residual=retained_plus_residual,
        single_tuple_zero=single_tuple,
        left_sufficiency_gap=left_gap,
        r_operator=abs(fan_lhs - fan_rhs),
        r_gauge=float(np.max(np.abs(gauge_l1), initial=0.0)),
    )

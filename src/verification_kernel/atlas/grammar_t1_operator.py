"""Exact delta forms for the GPTNeoX-family operator-grammar sibling class ``T1`` (Run Queue FP-22 / P12).

This module is the reusable *engine* half of the P12-B wave — the three ``T1`` deltas of Run Queue
section 29.3, each as an exact fp64 value object with an INDEPENDENT truth computed along a
deliberately different code path (Authority Plan section 11.6):

- **Delta R** (section 29.3.1): the partial rotary operator ``PRot_t`` (FM.57/FM.58) in the native
  rotate-half convention, the two-block score split (relative map on the rotated block, position-free
  on the unrotated block), and the K-bias split fact — the FM line-3143 cancellation-destruction
  statement made block-exact (routing-null survives on exactly the ``d_h - d_r`` unrotated
  coordinates).
- **Delta P** (section 29.3.2): the parallel-residual assembly identities — FM.65 finite branch
  independence, the FM.84 parallel branch ``Δx = ΔA``, the structurally absent ``M_q A_qr`` route
  (the serial-law adversary), and the ``b_O`` operating-point fact.
- **Delta U** (section 29.3.3): the untied terminal readout — FM.169's second line identically zero
  on the declared untied path (FM.64), with the tied-assumption adversary's miss exactly computable.

Everything else the ``T1`` class needs is INHERITED from ``grammar_operator`` (section 29.3.4's
table) — the softmax/V/O/suffix/terminal forms are reused, never re-derived (napkin 0j / 5); this
module imports the shared primitives from there.  Floors follow napkin 10: ``== 0.0`` bars ONLY on
byte-identical code paths (an untouched coordinate block, a zero-matrix product, a same-path
re-evaluation); every recombined/reassociated difference states a reduction-eps-class bar (the s47
re-buy: a reassociated term SUM never gets a 0.0 bar).

Nothing here accepts a model, backend, forward, callback, hook, RNG, or truth argument: every input
is a declared ``numpy.float64`` array on the fixed smooth branch (fixed weights, support, positions,
rotary tables, scale, evaluation mode).  The native-witness half (the model-supplied tables, seam 5)
lives in ``grammar_t1_native``; plant/adversary generators live in ``grammar_t1_plants``.
"""
from __future__ import annotations

from dataclasses import dataclass

import numpy as np

from .grammar_operator import arr, gelu, softmax


__all__ = [
    "rotary_tables",
    "prot",
    "prot_matrix",
    "PartialRotaryScore",
    "KBiasSplit",
    "ParallelAssembly",
    "UntiedReadout",
    "partial_rotary_score",
    "k_bias_split",
    "parallel_assembly",
    "untied_readout",
]


def _max(value: np.ndarray) -> float:
    return float(np.max(np.abs(np.asarray(value, dtype=np.float64)), initial=0.0))


def _floor(a: np.ndarray, b: np.ndarray) -> float:
    return _max(np.asarray(a, dtype=np.float64) - np.asarray(b, dtype=np.float64))


# --------------------------------------------------------------------------- Delta R primitives
def rotary_tables(*, d_r: int, positions: int, base: float = 10000.0) -> tuple[np.ndarray, np.ndarray]:
    """DECLARED plant rotary tables (cos, sin), each ``(positions, d_r)``, rotate-half convention.

    The half-frequencies are ``base**(-2i/d_r)`` for ``i in 0..d_r/2-1`` (the NeoX default policy),
    duplicated across the two halves so ``cos[t] = [c_t, c_t]`` — the exact layout ``prot`` consumes.
    These are the PLANT'S declared state; a native witness must instead borrow the model's own tables
    (FM section 10.2.2 seam 5 — the tables are execution state, not a position-free formula).
    """
    if d_r % 2 != 0:
        raise ValueError(f"d_r must be even, got {d_r}")
    half = d_r // 2
    inv_freq = np.asarray([base ** (-2.0 * i / d_r) for i in range(half)], dtype=np.float64)
    angles = np.outer(np.arange(positions, dtype=np.float64), inv_freq)      # (T, half)
    cos = np.concatenate([np.cos(angles), np.cos(angles)], axis=1)           # (T, d_r)
    sin = np.concatenate([np.sin(angles), np.sin(angles)], axis=1)
    return arr(cos), arr(sin)


def prot(vec: np.ndarray, cos_row: np.ndarray, sin_row: np.ndarray, d_r: int) -> np.ndarray:
    """``PRot_t`` (FM.57), rotate-half convention on the first ``d_r`` head coordinates.

    ``out[:d_r] = v[:d_r]*cos + rotate_half(v[:d_r])*sin`` with ``rotate_half(x) = (-x[h:], x[:h])``,
    ``h = d_r/2``; coordinates ``d_r:`` pass through UNTOUCHED (byte-identical — the one legitimate
    exact-0.0 tie surface of the split).
    """
    v = arr(vec)
    cos_row = arr(cos_row)
    sin_row = arr(sin_row)
    rot = v[:d_r]
    half = d_r // 2
    rotate_half = np.concatenate([-rot[half:], rot[:half]])
    return arr(np.concatenate([rot * cos_row + rotate_half * sin_row, v[d_r:]]))


def prot_matrix(cos_row: np.ndarray, sin_row: np.ndarray, d_r: int, d_h: int) -> np.ndarray:
    """The explicit ``(d_h, d_h)`` orthogonal matrix realizing ``PRot_t`` (the independent code path).

    Block form on the two rotated halves: ``[[C, -S], [S, C]]`` with ``C = diag(cos[:h])``,
    ``S = diag(sin[h:])``; identity on the unrotated block.  Orthogonal because ``cos^2 + sin^2 = 1``
    per frequency (the residual is printed by ``partial_rotary_score``, never assumed).
    """
    half = d_r // 2
    m = np.eye(d_h, dtype=np.float64)
    c1 = np.diag(np.asarray(cos_row[:half], dtype=np.float64))
    c2 = np.diag(np.asarray(cos_row[half:d_r], dtype=np.float64))
    s1 = np.diag(np.asarray(sin_row[:half], dtype=np.float64))
    s2 = np.diag(np.asarray(sin_row[half:d_r], dtype=np.float64))
    m[:half, :half] = c1
    m[:half, half:d_r] = -s1
    m[half:d_r, :half] = s2
    m[half:d_r, half:d_r] = c2
    return arr(m)


# =========================================================================== Delta R (section 29.3.1)
@dataclass(frozen=True)
class PartialRotaryScore:
    d_r: int
    score_row: np.ndarray            # c <PRot_q(qbar), PRot_s(kbar_s)>  (the vector path)
    rotated_term: np.ndarray         # c <(R_q qbar)[:d_r], (R_s kbar_s)[:d_r]> per key
    unrotated_term: np.ndarray       # c <qbar[d_r:], kbar_s[d_r:]> per key (position-free)
    split_residual: float            # |score_row - (rotated + unrotated)|  (reassociation-class bar)
    relative_map_row: np.ndarray     # c <qbar[:d_r], (R_q^T R_s) kbar_s[:d_r]> + unrotated  (matrix path)
    relative_residual: float         # vector path vs matrix path (cross-code-path bar)
    passthrough_max: float           # max |PRot(v)[d_r:] - v[d_r:]|  (byte-identical: EXACT 0.0)
    isometry_residual: float         # same-position <PRot_t q, PRot_t k> vs <q, k>
    orthogonality_residual: float    # max |R^T R - I| over the used positions
    miss_identity: float             # identity rotary (the T0-shaped error) max score miss
    miss_wrong_block: float          # rotating coordinates d_h-d_r: instead (the wrong-block error)
    miss_wrong_dr: float             # d_r' = d_r/2 with the same tables
    miss_full: float                 # full-head rotary (the Llama-shaped error), if full tables given


def partial_rotary_score(
    *,
    q_bar: np.ndarray,               # (d_h,) pre-rotation query at position q
    k_bars: np.ndarray,              # (m, d_h) pre-rotation keys over the support
    cos: np.ndarray,                 # (T, d_r) declared tables
    sin: np.ndarray,                 # (T, d_r)
    q_pos: int,
    support: tuple[int, ...],
    d_r: int,
    scale: float,
    cos_full: np.ndarray | None = None,   # (T, d_h) tables for the full-rotary adversary
    sin_full: np.ndarray | None = None,
) -> PartialRotaryScore:
    q_bar = arr(q_bar)
    k_bars = arr(k_bars)
    d_h = q_bar.shape[0]
    c = float(scale)
    m = len(support)

    q_tilde = prot(q_bar, cos[q_pos], sin[q_pos], d_r)
    k_tildes = np.stack([prot(k_bars[i], cos[s], sin[s], d_r) for i, s in enumerate(support)])

    score_row = arr([c * float(q_tilde @ k_tildes[i]) for i in range(m)])
    rotated = arr([c * float(q_tilde[:d_r] @ k_tildes[i][:d_r]) for i in range(m)])
    unrotated = arr([c * float(q_bar[d_r:] @ k_bars[i][d_r:]) for i in range(m)])
    split_residual = _floor(score_row, rotated + unrotated)

    # independent matrix path: c <qbar[:d_r], (R_q^T R_s) kbar[:d_r]> + the unrotated term.
    r_q = prot_matrix(cos[q_pos], sin[q_pos], d_r, d_h)[:d_r, :d_r]
    relative_row = np.empty(m, dtype=np.float64)
    ortho_res = _max(r_q.T @ r_q - np.eye(d_r))
    for i, s in enumerate(support):
        r_s = prot_matrix(cos[s], sin[s], d_r, d_h)[:d_r, :d_r]
        ortho_res = max(ortho_res, _max(r_s.T @ r_s - np.eye(d_r)))
        rel = r_q.T @ r_s
        relative_row[i] = c * float(q_bar[:d_r] @ (rel @ k_bars[i][:d_r])) + unrotated[i]
    relative_row = arr(relative_row)

    passthrough = max(
        _max(q_tilde[d_r:] - q_bar[d_r:]),
        max((_max(k_tildes[i][d_r:] - k_bars[i][d_r:]) for i in range(m)), default=0.0),
    )
    same_pos_k = prot(k_bars[0], cos[q_pos], sin[q_pos], d_r)
    isometry = abs(float(q_tilde @ same_pos_k) - float(q_bar @ k_bars[0]))

    # adversaries (each a wrong law's realized score row vs the true one).
    ident_row = arr([c * float(q_bar @ k_bars[i]) for i in range(m)])
    miss_identity = _floor(ident_row, score_row)

    def _wrong_block(v, cr, sr):
        # rotate the LAST d_r coordinates instead of the first (the wrong-block error).
        head = v[: d_h - d_r]
        rot = v[d_h - d_r:]
        half = d_r // 2
        rotate_half = np.concatenate([-rot[half:], rot[:half]])
        return arr(np.concatenate([head, rot * cr + rotate_half * sr]))

    wb_q = _wrong_block(q_bar, cos[q_pos], sin[q_pos])
    wb_row = arr([
        c * float(wb_q @ _wrong_block(k_bars[i], cos[s], sin[s])) for i, s in enumerate(support)
    ])
    miss_wrong_block = _floor(wb_row, score_row)

    d_r_half = d_r // 2
    wd_q = prot(q_bar, cos[q_pos][:d_r_half], sin[q_pos][:d_r_half], d_r_half)
    wd_row = arr([
        c * float(wd_q @ prot(k_bars[i], cos[s][:d_r_half], sin[s][:d_r_half], d_r_half))
        for i, s in enumerate(support)
    ])
    miss_wrong_dr = _floor(wd_row, score_row)

    if cos_full is not None and sin_full is not None:
        fq = prot(q_bar, cos_full[q_pos], sin_full[q_pos], d_h)
        f_row = arr([
            c * float(fq @ prot(k_bars[i], cos_full[s], sin_full[s], d_h))
            for i, s in enumerate(support)
        ])
        miss_full = _floor(f_row, score_row)
    else:
        miss_full = float("nan")

    return PartialRotaryScore(
        d_r=d_r,
        score_row=score_row,
        rotated_term=rotated,
        unrotated_term=unrotated,
        split_residual=split_residual,
        relative_map_row=relative_row,
        relative_residual=_floor(score_row, relative_row),
        passthrough_max=passthrough,
        isometry_residual=isometry,
        orthogonality_residual=ortho_res,
        miss_identity=miss_identity,
        miss_wrong_block=miss_wrong_block,
        miss_wrong_dr=miss_wrong_dr,
        miss_full=miss_full,
    )


@dataclass(frozen=True)
class KBiasSplit:
    bias_scores: np.ndarray          # per-key c <q~_q, PRot_s(b)>  (the realized bias score row)
    rotated_part: np.ndarray         # per-key c <q~_q[:d_r], R_s b[:d_r]>  (position-dependent, LIVE)
    unrotated_part: np.ndarray       # per-key c <qbar[d_r:], b[d_r:]>  (identical floats per key)
    unrotated_spread: float          # max spread of unrotated_part (same-path bytes: EXACT 0.0)
    split_residual: float            # bias_scores vs rotated + unrotated (reassociation-class bar)
    delta_p_unrotated_only: np.ndarray  # softmax tilt under the unrotated half alone (common shift -> ~0)
    delta_p_full: np.ndarray         # softmax tilt under the full bias row (LIVE)
    delta_p_unrotated_max: float
    delta_p_full_max: float          # the whole-bias-routing-null adversary's exact pattern miss
    rotated_position_spread: float   # max spread of rotated_part across keys (> 0: the live half)


def k_bias_split(
    *,
    q_bar: np.ndarray,               # (d_h,) pre-rotation query at position q
    base_scores: np.ndarray,         # (m,) realized bias-free score row
    bias: np.ndarray,                # (d_h,) the position-independent pre-rotation K bias
    cos: np.ndarray,
    sin: np.ndarray,
    q_pos: int,
    support: tuple[int, ...],
    d_r: int,
    scale: float,
) -> KBiasSplit:
    q_bar = arr(q_bar)
    base_scores = arr(base_scores)
    bias = arr(bias)
    c = float(scale)
    m = len(support)

    q_tilde = prot(q_bar, cos[q_pos], sin[q_pos], d_r)
    rotated_bias = np.stack([prot(bias, cos[s], sin[s], d_r) for s in support])

    bias_scores = arr([c * float(q_tilde @ rotated_bias[i]) for i in range(m)])
    rotated_part = arr([c * float(q_tilde[:d_r] @ rotated_bias[i][:d_r]) for i in range(m)])
    unrotated_part = arr([c * float(q_bar[d_r:] @ bias[d_r:]) for _ in range(m)])
    unrotated_spread = float(np.max(unrotated_part) - np.min(unrotated_part))

    p = softmax(base_scores)

    def _tilt(ds: np.ndarray) -> np.ndarray:
        e = np.exp(ds)
        return arr(p * e / float(np.sum(p * e)) - p)

    delta_p_unrot = _tilt(unrotated_part)
    delta_p_full = _tilt(bias_scores)

    return KBiasSplit(
        bias_scores=bias_scores,
        rotated_part=rotated_part,
        unrotated_part=unrotated_part,
        unrotated_spread=unrotated_spread,
        split_residual=_floor(bias_scores, rotated_part + unrotated_part),
        delta_p_unrotated_only=delta_p_unrot,
        delta_p_full=delta_p_full,
        delta_p_unrotated_max=_max(delta_p_unrot),
        delta_p_full_max=_max(delta_p_full),
        rotated_position_spread=float(np.max(rotated_part) - np.min(rotated_part)),
    )


# =========================================================================== Delta P (section 29.3.2)
def _mlp_ln(x: np.ndarray, p_in: np.ndarray, p_out: np.ndarray) -> np.ndarray:
    """The erf-GELU MLP branch with a plain LayerNorm read (FM.62's shape; gamma=1, beta=0, eps=0)."""
    x = np.asarray(x, dtype=np.float64)
    d = x.shape[0]
    centered = x - np.sum(x) / d
    normed = centered / np.sqrt(np.sum(centered * centered) / d)
    return arr(p_out @ gelu(p_in @ normed))


@dataclass(frozen=True)
class ParallelAssembly:
    block_out: np.ndarray            # FM.63: x + A(x) + M(x)
    branch_delta: np.ndarray         # (x + a + m) - (x + m)  (the FM.65 recombined difference)
    r_fm65: float                    # |branch_delta - a_x|  (REASSOCIATION-class bar, never 0.0 — napkin 10)
    mlp_unmoved_by_delta_a: float    # M(x) byte-tie under a changed attention write (EXACT 0.0)
    parallel_delta_out: np.ndarray   # out' - out under delta_a  (recombined; ties delta_a at eps-class)
    r_fm84_parallel: float           # |parallel_delta_out - delta_a|
    serial_prediction: np.ndarray    # delta_a + M(x+delta_a) - M(x)  (the serial-law adversary)
    serial_reshape_miss: float       # max |serial_prediction - delta_a|  (> 0 on a generic member)
    mlp_unmoved_by_b_o: float        # M(x) byte-tie under an attention output-bias shift (EXACT 0.0)
    serial_b_o_shift: float          # what the serial sibling's same-layer MLP would move by (> 0)


def parallel_assembly(
    *,
    x: np.ndarray,                   # (D,) block input
    a_x: np.ndarray,                 # (D,) realized attention branch write A_l(x)
    delta_a: np.ndarray,             # (D,) a changed attention write
    b_o_shift: np.ndarray,           # (D,) an attention output-bias shift
    p_in: np.ndarray,                # (M, D)
    p_out: np.ndarray,               # (D, M)
) -> ParallelAssembly:
    x = arr(x)
    a_x = arr(a_x)
    delta_a = arr(delta_a)
    b_o_shift = arr(b_o_shift)

    m_x = _mlp_ln(x, p_in, p_out)
    m_x_again = _mlp_ln(x, p_in, p_out)                    # same path, same input: byte-identical
    block_out = arr(x + a_x + m_x)

    branch_delta = arr((x + a_x + m_x) - (x + m_x))        # FM.65, recombined in fp
    out_edited = arr(x + (a_x + delta_a) + _mlp_ln(x, p_in, p_out))
    parallel_delta_out = arr(out_edited - block_out)

    serial_prediction = arr(delta_a + _mlp_ln(x + a_x + delta_a, p_in, p_out)
                            - _mlp_ln(x + a_x, p_in, p_out))

    # the b_O operating-point fact: the parallel MLP reads x, so an attention output-bias shift
    # cannot move it; the serial sibling's same-layer MLP (reading y = x + A) moves.
    m_x_after_bo = _mlp_ln(x, p_in, p_out)
    serial_bo = _floor(_mlp_ln(x + a_x + b_o_shift, p_in, p_out), _mlp_ln(x + a_x, p_in, p_out))

    return ParallelAssembly(
        block_out=block_out,
        branch_delta=branch_delta,
        r_fm65=_floor(branch_delta, a_x),
        mlp_unmoved_by_delta_a=_floor(m_x, m_x_again),
        parallel_delta_out=parallel_delta_out,
        r_fm84_parallel=_floor(parallel_delta_out, delta_a),
        serial_prediction=serial_prediction,
        serial_reshape_miss=_floor(serial_prediction, delta_a),
        mlp_unmoved_by_b_o=_floor(m_x, m_x_after_bo),
        serial_b_o_shift=serial_bo,
    )


# =========================================================================== Delta U (section 29.3.3)
def _layernorm(x: np.ndarray) -> np.ndarray:
    x = np.asarray(x, dtype=np.float64)
    d = x.shape[0]
    centered = x - np.sum(x) / d
    return arr(centered / np.sqrt(np.sum(centered * centered) / d))


def _ln_jacobian(x: np.ndarray) -> np.ndarray:
    x = np.asarray(x, dtype=np.float64)
    d = x.shape[0]
    centered = x - np.sum(x) / d
    sigma = np.sqrt(np.sum(centered * centered) / d)
    c_d = np.eye(d) - np.ones((d, d)) / d
    normed = centered / sigma
    return arr((c_d - np.outer(normed, normed) / d) / sigma)


@dataclass(frozen=True)
class UntiedReadout:
    delta_margin_untied: float       # FM.169 line 1: (U_v - U_u) J_Nf (K_transport @ delta_e)
    delta_margin_loop: float         # the same, assembled coordinate-by-coordinate (independent path)
    r_assembly: float                # cross-path tie
    tied_line_magnitude: float       # |(1{v=i} - 1{u=i}) N_f(R)^T delta_e|  (the manufactured line-2)
    no_occurrence_delta: float       # line 1 under K_transport = 0: EXACT 0.0 (zero-matrix product)
    u_edit_direct: float             # a U-row edit's direct term (1{v=w} - 1{u=w}) N_f(R)^T delta_u
    u_edit_input_side: float         # its input-embedding term on the untied path: EXACT 0.0 (absent)
    tied_would_add: float            # what a tied implementation adds to the E_in edit (== tied_line_magnitude)


def untied_readout(
    *,
    r_q: np.ndarray,                 # (D,) realized final raw residual
    readout: np.ndarray,             # (V, D) U = embed_out (independent of E_in — FM.64)
    v_index: int,
    u_index: int,
    k_transport: np.ndarray,         # (D, D) declared Sum_{p: i_p = i} K_qp for the edited row i
    delta_e: np.ndarray,             # (D,) the E_in row edit
    edited_is_v: bool,               # whether the edited row index equals v (makes line-2 nonzero when tied)
    delta_u: np.ndarray,             # (D,) a U-row edit on row w = v_index
) -> UntiedReadout:
    r_q = arr(r_q)
    readout = arr(readout)
    k_transport = arr(k_transport)
    delta_e = arr(delta_e)
    delta_u = arr(delta_u)

    j_nf = _ln_jacobian(r_q)
    n_f = _layernorm(r_q)
    u_diff = arr(readout[v_index] - readout[u_index])

    transported = arr(k_transport @ delta_e)
    delta_margin = float(u_diff @ (j_nf @ transported))

    loop = 0.0                                              # independent coordinate loop
    jt = j_nf @ transported
    for a in range(r_q.shape[0]):
        loop += float(u_diff[a]) * float(jt[a])

    indicator = (1.0 if edited_is_v else 0.0)               # v == i chosen by the plant; u != i
    tied_line = abs(indicator * float(n_f @ delta_e))

    zero_transport = arr(np.zeros_like(k_transport) @ delta_e)
    no_occ = abs(float(u_diff @ (j_nf @ zero_transport)))

    u_direct = abs(float(n_f @ delta_u))                    # w == v_index: indicator 1 - 0
    u_input_side = 0.0                                      # structurally absent on the untied path

    return UntiedReadout(
        delta_margin_untied=delta_margin,
        delta_margin_loop=loop,
        r_assembly=abs(delta_margin - loop),
        tied_line_magnitude=tied_line,
        no_occurrence_delta=no_occ,
        u_edit_direct=u_direct,
        u_edit_input_side=u_input_side,
        tied_would_add=tied_line,
    )

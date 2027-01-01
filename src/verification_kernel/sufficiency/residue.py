"""sufficiency/residue.py — TIER 2: the trajectory / cycle residue (FM.507–FM.511).

THE HYBRID-TRAJECTORY GRAIN. For a finite directed event graph with vertex–edge incidence
`B ∈ R^{|V|×|E|}`, edge increments `𝓔 = [η_e] ∈ R^{M×|E|}`, and `Z` a basis of `ker B`:

    R_C = 𝓔 Z,        𝓔 = Φ B for some Φ   ⟺   R_C = 0                          [FM.507]

If memory were a vertex POTENTIAL φ, every cycle would telescope. So **a nonzero `R_C` PROVES that
the projected vertex — (controller state, source state, chart identity), or whatever coordinate the
caller projected onto — is not a sufficient Markov state for the declared recurrence.** This is an
exact obstruction, not a statistic.

`rank R_C` is a LOWER BOUND on omitted causal-state dimension and is basis-invariant (`R_C′ = R_C Q`
under `Z′ = ZQ`). The observability split is exact too:

    rank(H R_C) < rank(R_C)   ⟺   im(R_C) ∩ ker(H) ≠ {0}                         [FM.508]

— an omitted mode that a declared consumer `H` CANNOT SEE. On the frozen H49 plant the evaluator is
exactly such a blind consumer (`H_E R_C = 0` while `H_T R_C ≠ 0`): instantaneous evaluator coverage
does not imply temporal observability of complete causal state.

THE BASIS MATTERS FOR THE VALUE, NOT THE RANK. The residue's NUMBER is read in a declared cycle
basis; FM.509's "residue 3" is the net memory change around the loop, i.e. the coefficient in the
natural INTEGER fundamental-cycle basis (±1 per traversed edge). So `cycle_residue` builds the
integer fundamental cycle basis from a spanning forest in the DECLARED vertex/edge order
(deterministic) and reports `R_C` in it, while `basis_invariance_residual` independently verifies
that the RANK and the COLUMN SPACE are unchanged under a random change of basis.

VOID, NOT A FALSE PASS. A tape with no closed loop (a tree/forest: `dim ker B == 0`) carries NO
information about sufficiency. It returns `VOID(no_cycles)` — it must NOT return `R_C = 0` as if
that were a pass. This is the single most important VOID in the drawer: an acyclic tape is the
easiest way to manufacture a spurious "the projected state is sufficient" result.

THE ONE RULE OF EVIDENCE: pure arithmetic on a caller-supplied event tape. No model, no hook.
"""
from __future__ import annotations

from dataclasses import dataclass

import numpy as np

from .void import Void, is_void

__all__ = ["CycleResidue", "cycle_residue", "project_tape", "repeated_loop_pump"]

SEED = 20260713
RANK_TOL = 1e-9


@dataclass
class CycleResidue:
    """FM.507's exact obstruction to projected-state sufficiency."""

    R_C: object                     # 𝓔Z — (M, cycle_basis_dim), in the INTEGER fundamental basis
    rank: object                    # rank R_C — a LOWER BOUND on omitted causal-state dimension
    basis_invariance_residual: object   # rank + column-space invariance under Z′ = ZQ  (→ 0)
    cycle_basis_dim: int            # dim ker B = |E| − |V| + #components
    per_consumer_rank: object       # {name: rank(H R_C)}
    silent_modes: object            # {name: {silent_dim, basis, visible_to}} — FM.508
    r_alg: object                   # the Hodge closure ‖𝓔 − (𝓔_exact + 𝓔_circ)‖ → 0
    potential_fit_residual: object  # ‖𝓔 − Φ̂B‖_F — the least-squares potential's irreducible error
    circulation_norm: object        # ‖𝓔 Z_orth‖_F — ties potential_fit_residual (independent path)
    n_vertices: int
    n_edges: int
    n_components: int
    memory_dim: int
    void: object = None


# ================================================================== the tape → graph projection
def project_tape(events, project, increment):
    """Project an ordered EVENT TAPE onto a caller-declared vertex coordinate.

    `events`    : the ordered tape (any records — dicts, objects).
    `project(e, end)` : `end` ∈ {"start","end"} → a HASHABLE projected vertex id. THE PROJECTION IS
                  THE CALLER'S DECLARATION — it is precisely the coordinate whose sufficiency is
                  being tested (e.g. `(controller_state, chart_id)`).
    `increment(e)`    : the edge's memory/state increment, an (M,) array.

    Returns `(vertices, edges, increments)` ready for `cycle_residue`. Vertex order is
    first-appearance order (deterministic). TAPE CONTINUITY is checked: event i+1's start vertex must
    equal event i's end vertex — a discontinuous tape is a caller error, not a finding."""
    events = list(events)
    if not events:
        return [], [], np.zeros((0, 0), np.float64)
    vertices, index = [], {}

    def _vid(v):
        if v not in index:
            index[v] = len(vertices)
            vertices.append(v)
        return index[v]

    edges, incs, prev_end = [], [], None
    for i, e in enumerate(events):
        a, b = project(e, "start"), project(e, "end")
        if prev_end is not None and a != prev_end:
            raise ValueError(f"project_tape: tape is discontinuous at event {i}: start {a!r} != "
                             f"previous end {prev_end!r}")
        edges.append((_vid(a), _vid(b)))
        incs.append(np.asarray(increment(e), np.float64).ravel())
        prev_end = b
    M = incs[0].shape[0]
    if any(x.shape[0] != M for x in incs):
        raise ValueError("project_tape: increments have inconsistent memory dimension")
    return vertices, [(vertices[t], vertices[h]) for (t, h) in edges], np.column_stack(incs)


# ================================================================== the integer cycle basis
def _incidence(n_v, edge_idx):
    """B ∈ R^{|V|×|E|}: B[tail,e] = −1, B[head,e] = +1. Then for a vertex potential φ (a row vector),
    (φB)[e] = φ_head − φ_tail — i.e. `𝓔 = ΦB` says exactly "the increments telescope"."""
    B = np.zeros((n_v, len(edge_idx)), np.float64)
    for e, (t, h) in enumerate(edge_idx):
        B[t, e] -= 1.0
        B[h, e] += 1.0
    return B


def _fundamental_cycle_basis(n_v, edge_idx):
    """The INTEGER fundamental cycle basis (±1 coefficients) from a spanning forest built in the
    declared vertex/edge order — deterministic, and the basis in which the residue's VALUE is the
    net increment around the loop (FM.509's "residue 3"). Returns (Z, n_components)."""
    parent = list(range(n_v))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    tree, chords = [], []
    for e, (t, h) in enumerate(edge_idx):
        rt, rh = find(t), find(h)
        if rt != rh and t != h:
            parent[rt] = rh
            tree.append(e)
        else:
            chords.append(e)                       # a chord (or a self-loop) closes a cycle
    n_components = len({find(v) for v in range(n_v)}) if n_v else 0

    # adjacency over the spanning-forest edges only (undirected walk; orientation via the edge sign)
    adj = {v: [] for v in range(n_v)}
    for e in tree:
        t, h = edge_idx[e]
        adj[t].append((h, e, +1))                  # traversing e tail→head is the +1 direction
        adj[h].append((t, e, -1))

    def _path(src, dst):
        """The unique forest path src→dst as [(edge, sign)] — BFS in the declared order."""
        if src == dst:
            return []
        seen, queue, back = {src}, [src], {}
        while queue:
            v = queue.pop(0)
            for (u, e, s) in adj[v]:
                if u not in seen:
                    seen.add(u)
                    back[u] = (v, e, s)
                    if u == dst:
                        out, cur = [], dst
                        while cur != src:
                            p, e2, s2 = back[cur]
                            out.append((e2, s2))
                            cur = p
                        return out[::-1]
                    queue.append(u)
        raise ValueError("internal: forest path missing inside a connected component")

    Z = np.zeros((len(edge_idx), len(chords)), np.float64)
    for j, e in enumerate(chords):
        t, h = edge_idx[e]
        Z[e, j] = 1.0                              # traverse the chord tail→head …
        for (e2, s2) in _path(h, t):               # … then walk the forest back head→tail
            Z[e2, j] += float(s2)
    return Z, n_components


# ================================================================== FM.507 — the cycle residue
def cycle_residue(vertices, edges, increments, *, consumers=None, rank_tol=RANK_TOL, seed=SEED):
    """FM.507 — the EXACT obstruction to projected-state sufficiency on a finite event graph.

    `vertices`   : the declared vertex set (hashable ids; order fixes the basis construction).
    `edges`      : ordered (tail, head) pairs of vertex ids — the tape's directed events.
    `increments` : `𝓔`, shape (M, |E|) — the memory/state increment carried by each edge.
    `consumers`  : optional {name: H}, each H of shape (p, M) — the DECLARED consumer maps.

    Returns a `CycleResidue`. **Nonzero `R_C` PROVES the projected vertex is not a sufficient Markov
    state.** Zero proves potential exactness only on THIS audited graph and edge law — never
    universal causal-state completeness (FM.507 is explicit about this).

    A tree/forest (`cycle_basis_dim == 0`) returns `VOID(no_cycles)`: a tape with no closed loop
    carries NO information about sufficiency and must say so rather than returning `R_C = 0` as if
    it were a pass."""
    vertices = list(vertices)
    edges = list(edges)
    n_v, n_e = len(vertices), len(edges)
    E = np.asarray(increments, np.float64)
    if E.ndim == 1:
        E = E[None, :]
    M = E.shape[0] if E.size else 0

    def _voided(v, dim=0, comps=0):
        return CycleResidue(R_C=v, rank=v, basis_invariance_residual=v, cycle_basis_dim=dim,
                            per_consumer_rank=v, silent_modes=v, r_alg=v, potential_fit_residual=v,
                            circulation_norm=v, n_vertices=n_v, n_edges=n_e, n_components=comps,
                            memory_dim=M, void=v)

    if n_e == 0 or n_v == 0:
        return _voided(Void("empty_tape", {"n_vertices": n_v, "n_edges": n_e}))
    if E.shape[1] != n_e:
        raise ValueError(f"increments must be (M,|E|) with |E|={n_e}, got {E.shape}")
    if not np.all(np.isfinite(E)):
        raise ValueError("cycle_residue: increments must be finite")

    vid = {v: i for i, v in enumerate(vertices)}
    if len(vid) != n_v:
        raise ValueError("cycle_residue: duplicate vertex ids")
    try:
        edge_idx = [(vid[t], vid[h]) for (t, h) in edges]
    except KeyError as exc:
        raise ValueError(f"cycle_residue: edge names an undeclared vertex {exc.args[0]!r}") from exc

    if not np.all(np.isfinite(E)):
        raise ValueError('cycle_residue: edge table E must be finite')
    B = _incidence(n_v, edge_idx)
    Z, n_components = _fundamental_cycle_basis(n_v, edge_idx)
    cycle_dim = Z.shape[1]
    if not (cycle_dim == n_e - n_v + n_components):
        raise AssertionError("internal: cycle-space dimension mismatch")

    if cycle_dim == 0:
        # A TREE. dim ker B == 0: there is no closed loop, so the tape says NOTHING about
        # sufficiency. R_C = 0 here would be a false pass — refuse it.
        return _voided(Void("no_cycles", {"n_vertices": n_v, "n_edges": n_e,
                                          "n_components": n_components,
                                          "note": "a tape with no closed loop carries no "
                                                  "information about sufficiency"}),
                       0, n_components)

    kernel_residual = float(np.max(np.abs(B @ Z)))     # the integer basis IS in ker B, exactly
    R_C = E @ Z                                        # (M, cycle_dim) — FM.507, in natural units
    rank = int(np.linalg.matrix_rank(R_C, tol=rank_tol)) if R_C.size else 0

    # --- the Hodge split: 𝓔 = 𝓔·P_{im Bᵀ} + 𝓔·P_{ker B}; the closure is the r_alg identity ---
    Zo = np.linalg.svd(B)[2][np.linalg.matrix_rank(B, tol=rank_tol):].T   # orthonormal ker(B) basis
    if Zo.shape[1] != cycle_dim:                       # defensive: SVD nullity must match the count
        raise AssertionError(f"internal: SVD nullity {Zo.shape[1]} != cycle dim {cycle_dim}")
    circ = E @ Zo @ Zo.T                               # the circulation (non-telescoping) part
    exact_part = E - circ                              # the potential (telescoping) part
    r_alg = max(float(np.max(np.abs(exact_part + circ - E))), kernel_residual)
    circulation_norm = float(np.linalg.norm(E @ Zo, ord="fro"))
    Phi = np.linalg.lstsq(B.T, E.T, rcond=None)[0].T   # Φ̂ = argmin ‖𝓔 − ΦB‖  (the best potential)
    potential_fit_residual = float(np.linalg.norm(E - Phi @ B, ord="fro"))

    # --- basis invariance: Z′ = ZQ ⇒ R_C′ = R_C Q (rank + column space unchanged) ---
    rng = np.random.default_rng(int(seed))
    Q = rng.standard_normal((cycle_dim, cycle_dim))
    while abs(np.linalg.det(Q)) < 1e-6:
        Q = rng.standard_normal((cycle_dim, cycle_dim))
    R_C2 = E @ (Z @ Q)
    if rank > 0:
        U = np.linalg.svd(R_C, full_matrices=False)[0][:, :rank]
        col_space_gap = float(np.linalg.norm(R_C2 - U @ (U.T @ R_C2), ord="fro"))
    else:
        col_space_gap = float(np.linalg.norm(R_C2, ord="fro"))
    rank2 = int(np.linalg.matrix_rank(R_C2, tol=rank_tol)) if R_C2.size else 0
    basis_invariance_residual = max(col_space_gap, float(abs(rank2 - rank)),
                                    float(np.max(np.abs(R_C2 - R_C @ Q))))

    # --- FM.508: the observability split, per declared consumer ---
    per_consumer_rank, silent = {}, {}
    if consumers:
        Ubase = (np.linalg.svd(R_C, full_matrices=False)[0][:, :rank] if rank > 0
                 else np.zeros((M, 0)))
        for name, H in consumers.items():
            Hm = np.atleast_2d(np.asarray(H, np.float64))
            if Hm.shape[1] != M:
                raise ValueError(f"consumer {name!r}: H must be (p,{M}), got {Hm.shape}")
            per_consumer_rank[name] = int(np.linalg.matrix_rank(Hm @ R_C, tol=rank_tol))
        for name, H in consumers.items():
            Hm = np.atleast_2d(np.asarray(H, np.float64))
            silent_dim = rank - per_consumer_rank[name]
            if silent_dim > 0 and rank > 0:
                # im(R_C) ∩ ker(H): the modes of the residue this consumer cannot see (FM.508)
                HU = Hm @ Ubase
                Vh = np.linalg.svd(HU, full_matrices=True)[2]
                basis = Ubase @ Vh[np.linalg.matrix_rank(HU, tol=rank_tol):].T   # (M, silent_dim)
                visible = [o for o in consumers
                           if o != name and float(np.max(np.abs(
                               np.atleast_2d(np.asarray(consumers[o], np.float64)) @ basis))) > rank_tol]
            else:
                basis, visible = np.zeros((M, 0)), []
            silent[name] = dict(silent_dim=int(silent_dim), basis=basis, visible_to=visible,
                                observability_split=bool(silent_dim > 0))

    return CycleResidue(
        R_C=R_C, rank=rank, basis_invariance_residual=basis_invariance_residual,
        cycle_basis_dim=cycle_dim, per_consumer_rank=per_consumer_rank, silent_modes=silent,
        r_alg=r_alg, potential_fit_residual=potential_fit_residual,
        circulation_norm=circulation_norm, n_vertices=n_v, n_edges=n_e,
        n_components=n_components, memory_dim=M, void=None)


# ================================================================== FM.509 — the repeated-loop pump
def repeated_loop_pump(res, consumer_map, base_consumers, k_max, *, cycle=0):
    """FM.509 — the exact additive pump from repeating an identical projected loop `k` times.

    A nonzero residue is a STATE-FIBER TRANSLATION, not geometric curvature: the memory advances by
    `R_C` per lap and the consumers ride it linearly.

        m_k = k · R_C[:, cycle],        q_k = q_0 + H · m_k

    On the frozen H49 plant this is exactly `m_k = 3k`, `E_k = 3`, `T_k = 1 − 3k`, `D_k = 5/2 − 3k`.
    Returns `{"memory": (k_max+1, M), "consumers": (k_max+1, p)}`. VOIDs propagate."""
    if is_void(res.R_C):
        return res.R_C
    R = np.asarray(res.R_C, np.float64)[:, int(cycle)]
    H = np.atleast_2d(np.asarray(consumer_map, np.float64))
    q0 = np.asarray(base_consumers, np.float64).ravel()
    ks = np.arange(int(k_max) + 1)
    mem = ks[:, None] * R[None, :]                                   # m_k = k · R_C
    return dict(memory=mem, consumers=q0[None, :] + mem @ H.T, k=ks)  # q_k = q_0 + H m_k

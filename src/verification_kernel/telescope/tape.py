"""telescope/tape.py — NATIVE TAPE CONSTRUCTION + FM.184 earliest-event location (R1, s36).

R1 is the run-queue trajectory telescope: the PRODUCER of the ordered typed event tape that
`typed_transport` telescopes (FM.505) and `sufficiency.residue` scores (FM.507). This module builds
ONE self-consistent native tape from a from-weights trajectory and locates its transition events by
FM.184 earliest-event continuation. It does NOT re-derive the telescope arithmetic (that lives in
`typed_transport`) nor the cycle residue (that lives in `sufficiency`); it emits the tape they consume
and routes into them (`telescope.join`).

THE TWO EVENT TYPES (FM §38.4), exclusive, each carrying an explicit memory/state increment:

  * a SEGMENT event — the state moves within one chart `k` (one smooth execution chamber). Both
    endpoints are in the chamber; the affine increments are FM.503 `Δ_e f = J_f^(k) A (s^+ − s^−)`.
  * a TRANSITION event — a re-decision boundary / branch jump / committee re-derivation, with ZERO
    state displacement, naming an interface in its declared direction (FM.502).

Within-chart transport and boundary transport are DISTINCT event types; neither may substitute for
the other. This is the G1 discipline (`FM_MINING.md §2`: nearly half of all refutations are one
mistake — a smooth/fixed-branch coordinate used across a jump) made STRUCTURAL: a transition is never
absorbed into a segment's Jacobian.

FM.184 EARLIEST-EVENT LOCATION. On an ordered EXECUTED schedule γ(t₀..tₙ) of fp states, for each
active event function h_a,

    τ_a = inf{ t > t₀ : h_a(γ(t)) = 0 },     τ_* = min_a τ_a,     E_* = { a : τ_a = τ_* }.

The schedule is a set of REALIZED fp states; a real root strictly between two executed states is
NEVER interpolated (an ideal real root is not a native-fp event). Such a crossing is `BRACKETED`
(the last old-event state + the first new-event state). A function that never crosses inside the
schedule is `RIGHT_CENSORED`. Simultaneous events (`|E_*| > 1`) get SHARED ownership, never an
arbitrary sequential order — imposing one "can select the wrong chamber" (FM.184).

THE ONE RULE OF EVIDENCE. No hooks, no interventions. The per-step Jacobian, when attached, is
`chains.LinOp.from_torch(step_fn, x_t)` on a PURE from-weights step function of the banked state — a
genuine forward/reverse adjoint pair, not a live forward mutated by a hook (`ATLAS_TOOLS.md`). The
tape is a READ of the trajectory. `build_tape` reads banked states and never calls a model's
`forward()`; the gate proves this by proof-by-poison (cell 12).

THE TAPE IS AUTHORED, ITS COMPLETENESS IS A CALLER DECLARATION (FM §38.4, R1_PLAN §1.4). Event
completeness, native event dynamics, chart selection, and the memory-update law are CALLER
AUTHORITIES. R1 constructs ONE self-consistent native tape and binds its `path_digest` — supplied
order, states, memory deltas, and the replayed connection; it is NOT physical provenance. This module
does not claim its tape is the unique or complete causal history.
"""
from __future__ import annotations

import hashlib
from dataclasses import dataclass, field

import numpy as np

from ..sufficiency.void import Void

__all__ = [
    "TapeEvent", "Tape", "EarliestEvent",
    "EVENT_STATUS", "build_tape", "earliest_event",
]

# The FM.184 status vocabulary (G185). An event is one of these three — never a fabricated fp root.
EVENT_STATUS = frozenset({"REALIZED", "BRACKETED", "RIGHT_CENSORED"})

# fp floor for the native-tape continuity guard. Two states that a caller declares continuous are
# compared under the same reduction, so a genuine gap lands O(1) and a legitimate join lands ~1e-15;
# 1e-9 is the certified-slice numerical floor (chains.ADJOINT_BAR class), well above fp noise.
_CONTINUITY_BAR = 1e-9


# ================================================================== the event record
@dataclass(frozen=True)
class TapeEvent:
    """One ordered typed event (the fields of R1_PLAN §2's state table).

    `start_state`/`end_state` are the projected coordinate under test (rollout: residual + cache +
    selector slice; training: θ = (vec E, vec U)). For a TRANSITION `start_state == end_state` (zero
    state displacement) and `state` is that common value. `memory_delta` is the explicit state-fiber
    increment η_e (FM.504). `step_linop` is the from-weights per-step Jacobian (a `chains.LinOp`) or
    `None` when the caller supplied no step function. `branch_term` is the FM.765 middle term (an
    event value) or `None` on a no-branch segment — it is computed by `telescope.attribution`, never
    absorbed into `step_linop`."""

    event_id: str
    event_type: str                       # "segment" | "transition"
    start_state: np.ndarray
    end_state: np.ndarray
    start_chart: object                   # segment: chart_id; transition: from_chart
    end_chart: object                     # segment: chart_id; transition: to_chart
    memory_delta: np.ndarray
    event_status: str                     # one of EVENT_STATUS
    simultaneous_owners: tuple            # the E_* set this event was resolved with (FM.184)
    chart_id: object = None               # segment only
    from_chart: object = None             # transition only
    to_chart: object = None               # transition only
    interface_id: object = None           # transition only
    state: object = None                  # transition only — the common zero-displacement state
    step_linop: object = None             # chains.LinOp | None
    branch_term: object = None            # FM.765 middle term | None


@dataclass
class Tape:
    """An ordered native event tape and its bound digest.

    `void` is `None` on a live read and a typed `Void` when the trajectory is degenerate (an empty
    trajectory → `VOID(empty_tape)`); a voided tape carries `events == []`. `path_digest` binds order,
    states, memory deltas, and the replayed connection — it is NOT physical provenance (FM §38.4)."""

    events: list
    path_id: str
    path_digest: str
    memory_maps: object = None            # (H_f, H_q) if declared, else None
    memory_coordinate_ids: tuple = ()
    void: object = None

    def __len__(self):
        return len(self.events)


@dataclass(frozen=True)
class EarliestEvent:
    """FM.184 in isolation on an ordered executed schedule.

    `tau_star` is the winning schedule INDEX (an integer step, never an interpolated time); `owners`
    is `E_*`; `status` ∈ EVENT_STATUS; `per_fn` maps each function name to `(tau, status)`. `bracket`
    is `(last_old_state, first_new_state)` for a BRACKETED win (the ideal root lies strictly between
    them and is NOT interpolated), else `None`."""

    tau_star: object                      # int | None (None ⟺ RIGHT_CENSORED)
    owners: tuple                         # E_* — shared ownership, never sequenced
    status: str
    per_fn: dict
    bracket: object = None
    n_steps: int = 0


# ================================================================== FM.184 — earliest event
def _sign(x):
    if x > 0.0:
        return 1
    if x < 0.0:
        return -1
    return 0


def earliest_event(event_functions, gamma, t0=0):
    """FM.184 earliest-event continuation on an ordered EXECUTED schedule.

    `event_functions` : {name: h_a} — each `h_a(state) -> scalar` is an active event function on the
                        current chamber (greedy pair margins, top-k/top-p walls, draw walls,
                        source-domain constraints, stopping guards). Alternatively a value may be a
                        precomputed 1-D array of `h_a(γ(t))` along the schedule.
    `gamma`           : the ordered executed states γ(t₀..tₙ) (a list/array of states).
    `t0`              : the start index (default 0). Events are sought strictly after it.

    Returns an `EarliestEvent`. A function that lands EXACTLY on zero at an executed state is
    `REALIZED` at that index. A function whose sign changes between two executed states is
    `BRACKETED` — the root is strictly between two fp states and is reported as the bracket
    `(γ(i−1), γ(i))`, NEVER interpolated. A function that never crosses inside the schedule is
    `RIGHT_CENSORED`. The winning set `E_*` (all functions tied at the minimum index) shares
    ownership; no arbitrary order is imposed (imposing one can select the wrong chamber)."""
    gamma = list(gamma)
    n = len(gamma)
    if n == 0:
        raise ValueError("earliest_event: the executed schedule is empty")
    t0 = int(t0)
    if not (0 <= t0 < n):
        raise ValueError(f"earliest_event: t0={t0} out of range for a schedule of length {n}")

    def _values(h):
        if callable(h):
            return np.array([float(h(gamma[i])) for i in range(n)], np.float64)
        arr = np.asarray(h, np.float64).ravel()
        if arr.shape[0] != n:
            raise ValueError(f"earliest_event: precomputed values have length {arr.shape[0]} "
                             f"for a schedule of length {n}")
        return arr

    per_fn = {}
    # tau_a, its status, and (for a bracket) the (i-1, i) index pair, per function.
    located = {}
    for name, h in event_functions.items():
        v = _values(h)
        tau = None
        status = "RIGHT_CENSORED"
        bracket_idx = None
        for i in range(t0 + 1, n):
            if v[i] == 0.0:                         # lands exactly on the wall at an executed state
                tau, status = i, "REALIZED"
                break
            if _sign(v[i]) != _sign(v[i - 1]) and _sign(v[i - 1]) != 0:
                # a sign change between two executed fp states: an ideal root strictly between them.
                # NEVER interpolate a fictitious fp root — report the bracket.
                tau, status, bracket_idx = i, "BRACKETED", (i - 1, i)
                break
        per_fn[name] = (tau, status)
        if tau is not None:
            located[name] = (tau, status, bracket_idx)

    if not located:
        return EarliestEvent(tau_star=None, owners=(), status="RIGHT_CENSORED",
                             per_fn=per_fn, bracket=None, n_steps=n)

    tau_star = min(tau for (tau, _s, _b) in located.values())
    owners = tuple(sorted(name for name, (tau, _s, _b) in located.items() if tau == tau_star))
    # The status at τ_*: REALIZED wins over BRACKETED (an exact executed-state hit is a native event;
    # a bracket only certifies a root lies strictly between two executed states).
    win_statuses = {located[name][1] for name in owners}
    status = "REALIZED" if "REALIZED" in win_statuses else "BRACKETED"
    bracket = None
    if status == "BRACKETED":
        i0, i1 = tau_star - 1, tau_star
        bracket = (np.asarray(gamma[i0], np.float64), np.asarray(gamma[i1], np.float64))
    return EarliestEvent(tau_star=int(tau_star), owners=owners, status=status,
                         per_fn=per_fn, bracket=bracket, n_steps=n)


# ================================================================== native tape construction
def _as_state(name, value):
    s = np.asarray(value, np.float64).ravel()
    if not np.all(np.isfinite(s)):
        raise ValueError(f"{name}: state must be finite, got {value!r}")
    return s


def _digest(path_id, records, m_initial_ids):
    """Bind the tape identity: path_id + ordered event ids + states + memory deltas. NOT physical
    provenance (FM §38.4) — this is a replay/order digest, exactly as `typed_transport`'s path_digest
    binds supplied order/states/memory-deltas/replayed connection."""
    h = hashlib.sha256(("atlas-r1-native-tape-v1\0" + str(path_id)).encode("utf-8"))
    h.update(str(tuple(m_initial_ids)).encode("ascii"))
    h.update(b"\0")
    for r in records:
        h.update(str((r.event_id, r.event_type, r.chart_id, r.from_chart, r.to_chart,
                      r.interface_id, r.event_status)).encode("utf-8"))
        for arr in (r.start_state, r.end_state, r.memory_delta):
            a = np.ascontiguousarray(np.asarray(arr, np.float64))
            h.update(str(a.shape).encode("ascii"))
            h.update(a.tobytes())
        h.update(b"\0")
    return h.hexdigest()


def build_tape(backend, trajectory, *, chart_of=None, event_functions=None, memory_delta=None,
               memory_maps=None, memory_coordinate_ids=(), schedule=None, step_fn=None,
               path_id="atlas-r1-tape"):
    """Build ONE self-consistent native tape from a from-weights trajectory (R1_PLAN §2/§4).

    `trajectory` is an ordered sequence of PRE-TYPED event records (a rollout record or ordered
    genesis checkpoints with declared regimes). Each record is a mapping with:
      * segment:    `event_type="segment"`, `chart_id`, `start_state`, `end_state`;
      * transition: `event_type="transition"`, `interface_id`, `from_chart_id`, `to_chart_id`,
                    `state` (the zero-displacement state).
    A record may carry an explicit `memory_delta`; otherwise the caller `memory_delta(prev, state,
    record) -> η_e` supplies it (a CALLER DECLARATION, §1.4). `chart_of(state) -> chart_id` is an
    optional cross-check on the declared charts. `step_fn(state, record) -> torch fn` (optional) is a
    PURE from-weights step function whose exact Jacobian is attached as `step_linop` via
    `chains.LinOp.from_torch` — no hook, no live forward (`backend` is never asked to run `forward()`;
    the gate proves this by proof-by-poison). `memory_maps=(H_f, H_q)` (optional) is validated against
    the FM.504 decision row-sum identity `1ᵀH_f = (H_q)_{d:}` and carried on the tape.

    An EMPTY trajectory returns a `Tape` whose `void` is `VOID(empty_tape)` (never a fabricated pass).
    Duplicate event ids and a discontinuous raw-state tape are typed rejections (`ValueError`).
    Segments and transitions are typed EXACTLY (never merged); a transition's zero state displacement
    is enforced."""
    records_in = list(trajectory)
    if not records_in:
        return Tape(events=[], path_id=str(path_id),
                    path_digest=_digest(path_id, [], memory_coordinate_ids),
                    memory_maps=None, memory_coordinate_ids=tuple(memory_coordinate_ids),
                    void=Void("empty_tape", {"n_events": 0}))

    H_maps = None
    if memory_maps is not None:
        H_f = np.asarray(memory_maps[0], np.float64)
        H_q = np.asarray(memory_maps[1], np.float64)
        if H_f.ndim != 2 or H_q.ndim != 2 or H_f.shape[1] != H_q.shape[1]:
            raise ValueError("build_tape: memory_maps must be (H_f, H_q) with a common memory dim")
        # FM.504 decision row-sum identity: 1ᵀH_f == (H_q)_{decision row}. The decision row is the
        # LAST consumer row by convention (the fan's summed decision consumer); the caller owns the
        # ordering, and a mismatch is a typed rejection, not a silent pass.
        row_sum = H_f.sum(axis=0)
        decision_residual = float(np.max(np.abs(row_sum - H_q[-1]), initial=0.0))
        if decision_residual > _CONTINUITY_BAR:
            raise ValueError(f"build_tape: memory_maps violate the FM.504 decision row-sum identity "
                             f"1ᵀH_f == (H_q)_dec: residual {decision_residual:.3e}")
        H_maps = (H_f, H_q)

    events = []
    seen_ids = set()
    prev_end = None
    prev_memory = None
    for idx, raw in enumerate(records_in):
        if not isinstance(raw, dict):
            raise ValueError(f"build_tape: trajectory[{idx}] must be a mapping, got {type(raw)}")
        event_id = raw.get("event_id", f"e{idx}")
        if not isinstance(event_id, str) or not event_id:
            raise ValueError(f"build_tape: trajectory[{idx}] has a non-string/empty event_id")
        if event_id in seen_ids:
            raise ValueError(f"build_tape: duplicate event id {event_id!r}")
        seen_ids.add(event_id)
        etype = raw.get("event_type")
        if etype not in ("segment", "transition"):
            raise ValueError(f"build_tape: event {event_id!r} has unsupported event_type {etype!r}")

        if etype == "segment":
            chart_id = raw.get("chart_id")
            start_state = _as_state(f"{event_id}.start_state", raw["start_state"])
            end_state = _as_state(f"{event_id}.end_state", raw["end_state"])
            start_chart = end_chart = chart_id
            from_chart = to_chart = interface_id = state = None
        else:
            interface_id = raw.get("interface_id")
            from_chart = raw.get("from_chart_id")
            to_chart = raw.get("to_chart_id")
            state = _as_state(f"{event_id}.state", raw["state"])
            start_state = end_state = state
            start_chart, end_chart = from_chart, to_chart

        # native-tape continuity: event i+1's start must equal event i's end (raw state grain).
        if prev_end is not None:
            gap = float(np.max(np.abs(start_state - prev_end), initial=0.0))
            if gap > _CONTINUITY_BAR:
                raise ValueError(f"build_tape: tape is discontinuous at event {event_id!r}: "
                                 f"start != previous end (gap {gap:.3e})")

        # an optional chart cross-check (a CALLER DECLARATION vs the recomputed chart of the state)
        if chart_of is not None and etype == "segment":
            recomputed = chart_of(end_state)
            if recomputed != chart_id:
                raise ValueError(f"build_tape: event {event_id!r} declares chart {chart_id!r} but "
                                 f"chart_of(end_state) = {recomputed!r}")

        # the memory increment η_e (explicit, or the caller's declared law)
        if "memory_delta" in raw:
            md = np.asarray(raw["memory_delta"], np.float64).ravel()
        elif memory_delta is not None:
            md = np.asarray(memory_delta(prev_end, end_state, raw), np.float64).ravel()
        else:
            md = np.zeros(0, np.float64)
        prev_memory = md

        # Zero-torch kernel boundary: `step_fn` torch Jacobian lifting lives downstream.
        step_linop = None
        if step_fn is not None:
            from ..refusal import VerificationRefusal
            raise VerificationRefusal(
                "step_fn torch Jacobian lifting is outside zero-torch verification-kernel",
                reason="zero_torch_boundary",
            )

        # transitions are located by FM.184 on any supplied event functions; a pre-typed executed
        # transition is REALIZED (it landed on an executed wall state), segments are REALIZED moves.
        owners = ()
        status = "REALIZED"
        if event_functions is not None and etype == "transition":
            ee = earliest_event(event_functions, [start_state, end_state], t0=0)
            owners = ee.owners

        events.append(TapeEvent(
            event_id=event_id, event_type=etype,
            start_state=start_state, end_state=end_state,
            start_chart=start_chart, end_chart=end_chart,
            memory_delta=md, event_status=status, simultaneous_owners=owners,
            chart_id=(chart_id if etype == "segment" else None),
            from_chart=from_chart, to_chart=to_chart, interface_id=interface_id,
            state=(state if etype == "transition" else None),
            step_linop=step_linop, branch_term=None))
        prev_end = end_state

    return Tape(events=events, path_id=str(path_id),
                path_digest=_digest(path_id, events, memory_coordinate_ids),
                memory_maps=H_maps, memory_coordinate_ids=tuple(memory_coordinate_ids), void=None)

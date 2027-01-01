import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Transducer

A deterministic event transducer runs a word from a state, and a realization is compared with an ideal along one word by the chain of runs that hand the word from one to the other: exactly where observations subtract, within the sum of the steps where they have only a distance.
-/

section

/-!
## Event transducers, the mixed run and the fidelity law along one word

The bottom of the kernel's semantics (A8, lane ROOT): Mathlib alone is below it, so that the algebra
layer imports it and the interaction root's telescope is PROVED from the law along one word
(`flow_sub_telescope`, `Algebra/FiniteChanges.lean`, at the stage transducers).  Every declaration
here stood in `Semantics/Simulation.lean` until A8, which imports this module; the names and the
statements are unchanged.
-/

universe u₁ u₂ u₃ u₄

namespace VerificationKernel.Mechanics.Recovered

/-- A deterministic event transducer: a successor for every event, the output
the event emits, and the immediate observation of every state. -/
structure Transducer (S : Type u₁) (E : Type u₂) (O : Type u₃) (P : Type u₄) where
  step : S → E → S
  out : S → E → O
  obs : S → P

namespace Transducer

variable {S : Type u₁} {E : Type u₂} {O : Type u₃} {P : Type u₄}

/-- The state reached from `s` after the event word `w`. -/
def run (M : Transducer S E O P) : S → List E → S
  | s, [] => s
  | s, e :: w => M.run (M.step s e) w

/-- The observation trace of `w` from `s`: for each event, its output and the
immediate observation of the state it reaches.  The observation of `s` itself
is `M.obs s`; `fullTrace` packages both, so an immediate observation is
recorded at every boundary. -/
def trace (M : Transducer S E O P) : S → List E → List (O × P)
  | _, [] => []
  | s, e :: w => (M.out s e, M.obs (M.step s e)) :: M.trace (M.step s e) w

/-- The complete observation trace: the present observation and the trace. -/
def fullTrace (M : Transducer S E O P) (s : S) (w : List E) : P × List (O × P) :=
  (M.obs s, M.trace s w)

@[simp] theorem run_nil (M : Transducer S E O P) (s : S) : M.run s [] = s := rfl

@[simp] theorem run_cons (M : Transducer S E O P) (s : S) (e : E) (w : List E) :
    M.run s (e :: w) = M.run (M.step s e) w := rfl

@[simp] theorem trace_nil (M : Transducer S E O P) (s : S) : M.trace s [] = [] := rfl

@[simp] theorem trace_cons (M : Transducer S E O P) (s : S) (e : E) (w : List E) :
    M.trace s (e :: w) = (M.out s e, M.obs (M.step s e)) :: M.trace (M.step s e) w :=
  rfl

theorem run_append (M : Transducer S E O P) (s : S) (u v : List E) :
    M.run s (u ++ v) = M.run (M.run s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons e u ih => exact ih (M.step s e)

theorem trace_append (M : Transducer S E O P) (s : S) (u v : List E) :
    M.trace s (u ++ v) = M.trace s u ++ M.trace (M.run s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons e u ih =>
      simp only [List.cons_append, trace_cons, run_cons, ih]

theorem trace_length (M : Transducer S E O P) (s : S) (w : List E) :
    (M.trace s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih => simp [ih]

end Transducer

open Transducer

section MixedRun

/-! ### The two-run clause once, in both forms (A8, lanes SEAM and SEAM2)

For a word `w` and a realized start `t`, the MIXED RUN at `k` runs the realization for the first
`k` events, reads the state back, and runs the ideal for the rest (`Transducer.mixedObs`).  At `0`
it is the ideal's observation from the read-back start (`mixedObs_zero`); at the word's length it
is the ideal's observation of the read-back of the realized end (`mixedObs_length`), which the
fidelity law's `obs_embed` makes the realized observation; and two consecutive mixed runs differ
by ONE step, the ideal's step at the read-back state against the read-back of the realized step,
both followed by the same ideal tail (`mixedObs_eq_ideal_step`, `mixedObs_succ_eq_real_step`).

* Where observations subtract, the change between the ends is the sum of the one-step changes
  (`mixedObs_sub_telescope`).  The root's telescope `flow_sub_telescope` (`RC-G-TELE`, under R2) is
  this at the stage transducers of two stage families: its hybrid run IS the mixed run there
  (`SoundBand.stage_mixedObs`), and since A8 (lane ROOT) the telescope is PROVED so, through the law
  below, in the algebra layer, which imports this module.
* Where they only have a distance, the distance between the ends is at most the sum of the one-step
  distances (`mixedObs_dist_le_sum`), and under a bounded-defect simulation each step is at most its
  event's defect times the sensitivity of the word after it (`DefectSimulation.mixedObs_step_le`).
  The fidelity law's `DefectSimulation.accumulation` is PROVED from these; it has no other proof.
* **The law along one word, in both forms** (A8, lanes WORD and WORD2): the clause with each step
  read as the ideal's remaining computation from its own step and from the read-back of the realized
  step at the `k`-th visited state.  Its premises are asked at the pairs one word visits and nowhere
  else.  EXACT (`Transducer.exact_along`): where observations subtract, the realized observation less
  the ideal's IS the sum of the steps' differences.  The root's telescope is this at two stage
  families (proved so), and the fan of a chain about a reference (`SoundBand.reference_deviation_fan`)
  is the telescope's additive form, the reference in the ideal's place: the root stands on this law,
  and the fan on the root.  DISTANCE (`Transducer.fidelity_along`): with a bound `c k`
  on each step's distance the realized observation lies within their sum of the ideal's.  The
  bounded-defect simulation's accumulation supplies each `c k` from uniform fields (defect times
  sensitivity); the band of a chain about a reference (`SoundBand.reference_fan_norm_le`) is the same
  theorem with the reference in the ideal's place.  Where both forms make sense, a normed group of
  observations, the distance form is the norm of the exact one.

So the exact two-run telescope and the defect band are one chain of mixed runs read with a
subtraction and with a distance; the law for event systems and the band for chains are one
statement; and a chain's exact fan and its band come from that statement's two forms. -/

variable {S₁ S₂ E O₁ O₂ P : Type*}

namespace Transducer

/-- **The mixed run** at `k`: the realization `R` for the first `k` events of `w` from `t`, the
read-back `embed`, then the ideal `I` for the rest; its observation. -/
def mixedObs (I : Transducer S₁ E O₁ P) (R : Transducer S₂ E O₂ P) (embed : S₂ → S₁) (t : S₂)
    (w : List E) (k : ℕ) : P :=
  I.obs (I.run (embed (R.run t (w.take k))) (w.drop k))

variable (I : Transducer S₁ E O₁ P) (R : Transducer S₂ E O₂ P) (embed : S₂ → S₁) (t : S₂)

/-- At `0` the mixed run is the ideal's run from the read-back start. -/
@[simp] theorem mixedObs_zero (w : List E) :
    I.mixedObs R embed t w 0 = I.obs (I.run (embed t) w) := by
  simp [mixedObs]

/-- At the word's length it is the ideal's observation of the read-back realized end. -/
theorem mixedObs_length (w : List E) :
    I.mixedObs R embed t w w.length = I.obs (embed (R.run t w)) := by
  simp [mixedObs]

/-- The `k`-th mixed run is the ideal tail after the IDEAL's step at the read-back state. -/
theorem mixedObs_eq_ideal_step (w : List E) {k : ℕ} (hk : k < w.length) :
    I.mixedObs R embed t w k =
      I.obs (I.run (I.step (embed (R.run t (w.take k))) w[k]) (w.drop (k + 1))) := by
  rw [mixedObs, List.drop_eq_getElem_cons hk, run_cons]

/-- The `(k+1)`-th is the same ideal tail after the read-back of the REALIZED step. -/
theorem mixedObs_succ_eq_real_step (w : List E) {k : ℕ} (hk : k < w.length) :
    I.mixedObs R embed t w (k + 1) =
      I.obs (I.run (embed (R.step (R.run t (w.take k)) w[k])) (w.drop (k + 1))) := by
  rw [mixedObs, List.take_succ_eq_append_getElem hk, run_append, run_cons, run_nil]

/-- Along `e :: v` the later mixed runs are those of `v` from the realized step. -/
@[simp] theorem mixedObs_cons_succ (e : E) (v : List E) (k : ℕ) :
    I.mixedObs R embed t (e :: v) (k + 1) = I.mixedObs R embed (R.step t e) v k := by
  simp [mixedObs]

/-- **The two-run clause, exact form** (B1 (a)): where observations subtract, the change from the
ideal's observation to the realized end of the mixed run is the sum of its one-step changes. -/
theorem mixedObs_sub_telescope [AddCommGroup P] (w : List E) :
    I.mixedObs R embed t w w.length - I.mixedObs R embed t w 0 =
      ∑ k ∈ Finset.range w.length, (I.mixedObs R embed t w (k + 1) - I.mixedObs R embed t w k) :=
  (Finset.sum_range_sub (I.mixedObs R embed t w) w.length).symm

/-- **The two-run clause, distance form** (B1 (b)): where observations only have a distance, the
distance between the ends is at most the sum of the one-step distances. -/
theorem mixedObs_dist_le_sum [PseudoMetricSpace P] (w : List E) :
    dist (I.mixedObs R embed t w 0) (I.mixedObs R embed t w w.length) ≤
      ∑ k ∈ Finset.range w.length,
        dist (I.mixedObs R embed t w k) (I.mixedObs R embed t w (k + 1)) :=
  dist_le_range_sum_dist (I.mixedObs R embed t w) w.length

/-- **THE FIDELITY LAW ALONG ONE WORD, EXACT FORM** (A8, lane WORD2).  Where observations subtract:
along the word `w` from the realized start `t`, if the realized observation of the end is the ideal's
observation of its read-back, the realized observation less the ideal's from the read-back start is
the sum, over the word's events, of what the ideal's remaining computation makes of the read-back of
the realized step less what it makes of the ideal's own step, both from the `k`-th visited state.
Nothing is bounded and nothing but the end's observation is assumed: the `d k` name the steps.  It is
the clause's exact form read step by step, as `fidelity_along` is its distance form, and in a normed
group of observations `fidelity_along`'s conclusion is the norm of this one.  At the stage transducers
of two stage families it is the root's telescope `flow_sub_telescope`, which is proved from it through
`SoundBand.stage_step` (A8, lane ROOT); with an additive reference in the ideal's place it is the exact
fan of a chain about its reference rows (`SoundBand.reference_deviation_fan`, the telescope's additive
form from the zero deviation). -/
theorem exact_along [AddCommGroup P] (w : List E) (d : ℕ → P)
    (hobs : R.obs (R.run t w) = I.obs (embed (R.run t w)))
    (hstep : ∀ k (hk : k < w.length),
      I.obs (I.run (embed (R.step (R.run t (w.take k)) w[k])) (w.drop (k + 1))) -
        I.obs (I.run (I.step (embed (R.run t (w.take k))) w[k]) (w.drop (k + 1))) = d k) :
    R.obs (R.run t w) - I.obs (I.run (embed t) w) = ∑ k ∈ Finset.range w.length, d k := by
  have h := I.mixedObs_sub_telescope R embed t w
  rw [mixedObs_zero, mixedObs_length, ← hobs] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [I.mixedObs_eq_ideal_step R embed t w hk', I.mixedObs_succ_eq_real_step R embed t w hk']
  exact hstep k hk'

/-- **THE FIDELITY LAW ALONG ONE WORD, DISTANCE FORM** (A8, lane WORD).  Along the word `w` from the
realized start `t`, let the `k`-th visited state be `R.run t (w.take k)`.  If at each of them the
ideal's remaining
computation (the word after event `k`) carries the gap between the ideal's own step from the read-back
state and the read-back of the realized step to within `c k`, and the realized observation of the end is
the ideal's observation of its read-back, then the realized observation lies within `∑ c k` of the
ideal's from the read-back start.  Every premise is asked at the `w.length` pairs this word visits and
at its end, nowhere else: no domain, reachable set or displacement is declared, and nothing is asked of a
word the computation does not run.  The two consecutive mixed runs that differ in who took event `k` are
exactly the two runs the premise compares (`mixedObs_eq_ideal_step`, `mixedObs_succ_eq_real_step`), so the
proof is the clause's distance form read step by step.  The fidelity law for event systems is this
theorem with each `c k` supplied by uniform fields (`DefectSimulation.accumulation`: event `k`'s defect
times the sensitivity of the word after it), and the band a chain of stages computes about a reference is
this theorem with the reference in the ideal's place (`SoundBand.reference_fan_norm_le`: `c k` any bound
on the `k`-th carried injection). -/
theorem fidelity_along [PseudoMetricSpace P] (w : List E) (c : ℕ → ℝ)
    (hobs : R.obs (R.run t w) = I.obs (embed (R.run t w)))
    (hstep : ∀ k (hk : k < w.length),
      dist (I.obs (I.run (I.step (embed (R.run t (w.take k))) w[k]) (w.drop (k + 1))))
        (I.obs (I.run (embed (R.step (R.run t (w.take k)) w[k])) (w.drop (k + 1)))) ≤ c k) :
    dist (I.obs (I.run (embed t) w)) (R.obs (R.run t w)) ≤ ∑ k ∈ Finset.range w.length, c k := by
  have h := I.mixedObs_dist_le_sum R embed t w
  rw [mixedObs_zero, mixedObs_length, ← hobs] at h
  refine h.trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' := Finset.mem_range.1 hk
  rw [I.mixedObs_eq_ideal_step R embed t w hk', I.mixedObs_succ_eq_real_step R embed t w hk']
  exact hstep k hk'

end Transducer

end MixedRun

end VerificationKernel.Mechanics.Recovered

end

import VerificationKernel.Kernel.Semantics.Transducer
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Defect simulation and fidelity accumulation

A `DefectSimulation` models a realization `R` of an ideal transducer `I` whose single-step
discrepancy is bounded by `defect e` and propagated through the remaining word with Lipschitz
sensitivity `sens v`. The accumulated observation distance is bounded by the defect fan `band w`
(`DefectSimulation.accumulation`), extending to displaced starts (`accumulation_from`,
`accumulation_from_triangle`) and exact zero-defect simulation (`dist_eq_zero_of_zero_defect`).
-/

namespace VerificationKernel.Mechanics.Recovered

open Transducer

section Fidelity

variable {S₁ S₂ E O₁ O₂ P : Type*} [PseudoMetricSpace P]

/-- **A bounded-defect simulation** of the ideal transducer `I` by a realization `R`:
`embed` reads realized states in ideal coordinates, `disp` is a state displacement, `defect e`
bounds single-step error, `sens v` bounds ideal suffix Lipschitz sensitivity on `Dom`, and
`Inv` restricts every premise to reachable realized states. -/
structure DefectSimulation (I : Transducer S₁ E O₁ P) (R : Transducer S₂ E O₂ P) where
  Inv : S₂ → Prop
  embed : S₂ → S₁
  Dom : S₁ → Prop
  disp : S₁ → S₁ → ℝ
  defect : E → ℝ
  sens : List E → ℝ
  inv_step : ∀ t e, Inv t → Inv (R.step t e)
  obs_embed : ∀ t, Inv t → R.obs t = I.obs (embed t)
  dom_ideal : ∀ t e, Inv t → Dom (I.step (embed t) e)
  dom_real : ∀ t e, Inv t → Dom (embed (R.step t e))
  defect_step : ∀ t e, Inv t → disp (I.step (embed t) e) (embed (R.step t e)) ≤ defect e
  sens_nonneg : ∀ v, 0 ≤ sens v
  sens_lip : ∀ v x y, Dom x → Dom y →
    dist (I.obs (I.run x v)) (I.obs (I.run y v)) ≤ sens v * disp x y

namespace DefectSimulation

variable {I : Transducer S₁ E O₁ P} {R : Transducer S₂ E O₂ P}

/-- **The band** of a word: the defect fan summing each event's defect times the sensitivity of
the remaining suffix. -/
def band (D : DefectSimulation I R) : List E → ℝ
  | [] => 0
  | e :: v => D.defect e * D.sens v + D.band v

@[simp] theorem band_nil (D : DefectSimulation I R) : D.band [] = 0 := rfl

@[simp] theorem band_cons (D : DefectSimulation I R) (e : E) (v : List E) :
    D.band (e :: v) = D.defect e * D.sens v + D.band v := rfl

/-- The band written as a `Finset.range` sum over word positions. -/
theorem band_eq_sum (D : DefectSimulation I R) (w : List E) :
    D.band w = ∑ k ∈ Finset.range w.length,
      if hk : k < w.length then D.defect w[k] * D.sens (w.drop (k + 1)) else 0 := by
  induction w with
  | nil => simp
  | cons e v ih =>
      rw [band_cons, ih]
      simp only [List.length_cons]
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [dif_pos hk', dif_pos (Nat.succ_lt_succ hk')]
      rfl

/-- Every state the realization reaches from a reachable state is reachable. -/
theorem inv_run (D : DefectSimulation I R) (u : List E) {t : S₂} (ht : D.Inv t) :
    D.Inv (R.run t u) := by
  induction u generalizing t with
  | nil => exact ht
  | cons e u ih => exact ih (D.inv_step t e ht)

/-- One step of the mixed run stays within its event defect times the suffix sensitivity. -/
theorem mixedObs_step_le (D : DefectSimulation I R) (w : List E) {t : S₂} (ht : D.Inv t) {k : ℕ}
    (hk : k < w.length) :
    dist (I.mixedObs R D.embed t w k) (I.mixedObs R D.embed t w (k + 1)) ≤
      D.defect w[k] * D.sens (w.drop (k + 1)) := by
  rw [I.mixedObs_eq_ideal_step R D.embed t w hk, I.mixedObs_succ_eq_real_step R D.embed t w hk]
  have hr := D.inv_run (w.take k) ht
  calc _ ≤ D.sens (w.drop (k + 1)) * D.disp (I.step (D.embed (R.run t (w.take k))) w[k])
          (D.embed (R.step (R.run t (w.take k)) w[k])) :=
        D.sens_lip _ _ _ (D.dom_ideal _ _ hr) (D.dom_real _ _ hr)
    _ ≤ D.sens (w.drop (k + 1)) * D.defect w[k] :=
        mul_le_mul_of_nonneg_left (D.defect_step _ _ hr) (D.sens_nonneg _)
    _ = D.defect w[k] * D.sens (w.drop (k + 1)) := mul_comm _ _

/-- Term-by-term fidelity chain: total observation distance is bounded by the mixed-run step
distances, which in turn sum to at most `D.band w`. -/
theorem mixed_chain (D : DefectSimulation I R) (w : List E) {t : S₂} (ht : D.Inv t) :
    dist (I.obs (I.run (D.embed t) w)) (R.obs (R.run t w)) ≤
        ∑ k ∈ Finset.range w.length,
          dist (I.mixedObs R D.embed t w k) (I.mixedObs R D.embed t w (k + 1)) ∧
      ∑ k ∈ Finset.range w.length,
          dist (I.mixedObs R D.embed t w k) (I.mixedObs R D.embed t w (k + 1)) ≤ D.band w := by
  constructor
  · refine I.fidelity_along R D.embed t w _ (D.obs_embed (R.run t w) (D.inv_run w ht))
      fun k hk => le_of_eq ?_
    rw [I.mixedObs_eq_ideal_step R D.embed t w hk, I.mixedObs_succ_eq_real_step R D.embed t w hk]
  · rw [D.band_eq_sum w]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [dif_pos (Finset.mem_range.1 hk)]
    exact D.mixedObs_step_le w ht (Finset.mem_range.1 hk)

/-- **The accumulation theorem**: the realized observation after any word `w` lies within
`D.band w` of the ideal observation from the read-back start. -/
theorem accumulation (D : DefectSimulation I R) (w : List E) (t : S₂) (ht : D.Inv t) :
    dist (I.obs (I.run (D.embed t) w)) (R.obs (R.run t w)) ≤ D.band w :=
  let ⟨h1, h2⟩ := D.mixed_chain w ht
  h1.trans h2

/-- Displaced-start accumulation: an initial displacement `≤ ε` adds `D.sens w * ε` to the band. -/
theorem accumulation_from (D : DefectSimulation I R) (w : List E) {s : S₁} {t : S₂}
    (ht : D.Inv t) (hs : D.Dom s) (hts : D.Dom (D.embed t)) {ε : ℝ}
    (hε : D.disp s (D.embed t) ≤ ε) :
    dist (I.obs (I.run s w)) (R.obs (R.run t w)) ≤ D.sens w * ε + D.band w :=
  (dist_triangle _ (I.obs (I.run (D.embed t) w)) _).trans <|
    add_le_add ((D.sens_lip w s (D.embed t) hs hts).trans
      (mul_le_mul_of_nonneg_left hε (D.sens_nonneg w))) (D.accumulation w t ht)

/-- Input-side composed residual bound splitting start displacement across an intermediate state
`y`: sensitivity multiplies the sum `ρp + εb`. -/
theorem accumulation_from_triangle (D : DefectSimulation I R) (w : List E) {s y : S₁} {t : S₂}
    (ht : D.Inv t) (hs : D.Dom s) (hts : D.Dom (D.embed t)) {ρp εb : ℝ}
    (htri : D.disp s (D.embed t) ≤ D.disp s y + D.disp y (D.embed t))
    (hp : D.disp s y ≤ ρp) (hb : D.disp y (D.embed t) ≤ εb) :
    dist (I.obs (I.run s w)) (R.obs (R.run t w)) ≤ D.sens w * (ρp + εb) + D.band w :=
  D.accumulation_from w ht hs hts (htri.trans (add_le_add hp hb))

theorem band_eq_zero (D : DefectSimulation I R) (hzero : ∀ e, D.defect e = 0) (w : List E) :
    D.band w = 0 := by
  induction w with
  | nil => rfl
  | cons e v ih => rw [band_cons, hzero e, zero_mul, zero_add, ih]

/-- **The exact case**: zero per-event defect forces zero observation distance on every word. -/
theorem dist_eq_zero_of_zero_defect (D : DefectSimulation I R) (hzero : ∀ e, D.defect e = 0)
    (w : List E) (t : S₂) (ht : D.Inv t) :
    dist (I.obs (I.run (D.embed t) w)) (R.obs (R.run t w)) = 0 :=
  le_antisymm ((D.accumulation w t ht).trans (D.band_eq_zero hzero w).le) dist_nonneg

end DefectSimulation

end Fidelity

end VerificationKernel.Mechanics.Recovered

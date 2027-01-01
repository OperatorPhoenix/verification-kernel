import VerificationKernel.Kernel.Consumer.NativeRegion

/-! Constructed adversarial applications of the composed laws. Expectations
were committed in REVIEW_PLAN.md before these proofs. No native-model result
or kernel release is asserted by this file. -/

noncomputable section
namespace VerificationKernel.Mechanics.Recovered.A12Review

open Finset
open SoundBand

def defect (e : Bool) : ℝ := if e then 1 / 8 else 1 / 4

def idealT : Transducer ℝ Bool Unit ℝ where
  step := fun x e => if e then 2 * x else x + 1
  out := fun _ _ => ()
  obs := id

def realT : Transducer ℝ Bool Unit ℝ where
  step := fun x e => idealT.step x e + defect e
  out := fun _ _ => ()
  obs := id

def gain : List Bool → ℝ
  | [] => 1
  | e :: w => (if e then 2 else 1) * gain w

theorem gain_nonneg (w : List Bool) : 0 ≤ gain w := by
  induction w with
  | nil => norm_num [gain]
  | cons e w ih => cases e <;> simp [gain] <;> positivity

theorem defect_nonneg (e : Bool) : 0 ≤ defect e := by
  cases e <;> norm_num [defect]

theorem ideal_tail_affine (w : List Bool) (x d : ℝ) :
    idealT.run (x + d) w = idealT.run x w + gain w * d := by
  induction w generalizing x d with
  | nil => simp [Transducer.run, gain]
  | cons e w ih =>
      change idealT.run (idealT.step (x + d) e) w =
        idealT.run (idealT.step x e) w + gain (e :: w) * d
      cases e
      · rw [show idealT.step (x + d) false = idealT.step x false + d by
          dsimp [idealT]; ring, ih]
        simp [gain]
      · rw [show idealT.step (x + d) true = idealT.step x true + 2 * d by
          dsimp [idealT]; ring, ih]
        dsimp [gain]
        ring

theorem ideal_tail_sub (w : List Bool) (x y : ℝ) :
    idealT.run x w - idealT.run y w = gain w * (x - y) := by
  have h := ideal_tail_affine w y (x - y)
  rw [show y + (x - y) = x by ring] at h
  linarith

def charge (w : List Bool) (k : ℕ) : ℝ :=
  if hk : k < w.length then gain (w.drop (k + 1)) * defect w[k] else 0

/-- Every word, through the named exact-along law, with the actual tail gain. -/
theorem word_exact (w : List Bool) (x : ℝ) :
    realT.run x w - idealT.run x w = ∑ k ∈ range w.length, charge w k := by
  refine idealT.exact_along realT id x w (charge w) rfl ?_
  intro k hk
  change idealT.run (idealT.step (realT.run x (w.take k)) w[k] + defect w[k])
      (w.drop (k + 1)) -
    idealT.run (idealT.step (realT.run x (w.take k)) w[k]) (w.drop (k + 1)) = charge w k
  rw [ideal_tail_affine]
  simp [charge, hk]

/-- The distance law accepts the same two-event source binding, for every word. -/
theorem word_fidelity (w : List Bool) (x : ℝ) :
    dist (idealT.run x w) (realT.run x w) ≤ ∑ k ∈ range w.length, charge w k := by
  refine idealT.fidelity_along realT id x w (charge w) rfl ?_
  intro k hk
  change dist
    (idealT.run (idealT.step (realT.run x (w.take k)) w[k]) (w.drop (k + 1)))
    (idealT.run (idealT.step (realT.run x (w.take k)) w[k] + defect w[k]) (w.drop (k + 1)))
      ≤ charge w k
  rw [dist_comm, Real.dist_eq, ideal_tail_affine, add_sub_cancel_left,
      abs_of_nonneg (mul_nonneg (gain_nonneg _) (defect_nonneg _))]
  simp [charge, hk]

def uniformSimulation : DefectSimulation idealT realT where
  Inv := fun _ => True
  embed := id
  Dom := fun _ => True
  disp := dist
  defect := defect
  sens := gain
  inv_step := fun _ _ _ => trivial
  obs_embed := fun _ _ => rfl
  dom_ideal := fun _ _ _ => trivial
  dom_real := fun _ _ _ => trivial
  defect_step := by
    intro x e _
    change dist (idealT.step x e) (idealT.step x e + defect e) ≤ defect e
    rw [dist_comm, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (defect_nonneg e)]
  sens_nonneg := gain_nonneg
  sens_lip := by
    intro w x y _ _
    change dist (idealT.run x w) (idealT.run y w) ≤ gain w * dist x y
    rw [Real.dist_eq, ideal_tail_sub, abs_mul, abs_of_nonneg (gain_nonneg w), Real.dist_eq]

theorem uniform_word (w : List Bool) (x : ℝ) :
    dist (idealT.run x w) (realT.run x w) ≤ uniformSimulation.band w :=
  uniformSimulation.accumulation w x trivial

/-- Same length and event counts, distinct errors: the tail order is essential. -/
theorem order_witness :
    realT.run 0 [false, true] - idealT.run 0 [false, true] = 5 / 8 ∧
    realT.run 0 [true, false] - idealT.run 0 [true, false] = 3 / 8 ∧
    uniformSimulation.band [false, true] = 5 / 8 ∧
    uniformSimulation.band [true, false] = 3 / 8 := by
  norm_num [realT, idealT, defect, Transducer.run, uniformSimulation, DefectSimulation.band, gain]

def identityT : Transducer ℝ Bool Unit ℝ where
  step := fun x _ => x
  out := fun _ _ => ()
  obs := id

def offsetObsT : Transducer ℝ Bool Unit ℝ :=
  { identityT with obs := fun x => x + 1 }

theorem identity_run (w : List Bool) (x : ℝ) : identityT.run x w = x := by
  induction w with
  | nil => rfl
  | cons e w ih => exact ih

theorem offset_run (w : List Bool) (x : ℝ) : offsetObsT.run x w = x := by
  induction w with
  | nil => rfl
  | cons e w ih => exact ih

/-- Zero transition defect alone cannot protect a different observation. -/
theorem observation_required (w : List Bool) :
    (∀ x e, identityT.step x e = offsetObsT.step x e) ∧
    offsetObsT.obs (offsetObsT.run 0 w) - identityT.obs (identityT.run 0 w) = 1 ∧
    offsetObsT.obs (offsetObsT.run 0 w) ≠ identityT.obs (offsetObsT.run 0 w) := by
  simp only [identity_run, offset_run]
  simp [identityT, offsetObsT]

/-- Identical steps do not remove an initial displacement. -/
theorem initial_required (w : List Bool) :
    identityT.run 1 w - identityT.run 0 w = 1 := by
  simp [identity_run]

def oldStage (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then x + 1 else if k = 1 then 2 * x else x

def newStage (_ : ℕ) (x : ℝ) : ℝ := x

def game (S : Finset ℕ) : ℝ := switchRun oldStage newStage S 2 0

theorem game_values : game ∅ = 0 ∧ game {0} = 1 ∧ game {1} = 0 ∧ game {0, 1} = 2 := by
  norm_num [game, switchRun, flow, stageRun, oldStage, newStage]

theorem dividend_values :
    Deciding.interaction game {0} = 1 ∧ Deciding.interaction game {1} = 0 ∧
    Deciding.interaction game {0, 1} = 1 := by
  rcases game_values with ⟨h0, ha, hb, hab⟩
  rw [Deciding.interaction_singleton, Deciding.interaction_singleton,
      Deciding.interaction_pair game (by decide : (0 : ℕ) ≠ 1)]
  norm_num [h0, ha, hb, hab]

theorem last_allocation (k : ℕ) (hk : k < 2) :
    (flow newStage 2 (k + 1) (oldStage k (flow oldStage k 0 0))) -
      (flow newStage 2 (k + 1) (newStage k (flow oldStage k 0 0))) =
        ∑ T ∈ (range k).powerset, Deciding.interaction game (insert k T) :=
  step_eq_dividends oldStage newStage id hk 0

theorem first_allocation (k : ℕ) (hk : k < 2) :
    (flow oldStage 2 (k + 1) (oldStage k (flow newStage k 0 0))) -
      (flow oldStage 2 (k + 1) (newStage k (flow newStage k 0 0))) =
        ∑ T ∈ (Ico (k + 1) 2).powerset, Deciding.interaction game (insert k T) :=
  step_eq_dividends_first oldStage newStage id hk 0

theorem allocation_values :
    (flow newStage 2 1 (oldStage 0 (flow oldStage 0 0 0)) -
      flow newStage 2 1 (newStage 0 (flow oldStage 0 0 0)) = 1) ∧
    (flow newStage 2 2 (oldStage 1 (flow oldStage 1 0 0)) -
      flow newStage 2 2 (newStage 1 (flow oldStage 1 0 0)) = 1) ∧
    (flow oldStage 2 1 (oldStage 0 (flow newStage 0 0 0)) -
      flow oldStage 2 1 (newStage 0 (flow newStage 0 0 0)) = 2) ∧
    (flow oldStage 2 2 (oldStage 1 (flow newStage 1 0 0)) -
      flow oldStage 2 2 (newStage 1 (flow newStage 1 0 0)) = 0) := by
  norm_num [flow, stageRun, oldStage, newStage]

def resetDev (z : ℝ) (k : ℕ) (_ : ℝ) : ℝ := if k = 0 then z else 0

def resetPass (z : ℝ) : ChainPass ℝ Unit Unit where
  C := {()}
  dev := resetDev z
  ref := fun _ => AddMonoidHom.id ℝ
  coord := fun _ => AddMonoidHom.id ℝ
  pre := fun _ _ => AddMonoidHom.id ℝ
  ideal := fun _ _ => 0
  sel := fun _ _ _ => ()
  row := fun _ _ _ _ => 1
  defect := fun _ _ => |z|
  gate := fun _ _ _ => 0

theorem reset_flow (z : ℝ) :
    flow (resetDev z) 1 0 0 = z ∧ flow (resetDev z) 2 0 0 = 0 := by
  simp [flow, stageRun, resetDev]

/-- The shared original creates opposite signed injections. -/
theorem reset_injections (z : ℝ) :
    (resetPass z).ref 0 (flow (resetDev z) 0 0 0) -
      resetDev z 0 (flow (resetDev z) 0 0 0) = -z ∧
    (resetPass z).ref 1 (flow (resetDev z) 1 0 0) -
      resetDev z 1 (flow (resetDev z) 1 0 0) = z := by
  simp [resetPass, flow, stageRun, resetDev]

theorem reset_exact_fan (z : ℝ) :
    flow (resetDev z) 2 0 0 =
      -∑ j ∈ range 2, flow (fun k => (resetPass z).ref k) 2 (j + 1)
        ((resetPass z).ref j (flow (resetDev z) j 0 0) - resetDev z j (flow (resetDev z) j 0 0)) :=
  reference_deviation_fan (resetDev z) (resetPass z).ref 2

theorem identity_reference_flow (z : ℝ) (n m : ℕ) (y : ℝ) :
    flow (fun k => (resetPass z).ref k) n m y = y := by
  unfold flow
  induction n - m with
  | zero => rfl
  | succ k ih => exact ih

theorem reset_bandOf (z : ℝ) (k : ℕ) :
    (resetPass z).bandOf (fun _ _ => |z|) k () = (k : ℝ) * |z| := by
  simp [ChainPass.bandOf, resetPass, nsmul_eq_mul]

/-- A nonempty regional instance of the named pass, for every original z. -/
theorem reset_region (z : ℝ) :
    ∀ k ≤ 2, |flow (resetDev z) k 0 0| ≤ (k : ℝ) * |z| := by
  have h := (resetPass z).on_region 2 (fun k _ => (k : ℝ) * |z|) (fun _ _ => |z|)
    (by
      intro k hk i hi j hj y
      cases i
      simpa [resetPass] using identity_reference_flow z k (j + 1) y)
    (by
      intro k hk i hi
      cases i
      exact le_of_eq (reset_bandOf z k))
    (by
      intro k hk y hy i hi
      cases i
      have hy' := hy () (by simp [resetPass])
      interval_cases k
      · have hy0 : |y| ≤ 0 := by simpa [resetPass] using hy'
        have ey : y = 0 := abs_eq_zero.mp (le_antisymm hy0 (abs_nonneg y))
        simp [resetPass, resetDev, ey]
      · simpa [resetPass, resetDev] using hy')
  intro k hk
  simpa [resetPass] using h.1 k hk () (by simp [resetPass])

theorem pass_band_two : (resetPass 1).band 2 () = 2 := by
  norm_num [ChainPass.band, ChainPass.bandOf, ChainPass.charge, ChainPass.table,
    ChainPass.chargeAt, NoGateOn, resetPass, Finset.sum_range_succ]

theorem fan_wider_than_reset :
    (resetPass 1).bandOf (fun _ _ => 1) 2 () = 2 ∧
    |(resetPass 1).pre 2 () (flow (resetPass 1).dev 2 0 0)| = 0 ∧
    (∀ y : ℝ, |resetDev 1 1 y| ≤ 0) := by
  norm_num [ChainPass.bandOf, resetPass, flow, stageRun, resetDev, Finset.sum_range_succ]

theorem no_fan_domination_at_zero :
    ¬ (resetPass 1).bandOf (fun _ _ => 1) 2 () ≤ 0 := by
  rw [fan_wider_than_reset.1]
  norm_num

end VerificationKernel.Mechanics.Recovered.A12Review

#print axioms VerificationKernel.Mechanics.Recovered.A12Review.word_exact
#print axioms VerificationKernel.Mechanics.Recovered.A12Review.word_fidelity
#print axioms VerificationKernel.Mechanics.Recovered.A12Review.uniform_word
#print axioms VerificationKernel.Mechanics.Recovered.A12Review.order_witness
#print axioms VerificationKernel.Mechanics.Recovered.A12Review.observation_required
#print axioms VerificationKernel.Mechanics.Recovered.A12Review.initial_required
#print axioms VerificationKernel.Mechanics.Recovered.A12Review.dividend_values
#print axioms VerificationKernel.Mechanics.Recovered.A12Review.last_allocation
#print axioms VerificationKernel.Mechanics.Recovered.A12Review.first_allocation
#print axioms VerificationKernel.Mechanics.Recovered.A12Review.allocation_values
#print axioms VerificationKernel.Mechanics.Recovered.A12Review.reset_exact_fan
#print axioms VerificationKernel.Mechanics.Recovered.A12Review.reset_region
#print axioms VerificationKernel.Mechanics.Recovered.A12Review.pass_band_two
#print axioms VerificationKernel.Mechanics.Recovered.A12Review.no_fan_domination_at_zero

#print axioms VerificationKernel.Mechanics.Recovered.Transducer.exact_along
#print axioms VerificationKernel.Mechanics.Recovered.Transducer.fidelity_along
#print axioms VerificationKernel.Mechanics.Recovered.DefectSimulation.accumulation
#print axioms VerificationKernel.Mechanics.Recovered.flow_sub_telescope
#print axioms VerificationKernel.Mechanics.Recovered.step_eq_dividends
#print axioms VerificationKernel.Mechanics.Recovered.step_eq_dividends_first
#print axioms VerificationKernel.Mechanics.Recovered.SoundBand.reference_deviation_fan
#print axioms VerificationKernel.Mechanics.Recovered.SoundBand.reference_fan_norm_le
#print axioms VerificationKernel.Mechanics.Recovered.SoundBand.ChainPass.at_point
#print axioms VerificationKernel.Mechanics.Recovered.SoundBand.ChainPass.on_region
#print axioms VerificationKernel.Mechanics.Recovered.SoundBand.ChainPass.sound
#print axioms VerificationKernel.Mechanics.Recovered.SoundBand.ChainPass.least

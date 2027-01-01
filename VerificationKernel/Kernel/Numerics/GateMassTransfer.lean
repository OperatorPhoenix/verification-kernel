import VerificationKernel.Kernel.Numerics.Binary32Projection

/-! Uniform consequences of a floor on the installed exponential mass.
The native return order is used only to pay that floor on the original domain.
Phase A repair: Mathlib v4.32.1 `add_le_add_right` (`a + b ≤ a + c`), and tightened import
to `VerificationKernel.Kernel.Numerics.Binary32Projection`. -/
open scoped NNReal
namespace VerificationKernel.Kernel.GateMassTransfer

open Binary32

theorem finite_mass_antitone {a b : ℝ≥0} (hab : a ≤ b) :
    sigmoidAfterExp (some b) ≤ sigmoidAfterExp (some a) := by
  have h₁ : (1 : ℝ) ≤ project (1 + (a : ℝ)) := by
    simpa using project_monotone (show (1 : ℝ) ≤ 1 + (a : ℝ) by linarith [a.property])
  have h₂ : project (1 + (a : ℝ)) ≤ project (1 + (b : ℝ)) :=
    project_monotone (add_le_add_right (show (a : ℝ) ≤ b from hab) 1)
  exact project_monotone (div_le_div_of_nonneg_left zero_le_one (lt_of_lt_of_le zero_lt_one h₁) h₂)

/-- Positive infinity is the zero-activation alternative. -/
def AboveFloor (floor : ℝ≥0) : Option ℝ≥0 → Prop
  | none => True
  | some m => floor ≤ m

theorem gate_cap {floor : ℝ≥0} {mass : Option ℝ≥0} (h : AboveFloor floor mass) :
    0 ≤ sigmoidAfterExp mass ∧ sigmoidAfterExp mass ≤ sigmoidAfterExp (some floor) := by
  refine ⟨(sigmoidAfterExp_range _).1, ?_⟩
  cases mass with
  | none => exact (sigmoidAfterExp_range _).1
  | some m => exact finite_mass_antitone h

/-- Transport a prior mass-word reading through the measured maximum drawdown.
A downward step is allowed. The anchor input is the negated upper gate operand. -/
theorem anchored_floor {α : Type*} [LinearOrder α] (expWord : α → ℕ) (budget : ℕ)
    (bound : ∀ a z, a ≤ z → expWord a ≤ expWord z + budget) {anchor actual : α} (h : anchor ≤ actual) :
    expWord anchor - budget ≤ expWord actual := by
  have := bound anchor actual h
  omega

theorem product_range {l x h g cap : ℝ} (hl : l ≤ x) (hh : x ≤ h) (hg : 0 ≤ g) (hc : g ≤ cap) :
    project (min 0 (l * cap)) ≤ project (x * g) ∧ project (x * g) ≤ project (max 0 (h * cap)) := by
  have hu := hg.trans hc
  constructor <;> apply project_monotone
  · rcases le_total 0 x with hx | hx
    · exact (min_le_left _ _).trans (mul_nonneg hx hg)
    · exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_right hl hu).trans (mul_le_mul_of_nonpos_left hc hx))
  · rcases le_total 0 x with hx | hx
    · exact ((mul_le_mul_of_nonneg_left hc hx).trans (mul_le_mul_of_nonneg_right hh hu)).trans (le_max_right _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hx hg).trans (le_max_left _ _)

/-- The whole receiving channel factors through a *single* bounded gain.
For every pair of its spatial positions, material order survives the native product. -/
theorem shared_receiver {ι : Type*} (lo content hi : ι → ℝ) (floor : ℝ≥0) (mass : Option ℝ≥0)
    (hm : AboveFloor floor mass) (hx : ∀ i, lo i ≤ content i ∧ content i ≤ hi i) :
    let g := sigmoidAfterExp mass
    let cap := sigmoidAfterExp (some floor)
    (∀ i, project (min 0 (lo i * cap)) ≤ project (content i * g) ∧
      project (content i * g) ≤ project (max 0 (hi i * cap))) ∧
    (∀ i j, content i ≤ content j → project (content i * g) ≤ project (content j * g)) := by
  have h := gate_cap hm
  exact ⟨fun i => product_range (hx i).1 (hx i).2 h.1 h.2,
    fun _ _ hxy => project_monotone (mul_le_mul_of_nonneg_right hxy h.1)⟩

/-- Two independent legal choices of gain can reverse ordered source contents. -/
theorem independently_replaced_order : (1 : ℝ) < 2 ∧ project (2 * 0) < project (1 * (1 / 4)) := by
  have fixed : project (1 / 4) = (1 : ℝ) / 4 := by
    have v : realValue (false, ⟨0x3e800000, by decide⟩) = (1 : ℝ) / 4 := by
      norm_num [realValue, wordTicks, signedMagnitude, magnitude, significand, exponent]
    simpa only [v] using project_fixes_word (false, ⟨0x3e800000, by decide⟩)
  norm_num [fixed]

end VerificationKernel.Kernel.GateMassTransfer

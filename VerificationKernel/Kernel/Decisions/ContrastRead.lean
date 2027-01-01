import VerificationKernel.Kernel.Decisions.PairedNormalization
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Pairwise layer contrast and least-squares subtraction on a fixed eligible vocabulary. -/

namespace VerificationKernel.Mechanics.Recovered.ContrastRead
noncomputable section

def logSoftmax {I : Type*} [Fintype I] (z : I → ℝ) (i : I) : ℝ :=
  z i - Real.log (∑ j, Real.exp (z j))

/-- Both log partitions are common offsets. This also applies to any two scalar shifts. -/
theorem offset_margin (l₁ l₂ e₁ e₂ a l₀ e₀ : ℝ) :
    ((l₁-l₀) - a*(e₁-e₀)) - ((l₂-l₀) - a*(e₂-e₀)) =
    (l₁-a*e₁) - (l₂-a*e₂) := by ring

theorem log_softmax_margin {I : Type*} [Fintype I] (l e : I → ℝ) (i j : I) (a : ℝ) :
    (logSoftmax l i - a * logSoftmax e i) - (logSoftmax l j - a * logSoftmax e j) =
      (l i - a * e i) - (l j - a * e j) := offset_margin ..

/-- Applies to any pair on the chosen gate. Equality of margins also preserves ties. -/
theorem log_softmax_order {I : Type*} [Fintype I] (l e : I → ℝ) (i j : I) (a : ℝ) :
    logSoftmax l i - a * logSoftmax e i ≤ logSoftmax l j - a * logSoftmax e j ↔
      l i - a * e i ≤ l j - a * e j := by
  simpa only [sub_nonpos] using
    (congrArg (fun m : ℝ => m ≤ 0) (log_softmax_margin l e i j a)).to_iff

theorem flip_iff (lg lb eg eb a : ℝ) :
    lg - a*eg > lb - a*eb ↔ a*(eb-eg) > lb-lg := by constructor <;> intro h <;> linarith

theorem ungated_outsider (a bound gold gap : ℝ) (ha : 0 < a) :
    ∃ late early : ℝ, late < bound ∧ gold + gap < late - a * early := by
  refine ⟨bound-1, (bound-1-(gold+gap+1))/a, by linarith, ?_⟩
  field_simp [ha.ne']
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a finite plausibility set S, take I to be its subtype. -/
def centered {I : Type*} [Fintype I] (z : I → ℝ) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i => z i - (∑ j, z j) / Fintype.card I)

def alpha (x y : E) : ℝ := inner ℝ x y / ‖y‖ ^ 2

theorem ols_orthogonal (x y : E) :
    inner ℝ (x - alpha x y • y) y = 0 := by
  by_cases h : y = 0
  · simp [h]
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, alpha,
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr h)), sub_self]

/-- Exact excess energy for every coefficient, including a zero predictor. -/
theorem ols_excess (x y : E) (t : ℝ) :
    ‖x - t • y‖^2 = ‖x - alpha x y • y‖^2 + (t - alpha x y)^2 * ‖y‖^2 := by
  by_cases h : y = 0
  · simp [h]
  simp only [PairedNormalizationGram.norm_affine_sq, alpha]
  field_simp [norm_ne_zero_iff.mpr h]
  ring

theorem correlation_drop (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x - alpha x y • y‖^2 = (1-(inner ℝ x y/(‖x‖*‖y‖))^2) * ‖x‖^2 := by
  rw [PairedNormalizationGram.norm_affine_sq, alpha]
  field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hy]
  ring

theorem alpha_sign (x y : E) (hy : y ≠ 0) :
    (0 < alpha x y ↔ 0 < inner ℝ x y) ∧ (alpha x y ≤ 0 ↔ inner ℝ x y ≤ 0) := by
  have hp : 0 < ‖y‖^2 := pow_pos (norm_pos_iff.mpr hy) _
  simp [alpha, lt_div_iff₀ hp, div_le_iff₀ hp]

theorem clipped_minimum (x y : E) (t : ℝ) (ht : 0 ≤ t) :
    ‖x - max 0 (alpha x y) • y‖^2 ≤ ‖x - t • y‖^2 := by
  rw [ols_excess x y (max 0 (alpha x y)), ols_excess x y t]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases h : 0 ≤ alpha x y
  · simp [max_eq_right h, sq_nonneg]
  · rw [max_eq_left (le_of_not_ge h)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

theorem clipped_drop (x y : E) (hy : y ≠ 0) :
    ‖x‖^2 - ‖x - max 0 (alpha x y) • y‖^2 = (max 0 (inner ℝ x y))^2 / ‖y‖^2 := by
  have den := pow_pos (norm_pos_iff.mpr hy) 2
  by_cases h : 0 < inner ℝ x y
  · rw [max_eq_right h.le, max_eq_right (((alpha_sign x y hy).1.mpr h).le),
      PairedNormalizationGram.norm_affine_sq, alpha]
    field_simp [den.ne']
    ring
  · have hn := le_of_not_gt h
    simp [max_eq_left hn, max_eq_left ((alpha_sign x y hy).2.mpr hn)]

/-- Realizes the gated formula from both logit fields at the same subset, including centering. -/
theorem gated_ols {V : Type*} (S : Finset V) (late early : V → ℝ) :
    let x := centered (fun i : S => late i)
    let y := centered (fun i : S => early i)
    inner ℝ (x - alpha x y • y) y = 0 ∧
      ∀ t : ℝ, 0 ≤ t → ‖x - max 0 (alpha x y) • y‖^2 ≤ ‖x - t • y‖^2 :=
  ⟨ols_orthogonal .., fun t ht => clipped_minimum _ _ t ht⟩

end
end VerificationKernel.Mechanics.Recovered.ContrastRead

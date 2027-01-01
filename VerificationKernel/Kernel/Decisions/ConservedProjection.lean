import VerificationKernel.Kernel.Decisions.PairedNormalization
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Conserved orthonormal coordinates, common RMS scale, and the exact learned-gain obstruction. -/

namespace VerificationKernel.Mechanics.Recovered.ConservedProjection
open PairedNormalizationRemainder
noncomputable section

variable {I : Type*} [Fintype I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Remove U Uᵀ x, where the columns of U are the frame u. -/
def residual (u : I → E) (x : E) : E := x - ∑ i, inner ℝ (u i) x • u i

theorem residual_energy (u : I → E) (hu : Orthonormal ℝ u) (x : E) :
    ‖residual u x‖^2 = ‖x‖^2 - ∑ i, (inner ℝ (u i) x)^2 := by
  let b := fun i => inner ℝ (u i) x
  let w := ∑ i, b i • u i
  have hw : ‖w‖^2 = ∑ i, (b i)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    calc
      inner ℝ w w = ∑ i, b i * inner ℝ (u i) w := by
        conv_lhs => arg 2; change ∑ i, b i • u i
        rw [sum_inner]
        simp only [real_inner_smul_left]
      _ = _ := by simp only [w, hu.inner_right_fintype, pow_two]
  have cross : inner ℝ x w = ∑ i, (b i)^2 := by
    rw [real_inner_comm w x, sum_inner]
    simp only [real_inner_smul_left, b, pow_two]
  change ‖x-w‖^2 = _
  rw [norm_sub_sq_real, hw, cross]
  dsimp only [b]
  ring

theorem retained_read (u : I → E) (x v : E) (hv : ∀ i, inner ℝ v (u i) = 0) :
    inner ℝ v (residual u x) = inner ℝ v x := by
  simp [residual, inner_sub_right, inner_sum, real_inner_smul_right, hv]

/-- Multiplicative form also holds for a zero signed read. -/
theorem margin_factor (D eps : ℝ) (x p v : E) (hD : 0 < D) (he : 0 < eps)
    (hv : inner ℝ v p = inner ℝ v x) :
    pure D eps v p = (scale D eps x / scale D eps p) * pure D eps v x := by
  unfold PairedNormalizationRemainder.pure
  rw [hv]
  field_simp [(scale_pos D eps p hD he).ne', (scale_pos D eps x hD he).ne']

theorem scale_ratio (D eps : ℝ) (x p : E) (hD : 0 < D) (he : 0 < eps) :
    scale D eps x / scale D eps p = Real.sqrt ((‖x‖^2+D*eps)/(‖p‖^2+D*eps)) := by
  have hp := scale_pos D eps p hD he
  have hx := scale_pos D eps x hD he
  rw [← Real.sqrt_sq (div_nonneg hx.le hp.le), div_pow, scale_sq D eps x hD he,
    scale_sq D eps p hD he]
  congr 1
  have hden : 0 < ‖p‖^2+D*eps := by positivity
  have hden' : 0 < eps+‖p‖^2/D := by positivity
  field_simp
  ring

theorem margin_ratio (D eps : ℝ) (x p v : E) (hD : 0 < D) (he : 0 < eps)
    (hn : ‖p‖^2 ≤ ‖x‖^2) (hv : inner ℝ v p = inner ℝ v x) (hm : inner ℝ v x ≠ 0) :
    pure D eps v p / pure D eps v x = Real.sqrt ((‖x‖^2+D*eps)/(‖p‖^2+D*eps)) ∧
    1 ≤ pure D eps v p / pure D eps v x := by
  have hm' : pure D eps v x ≠ 0 := div_ne_zero hm (scale_pos D eps x hD he).ne'
  rw [margin_factor D eps x p v hD he hv, mul_div_cancel_right₀ _ hm']
  refine ⟨scale_ratio D eps x p hD he, (one_le_div (scale_pos D eps p hD he)).mpr ?_⟩
  apply Real.sqrt_le_sqrt
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hn hD.le)

theorem projected_margin (u : I → E) (hu : Orthonormal ℝ u) (D eps : ℝ) (x v : E)
    (hD : 0 < D) (he : 0 < eps) (hv : ∀ i, inner ℝ v (u i) = 0) (hm : inner ℝ v x ≠ 0) :
    pure D eps v (residual u x) / pure D eps v x =
      Real.sqrt ((‖x‖^2 + D*eps) / (‖residual u x‖^2 + D*eps)) ∧
      1 ≤ pure D eps v (residual u x) / pure D eps v x := by
  apply margin_ratio D eps x _ v hD he _ (retained_read u x v hv) hm
  rw [residual_energy u hu]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem uniform_equivariant (Q : E ≃ₗᵢ[ℝ] E) (D eps g : ℝ) (x : E) :
    (g / scale D eps (Q x)) • Q x = Q ((g / scale D eps x) • x) := by
  simp [scale]

/-- Epsilon must scale quadratically to maintain positive homogeneity in the RMS divisor. -/
theorem epsilon_rescaling (D eps c : ℝ) (hc : 0 < c) (x : E) :
    scale D (c^2*eps) (c • x) = c * scale D eps x := by
  rw [scale, scale, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow,
    show c^2*eps + c^2*‖x‖^2/D = c^2*(eps+‖x‖^2/D) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]

theorem gain_defect (G : E →ₗ[ℝ] E) (Q : E ≃ₗᵢ[ℝ] E) (D eps : ℝ) (x : E) :
    (scale D eps (Q x))⁻¹ • G (Q x) - Q ((scale D eps x)⁻¹ • G x) =
      (scale D eps x)⁻¹ • (G (Q x) - Q (G x)) := by simp [scale, smul_sub]

/-- Coordinate form of diag(g) Q - Q diag(g). -/
theorem gain_coordinates (Q : I → I → ℝ) (g x : I → ℝ) (i : I) :
    g i * (∑ j, Q i j * x j) - (∑ j, Q i j * (g j * x j)) =
      ∑ j, (g i-g j) * Q i j * x j := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gain_commutes_iff (Q : I → I → ℝ) (g : I → ℝ) :
    (∀ (x : I → ℝ) i, g i * (∑ j, Q i j * x j) = ∑ j, Q i j * (g j * x j)) ↔
      ∀ i j, g i = g j ∨ Q i j = 0 := by
  classical
  constructor
  · intro h i j
    let e := fun k : I => if k = j then (1 : ℝ) else 0
    have zero := (gain_coordinates Q g e i).symm.trans (sub_eq_zero.mpr (h e i))
    simpa [e, mul_ite, sub_eq_zero, mul_eq_zero] using zero
  · intro h x i
    apply sub_eq_zero.mp
    rw [gain_coordinates]
    apply Finset.sum_eq_zero
    intro j _
    rcases h i j with he | hz
    · simp [he]
    · simp [hz]

/-- Swapping the two coordinates is orthogonal. At e₁ its second-coordinate
defect is exactly the difference of the two gains. -/
theorem swap_obstruction (g₀ g₁ : ℝ) (h : g₀ ≠ g₁) :
    (g₀*0, g₁*1) ≠ ((g₁*0 : ℝ), g₀*1) := by
  simpa using Ne.symm h

end
end VerificationKernel.Mechanics.Recovered.ConservedProjection

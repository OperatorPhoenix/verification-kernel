import VerificationKernel.Kernel.Numerics.SoftmaxIdentity

/-!
# Softmax Bound

Apply the exponential remainder bound to the centered identity for the complete signed consumer.
-/

section

/-! RX1-B: the complete consumer's centered-score Lagrange bound. The exact
identity lives in SoftmaxRemainder; every relaxation premise is explicit here. -/
namespace VerificationKernel.Mechanics.Recovered.SoftmaxRemainder
open Finset
noncomputable section
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

def envelope (u b : ℝ) : ℝ := Real.exp b * u ^ 2 / 2

theorem envelope_nonneg (u b : ℝ) : 0 ≤ envelope u b := by
  unfold envelope
  positivity

/-- Full RX1-B. A general payload center keeps its kappa correction; score
centering, nonnegative probability and the full absolute cover are premises. -/
theorem consumer_lagrange_bound (p u b : I → ℝ) (v : I → E) (v0 : E)
    (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i) (hmu : mean p u = 0)
    (hb : ∀ i, |u i| ≤ b i) :
    ‖∑ i, remainder p u i • v i‖ ≤
      (∑ i, p i * envelope (u i) (b i) * ‖v i - v0‖) +
      (∑ i, p i * envelope (u i) (b i)) * (∑ i, p i * b i * ‖v i - v0‖) +
      |kappa p u| * ‖∑ i, p i • (v i - v0)‖ := by
  let A := ∑ i, p i * envelope (u i) (b i)
  have hA : 0 ≤ A := sum_nonneg fun i _ => mul_nonneg (hn i) (envelope_nonneg _ _)
  have hw := centered_mass_nonneg p u hn hmu
  have hz : 0 < 1 + mass p u := by linarith
  have hz1 : 1 ≤ 1 + mass p u := by linarith
  have hcap (i : I) : curvature (u i) ≤ envelope (u i) (b i) :=
    curvature_le_abs_bound _ _ (hb i)
  have hwA : mass p u ≤ A := by
    rw [centered_mass p u hmu]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcap i) (hn i)
  have hpoint (i : I) :
      ‖(p i * (curvature (u i) - mass p u * u i) / (1 + mass p u)) • (v i - v0)‖ ≤
      p i * envelope (u i) (b i) * ‖v i - v0‖ + A * (p i * b i * ‖v i - v0‖) := by
    have habs : |curvature (u i) - mass p u * u i| ≤
        curvature (u i) + mass p u * |u i| := by
      calc
        _ ≤ |curvature (u i)| + |mass p u * u i| := abs_sub _ _
        _ = _ := by rw [abs_of_nonneg (curvature_nonneg _), abs_mul, abs_of_nonneg hw]
    have hnum : |p i * (curvature (u i) - mass p u * u i)| ≤
        p i * (curvature (u i) + mass p u * |u i|) := by
      rw [abs_mul, abs_of_nonneg (hn i)]
      exact mul_le_mul_of_nonneg_left habs (hn i)
    have hcoef : |p i * (curvature (u i) - mass p u * u i) / (1 + mass p u)| ≤
        p i * (envelope (u i) (b i) + A * b i) := by
      rw [abs_div, abs_of_pos hz]
      calc
        _ ≤ |p i * (curvature (u i) - mass p u * u i)| :=
          div_le_self (abs_nonneg _) hz1
        _ ≤ p i * (curvature (u i) + mass p u * |u i|) := hnum
        _ ≤ p i * (envelope (u i) (b i) + A * b i) := by
          apply mul_le_mul_of_nonneg_left _ (hn i)
          exact add_le_add (hcap i) (mul_le_mul hwA (hb i) (abs_nonneg _) hA)
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (p i * (envelope (u i) (b i) + A * b i)) * ‖v i - v0‖ :=
        mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
      _ = _ := by ring
  rw [consumer_identity p u v v0 hp hz.ne']
  calc
    _ ≤ ‖∑ i, (p i * (curvature (u i) - mass p u * u i) / (1 + mass p u)) •
        (v i - v0)‖ + ‖kappa p u • (∑ i, p i • (v i - v0))‖ := norm_add_le _ _
    _ ≤ (∑ i, ‖(p i * (curvature (u i) - mass p u * u i) / (1 + mass p u)) •
        (v i - v0)‖) + |kappa p u| * ‖∑ i, p i • (v i - v0)‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact _root_.add_le_add (norm_sum_le _ _) (le_refl _)
    _ ≤ (∑ i, (p i * envelope (u i) (b i) * ‖v i - v0‖ +
        A * (p i * b i * ‖v i - v0‖))) +
        |kappa p u| * ‖∑ i, p i • (v i - v0)‖ :=
      _root_.add_le_add (sum_le_sum fun i _ => hpoint i) (le_refl _)
    _ = _ := by rw [sum_add_distrib, ← mul_sum]

/-- With the weighted consumer center, there is no residual common-payload
term. The complete signed identity, not a contribution ranking, justifies it. -/
theorem mean_center_lagrange_bound (p u b : I → ℝ) (v : I → E)
    (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i) (hmu : mean p u = 0)
    (hb : ∀ i, |u i| ≤ b i) :
    ‖∑ i, remainder p u i • v i‖ ≤
      (∑ i, p i * envelope (u i) (b i) * ‖v i - ∑ j, p j • v j‖) +
      (∑ i, p i * envelope (u i) (b i)) *
        (∑ i, p i * b i * ‖v i - ∑ j, p j • v j‖) := by
  have h := consumer_lagrange_bound p u b v (∑ j, p j • v j) hp hn hmu hb
  rw [consumer_center p v _ hp, sub_self, norm_zero, mul_zero, add_zero] at h
  exact h

end
end VerificationKernel.Mechanics.Recovered.SoftmaxRemainder

end

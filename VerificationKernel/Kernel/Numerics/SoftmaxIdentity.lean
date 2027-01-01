import VerificationKernel.Kernel.Numerics.NativeAlgebra
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Softmax Identity

Reweight the shared exponential row and subtract its tangent to obtain the exact centered remainder.
-/

section

/-!
RX1: exact second-order exponential-tilt remainder at a complete linear
consumer. RC-Q3 supplies the ratio identity; Mathlib supplies Taylor/Lagrange.
These are real-arithmetic theorems. No source/native-error/read-support premise
is inferred, and no bound is asserted to attain its enclosed supremum.
-/
namespace VerificationKernel.Mechanics.Recovered.SoftmaxRemainder
open Finset
noncomputable section
variable {I E : Type*} [Fintype I]

def mean (p u : I → ℝ) : ℝ := ∑ i, p i * u i
def mass (p u : I → ℝ) : ℝ := ∑ i, p i * (Real.exp (u i) - 1)
def curvature (u : ℝ) : ℝ := Real.exp u - 1 - u
def tilt (p u : I → ℝ) (i : I) : ℝ := p i * Real.exp (u i) / (1 + mass p u)
def remainder (p u : I → ℝ) (i : I) : ℝ :=
  tilt p u i - p i - p i * (u i - mean p u)
def kappa (p u : I → ℝ) : ℝ := mean p u - mass p u / (1 + mass p u)

theorem denominator_eq (p u : I → ℝ) (hp : ∑ i, p i = 1) :
    1 + mass p u = ∑ i, p i * Real.exp (u i) := by
  simp only [mass, mul_sub, mul_one, sum_sub_distrib, hp]
  ring

theorem denominator_pos (p u : I → ℝ) (hp : ∑ i, p i = 1)
    (hn : ∀ i, 0 ≤ p i) : 0 < 1 + mass p u := by
  rw [denominator_eq p u hp]
  have hsum : 0 < ∑ i, p i := by rw [hp]; norm_num
  obtain ⟨i, hi, hpi⟩ := (sum_pos_iff_of_nonneg (fun i _ => hn i)).mp hsum
  exact sum_pos' (fun j _ => mul_nonneg (hn j) (Real.exp_pos _).le)
    ⟨i, hi, mul_pos hpi (Real.exp_pos _)⟩

theorem mean_shift (p d : I → ℝ) (c : ℝ) (hp : ∑ i, p i = 1) :
    mean p (fun i => d i - c) = mean p d - c := by
  simp only [mean, mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul]

theorem centered_mean (p d : I → ℝ) (hp : ∑ i, p i = 1) :
    mean p (fun i => d i - mean p d) = 0 := by
  rw [mean_shift p d _ hp, sub_self]

/-- Removing a common score shift leaves the complete tangent unchanged. -/
theorem tangent_shift (p d : I → ℝ) (c : ℝ) (hp : ∑ i, p i = 1) (i : I) :
    p i * ((d i - c) - mean p (fun j => d j - c)) =
      p i * (d i - mean p d) := by
  rw [mean_shift p d c hp]
  ring

/-- RC-Q3, followed by subtracting the softmax tangent. -/
theorem coordinate_identity (p u : I → ℝ) (hz : 1 + mass p u ≠ 0) (i : I) :
    remainder p u i =
      p i * (curvature (u i) - mass p u * u i) / (1 + mass p u) +
      kappa p u * p i := by
  have h := VerificationKernel.Mechanics.Recovered.query_split (1 : ℝ) (p i) (mass p u)
    (p i * (Real.exp (u i) - 1)) one_ne_zero hz
  have hnum : p i + p i * (Real.exp (u i) - 1) = p i * Real.exp (u i) := by ring
  simp only [hnum, div_one] at h
  unfold remainder tilt
  rw [h]
  unfold curvature kappa
  field_simp
  ring

theorem tilt_sum (p u : I → ℝ) (hp : ∑ i, p i = 1)
    (hz : 1 + mass p u ≠ 0) : ∑ i, tilt p u i = 1 := by
  simp only [tilt, ← sum_div, ← denominator_eq p u hp]
  exact div_self hz

theorem remainder_sum (p u : I → ℝ) (hp : ∑ i, p i = 1)
    (hz : 1 + mass p u ≠ 0) : ∑ i, remainder p u i = 0 := by
  have hlin : ∑ i, p i * (u i - mean p u) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul]
    exact sub_self _
  simp only [remainder, sum_sub_distrib, tilt_sum p u hp hz, hp, hlin]
  ring

section Consumer
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem consumer_center (p : I → ℝ) (v : I → E) (v0 : E)
    (hp : ∑ i, p i = 1) :
    ∑ i, p i • (v i - v0) = (∑ i, p i • v i) - v0 := by
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, hp, one_smul]

/-- RX1, with arbitrary consumer center and arbitrary score shift already
absorbed into u. The complete centered term is retained. -/
theorem consumer_identity (p u : I → ℝ) (v : I → E) (v0 : E)
    (hp : ∑ i, p i = 1) (hz : 1 + mass p u ≠ 0) :
    (∑ i, remainder p u i • v i) =
      (∑ i, (p i * (curvature (u i) - mass p u * u i) / (1 + mass p u)) •
        (v i - v0)) + kappa p u • (∑ i, p i • (v i - v0)) := by
  have hc : (∑ i, remainder p u i • (v i - v0)) =
      ∑ i, remainder p u i • v i := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, remainder_sum p u hp hz,
      zero_smul, sub_zero]
  rw [← hc]
  simp only [coordinate_identity p u hz, add_smul, mul_smul, sum_add_distrib,
    smul_sum]

theorem mean_center_identity (p u : I → ℝ) (v : I → E)
    (hp : ∑ i, p i = 1) (hz : 1 + mass p u ≠ 0) :
    (∑ i, remainder p u i • v i) =
      ∑ i, (p i * (curvature (u i) - mass p u * u i) / (1 + mass p u)) •
        (v i - ∑ j, p j • v j) := by
  rw [consumer_identity p u v (∑ j, p j • v j) hp hz,
    consumer_center p v _ hp, sub_self, smul_zero, add_zero]

end Consumer

theorem curvature_nonneg (u : ℝ) : 0 ≤ curvature u := by
  have h := Real.add_one_le_exp u
  unfold curvature
  linarith

theorem centered_mass (p u : I → ℝ) (hmu : mean p u = 0) :
    mass p u = ∑ i, p i * curvature (u i) := by
  have h : (∑ i, p i * curvature (u i)) = mass p u - mean p u := by
    simp only [curvature, mul_sub, sum_sub_distrib, mass, mean, mul_one]
  rw [h, hmu, sub_zero]

theorem centered_mass_nonneg (p u : I → ℝ) (hn : ∀ i, 0 ≤ p i)
    (hmu : mean p u = 0) : 0 ≤ mass p u := by
  rw [centered_mass p u hmu]
  exact sum_nonneg fun i _ => mul_nonneg (hn i) (curvature_nonneg _)

/-- Scalar Lagrange form, including the zero-deviation case. -/
theorem exp_lagrange (u : ℝ) :
    ∃ t ∈ Set.uIcc (0 : ℝ) u, curvature u = Real.exp t * u ^ 2 / 2 := by
  by_cases hu : u = 0
  · subst u
    exact ⟨0, by simp, by simp [curvature]⟩
  have hdiff : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) u) :=
    uniqueDiffOn_Icc (by grind)
  have hp : taylorWithinEval Real.exp 1 (Set.uIcc (0 : ℝ) u) 0 u = 1 + u := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ]
    rw [iteratedDerivWithin_eq_iteratedDeriv hdiff Real.contDiff_exp.contDiffAt
      (Set.left_mem_uIcc)]
    simp [iteratedDeriv_eq_iterate]
  obtain ⟨t, ht, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.exp) (x := u) (x₀ := 0) (n := 1) (Ne.symm hu)
    Real.contDiff_exp.contDiffOn
  rw [hp] at he
  simp only [iteratedDeriv_eq_iterate, Real.iter_deriv_exp] at he
  refine ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩
  norm_num at he
  unfold curvature
  linarith

theorem curvature_le_max (u : ℝ) :
    curvature u ≤ Real.exp (max u 0) * u ^ 2 / 2 := by
  obtain ⟨t, ht, he⟩ := exp_lagrange u
  rw [he]
  have ht' : t ≤ max u 0 := by simpa [max_comm] using ht.2
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht') (sq_nonneg u)) (by norm_num)

theorem curvature_le_abs_bound (u b : ℝ) (hb : |u| ≤ b) :
    curvature u ≤ Real.exp b * u ^ 2 / 2 := by
  have hmax : max u 0 ≤ b := max_le (le_trans (le_abs_self u) hb)
    (le_trans (abs_nonneg u) hb)
  exact (curvature_le_max u).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmax) (sq_nonneg u)) (by norm_num))

end
end VerificationKernel.Mechanics.Recovered.SoftmaxRemainder

end

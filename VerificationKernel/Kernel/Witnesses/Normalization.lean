import VerificationKernel.Kernel.Decisions.NormalizationCapacity
import VerificationKernel.Kernel.Decisions.NormalizedObservation
import VerificationKernel.Kernel.Decisions.PairedNormalization

/-!
# Normalization

Source-bound examples and counterexamples for normalization. Each statement retains its original premises.
-/

section

namespace VerificationKernel.Mechanics.Calibration.PairedNormalizationControls
open Recovered.PairedNormalizationScalar Recovered.PairedNormalizationRadicals

/-- The active tangent is a singleton, including its exact weak equality. -/
theorem tangent_equality : Weak 1 1 1 2 1 1 1 ∧ ¬Strict 1 1 1 2 1 1 1 := by
  norm_num [Weak,Strict,Inactive,T]

/-- A positive squared expression does not repair a negative oriented sheet. -/
theorem opposite_sheet :
    0<(1*2-2*1*2*1:ℝ)^2-(1*1-1^2)*(4*1*1-2^2) ∧
      ¬Weak 1 1 1 2 1 1 2 := by
  norm_num [Weak,Inactive,T]

theorem free_boundary_equality :
    Weak 1 1 (-1) 2 1 1 (-1) ∧ ¬Strict 1 1 (-1) 2 1 1 (-1) := by
  norm_num [Weak,Strict,Inactive,T]

theorem zero_direction : Weak 1 0 0 2 1 1 0 ∧ ¬Strict 1 0 0 2 1 1 0 := by
  norm_num [Weak,Strict]

/-- A negative cap discriminant is permitted when the full sphere is inside
the ball. Dropping L<=0 would remove this admitted original radius. -/
theorem full_sphere_admission :
    Recovered.PairedNormalizationCover.admittedScale 2 1 1 3 1 ∧
      (4*1*(2*(1^2-1))-(2*(1^2-1)+1-3^2)^2:ℝ)<0 := by
  norm_num [Recovered.PairedNormalizationCover.admittedScale]

end VerificationKernel.Mechanics.Calibration.PairedNormalizationControls

end

section

/-! Discriminators are exact continuous/algebraic controls, not model runs. -/
namespace VerificationKernel.Mechanics.Calibration.NormalizedReadControls
open VerificationKernel.Mechanics.Recovered.NormalizedReadSlice
noncomputable section

theorem sign_reverses_extremum :
    score 1 7 1 0 3 0 = 3/4 ∧ score 1 7 1 0 3 3 = 3/5 ∧
    score 1 7 1 0 (-3) 0 = -3/4 ∧ score 1 7 1 0 (-3) 3 = -3/5 := by
  norm_num [score]

/-- An entire ball, not a finite successful roster. -/
theorem centered_ball_closes (t s : ℝ) (h : t^2+s^2 ≤ (3/4 : ℝ)^2) :
    (1/15 : ℝ) ≤ score 1 1 1 (2/3) t s := by
  let d := Real.sqrt (1+t^2+s^2)
  have hp : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd : d^2=1+t^2+s^2 := Real.sq_sqrt (by positivity)
  have hs : t^2 ≤ ((3/5 : ℝ)*d)^2 := by nlinarith [sq_nonneg s]
  have ht := (abs_le_of_sq_le_sq' hs (by positivity)).1
  have hdiv : (-3/5 : ℝ) ≤ t/d := (le_div_iff₀ hp).mpr (by linarith)
  have hx : score 1 1 1 (2/3) t s = 2/3+t/d := by
    simp only [score, one_mul, div_one]
    dsimp [d]
    congr 2
    ring
  rw [hx]
  linarith

theorem centered_bound_attained :
    admitted (3/4) 0 0 (-3/4) 0 ∧
      score 1 1 1 (2/3) (-3/4) 0 = 1/15 := by
  norm_num [admitted, score]

theorem old_mean_value_bound_does_not_close :
    (2/3 : ℝ)-1*(3/4) = -1/12 ∧ (1/15 : ℝ)>0 := by norm_num

theorem mixed_numerator_and_perpendicular_extrema_infeasible :
    ¬ admitted (3/4) 0 0 (-3/4) (3/4) := by norm_num [admitted]

theorem native_contact_can_exhaust_new_margin :
    (1/15 : ℝ)-(1/10) = -1/30 ∧ (1/15 : ℝ)-(1/10)<0 := by norm_num

theorem no_perpendicular_unit_in_one_dimension :
    ¬ ∃ u : ℝ, inner ℝ (1 : ℝ) u=0 ∧ ‖u‖=1 := by
  rintro ⟨u, ho, hn⟩
  simp only [real_inner_eq_re_inner, inner_self_eq_norm_sq_to_K] at ho
  have hu : u=0 := by simpa using ho
  simp [hu] at hn

theorem interior_slice_is_admitted : admitted 3 5 0 3 (Real.sqrt 5) := by
  constructor
  · positivity
  · norm_num

/-- Checking only the scalar interval's endpoints would miss a worse interior
slice. This controls a tempting but unjustified numerical shortcut. -/
theorem interior_slice_beats_endpoints :
    score 1 1 1 0 3 (Real.sqrt 5) < score 1 1 1 0 2 0 ∧
    score 1 1 1 0 3 (Real.sqrt 5) < score 1 1 1 0 8 0 := by
  have h5 : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have h15 : (Real.sqrt 15)^2=15 := Real.sq_sqrt (by norm_num)
  have h65 : (Real.sqrt 65)^2=65 := Real.sq_sqrt (by norm_num)
  norm_num [score]
  constructor
  · apply (div_lt_div_iff₀ (by positivity : 0 < Real.sqrt 15)
      (by positivity : 0 < Real.sqrt 5)).mpr
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    nlinarith
  · apply (div_lt_div_iff₀ (by positivity : 0 < Real.sqrt 15)
      (by positivity : 0 < Real.sqrt 65)).mpr
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    nlinarith

end
end VerificationKernel.Mechanics.Calibration.NormalizedReadControls

end

section

namespace VerificationKernel.Mechanics.Calibration.NormalizedQuarticControls
open Recovered.NormalizedQuarticCore Recovered.NormalizedQuarticRule

/-- Squaring alone accepts the wrong sheet: the side guard matters. -/
theorem wrong_sheet : 0 < J 1 1 1 1 1 1 ∧ ¬Weak 1 1 1 1 1 1 := by
  norm_num [Weak, K, J]

/-- An attained equality is a weak certificate and fails the strict one. -/
theorem equality_root : Weak 1 7 3 9 0 (3/5) ∧ ¬Strict 1 7 3 9 0 (3/5) := by
  norm_num [Weak, Strict, K, J]

theorem negative_mixed_sheet : Weak 1 1 (-1) 4 1 (-1) ∧ Strict 1 1 (-1) 4 1 (-1) := by
  norm_num [Weak, Strict, K, J]

theorem zero_threshold : Weak 1 1 0 0 0 0 ∧ ¬Strict 1 1 0 0 0 0 := by
  norm_num [Weak, Strict]

end VerificationKernel.Mechanics.Calibration.NormalizedQuarticControls

end

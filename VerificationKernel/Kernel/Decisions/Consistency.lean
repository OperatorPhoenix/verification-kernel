import VerificationKernel.Kernel.Decisions.Grain

/-!
# Consistency

Compatibility of the declared reference and grouped deciding conditions.
-/

section

/-! Reference averaging and regrouping share one account and one exact cancellation ledger. -/

namespace VerificationKernel.Mechanics.Recovered.DecidingComposition
open Finset Deciding
noncomputable section

variable {ι κ B : Type*} [DecidableEq ι] [Fintype ι]
  [DecidableEq κ] [Fintype κ] [Fintype B]

omit [DecidableEq ι] [Fintype κ] in
theorem coarse_average (π : ι → κ) (μ : Reference B) (g : B → Finset ι → ℝ) :
    coarse π (fun U => μ.average (fun b => g b U)) =
      fun R => μ.average (fun b => coarse π (g b) R) := rfl

omit [DecidableEq ι] [Fintype κ] in
theorem blockCoefficient_average (π : ι → κ) (μ : Reference B)
    (a : B → Finset ι → ℝ) (R : Finset κ) :
    blockCoefficient π (fun T => μ.average (fun b => a b T)) R =
      μ.average (fun b => blockCoefficient π (a b) R) := by
  exact (μ.average_sum (blockFiber π R) (fun T b => a b T)).symm

omit [Fintype κ] in
theorem coarse_interaction_average (π : ι → κ) (μ : Reference B)
    (g : B → Finset ι → ℝ) (R : Finset κ) :
    interaction (coarse π (fun U => μ.average (fun b => g b U))) R =
      μ.average (fun b => blockCoefficient π (interaction (g b)) R) := by
  rw [coarse_average, interaction_average]
  simp only [coarse_interaction]

def referenceGain (μ : Reference B) (g : B → Finset ι → ℝ) (S : Finset ι) : ℝ :=
  lower (fun U => μ.average (fun b => g b U)) S - μ.average (fun b => lower (g b) S)

def grainGain (π : ι → κ) (g : Finset ι → ℝ) (R : Finset κ) : ℝ :=
  lower (coarse π g) R - lower g (blockPreimage π R)

theorem referenceGain_nonneg (μ : Reference B) (g : B → Finset ι → ℝ) (S : Finset ι) :
    0 ≤ referenceGain μ g S := sub_nonneg.mpr (lower_average μ g S)

theorem grainGain_nonneg (π : ι → κ) (g : Finset ι → ℝ) (R : Finset κ) :
    0 ≤ grainGain π g R := sub_nonneg.mpr (lower_coarse_ge π g R)

theorem average_grainGain_nonneg (π : ι → κ) (μ : Reference B)
    (g : B → Finset ι → ℝ) (R : Finset κ) :
    0 ≤ μ.average (fun b => grainGain π (g b) R) := by
  simpa using μ.average_mono (fun b => grainGain_nonneg π (g b) R)

/-- Both orders reach the identical final account; their gain decompositions must agree. -/
theorem reference_grain_balance (π : ι → κ) (μ : Reference B)
    (g : B → Finset ι → ℝ) (R : Finset κ) :
    referenceGain μ g (blockPreimage π R) +
      grainGain π (fun U => μ.average (fun b => g b U)) R =
    μ.average (fun b => grainGain π (g b) R) +
      referenceGain μ (fun b => coarse π (g b)) R := by
  simp only [referenceGain, grainGain, average_sub, coarse_average]
  ring

theorem total_reference_grain_gain (π : ι → κ) (μ : Reference B)
    (g : B → Finset ι → ℝ) (R : Finset κ) :
    lower (coarse π (fun U => μ.average (fun b => g b U))) R -
      μ.average (fun b => lower (g b) (blockPreimage π R)) =
    referenceGain μ g (blockPreimage π R) +
      grainGain π (fun U => μ.average (fun b => g b U)) R := by
  unfold referenceGain grainGain
  ring

/-- The two exact sources of excess above any common point lower bound. -/
theorem excess_over_point_bound (μ : Reference B) (g : B → Finset ι → ℝ)
    (S : Finset ι) (m : ℝ) :
    lower (fun U => μ.average (fun b => g b U)) S - m =
      μ.average (fun b => lower (g b) S - m) +
      (∑ T ∈ mixed S,
        (μ.average (fun b => |interaction (g b) T|) -
         |μ.average (fun b => interaction (g b) T)|)) / 2 := by
  have h := lower_reference_gap_exact μ g S
  rw [average_sub, Reference.average_const]
  linarith

theorem point_excess_nonneg (μ : Reference B) (g : B → Finset ι → ℝ)
    (S : Finset ι) (m : ℝ) (hm : ∀ b, m ≤ lower (g b) S) :
    0 ≤ μ.average (fun b => lower (g b) S - m) := by
  simpa using μ.average_mono (fun b => sub_nonneg.mpr (hm b))

omit [DecidableEq κ] [Fintype κ] [Fintype B] in
theorem lower_constant (c : ℝ) (S : Finset ι) : lower (fun _ => c) S = c := by
  have hz : ∑ T ∈ mixed S, min 0 (interaction (fun _ => c) T) = 0 := by
    apply sum_eq_zero
    intro T hT
    have hn : T.Nonempty := by
      by_contra hh
      have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hh
      subst T
      simp [mixed] at hT
    rw [interaction_const_nonempty c T hn]
    simp
  simp only [lower, hz, add_zero]

end
end VerificationKernel.Mechanics.Recovered.DecidingComposition

end

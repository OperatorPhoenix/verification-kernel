import Mathlib.Tactic

/-! # Projected writer budgets and the sharp scalar flip radius -/

namespace VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw

open scoped BigOperators
open Finset

section FixedFan

variable {ι : Type*}

/-- Parent closing margin `M = ∑_{i ∈ s} f_i` of a signed fan on `s`. -/
def fanMargin (s : Finset ι) (f : ι → ℝ) : ℝ :=
  ∑ i ∈ s, f i

/-- Positive contributing mass `P = ∑_{i ∈ s} max(f_i, 0)`. -/
def posMass (s : Finset ι) (f : ι → ℝ) : ℝ :=
  ∑ i ∈ s, max (f i) 0

/-- Opposing (negative) mass `N = ∑_{i ∈ s} max(-f_i, 0)`. -/
def negMass (s : Finset ι) (f : ι → ℝ) : ℝ :=
  ∑ i ∈ s, max (-f i) 0

/-- Gross fan mass `G = ∑_{i ∈ s} |f_i|`. -/
def grossMass (s : Finset ι) (f : ι → ℝ) : ℝ :=
  ∑ i ∈ s, |f i|

/-- Cancellation ratio / class share `CS = P / M`. -/
noncomputable def classShare (s : Finset ι) (f : ι → ℝ) : ℝ :=
  posMass s f / fanMargin s f

/-- Gross-to-net condition number `κ = G / M`. -/
noncomputable def kappa (s : Finset ι) (f : ι → ℝ) : ℝ :=
  grossMass s f / fanMargin s f

/-- Sharp coordinatewise-relative no-flip radius `r* = κ⁻¹ = M / G`. -/
noncomputable def flipRadius (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (kappa s f)⁻¹

/-- Coordinatewise-relative perturbation class: `|δ_i| ≤ ε |f_i|` for every `i ∈ s`. -/
def AdmissibleRel (s : Finset ι) (f : ι → ℝ) (ε : ℝ) (δ : ι → ℝ) : Prop :=
  ∀ i ∈ s, |δ i| ≤ ε * |f i|

/-- Worst-case adversarial perturbation at radius `ε`: `δ_i = -ε |f_i|`. -/
def adversarialPert (f : ι → ℝ) (ε : ℝ) : ι → ℝ :=
  fun i => -(ε * |f i|)

private theorem max_zero_sub_max_neg_zero (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring

private theorem max_zero_add_max_neg_zero (x : ℝ) : max x 0 + max (-x) 0 = |x| := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]

theorem negMass_nonneg (s : Finset ι) (f : ι → ℝ) : 0 ≤ negMass s f :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

/-- Exact signed mass split: `P - N = M`. -/
theorem posMass_sub_negMass (s : Finset ι) (f : ι → ℝ) :
    posMass s f - negMass s f = fanMargin s f := by
  unfold posMass negMass fanMargin
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => max_zero_sub_max_neg_zero (f i)

/-- Exact gross mass split: `P + N = G`. -/
theorem posMass_add_negMass (s : Finset ι) (f : ι → ℝ) :
    posMass s f + negMass s f = grossMass s f := by
  unfold posMass negMass grossMass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => max_zero_add_max_neg_zero (f i)

/-- Exact algebraic relation `G = 2 * P - M`. -/
theorem grossMass_eq_two_posMass_sub_margin (s : Finset ι) (f : ι → ℝ) :
    grossMass s f = 2 * posMass s f - fanMargin s f := by
  linarith [posMass_sub_negMass s f, posMass_add_negMass s f]

/-- `M ≤ G` identically on every fan. -/
theorem fanMargin_le_grossMass (s : Finset ι) (f : ι → ℝ) :
    fanMargin s f ≤ grossMass s f := by
  linarith [posMass_sub_negMass s f, posMass_add_negMass s f, negMass_nonneg s f]

theorem grossMass_pos_of_margin_pos {s : Finset ι} {f : ι → ℝ} (hM : 0 < fanMargin s f) :
    0 < grossMass s f :=
  lt_of_lt_of_le hM (fanMargin_le_grossMass s f)

/-- **C100 exact condition number identity:** `κ = 2 * CS - 1` whenever `M ≠ 0`. -/
theorem kappa_eq_two_classShare_sub_one {s : Finset ι} {f : ι → ℝ} (hM : fanMargin s f ≠ 0) :
    kappa s f = 2 * classShare s f - 1 := by
  unfold kappa classShare
  rw [grossMass_eq_two_posMass_sub_margin]
  field_simp [hM]

theorem flipRadius_eq_margin_div_grossMass (s : Finset ι) (f : ι → ℝ) :
    flipRadius s f = fanMargin s f / grossMass s f := by
  unfold flipRadius kappa
  rw [inv_div]

theorem flipRadius_pos {s : Finset ι} {f : ι → ℝ} (hM : 0 < fanMargin s f) :
    0 < flipRadius s f := by
  rw [flipRadius_eq_margin_div_grossMass]
  exact div_pos hM (grossMass_pos_of_margin_pos hM)

/-- Exact lower bound on the perturbed margin for every admissible perturbation. -/
theorem perturbed_margin_lower_bound {s : Finset ι} {f δ : ι → ℝ} {ε : ℝ}
    (hadm : AdmissibleRel s f ε δ) :
    fanMargin s f - ε * grossMass s f ≤ fanMargin s (fun i => f i + δ i) := by
  unfold fanMargin grossMass
  rw [Finset.sum_add_distrib, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply add_le_add_right
  exact Finset.sum_le_sum fun i hi => neg_le_of_abs_le (hadm i hi)

/-- The adversarial perturbation `δ_i = -ε |f_i|` is admissible for every `ε ≥ 0`. -/
theorem adversarialPert_admissible (s : Finset ι) (f : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    AdmissibleRel s f ε (adversarialPert f ε) := by
  intro i _
  unfold adversarialPert
  rw [abs_neg, abs_of_nonneg (mul_nonneg hε (abs_nonneg _))]

/-- Exact margin attained by the adversarial perturbation `δ_i = -ε |f_i|`: `M' = M - ε G`. -/
theorem adversarialPert_margin_eq (s : Finset ι) (f : ι → ℝ) (ε : ℝ) :
    fanMargin s (fun i => f i + adversarialPert f ε i) = fanMargin s f - ε * grossMass s f := by
  unfold fanMargin adversarialPert grossMass
  rw [Finset.sum_add_distrib, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]

/-- **Sufficient no-flip bound (`ε < r*`):** every admissible perturbation with `ε < 1 / κ`
strictly preserves the positive sign of the margin. -/
theorem no_flip_of_lt_flipRadius {s : Finset ι} {f δ : ι → ℝ} {ε : ℝ}
    (hM : 0 < fanMargin s f) (hε : ε < flipRadius s f) (hadm : AdmissibleRel s f ε δ) :
    0 < fanMargin s (fun i => f i + δ i) := by
  have hG : 0 < grossMass s f := grossMass_pos_of_margin_pos hM
  rw [flipRadius_eq_margin_div_grossMass, lt_div_iff₀ hG] at hε
  linarith [perturbed_margin_lower_bound hadm]

/-- Closed-ball non-negativity (`ε ≤ r*`): no admissible perturbation at radius `ε ≤ 1 / κ`
can strictly flip the margin negative. -/
theorem nonneg_margin_of_le_flipRadius {s : Finset ι} {f δ : ι → ℝ} {ε : ℝ}
    (hM : 0 < fanMargin s f) (hε : ε ≤ flipRadius s f) (hadm : AdmissibleRel s f ε δ) :
    0 ≤ fanMargin s (fun i => f i + δ i) := by
  have hG : 0 < grossMass s f := grossMass_pos_of_margin_pos hM
  rw [flipRadius_eq_margin_div_grossMass, le_div_iff₀ hG] at hε
  linarith [perturbed_margin_lower_bound hadm]

/-- **Sharp fixed-fan no-flip characterization (`↔`):** for `M > 0` and `ε ≥ 0`, every
coordinatewise-relative perturbation at radius `ε` preserves `M' > 0` iff `ε < 1 / κ`. -/
theorem sharp_no_flip_iff {s : Finset ι} {f : ι → ℝ} (hM : 0 < fanMargin s f)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ δ : ι → ℝ, AdmissibleRel s f ε δ → 0 < fanMargin s (fun i => f i + δ i)) ↔
      ε < flipRadius s f := by
  constructor
  · intro hall
    have hpos := hall (adversarialPert f ε) (adversarialPert_admissible s f hε)
    rw [adversarialPert_margin_eq] at hpos
    rw [flipRadius_eq_margin_div_grossMass, lt_div_iff₀ (grossMass_pos_of_margin_pos hM)]
    linarith
  · intro hlt δ hadm
    exact no_flip_of_lt_flipRadius hM hlt hadm

end FixedFan

end VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw

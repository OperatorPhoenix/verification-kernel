import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Tactic
import VerificationKernel.Kernel.Decisions.NormalizedRead
import VerificationKernel.Kernel.Decisions.ProjectedFan

/-! # When the projected flip radius certifies a normalized decision -/

namespace VerificationKernel.Foundations.DecisionContracts.ReadoutConvexity

open scoped BigOperators
open Finset

section LinearReadout

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K : Type*}

/-- Folded linear readout logit `ℓ_k(ν) = ⟨a_k, ν⟩ + c_k`. -/
noncomputable def logit (a : K → E) (c : K → ℝ) (k : K) (ν : E) : ℝ :=
  inner ℝ (a k) ν + c k

/-- Pairwise readout margin `M_{s,j}(ν) = ℓ_s(ν) - ℓ_j(ν)`. -/
noncomputable def margin (a : K → E) (c : K → ℝ) (s j : K) (ν : E) : ℝ :=
  logit a c s ν - logit a c j ν

end LinearReadout

end VerificationKernel.Foundations.DecisionContracts.ReadoutConvexity

namespace VerificationKernel.Foundations.DecisionContracts.ReadoutConvexity

open VerificationKernel.Mechanics.Recovered

section NormalizationAndPreNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Final normalization denominator `σ(x) = √(ε + ‖x‖² / D)`. -/
noncomputable def normScale (D eps : ℝ) (x : E) : ℝ :=
  Real.sqrt (eps + ‖x‖ ^ 2 / D)

/-- Normalized vector `ν(x) = x / σ(x)` entering the folded linear readout (`FM.23`). -/
noncomputable def normVec (D eps : ℝ) (x : E) : E :=
  (normScale D eps x)⁻¹ • x

omit [InnerProductSpace ℝ E] in
theorem normScale_pos {D eps : ℝ} (hD : 0 < D) (heps : 0 < eps) (x : E) :
    0 < normScale D eps x :=
  Real.sqrt_pos.mpr (by positivity)

omit [InnerProductSpace ℝ E] in
theorem normScale_sq {D eps : ℝ} (hD : 0 < D) (heps : 0 ≤ eps) (x : E) :
    (normScale D eps x) ^ 2 = eps + ‖x‖ ^ 2 / D :=
  Real.sq_sqrt (by positivity)

end NormalizationAndPreNorm

end VerificationKernel.Foundations.DecisionContracts.ReadoutConvexity

set_option autoImplicit false

namespace VerificationKernel.Foundations.DecisionContracts.NormalizedReadoutFlipRadius

open VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw VerificationKernel.Foundations.DecisionContracts.ReadoutConvexity

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K ι : Type*}

/-- With equal biases the normalized pair margin is the pre-norm projection over the scale. -/
private theorem margin_normVec_of_eq_bias {D eps : ℝ} (a : K → E) (c : K → ℝ) (t j : K)
    (hc : c t = c j) (x : E) :
    margin a c t j (normVec D eps x) = (normScale D eps x)⁻¹ * inner ℝ (a t - a j) x := by
  unfold margin logit normVec
  rw [real_inner_smul_right, real_inner_smul_right, inner_sub_left, hc]
  ring

/-- So its sign is the sign of the pre-norm projection. -/
private theorem margin_normVec_pos_iff {D eps : ℝ} (hD : 0 < D) (heps : 0 < eps) (a : K → E)
    (c : K → ℝ) (t j : K) (hc : c t = c j) (x : E) :
    0 < margin a c t j (normVec D eps x) ↔ 0 < inner ℝ (a t - a j) x := by
  rw [margin_normVec_of_eq_bias a c t j hc x]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr (normScale_pos hD heps x))

/-- The projection of the perturbed residual is the perturbed scalar fan. -/
private theorem inner_sum_writes (v : E) (S : Finset ι) (w δ : ι → E) :
    inner ℝ v (∑ i ∈ S, (w i + δ i)) =
      fanMargin S (fun i => inner ℝ v (w i) + inner ℝ v (δ i)) := by
  unfold fanMargin
  rw [inner_sum]
  exact Finset.sum_congr rfl fun i _ => inner_add_right _ _ _

/-- The stated F02T-C3, repeated. -/
theorem stated_equal_bias_sharp_flip_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K ι : Type*} {D eps : ℝ}
    (hD : 0 < D) (heps : 0 < eps) (a : K → E) (c : K → ℝ) (t j : K) (hc : c t = c j)
    (S : Finset ι) (w : ι → E)
    (hM : 0 < VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw.fanMargin S
      (fun i => inner ℝ (a t - a j) (w i)))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ δ : ι → E, (∀ i ∈ S, |inner ℝ (a t - a j) (δ i)| ≤ ε * |inner ℝ (a t - a j) (w i)|) →
        0 < VerificationKernel.Foundations.DecisionContracts.ReadoutConvexity.margin a c t j
          (VerificationKernel.Foundations.DecisionContracts.ReadoutConvexity.normVec D eps (∑ i ∈ S, (w i + δ i)))) ↔
      ε < VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw.flipRadius S
        (fun i => inner ℝ (a t - a j) (w i)) := by
  have key : ∀ δ : ι → E,
      0 < margin a c t j (normVec D eps (∑ i ∈ S, (w i + δ i))) ↔
        0 < fanMargin S (fun i => inner ℝ (a t - a j) (w i) + inner ℝ (a t - a j) (δ i)) := by
    intro δ
    rw [margin_normVec_pos_iff hD heps a c t j hc, inner_sum_writes]
  constructor
  · intro hall
    refine (sharp_no_flip_iff hM hε).mp ?_
    intro δ' hadm
    -- the readout direction is nonzero because the fan margin is positive
    have hv : a t - a j ≠ 0 := by
      intro h0
      rw [h0] at hM
      simp [fanMargin] at hM
    have hn : ‖a t - a j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    -- every scalar perturbation is the projection of a vector perturbation along the direction
    have hin : ∀ i, inner ℝ (a t - a j) ((δ' i / ‖a t - a j‖ ^ 2) • (a t - a j)) = δ' i := by
      intro i
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn]
    have h1 := hall (fun i => (δ' i / ‖a t - a j‖ ^ 2) • (a t - a j))
      (by intro i hi; rw [hin i]; exact hadm i hi)
    rw [key] at h1
    simpa only [hin] using h1
  · intro hlt δ hδ
    rw [key]
    exact no_flip_of_lt_flipRadius hM hlt (fun i hi => hδ i hi)

/-- The normalized pair margin in general: the pre-norm projection over the scale, plus the bias gap. -/
theorem margin_normVec_eq {D eps : ℝ} (a : K → E) (c : K → ℝ) (t j : K) (x : E) :
    margin a c t j (normVec D eps x) =
      (normScale D eps x)⁻¹ * inner ℝ (a t - a j) x + (c t - c j) := by
  unfold margin logit normVec
  rw [real_inner_smul_right, real_inner_smul_right, inner_sub_left]
  ring

/-- With a bias surplus on t the fan's flip radius is too small: at that radius itself every
admissible perturbation still keeps t strictly ahead. -/
theorem surplus_bias_no_flip_at_radius {D eps : ℝ} (hD : 0 < D) (heps : 0 < eps) (a : K → E)
    (c : K → ℝ) (t j : K) (hc : c j < c t) (S : Finset ι) (w : ι → E)
    (hM : 0 < fanMargin S (fun i => inner ℝ (a t - a j) (w i))) :
    ∀ δ : ι → E, (∀ i ∈ S, |inner ℝ (a t - a j) (δ i)| ≤
        flipRadius S (fun i => inner ℝ (a t - a j) (w i)) * |inner ℝ (a t - a j) (w i)|) →
      0 < margin a c t j (normVec D eps (∑ i ∈ S, (w i + δ i))) := by
  intro δ hδ
  rw [margin_normVec_eq, inner_sum_writes]
  have h0 := nonneg_margin_of_le_flipRadius (f := fun i => inner ℝ (a t - a j) (w i))
    (δ := fun i => inner ℝ (a t - a j) (δ i)) hM le_rfl (fun i hi => hδ i hi)
  have hσ := inv_pos.mpr (normScale_pos hD heps (∑ i ∈ S, (w i + δ i)))
  have := mul_nonneg hσ.le h0
  linarith

/-- With a bias deficit on t and one direction orthogonal to the readout direction, the fan's flip
radius is too large: a perturbation that leaves every projection untouched (radius zero) already puts
j strictly ahead, by inflating the normalization scale. -/
theorem deficit_bias_flips_at_zero_radius {D eps : ℝ} (hD : 0 < D) (heps : 0 < eps) (a : K → E)
    (c : K → ℝ) (t j : K) (hc : c t < c j) (S : Finset ι) (w : ι → E) (hS : S.Nonempty)
    (u : E) (hu : u ≠ 0) (hperp : inner ℝ (a t - a j) u = 0) :
    ∃ δ : ι → E, (∀ i, inner ℝ (a t - a j) (δ i) = 0) ∧
      margin a c t j (normVec D eps (∑ i ∈ S, (w i + δ i))) < 0 := by
  classical
  obtain ⟨i0, hi0⟩ := hS
  have hΔ : 0 < c j - c t := sub_pos.mpr hc
  have hΔ2 : 0 < (c j - c t) ^ 2 := pow_pos hΔ 2
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  obtain ⟨x, hx⟩ : ∃ x : E, x = ∑ i ∈ S, w i := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = inner ℝ (a t - a j) x := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = M ^ 2 * D / (c j - c t) ^ 2 + 1 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    have : 0 ≤ M ^ 2 * D / (c j - c t) ^ 2 :=
      div_nonneg (mul_nonneg (sq_nonneg M) hD.le) hΔ2.le
    rw [hB]; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (B + ‖x‖) / ‖u‖ := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]; exact div_nonneg (by linarith [norm_nonneg x]) hun.le
  refine ⟨fun i => if i = i0 then s • u else 0, ?_, ?_⟩
  · intro i
    dsimp only
    by_cases h : i = i0
    · rw [if_pos h, real_inner_smul_right, hperp, mul_zero]
    · rw [if_neg h, inner_zero_right]
  · have hsum : ∑ i ∈ S, (w i + (if i = i0 then s • u else 0)) = x + s • u := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hi0, hx]
    rw [hsum, margin_normVec_eq]
    have hin : inner ℝ (a t - a j) (x + s • u) = M := by
      rw [inner_add_right, real_inner_smul_right, hperp, mul_zero, add_zero, hMdef]
    rw [hin]
    have hσ : 0 < normScale D eps (x + s • u) := normScale_pos hD heps _
    have hσ2 : normScale D eps (x + s • u) ^ 2 = eps + ‖x + s • u‖ ^ 2 / D :=
      normScale_sq hD heps.le _
    have hnorm : B ≤ ‖x + s • u‖ := by
      have h1 : ‖s • u‖ = B + ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, hs, div_mul_cancel₀ _ hun.ne']
      have h2 : ‖s • u‖ ≤ ‖x + s • u‖ + ‖x‖ := by
        have h3 := norm_sub_le (x + s • u) x
        rwa [add_sub_cancel_left] at h3
      linarith
    have hsq : B ≤ ‖x + s • u‖ ^ 2 := by nlinarith
    have hlt : M ^ 2 < ((c j - c t) * normScale D eps (x + s • u)) ^ 2 := by
      have h3 : M ^ 2 * D / (c j - c t) ^ 2 < B := by rw [hB]; linarith
      have h4 : M ^ 2 * D < B * (c j - c t) ^ 2 := by
        rwa [div_lt_iff₀ hΔ2] at h3
      have h5 : B * (c j - c t) ^ 2 ≤ ‖x + s • u‖ ^ 2 * (c j - c t) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq hΔ2.le
      have h6 : M ^ 2 < (c j - c t) ^ 2 * ‖x + s • u‖ ^ 2 / D := by
        rw [lt_div_iff₀ hD]; linarith
      have h7 : 0 < (c j - c t) ^ 2 * eps := mul_pos hΔ2 heps
      rw [mul_pow, hσ2, mul_add, ← mul_div_assoc]
      linarith
    have hML : M < (c j - c t) * normScale D eps (x + s • u) :=
      lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hΔ.le hσ.le) hlt
    have hfin : (normScale D eps (x + s • u))⁻¹ * M < c j - c t := by
      rw [inv_mul_lt_iff₀ hσ]; linarith
    linarith

/-- In a residual space with a direction orthogonal to the readout direction, the fan's
flip radius is the sharp no-flip radius of the normalized readout if and only if the two tokens'
biases are equal. -/
theorem normalized_sharp_flip_law_iff_equal_bias {D eps : ℝ}
    (hD : 0 < D) (heps : 0 < eps) (a : K → E) (c : K → ℝ) (t j : K)
    (S : Finset ι) (w : ι → E)
    (hM : 0 < fanMargin S (fun i => inner ℝ (a t - a j) (w i)))
    (u : E) (hu : u ≠ 0) (hperp : inner ℝ (a t - a j) u = 0) :
    (∀ ε : ℝ, 0 ≤ ε →
      ((∀ δ : ι → E, (∀ i ∈ S, |inner ℝ (a t - a j) (δ i)| ≤ ε * |inner ℝ (a t - a j) (w i)|) →
          0 < margin a c t j (normVec D eps (∑ i ∈ S, (w i + δ i)))) ↔
        ε < flipRadius S (fun i => inner ℝ (a t - a j) (w i)))) ↔ c t = c j := by
  constructor
  · intro hall
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hS : S.Nonempty := by
        rcases S.eq_empty_or_nonempty with h | h
        · subst h; simp [fanMargin] at hM
        · exact h
      obtain ⟨δ, hδ0, hneg⟩ :=
        deficit_bias_flips_at_zero_radius hD heps a c t j hlt S w hS u hu hperp
      have hpos := (hall 0 le_rfl).mpr (flipRadius_pos hM) δ
        (by intro i _; rw [hδ0 i]; simp)
      linarith
    · have h := (hall _ (flipRadius_pos hM).le).mp
        (surplus_bias_no_flip_at_radius hD heps a c t j hgt S w hM)
      exact lt_irrefl _ h
  · intro hc ε hε
    exact stated_equal_bias_sharp_flip_iff hD heps a c t j hc S w hM hε

end

end VerificationKernel.Foundations.DecisionContracts.NormalizedReadoutFlipRadius

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic

/-! # Definite linear combinations of real quadratic forms -/

set_option autoImplicit false

namespace VerificationKernel.Foundations.Editing.SProcedureCalabi

open QuadraticMap

/-- Scalar form of the two-root inequality. Let `q t = gx + t * b + t ^ 2 * gy` with `gx < 0 < gy`,
and suppose `fx + t * c + t ^ 2 * fy ≥ 0` at every real zero `t` of `q`. Then
`0 ≤ gy * fx - fy * gx`. -/
theorem two_point_scalar {fx fy c gx gy b : ℝ} (hx : gx < 0) (hy : 0 < gy)
    (hroot : ∀ t : ℝ, gx + t * b + t ^ 2 * gy = 0 → 0 ≤ fx + t * c + t ^ 2 * fy) :
    0 ≤ gy * fx - fy * gx := by
  have hDpos : 0 < b ^ 2 - 4 * gy * gx := by nlinarith [sq_nonneg b]
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s * s = b ^ 2 - 4 * gy * gx :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.mul_self_sqrt hDpos.le⟩
  have hbs : b < s := by nlinarith [sq_nonneg b]
  have hbs' : -b < s := by nlinarith [sq_nonneg b]
  have hgy2 : 0 < 2 * gy := by linarith
  obtain ⟨t₁, e₁⟩ : ∃ t₁ : ℝ, 2 * gy * t₁ = -b - s := ⟨(-b - s) / (2 * gy), by field_simp⟩
  obtain ⟨t₂, e₂⟩ : ∃ t₂ : ℝ, 2 * gy * t₂ = -b + s := ⟨(-b + s) / (2 * gy), by field_simp⟩
  have ht₁ : t₁ < 0 := by nlinarith
  have ht₂ : 0 < t₂ := by nlinarith
  have hq₁ : gx + t₁ * b + t₁ ^ 2 * gy = 0 := by
    have : 4 * gy * (gx + t₁ * b + t₁ ^ 2 * gy) = 0 := by
      linear_combination (2 * gy * t₁ + b - s) * e₁ + hs
    rcases mul_eq_zero.mp this with h | h
    · nlinarith
    · exact h
  have hq₂ : gx + t₂ * b + t₂ ^ 2 * gy = 0 := by
    have : 4 * gy * (gx + t₂ * b + t₂ ^ 2 * gy) = 0 := by
      linear_combination (2 * gy * t₂ + b + s) * e₂ + hs
    rcases mul_eq_zero.mp this with h | h
    · nlinarith
    · exact h
  have hf₁ := hroot t₁ hq₁
  have hf₂ := hroot t₂ hq₂
  have k₁ : gy * fx - fy * gx = gy * (fx + t₁ * c + t₁ ^ 2 * fy) - t₁ * (gy * c - fy * b)
      - fy * (gx + t₁ * b + t₁ ^ 2 * gy) := by ring
  have k₂ : gy * fx - fy * gx = gy * (fx + t₂ * c + t₂ ^ 2 * fy) - t₂ * (gy * c - fy * b)
      - fy * (gx + t₂ * b + t₂ ^ 2 * gy) := by ring
  rcases le_total 0 (gy * c - fy * b) with hr | hr
  · rw [k₁, hq₁, mul_zero, sub_zero]
    nlinarith [mul_nonneg hy.le hf₁, mul_nonpos_of_nonpos_of_nonneg ht₁.le hr]
  · rw [k₂, hq₂, mul_zero, sub_zero]
    nlinarith [mul_nonneg hy.le hf₂, mul_nonpos_of_nonneg_of_nonpos ht₂.le hr]

section General

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A quadratic form along a line: `f (x + t • y) = f x + t * polar f x y + t ^ 2 * f y`. -/
theorem quadForm_line (f : QuadraticForm ℝ V) (x y : V) (t : ℝ) :
    f (x + t • y) = f x + t * polar f x y + t ^ 2 * f y := by
  rw [QuadraticMap.map_add (⇑f) x (t • y), QuadraticMap.map_smul, polar_smul_right, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The two-root inequality for quadratic forms. If `g x < 0 < g y` and `f` is nonnegative at
every zero of `t ↦ g (x + t • y)`, then `0 ≤ g y * f x - f y * g x`. -/
theorem two_point_nonneg (f g : QuadraticForm ℝ V) {x y : V} (hx : g x < 0) (hy : 0 < g y)
    (hroot : ∀ t : ℝ, g (x + t • y) = 0 → 0 ≤ f (x + t • y)) :
    0 ≤ g y * f x - f y * g x := by
  refine two_point_scalar (c := polar f x y) (b := polar g x y) hx hy fun t ht => ?_
  rw [← quadForm_line] at ht ⊢
  exact hroot t ht

/-- Non-strict Finsler lemma for an indefinite constraint, on any real vector space. If `g`
takes a positive and a negative value, then `f` is nonnegative on the zero set of `g` iff
`0 ≤ f x + μ * g x` for all `x`, for some real `μ`. -/
theorem finsler_nonstrict_of_indefinite (f g : QuadraticForm ℝ V) (hpos : ∃ y, 0 < g y)
    (hneg : ∃ x, g x < 0) :
    (∀ x, g x = 0 → 0 ≤ f x) ↔ ∃ μ : ℝ, ∀ x, 0 ≤ f x + μ * g x := by
  constructor
  · intro h
    obtain ⟨y₀, hy₀⟩ := hpos
    obtain ⟨x₀, hx₀⟩ := hneg
    haveI : Nonempty {y : V // 0 < g y} := ⟨⟨y₀, hy₀⟩⟩
    have key : ∀ x y, g x < 0 → 0 < g y → -f y / g y ≤ -f x / g x := by
      intro x y hx hy
      have k := two_point_nonneg f g hx hy fun t ht => h _ ht
      have e : -f x / g x - -f y / g y = (g y * f x - f y * g x) / (-(g x) * g y) := by
        have := hx.ne
        have := hy.ne'
        field_simp
        ring
      have hden : 0 < -(g x) * g y := mul_pos (neg_pos.mpr hx) hy
      have : 0 ≤ -f x / g x - -f y / g y := by rw [e]; exact div_nonneg k hden.le
      linarith
    have hbdd : BddAbove (Set.range fun y : {y : V // 0 < g y} => -f y / g y) :=
      ⟨-f x₀ / g x₀, by rintro _ ⟨y, rfl⟩; exact key x₀ y hx₀ y.2⟩
    refine ⟨⨆ y : {y : V // 0 < g y}, -f y / g y, fun x => ?_⟩
    rcases lt_trichotomy (g x) 0 with hx | hx | hx
    · have hle : (⨆ y : {y : V // 0 < g y}, -f y / g y) ≤ -f x / g x :=
        ciSup_le fun y => key x y hx y.2
      have := mul_le_mul_of_nonpos_right hle hx.le
      rw [div_mul_cancel₀ _ hx.ne] at this
      linarith
    · rw [hx, mul_zero, add_zero]
      exact h x hx
    · have hle : -f x / g x ≤ ⨆ y : {y : V // 0 < g y}, -f y / g y := le_ciSup hbdd ⟨x, hx⟩
      have := mul_le_mul_of_nonneg_right hle hx.le
      rw [div_mul_cancel₀ _ hx.ne'] at this
      linarith
  · rintro ⟨μ, hμ⟩ x hx
    simpa [hx] using hμ x

end General

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared norm `‖x‖ ^ 2` as a quadratic form. -/
noncomputable def normSqForm : QuadraticForm ℝ E := LinearMap.BilinMap.toQuadraticMap (innerₗ E)

/-- `normSqForm x = ‖x‖ ^ 2`. -/
theorem normSqForm_apply (x : E) : normSqForm x = ‖x‖ ^ 2 := by
  simp [normSqForm]

/-- Scaling to the unit sphere: `f x = ‖x‖ ^ 2 * f (‖x‖⁻¹ • x)` for `x ≠ 0`. -/
theorem quadForm_eq_norm_sq_mul (f : QuadraticForm ℝ E) {x : E} (hx : x ≠ 0) :
    f x = ‖x‖ ^ 2 * f (‖x‖⁻¹ • x) := by
  rw [QuadraticMap.map_smul, smul_eq_mul]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp

/-- `‖x‖⁻¹ • x` lies on the unit sphere for `x ≠ 0`. -/
theorem inv_norm_smul_mem_sphere {x : E} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

variable [FiniteDimensional ℝ E]

/-- A quadratic form on a finite-dimensional real inner product space is continuous. -/
theorem quadForm_continuous (f : QuadraticForm ℝ E) : Continuous f := by
  let Φ : E →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E →L[ℝ] ℝ).toLinearMap ∘ₗ polarBilin f
  have hΦ : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have h2 : Continuous fun x => Φ x x := hΦ.clm_apply continuous_id
  have heq : (fun x => f x) = fun x => (1 / 2 : ℝ) * Φ x x := by
    funext x
    simp [Φ, polar_self]
  show Continuous fun x => f x
  rw [heq]
  exact continuous_const.mul h2

/-- Uniform margin on a closed cone. Let `C` be closed and invariant under scalar multiplication,
and let `f` be positive at the nonzero points of `C`. Then `ε * ‖x‖ ^ 2 ≤ f x` on `C` for some
`ε > 0`. -/
theorem exists_pos_mul_norm_sq_le (f : QuadraticForm ℝ E) {C : Set E} (hC : IsClosed C)
    (hcone : ∀ x ∈ C, ∀ t : ℝ, t • x ∈ C) (hpos : ∀ x ∈ C, x ≠ 0 → 0 < f x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ε * ‖x‖ ^ 2 ≤ f x := by
  have hK : IsCompact (Metric.sphere (0 : E) 1 ∩ C) := (isCompact_sphere 0 1).inter_right hC
  obtain ⟨ε, hε, hεK⟩ := hK.exists_forall_le' (quadForm_continuous f).continuousOn
    (a := 0) fun u hu => hpos u hu.2 (by
      rintro rfl
      have := hu.1
      rw [mem_sphere_zero_iff_norm, norm_zero] at this
      exact zero_ne_one this)
  refine ⟨ε, hε, fun x hx => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 ∩ C :=
      ⟨inv_norm_smul_mem_sphere hx0, hcone x hx _⟩
    have h1 := hεK _ hu
    rw [quadForm_eq_norm_sq_mul f hx0]
    have h2 : 0 < ‖x‖ ^ 2 := by positivity
    nlinarith

/-- A quadratic form on a finite-dimensional real inner product space satisfies
`|f x| ≤ M * ‖x‖ ^ 2` for some `M ≥ 0`. -/
theorem exists_abs_le_mul_norm_sq (f : QuadraticForm ℝ E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M * ‖x‖ ^ 2 := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    (quadForm_continuous f).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have h1 := hM _ (inv_norm_smul_mem_sphere hx0)
    rw [Real.norm_eq_abs] at h1
    rw [quadForm_eq_norm_sq_mul f hx0, abs_mul, abs_of_nonneg (by positivity)]
    have h2 : |f (‖x‖⁻¹ • x)| ≤ max M 0 := le_trans h1 (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _)

/-- Forward direction of Finsler's lemma when `0 ≤ g x` for all `x`, on a finite-dimensional real
inner product space. -/
theorem finsler_semidef_core (f g : QuadraticForm ℝ E) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x, x ≠ 0 → g x = 0 → 0 < f x) : ∃ μ : ℝ, (f + μ • g).PosDef := by
  obtain ⟨c, hc, hcg⟩ := exists_pos_mul_norm_sq_le g (C := {x | f x ≤ 0})
    (isClosed_le (quadForm_continuous f) continuous_const)
    (fun x hx t => by
      simp only [Set.mem_setOf_eq, QuadraticMap.map_smul, smul_eq_mul] at hx ⊢
      exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg t) hx)
    (fun x hx hx0 => by
      rcases (hg x).lt_or_eq with h1 | h1
      · exact h1
      · exact absurd (h x hx0 h1.symm) (not_lt.mpr hx))
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_mul_norm_sq f
  refine ⟨(M + 1) / c, fun x hx0 => ?_⟩
  rw [QuadraticMap.add_apply, QuadraticMap.smul_apply, smul_eq_mul]
  have hn : 0 < ‖x‖ ^ 2 := by
    have := norm_pos_iff.mpr hx0
    positivity
  have hμ : 0 ≤ (M + 1) / c := by positivity
  by_cases hfx : f x ≤ 0
  · have h1 := hcg x hfx
    have h3 : -(M * ‖x‖ ^ 2) ≤ f x := by
      have := neg_abs_le (f x)
      linarith [hM x]
    have h4 : (M + 1) / c * (c * ‖x‖ ^ 2) ≤ (M + 1) / c * g x := mul_le_mul_of_nonneg_left h1 hμ
    have h5 : (M + 1) / c * (c * ‖x‖ ^ 2) = (M + 1) * ‖x‖ ^ 2 := by field_simp
    nlinarith
  · have := mul_nonneg hμ (hg x)
    linarith [not_le.mp hfx]

/-- Finsler's lemma (forward direction) on a finite-dimensional real inner product space. -/
theorem finsler_core (f g : QuadraticForm ℝ E) (h : ∀ x, x ≠ 0 → g x = 0 → 0 < f x) :
    ∃ μ : ℝ, (f + μ • g).PosDef := by
  by_cases hneg : ∃ x, g x < 0
  · by_cases hpos : ∃ y, 0 < g y
    · obtain ⟨ε, hε, hεf⟩ := exists_pos_mul_norm_sq_le f (C := {x | g x = 0})
        (isClosed_eq (quadForm_continuous g) continuous_const)
        (fun x hx t => by
          simp only [Set.mem_setOf_eq, QuadraticMap.map_smul, smul_eq_mul] at hx ⊢
          rw [hx, mul_zero])
        (fun x hx hx0 => h x hx0 hx)
      obtain ⟨μ, hμ⟩ := (finsler_nonstrict_of_indefinite (f - ε • normSqForm) g hpos hneg).mp
        (fun x hx => by
          rw [QuadraticMap.sub_apply, QuadraticMap.smul_apply, smul_eq_mul, normSqForm_apply]
          linarith [hεf x hx])
      refine ⟨μ, fun x hx0 => ?_⟩
      have h1 := hμ x
      rw [QuadraticMap.sub_apply, QuadraticMap.smul_apply, smul_eq_mul, normSqForm_apply] at h1
      rw [QuadraticMap.add_apply, QuadraticMap.smul_apply, smul_eq_mul]
      have : 0 < ‖x‖ ^ 2 := by
        have := norm_pos_iff.mpr hx0
        positivity
      nlinarith
    · have hle : ∀ x, 0 ≤ (-g) x := fun x => by
        rw [QuadraticMap.neg_apply]
        exact neg_nonneg.mpr (not_lt.mp fun hx => hpos ⟨x, hx⟩)
      obtain ⟨μ, hμ⟩ := finsler_semidef_core f (-g) hle
        (fun x hx0 hgx => h x hx0 (by rw [QuadraticMap.neg_apply] at hgx; linarith))
      refine ⟨-μ, fun x hx0 => ?_⟩
      have h1 := hμ x hx0
      rw [QuadraticMap.add_apply, QuadraticMap.smul_apply, QuadraticMap.neg_apply,
        smul_eq_mul] at h1
      rw [QuadraticMap.add_apply, QuadraticMap.smul_apply, smul_eq_mul]
      linarith
  · exact finsler_semidef_core f g (fun x => not_lt.mp fun hx => hneg ⟨x, hx⟩) h

end InnerProduct

section FiniteDimensional

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Finsler's lemma, on a finite-dimensional real vector space. `f` is positive at every nonzero
zero of `g` iff `f + μ • g` is positive definite for some real `μ`. -/
theorem finsler_lemma (f g : QuadraticForm ℝ V) :
    (∀ x, x ≠ 0 → g x = 0 → 0 < f x) ↔ ∃ μ : ℝ, (f + μ • g).PosDef := by
  constructor
  · intro h
    let e : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
      LinearEquiv.ofFinrankEq _ _ (by simp)
    obtain ⟨μ, hμ⟩ := finsler_core (f.comp e.symm.toLinearMap) (g.comp e.symm.toLinearMap)
      (fun y hy hgy => h _ (by simpa using hy) hgy)
    refine ⟨μ, fun x hx => ?_⟩
    have := hμ (e x) (by simpa using hx)
    simpa using this
  · rintro ⟨μ, hμ⟩ x hx hgx
    have := hμ x hx
    simpa [hgx] using this

end FiniteDimensional

end VerificationKernel.Foundations.Editing.SProcedureCalabi

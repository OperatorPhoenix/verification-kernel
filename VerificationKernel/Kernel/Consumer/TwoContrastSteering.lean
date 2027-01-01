import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic
import VerificationKernel.Kernel.Consumer.DefiniteQuadraticPencil
import VerificationKernel.Kernel.Consumer.QuadraticResponse.CompleteQuadraticAndContact
import VerificationKernel.Kernel.Consumer.QuadraticSteeringForms

/-! # Two protected quadratic responses at every edit strength -/

set_option autoImplicit false

namespace VerificationKernel.Foundations.Editing.SProcedureCalabi

open QuadraticMap

section Calabi

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A quadratic form on the span of two vectors:
`f (a • x + b • y) = a ^ 2 * f x + b ^ 2 * f y + a * b * polar f x y`. -/
theorem quadForm_plane (f : QuadraticForm ℝ V) (x y : V) (a b : ℝ) :
    f (a • x + b • y) = a ^ 2 * f x + b ^ 2 * f y + a * b * polar f x y := by
  rw [QuadraticMap.map_add (⇑f) (a • x) (b • y), QuadraticMap.map_smul, QuadraticMap.map_smul,
    polar_smul_left, polar_smul_right]
  simp only [smul_eq_mul]
  ring

/-- A quadratic form on the span of three vectors: `f (a • x + b • y + c • z)` expanded in `f x`,
`f y`, `f z` and the polar values `polar f x y`, `polar f x z`, `polar f y z`. -/
theorem quadForm_space (f : QuadraticForm ℝ V) (x y z : V) (a b c : ℝ) :
    f (a • x + b • y + c • z) = a ^ 2 * f x + b ^ 2 * f y + c ^ 2 * f z + a * b * polar f x y
      + a * c * polar f x z + b * c * polar f y z := by
  rw [QuadraticMap.map_add (⇑f) (a • x + b • y) (c • z), quadForm_plane, QuadraticMap.map_smul,
    polar_add_left, polar_smul_left, polar_smul_right, polar_smul_left, polar_smul_right]
  simp only [smul_eq_mul]
  ring

/-- Common zero on a null plane. Suppose `g x = g y = 0` and `polar g x y = 0`, so that `g` vanishes
on the span of `x` and `y`. If `f x > 0 > f y`, then `f` and `g` have a common nonzero zero. -/
theorem common_zero_of_null_plane (f g : QuadraticForm ℝ V) {x y : V} (hgx : g x = 0)
    (hgy : g y = 0) (hxy : polar g x y = 0) (hfx : 0 < f x) (hfy : f y < 0) :
    ∃ v : V, v ≠ 0 ∧ f v = 0 ∧ g v = 0 := by
  have hdisc : 0 ≤ discrim (f x) (polar f x y) (f y) := by
    unfold discrim
    nlinarith [sq_nonneg (polar f x y)]
  obtain ⟨a, ha⟩ := exists_quadratic_eq_zero hfx.ne'
    ⟨Real.sqrt _, (Real.mul_self_sqrt hdisc).symm⟩
  refine ⟨a • x + (1 : ℝ) • y, fun h0 => ?_, ?_, ?_⟩
  · have hy : y = (-a) • x := by
      rw [one_smul] at h0
      rw [eq_neg_of_add_eq_zero_right h0, neg_smul]
    have : f y = a ^ 2 * f x := by
      rw [hy, QuadraticMap.map_smul, smul_eq_mul]
      ring
    nlinarith [sq_nonneg a]
  · rw [quadForm_plane]
    linear_combination ha
  · rw [quadForm_plane, hgx, hgy, hxy]
    ring

/-- In dimension at least three, two vectors do not span the space. -/
theorem exists_not_mem_span_pair (hV : 3 ≤ Module.finrank ℝ V) (x y : V) :
    ∃ w : V, w ∉ Submodule.span ℝ ({x, y} : Set V) := by
  classical
  by_contra hcon
  have htop : Submodule.span ℝ ({x, y} : Set V) = ⊤ :=
    Submodule.eq_top_iff'.mpr fun w => not_not.mp fun hw => hcon ⟨w, hw⟩
  have h1 : Set.finrank ℝ ((({x, y} : Finset V)) : Set V) ≤ ({x, y} : Finset V).card :=
    finrank_span_finset_le_card _
  have h2 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
  have h3 : Set.finrank ℝ ((({x, y} : Finset V)) : Set V) = Module.finrank ℝ V := by
    rw [Set.finrank, Finset.coe_pair, htop, finrank_top]
  omega

/-- Calabi's constant-sign lemma. Let `finrank ℝ V ≥ 3`. If `x` and `y` are zeros of `g` with
`f x > 0 > f y`, then `f` and `g` have a common nonzero zero. -/
theorem calabi_common_zero (hV : 3 ≤ Module.finrank ℝ V) (f g : QuadraticForm ℝ V) {x y : V}
    (hgx : g x = 0) (hgy : g y = 0) (hfx : 0 < f x) (hfy : f y < 0) :
    ∃ v : V, v ≠ 0 ∧ f v = 0 ∧ g v = 0 := by
  by_cases hβ : polar g x y = 0
  · exact common_zero_of_null_plane f g hgx hgy hβ hfx hfy
  obtain ⟨w, hw⟩ := exists_not_mem_span_pair hV x y
  obtain ⟨z, hzdef⟩ : ∃ z : V,
      z = w - (polar g w y / polar g x y) • x - (polar g w x / polar g x y) • y := ⟨_, rfl⟩
  have hgxx : polar g x x = 0 := by rw [polar_self, hgx, smul_zero]
  have hgyy : polar g y y = 0 := by rw [polar_self, hgy, smul_zero]
  have hzx : polar g z x = 0 := by
    rw [hzdef, polar_sub_left, polar_sub_left, polar_smul_left, polar_smul_left, hgxx,
      polar_comm (⇑g) y x]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hzy : polar g z y = 0 := by
    rw [hzdef, polar_sub_left, polar_sub_left, polar_smul_left, polar_smul_left, hgyy]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hxmem : x ∈ Submodule.span ℝ ({x, y} : Set V) := Submodule.subset_span (by simp)
  have hymem : y ∈ Submodule.span ℝ ({x, y} : Set V) := Submodule.subset_span (by simp)
  have hz : z ∉ Submodule.span ℝ ({x, y} : Set V) := by
    intro hzmem
    apply hw
    have hwz : w = z + (polar g w y / polar g x y) • x + (polar g w x / polar g x y) • y := by
      rw [hzdef]
      abel
    rw [hwz]
    exact Submodule.add_mem _ (Submodule.add_mem _ hzmem (Submodule.smul_mem _ _ hxmem))
      (Submodule.smul_mem _ _ hymem)
  have hz0 : z ≠ 0 := fun h => hz (h ▸ Submodule.zero_mem _)
  by_cases hγ : g z = 0
  · rcases lt_trichotomy (f z) 0 with h | h | h
    · exact common_zero_of_null_plane f g hgx hγ (by rw [polar_comm]; exact hzx) hfx h
    · exact ⟨z, hz0, h, hγ⟩
    · exact common_zero_of_null_plane f g hγ hgy hzy h hfy
  · obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = -(g z) / polar g x y := ⟨_, rfl⟩
    have hκ0 : κ ≠ 0 := by
      rw [hκ]
      exact div_ne_zero (neg_ne_zero.mpr hγ) hβ
    have hκβ : κ * polar g x y = -(g z) := by
      rw [hκ]
      field_simp
    obtain ⟨v, hv⟩ : ∃ v : ℝ → V,
        ∀ s, v s = (1 - s) ^ 2 • x + (κ * s ^ 2) • y + (s * (1 - s)) • z :=
      ⟨fun s => (1 - s) ^ 2 • x + (κ * s ^ 2) • y + (s * (1 - s)) • z, fun _ => rfl⟩
    have hgv : ∀ s, g (v s) = 0 := by
      intro s
      rw [hv, quadForm_space, hgx, hgy, polar_comm (⇑g) x z, hzx, polar_comm (⇑g) y z, hzy]
      linear_combination ((1 - s) ^ 2 * s ^ 2) * hκβ
    have hfv : (fun s => f (v s)) = fun s => ((1 - s) ^ 2) ^ 2 * f x + (κ * s ^ 2) ^ 2 * f y
        + (s * (1 - s)) ^ 2 * f z + (1 - s) ^ 2 * (κ * s ^ 2) * polar f x y
        + (1 - s) ^ 2 * (s * (1 - s)) * polar f x z + κ * s ^ 2 * (s * (1 - s)) * polar f y z := by
      funext s
      rw [hv, quadForm_space]
    have hcont : Continuous fun s => f (v s) := by
      rw [hfv]
      fun_prop
    have h0 : f (v 0) = f x := by
      have := congrFun hfv 0
      rw [this]
      ring
    have h1 : f (v 1) = κ ^ 2 * f y := by
      have := congrFun hfv 1
      rw [this]
      ring
    have hκ2 : 0 < κ ^ 2 := lt_of_le_of_ne (sq_nonneg κ) (Ne.symm (pow_ne_zero 2 hκ0))
    have h1neg : f (v 1) < 0 := by
      rw [h1]
      exact mul_neg_of_pos_of_neg hκ2 hfy
    obtain ⟨s, ⟨-, -⟩, hfs⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcont.continuousOn
      ⟨h1neg.le, by rw [h0]; exact hfx.le⟩
    simp only at hfs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [h0] at hfs
      linarith
    have hs1 : s ≠ 1 := by
      rintro rfl
      linarith
    refine ⟨v s, fun hv0 => hz ?_, hfs, hgv s⟩
    have hc : s * (1 - s) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr (Ne.symm hs1))
    rw [hv] at hv0
    have hcz : (s * (1 - s)) • z = -((1 - s) ^ 2 • x + (κ * s ^ 2) • y) :=
      eq_neg_of_add_eq_zero_right hv0
    rw [← Submodule.smul_mem_iff _ hc, hcz]
    exact Submodule.neg_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hxmem) (Submodule.smul_mem _ _ hymem))

/-- Calabi's theorem (1964). Let `finrank ℝ V ≥ 3`. Then `f` and `g` have no common nonzero zero iff
`a • f + b • g` is positive definite for some real `a`, `b`. -/
theorem calabi (hV : 3 ≤ Module.finrank ℝ V) (f g : QuadraticForm ℝ V) :
    (∀ x, f x = 0 → g x = 0 → x = 0) ↔ ∃ a b : ℝ, (a • f + b • g).PosDef := by
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  constructor
  · intro h
    by_cases hpos : ∀ x, x ≠ 0 → g x = 0 → 0 < f x
    · obtain ⟨μ, hμ⟩ := (finsler_lemma f g).mp hpos
      exact ⟨1, μ, by rwa [one_smul]⟩
    · obtain ⟨x, hx0, hgx, hfx⟩ : ∃ x, x ≠ 0 ∧ g x = 0 ∧ f x ≤ 0 := by
        by_contra hcon
        apply hpos
        intro x hx0 hgx
        by_contra hfx
        exact hcon ⟨x, hx0, hgx, not_lt.mp hfx⟩
      have hfx' : f x < 0 := lt_of_le_of_ne hfx fun h0 => hx0 (h x h0 hgx)
      have hneg : ∀ y, y ≠ 0 → g y = 0 → 0 < (-f) y := by
        intro y hy0 hgy
        rw [QuadraticMap.neg_apply, neg_pos]
        rcases lt_trichotomy (f y) 0 with hlt | heq | hgt
        · exact hlt
        · exact absurd (h y heq hgy) hy0
        · obtain ⟨v, hv0, hfv, hgv⟩ := calabi_common_zero hV f g hgy hgx hgt hfx'
          exact absurd (h v hfv hgv) hv0
      obtain ⟨μ, hμ⟩ := (finsler_lemma (-f) g).mp hneg
      refine ⟨-1, μ, fun y hy => ?_⟩
      have h1 := hμ y hy
      rw [QuadraticMap.add_apply, QuadraticMap.smul_apply, QuadraticMap.neg_apply] at h1
      rw [QuadraticMap.add_apply, QuadraticMap.smul_apply, QuadraticMap.smul_apply]
      simp only [smul_eq_mul] at h1 ⊢
      linarith
  · rintro ⟨a, b, hpd⟩ x hfx hgx
    by_contra hx
    have := hpd x hx
    rw [QuadraticMap.add_apply, QuadraticMap.smul_apply, QuadraticMap.smul_apply, hfx, hgx] at this
    simp at this

end Calabi

section Ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic form `x ↦ ⟪x, A x⟫` of a linear operator `A`. -/
noncomputable def opQuadForm (A : E →ₗ[ℝ] E) : QuadraticForm ℝ E :=
  LinearMap.BilinMap.toQuadraticMap ((innerₗ E).compl₂ A)

/-- `opQuadForm A x = ⟪x, A x⟫`. -/
theorem opQuadForm_apply (A : E →ₗ[ℝ] E) (x : E) : opQuadForm A x = inner ℝ x (A x) := by
  simp [opQuadForm]

end Ball

section TwoContrast

open VerificationKernel.Foundations.Editing.IndefiniteNullConeControl
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic form `s ↦ ⟪s, H s⟫` restricted to a subspace `S`. -/
noncomputable def restrictQuadForm (H : E →ₗ[ℝ] E) (S : Submodule ℝ E) : QuadraticForm ℝ S :=
  (opQuadForm H).comp S.subtype

/-- `restrictQuadForm H S s = ⟪s, H s⟫`. -/
theorem restrictQuadForm_apply (H : E →ₗ[ℝ] E) (S : Submodule ℝ E) (s : S) :
    restrictQuadForm H S s = inner ℝ (s : E) (H s) := by
  simp [restrictQuadForm, opQuadForm_apply]

/-- A two-term pencil of restricted forms is the restricted form of the weighted operator:
`(a • q₀ + b • q₁) s = ⟪s, weightedSumOp univ ![a, b] H s⟫`. -/
theorem restrictQuadForm_pencil_apply (H : Fin 2 → (E →ₗ[ℝ] E)) (S : Submodule ℝ E) (a b : ℝ)
    (s : S) :
    (a • restrictQuadForm (H 0) S + b • restrictQuadForm (H 1) S) s =
      inner ℝ (s : E) (weightedSumOp Finset.univ ![a, b] H s) := by
  rw [weightedSumOp_quadForm_eq, Fin.sum_univ_two]
  simp [restrictQuadForm_apply]

/-- Exact converse of `simultaneous_null_cone_sylvester_obstruction` for two contrasts. Let `S` be a
subspace with `finrank ℝ S ≥ 3` and `H 0`, `H 1` linear operators (no symmetry assumed). A nonzero
`s ∈ S` with `⟪s, H j s⟫ = 0` for both `j` exists iff no real combination
`weightedSumOp univ lam H` is strictly definite on `S`. -/
theorem two_contrast_null_cone_iff (S : Submodule ℝ E) (hS : 3 ≤ Module.finrank ℝ S)
    (H : Fin 2 → (E →ₗ[ℝ] E)) :
    (∃ s ∈ S, s ≠ 0 ∧ ∀ j, inner ℝ s (H j s) = 0) ↔
      ¬ ∃ lam : Fin 2 → ℝ, IsStrictDefiniteOn (weightedSumOp Finset.univ lam H) S := by
  constructor
  · rintro ⟨s, hs, hs0, hnull⟩ ⟨lam, hdef⟩
    exact hs0 (simultaneous_null_cone_sylvester_obstruction Finset.univ H S lam hdef hs
      fun j _ => hnull j)
  · intro hno
    by_contra hcon
    apply hno
    obtain ⟨a, b, hpd⟩ := (calabi hS (restrictQuadForm (H 0) S) (restrictQuadForm (H 1) S)).mp
      fun s h0 h1 => by
        by_contra hs
        refine hcon ⟨s, s.2, fun h => hs ((Submodule.coe_eq_zero).mp h), fun j => ?_⟩
        fin_cases j
        · simpa [restrictQuadForm_apply] using h0
        · simpa [restrictQuadForm_apply] using h1
    refine ⟨![a, b], Or.inl fun u hu hu0 => ?_⟩
    have := hpd ⟨u, hu⟩ fun h => hu0 (congrArg Subtype.val h)
    rwa [restrictQuadForm_pencil_apply] at this

/-- Steering form of the two-contrast converse. Let `H 0`, `H 1` be symmetric and let
`S' = W_protᗮ ⊓ ⨅ j, (span {H j x})ᗮ` have `finrank ℝ S' ≥ 3`. A nonzero `s ∈ S'` with
`⟪x + α • s, H j (x + α • s)⟫ = ⟪x, H j x⟫` for both `j` and every real `α` exists iff no real
combination `weightedSumOp univ lam H` is strictly definite on `S'`. This is the exact converse of
`simultaneous_pearce_collateral_sylvester_obstruction` for two contrasts. -/
theorem two_contrast_all_alpha_steering_iff (W_prot : Submodule ℝ E) (H : Fin 2 → (E →ₗ[ℝ] E))
    (hSym : ∀ j, (H j).IsSymmetric) (x : E)
    (hS : 3 ≤ Module.finrank ℝ ↥(W_protᗮ ⊓
      (⨅ j ∈ (Finset.univ : Finset (Fin 2)), (Submodule.span ℝ {H j x})ᗮ))) :
    (∃ s ∈ W_protᗮ ⊓ (⨅ j ∈ (Finset.univ : Finset (Fin 2)), (Submodule.span ℝ {H j x})ᗮ),
        s ≠ 0 ∧ ∀ (j : Fin 2) (α : ℝ),
          inner ℝ (x + α • s) (H j (x + α • s)) = inner ℝ x (H j x)) ↔
      ¬ ∃ lam : Fin 2 → ℝ, IsStrictDefiniteOn (weightedSumOp Finset.univ lam H)
        (W_protᗮ ⊓ (⨅ j ∈ (Finset.univ : Finset (Fin 2)), (Submodule.span ℝ {H j x})ᗮ)) := by
  rw [← two_contrast_null_cone_iff _ hS H]
  refine exists_congr fun s => and_congr_right fun hs => and_congr_right fun _ =>
    forall_congr' fun j => ?_
  have hI := (Submodule.mem_inf.mp hs).2
  have hj : s ∈ (Submodule.span ℝ {H j x})ᗮ :=
    (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hI j) (Finset.mem_univ j)
  have hcross : inner ℝ x (H j s) = 0 := by
    rw [← hSym j x s]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hj
  rw [← zeroSecondOrderCone_iff_all_alpha_zero_collateral (hSym j) x s]
  simp only [zeroSecondOrderCone, Set.mem_setOf_eq]
  exact ⟨fun h => h.2, fun h => ⟨hcross, h⟩⟩

end TwoContrast

section Sharpness

open VerificationKernel.Foundations.Editing.IndefiniteNullConeControl

/-- The coordinate swap `(s 0, s 1) ↦ (s 1, s 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def swapOp : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 1, x 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp

/-- `⟪x, swapOp y⟫ = x 0 * y 1 + x 1 * y 0`. -/
theorem swapOp_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x (swapOp y) = x 0 * y 1 + x 1 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [swapOp]
  ring

/-- `swapOp` is symmetric. -/
theorem swapOp_isSymmetric : swapOp.IsSymmetric := fun x y => by
  rw [real_inner_comm y (swapOp x), swapOp_inner, swapOp_inner]
  ring

/-- The hypothesis `3 ≤ finrank ℝ S` of `two_contrast_null_cone_iff` cannot be dropped. On
`EuclideanSpace ℝ (Fin 2)`, the symmetric operators `diagOp ![1, -1]` and `swapOp` (forms
`s 0 ^ 2 - s 1 ^ 2` and `2 * s 0 * s 1`) have no common nonzero null vector, and no real combination
of them is strictly definite on the whole space. -/
theorem two_contrast_null_cone_fails_dim_two :
    ∃ H : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ j, (H j).IsSymmetric) ∧ (∀ s, (∀ j, inner ℝ s (H j s) = 0) → s = 0) ∧
        ¬ ∃ lam : Fin 2 → ℝ, IsStrictDefiniteOn (weightedSumOp Finset.univ lam H) ⊤ := by
  refine ⟨![diagOp ![1, -1], swapOp], fun j => ?_, fun s hs => ?_, ?_⟩
  · fin_cases j
    · exact diagOp_isSymmetric _
    · exact swapOp_isSymmetric
  · have h0 := hs 0
    have h1 := hs 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [diagOp_quad, Fin.sum_univ_two] at h0
    rw [swapOp_inner] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    have hsq : s 0 ^ 2 = s 1 ^ 2 := by linarith
    have hprod : s 0 * s 1 = 0 := by linarith
    have h4 : s 0 ^ 4 = 0 := by
      calc s 0 ^ 4 = s 0 ^ 2 * s 1 ^ 2 := by rw [← hsq]; ring
        _ = (s 0 * s 1) ^ 2 := by ring
        _ = 0 := by rw [hprod]; ring
    have hs0 : s 0 = 0 := pow_eq_zero_iff (by norm_num) |>.mp h4
    have hs1 : s 1 = 0 := by
      have : s 1 ^ 2 = 0 := by rw [← hsq, hs0]; ring
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    ext i
    fin_cases i
    · exact hs0
    · exact hs1
  · rintro ⟨lam, hdef⟩
    have hval : ∀ u : EuclideanSpace ℝ (Fin 2),
        inner ℝ u (weightedSumOp Finset.univ lam ![diagOp ![1, -1], swapOp] u)
          = lam 0 * (u 0 ^ 2 - u 1 ^ 2) + lam 1 * (2 * (u 0 * u 1)) := by
      intro u
      rw [weightedSumOp_quadForm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [diagOp_quad, Fin.sum_univ_two, swapOp_inner]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₀ : e₀ ≠ 0 := fun h => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
      simp [e₀] at this
    have he₁ : e₁ ≠ 0 := fun h => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
      simp [e₁] at this
    have v₀ : inner ℝ e₀ (weightedSumOp Finset.univ lam ![diagOp ![1, -1], swapOp] e₀) = lam 0 := by
      rw [hval]
      simp [e₀]
    have v₁ : inner ℝ e₁ (weightedSumOp Finset.univ lam ![diagOp ![1, -1], swapOp] e₁)
        = -lam 0 := by
      rw [hval]
      simp [e₁]
    rcases hdef with hpos | hneg
    · have a₀ := hpos e₀ trivial he₀
      have a₁ := hpos e₁ trivial he₁
      rw [v₀] at a₀
      rw [v₁] at a₁
      linarith
    · have a₀ := hneg e₀ trivial he₀
      have a₁ := hneg e₁ trivial he₁
      rw [v₀] at a₀
      rw [v₁] at a₁
      linarith

end Sharpness

end VerificationKernel.Foundations.Editing.SProcedureCalabi

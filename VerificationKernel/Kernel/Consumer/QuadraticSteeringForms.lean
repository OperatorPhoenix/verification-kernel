import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # Restricted quadratic edit forms and definite combinations -/

namespace VerificationKernel.Foundations.Editing.SteeringVectorExactGeometry

set_option autoImplicit false

open scoped BigOperators
open Finset Filter Topology Metric

noncomputable section

section ZeroCollateralAndPearceLeakage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exact Quadratic Shift of ANY Symmetric Operator Under Activation Steering:**
`⟨x + α s, H(x + α s)⟩ - ⟨x, H x⟩ = 2 α ⟨x, H s⟩ + α² ⟨s, H s⟩`. -/
theorem symOp_quadratic_shift_exact {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) (x s : E) (α : ℝ) :
    inner ℝ (x + α • s) (H (x + α • s)) - inner ℝ x (H x) =
      2 * α * inner ℝ x (H s) + α ^ 2 * inner ℝ s (H s) := by
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  have hsym : inner ℝ s (H x) = inner ℝ x (H s) := by
    rw [← real_inner_comm s (H x), hH x s]
  rw [hsym]
  ring

/-- **Zero Quadratic Collateral Characterization (`iff`):**
A symmetric operator `H` has zero steered quadratic collateral for ALL `α : ℝ` at base state `x`
**if and only if** BOTH the linear cross-term `⟨x, H s⟩ = 0` AND the self-term `⟨s, H s⟩ = 0` vanish! -/
theorem symOp_quadratic_shift_zero_iff {H : E →ₗ[ℝ] E} (hH : H.IsSymmetric) (x s : E) :
    (∀ α : ℝ, inner ℝ (x + α • s) (H (x + α • s)) = inner ℝ x (H x)) ↔
      (inner ℝ x (H s) = 0 ∧ inner ℝ s (H s) = 0) := by
  constructor
  · intro hall
    have h1 := symOp_quadratic_shift_exact hH x s 1
    have hm1 := symOp_quadratic_shift_exact hH x s (-1)
    rw [hall 1, sub_self] at h1
    rw [hall (-1), sub_self] at hm1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ α
    have h := symOp_quadratic_shift_exact hH x s α
    rw [h1, h2] at h
    linarith

end ZeroCollateralAndPearceLeakage

end

end VerificationKernel.Foundations.Editing.SteeringVectorExactGeometry

namespace VerificationKernel.Foundations.Editing.IndefiniteNullConeControl

set_option autoImplicit false

open scoped BigOperators
open Finset
open VerificationKernel.Foundations.Editing.SteeringVectorExactGeometry

noncomputable section

section SignatureDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact zero-second-order-collateral cone at state `x`:
`{s | ⟨x, H s⟩ = 0 ∧ ⟨s, H s⟩ = 0}`. -/
def zeroSecondOrderCone (H : E →ₗ[ℝ] E) (x : E) : Set E :=
  {s | inner ℝ x (H s) = 0 ∧ inner ℝ s (H s) = 0}

/-- `H` is strictly positive definite on subspace `S`: `⟨u, H u⟩ > 0` for every nonzero `u ∈ S`. -/
def IsPosDefOn (H : E →ₗ[ℝ] E) (S : Submodule ℝ E) : Prop :=
  ∀ u ∈ S, u ≠ 0 → 0 < inner ℝ u (H u)

/-- `H` is strictly negative definite on subspace `S`: `⟨u, H u⟩ < 0` for every nonzero `u ∈ S`. -/
def IsNegDefOn (H : E →ₗ[ℝ] E) (S : Submodule ℝ E) : Prop :=
  ∀ u ∈ S, u ≠ 0 → inner ℝ u (H u) < 0

/-- `H` is strictly definite (either positive definite or negative definite) on subspace `S`. -/
def IsStrictDefiniteOn (H : E →ₗ[ℝ] E) (S : Submodule ℝ E) : Prop :=
  IsPosDefOn H S ∨ IsNegDefOn H S

/-- Diagonal symmetric linear operator on `EuclideanSpace ℝ (Fin N)` with eigenvalues `d`. -/
def diagOp {N : ℕ} (d : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := WithLp.toLp 2 (fun i => d i * x i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

theorem diagOp_inner {N : ℕ} (d : Fin N → ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    inner ℝ x (diagOp d y) = ∑ i : Fin N, d i * x i * y i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ => by simp [diagOp]; ring

theorem diagOp_isSymmetric {N : ℕ} (d : Fin N → ℝ) : (diagOp d).IsSymmetric := fun x y => by
  rw [real_inner_comm y (diagOp d x), diagOp_inner, diagOp_inner]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem diagOp_quad {N : ℕ} (d : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    inner ℝ x (diagOp d x) = ∑ i : Fin N, d i * (x i) ^ 2 := by
  rw [diagOp_inner]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Exact Characterization of All-`α` Zero Quadratic Collateral (`zeroSecondOrderCone`):**
Direct bridge to `SteeringVectorExactGeometry.symOp_quadratic_shift_zero_iff`: steering along `s`
preserves `⟨x + α s, H (x + α s)⟩ = ⟨x, H x⟩` for ALL `α : ℝ` **iff** `s ∈ zeroSecondOrderCone H x`! -/
theorem zeroSecondOrderCone_iff_all_alpha_zero_collateral {H : E →ₗ[ℝ] E} (hSym : H.IsSymmetric)
    (x s : E) :
    s ∈ zeroSecondOrderCone H x ↔
      ∀ α : ℝ, inner ℝ (x + α • s) (H (x + α • s)) = inner ℝ x (H x) :=
  (symOp_quadratic_shift_zero_iff hSym x s).symm

/-- **Definite Pearce Impossibility Theorem:**
If `H` is strictly definite (positive definite or negative definite) on subspace `S`, then NO
nonzero vector `s ∈ S` can lie in the quadratic null cone `{s | ⟨s, H s⟩ = 0}`! -/
theorem definite_pearce_zero_collateral_impossible {H : E →ₗ[ℝ] E} {S : Submodule ℝ E}
    (hdef : IsStrictDefiniteOn H S) {s : E} (hs : s ∈ S) (h0 : inner ℝ s (H s) = 0) :
    s = 0 := by
  by_contra hne; rcases hdef with hpos | hneg
  · linarith [hpos s hs hne]
  · linarith [hneg s hs hne]

end SignatureDichotomy

end

end VerificationKernel.Foundations.Editing.IndefiniteNullConeControl

namespace VerificationKernel.Foundations.Editing.IndefiniteNullConeControl

set_option autoImplicit false

open scoped BigOperators
open Finset Matrix

noncomputable section

section SimultaneousSylvesterObstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted linear combination `∑_{j ∈ S_quad} lam_j • H_j` of symmetric operators. -/
def weightedSumOp {κ : Type*} (S_quad : Finset κ) (lam : κ → ℝ)
    (H : κ → (E →ₗ[ℝ] E)) : E →ₗ[ℝ] E :=
  ∑ j ∈ S_quad, (lam j) • H j

theorem weightedSumOp_quadForm_eq {κ : Type*} (S_quad : Finset κ) (lam : κ → ℝ)
    (H : κ → (E →ₗ[ℝ] E)) (u : E) :
    inner ℝ u (weightedSumOp S_quad lam H u) = ∑ j ∈ S_quad, lam j * inner ℝ u (H j u) := by
  simp only [weightedSumOp, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, real_inner_smul_right]

/-- **Multi-Contrast Simultaneous Null-Cone Sylvester Obstruction:**
For `m` simultaneous off-target operators `H_1, ..., H_m`, if ANY real linear combination
`∑_{j ∈ S_quad} lam_j H_j` (in particular any nonnegative combination `lam_j ≥ 0`) is strictly
definite on subspace `S`, then **NO nonzero `s ∈ S` can simultaneously vanish on all `m` quadratic
null cones**! -/
theorem simultaneous_null_cone_sylvester_obstruction {κ : Type*} (S_quad : Finset κ)
    (H : κ → (E →ₗ[ℝ] E)) (S : Submodule ℝ E) (lam : κ → ℝ)
    (hdef : IsStrictDefiniteOn (weightedSumOp S_quad lam H) S)
    {s : E} (hs : s ∈ S) (h0 : ∀ j ∈ S_quad, inner ℝ s (H j s) = 0) :
    s = 0 :=
  definite_pearce_zero_collateral_impossible hdef hs <| by
    rw [weightedSumOp_quadForm_eq]; exact Finset.sum_eq_zero fun j hj => by rw [h0 j hj, mul_zero]

end SimultaneousSylvesterObstruction

end

end VerificationKernel.Foundations.Editing.IndefiniteNullConeControl

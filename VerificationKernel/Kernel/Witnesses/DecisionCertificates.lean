import VerificationKernel.Kernel.Decisions.NormalizedFlipRadius
import VerificationKernel.Kernel.Numerics.RoundedTreeDecision
import VerificationKernel.Kernel.Semantics.ChannelScoreModulus
import VerificationKernel.Kernel.Consumer.TwoContrastSteering

/-! # Inputs to the four portable decision certificates -/

namespace VerificationKernel.Kernel.Witnesses.DecisionCertificates

open VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw
open VerificationKernel.Foundations.DecisionContracts.ReadoutConvexity
open VerificationKernel.Foundations.DecisionContracts.NormalizedReadoutFlipRadius

/-- A unit writer in the first coordinate and a free perpendicular coordinate, with arbitrary biases. -/
theorem normalizedTwoCoordinates (c : Bool → ℝ) :
    let a : Bool → EuclideanSpace ℝ (Fin 2) := fun b => if b then EuclideanSpace.single 0 1 else 0
    let w : Unit → EuclideanSpace ℝ (Fin 2) := fun _ => EuclideanSpace.single 0 1
    (∀ r : ℝ, 0 ≤ r →
      ((∀ δ : Unit → EuclideanSpace ℝ (Fin 2),
          (∀ i ∈ ({()} : Finset Unit), |inner ℝ (a true - a false) (δ i)| ≤
            r * |inner ℝ (a true - a false) (w i)|) →
          0 < margin a c true false (normVec 2 (1/2) (∑ i ∈ ({()} : Finset Unit), (w i + δ i)))) ↔
          r < flipRadius ({()} : Finset Unit) (fun i => inner ℝ (a true - a false) (w i)))) ↔
      c true = c false := by
  let a : Bool → EuclideanSpace ℝ (Fin 2) := fun b => if b then EuclideanSpace.single 0 1 else 0
  let w : Unit → EuclideanSpace ℝ (Fin 2) := fun _ => EuclideanSpace.single 0 1
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  exact normalized_sharp_flip_law_iff_equal_bias (D := 2) (eps := 1/2) (by norm_num) (by norm_num)
    a c true false {()} w (by simp [a, w, fanMargin]) u
    (by intro hz; have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hz; simp [u] at h)
    (by simp [a, u, EuclideanSpace.inner_single_left])

open VerificationKernel.Foundations.Numerics.FloatCancellationFlipLaw
open VerificationKernel.Foundations.Numerics.BitExactSummation

/-- Adjacent opposite-signed leaves can lose their small difference. This wider positive
    difference survives one binary32 rounding for every positive integer scale. -/
theorem roundedPositivePair (n : ℕ) :
    0 < flTree FloatFormat.binary32 (.add (.leaf (3 * (n + 1 : ℤ))) (.leaf (-(n + 1 : ℤ)))) := by
  let z : ℝ := n + 1
  have hz : 0 < z := by dsimp [z]; positivity
  let f : Bool → ℝ := fun b => if b then 3*z else -z
  have hM : fanMargin Finset.univ f = 2*z := by simp [fanMargin, f]; ring
  have hG : grossMass Finset.univ f = 4*z := by
    simp [grossMass, f, abs_of_pos hz, abs_of_pos (mul_pos (by norm_num : (0:ℝ)<3) hz)]
    ring
  have hC : classShare Finset.univ f = 3/2 := by
    rw [classShare, hM]
    simp [posMass, f, max_eq_left (by linarith : 0 ≤ 3*z), max_eq_right (by linarith : -z ≤ 0)]
    field_simp
  apply flTree_safe_margin (s := (Finset.univ : Finset Bool)) (f := f)
  · norm_num [SumTree.depth, FloatFormat.binary32]
  · rw [hM]
    simp [toRealTree, SumTree.exactSum, z]
    ring
  · rw [hG]
    simp only [toRealTree, SumTree.absSum, Int.cast_neg, abs_neg, Int.cast_mul, abs_mul,
      Int.cast_ofNat, Int.cast_add, Int.cast_one, Int.cast_natCast, z]
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 3),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)]
    ring
  · rw [hM]; positivity
  · rw [hC]
    norm_num [highamGamma, SumTree.depth, FloatFormat.binary32]

open VerificationKernel.Foundations.Emergence.SharpEntropyContinuity
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.CausalEmergenceMultiscaleRDT

/-- The attained binary score difference at one percent total variation. -/
theorem binaryOnePercent :
    IsGreatest {d : ℝ | ∃ T₁ T₂ : Fin 2 → Fin 2 → ℝ,
      IsStochasticChannel T₁ ∧ IsStochasticChannel T₂ ∧
      (∀ x, tvDist (T₁ x) (T₂ x) ≤ 1/100) ∧ d = |causalPrimitives T₁ - causalPrimitives T₂|}
      (Real.qaryEntropy 2 (1/100) / Real.log 2) := by
  convert causalPrimitives_tv_modulus_isGreatest (X := Fin 2) (by simp) (δ := 1/100) (by norm_num) using 1
  norm_num

open VerificationKernel.Foundations.Editing.IndefiniteNullConeControl
open VerificationKernel.Foundations.Editing.SProcedureCalabi

local notation "Space3" => EuclideanSpace ℝ (Fin 3)

/-- At the origin in three coordinates the alternative applies to every pair of diagonal forms. -/
theorem diagonalSteering (d : Fin 2 → Fin 3 → ℝ) :
    (∃ s : EuclideanSpace ℝ (Fin 3), s ≠ 0 ∧ ∀ (j : Fin 2) (α : ℝ),
      inner ℝ (α • s) (diagOp (d j) (α • s)) = 0) ↔
    ¬ ∃ lam : Fin 2 → ℝ, IsStrictDefiniteOn
      (weightedSumOp Finset.univ lam (fun j => diagOp (d j))) ⊤ := by
  let H : Fin 2 → Space3 →ₗ[ℝ] Space3 := fun j => diagOp (d j)
  have hspace : (⊥ : Submodule ℝ Space3)ᗮ ⊓
      (⨅ j ∈ (Finset.univ : Finset (Fin 2)), (Submodule.span ℝ {H j (0:Space3)})ᗮ) = ⊤ := by
    simp only [map_zero, Submodule.span_zero_singleton, Submodule.bot_orthogonal_eq_top,
      iInf_top, inf_top_eq]
  have dim : 3 ≤ Module.finrank ℝ (↥(⊤ : Submodule ℝ Space3)) := by simp
  have h := two_contrast_all_alpha_steering_iff (⊥ : Submodule ℝ Space3) H
    (fun j => diagOp_isSymmetric (d j)) 0 (by rw [hspace]; exact dim)
  rw [hspace] at h
  simpa [H] using h

end VerificationKernel.Kernel.Witnesses.DecisionCertificates


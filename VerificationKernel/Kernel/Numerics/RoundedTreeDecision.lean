import Mathlib.Tactic
import VerificationKernel.Kernel.Decisions.ProjectedFan
import VerificationKernel.Kernel.Numerics.Binary32Bridge
import VerificationKernel.Kernel.Numerics.RoundedTreeError
import VerificationKernel.Kernel.Numerics.SignedTickRounding

/-! # Positive decisions under ties-to-even reduction and finite binary32 projection -/

namespace VerificationKernel.Foundations.Numerics.BitExactSummation

open VerificationKernel.Kernel VerificationKernel.Foundations.Numerics.FloatCancellationFlipLaw VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw VerificationKernel.Foundations.Numerics.BitExactStandardModel

section Trees

/-- The leaves of an integer tree read as reals. -/
noncomputable def toRealTree : SumTree ℤ → SumTree ℝ
  | .leaf z => .leaf (z : ℝ)
  | .add l r => .add (toRealTree l) (toRealTree r)

/-- **The bit-exact evaluation**: exact leaves, each node the signed round-to-nearest-even `rn` of
the exact sum of its children (any reduction order is some tree). -/
def flTree (F : FloatFormat) : SumTree ℤ → ℤ
  | .leaf z => z
  | .add l r => rn F (flTree F l + flTree F r)

theorem depth_toRealTree : ∀ t : SumTree ℤ, (toRealTree t).depth = t.depth
  | .leaf _ => rfl
  | .add l r => by
    simp only [toRealTree, SumTree.depth, depth_toRealTree l, depth_toRealTree r]

/-- **(v) Every bit-exact tree evaluation is a `RoundedEval (u/(1+u))` trace**, in every binary
format: the rounding hypothesis of the Higham tree laws holds for real RNE reductions. -/
theorem flTree_roundedEval (F : FloatFormat) :
    ∀ t : SumTree ℤ, RoundedEval (1 / ((2 : ℝ) ^ (F.mantissaBits + 1) + 1)) (toRealTree t)
      ((flTree F t : ℤ) : ℝ)
  | .leaf z => RoundedEval.leaf (z : ℝ)
  | .add l r => by
    refine RoundedEval.add (flTree_roundedEval F l) (flTree_roundedEval F r) ?_
    have h := rn_relErr_real F (flTree F l + flTree F r)
    push_cast at h
    simpa only [flTree] using h

/-- **The safe-margin law for real RNE reductions**: a tree realizing a fan with positive margin
keeps a positive bit-exact sum whenever `γ_depth(u/(1+u)) * (2 CS - 1) < 1`. -/
theorem flTree_safe_margin {ι : Type*} {s : Finset ι} {f : ι → ℝ} (F : FloatFormat)
    (t : SumTree ℤ) (hdu : (t.depth : ℝ) * (1 / ((2 : ℝ) ^ (F.mantissaBits + 1) + 1)) < 1)
    (hexact : (toRealTree t).exactSum = fanMargin s f)
    (habs : (toRealTree t).absSum = grossMass s f) (hM : 0 < fanMargin s f)
    (hcond : highamGamma t.depth (1 / ((2 : ℝ) ^ (F.mantissaBits + 1) + 1)) *
      (2 * classShare s f - 1) < 1) :
    0 < flTree F t := by
  have h := tree_rounding_safe_margin (by positivity) (by rwa [depth_toRealTree]) hexact habs hM
    (by rwa [depth_toRealTree]) (flTree_roundedEval F t)
  exact_mod_cast h

end Trees

section Binary32Corollary

/-- At binary32 the signed rounding is the kernel's `Binary32` one. -/
theorem rn_binary32 (z : ℤ) :
    rn FloatFormat.binary32 z =
      Binary32.signedMagnitude (decide (z < 0)) (Binary32.roundMag z.natAbs) := rfl

/-- **binary32 corollary.** If the rounding of `z` ticks is finite, the nearest-even projection of
`x = z / 2^149` errs by at most `|x| / (2^24 + 1)`. -/
theorem binary32_project_relErr (z : ℤ) (h : Binary32.roundMag z.natAbs ≤ (2 ^ 24 - 1) * 2 ^ 253) :
    |Binary32.project ((z : ℝ) / 2 ^ 149) - (z : ℝ) / 2 ^ 149| ≤
      ((2 : ℝ) ^ 24 + 1)⁻¹ * |(z : ℝ) / 2 ^ 149| := by
  rw [Binary32.project_int_eq_round z h, ← rn_binary32, ← sub_div, abs_div, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 149), ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 := rn_relErr_real FloatFormat.binary32 z
  have hm : FloatFormat.binary32.mantissaBits + 1 = 24 := rfl
  rw [hm, one_div] at h1
  exact h1

/-- The finite-range premise cannot be dropped: at `x = 2^128` the projection saturates at
`(2^24 - 1) 2^104` and errs by `2^104 > 2^128 / (2^24 + 1)`. -/
theorem binary32_project_relErr_needs_finite :
    ¬ ∀ z : ℤ, |Binary32.project ((z : ℝ) / 2 ^ 149) - (z : ℝ) / 2 ^ 149| ≤
      ((2 : ℝ) ^ 24 + 1)⁻¹ * |(z : ℝ) / 2 ^ 149| := by
  intro hall
  have h := hall (2 ^ 128 * 2 ^ 149)
  have hx : ((2 ^ 128 * 2 ^ 149 : ℤ) : ℝ) / 2 ^ 149 = 2 ^ 128 := by
    push_cast
    norm_num
  rw [hx, Binary32.project_of_ge_max (by rw [Binary32.realValue_maxWord]; norm_num),
    Binary32.realValue_maxWord] at h
  norm_num at h

end Binary32Corollary

end VerificationKernel.Foundations.Numerics.BitExactSummation

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic
import VerificationKernel.Kernel.Decisions.ProjectedFan

/-! # Error budgets for a tree of relative-error additions -/

namespace VerificationKernel.Foundations.Numerics.FloatCancellationFlipLaw

open scoped BigOperators
open Finset
open VerificationKernel.Foundations.DecisionContracts.ControlFlipLaw

section HighamTree

/-- Higham error factor `γ_n(u) = n u / (1 - n u)`. -/
noncomputable def highamGamma (n : ℕ) (u : ℝ) : ℝ :=
  (n : ℝ) * u / (1 - (n : ℝ) * u)

/-- Core inductive inequality for Higham's Lemma 3.1: `(1 + u)^n * (1 - n u) ≤ 1`. -/
theorem higham_prod_bound : ∀ (n : ℕ) {u : ℝ}, 0 ≤ u → (n : ℝ) * u < 1 →
    (1 + u) ^ n * (1 - (n : ℝ) * u) ≤ 1
  | 0, _, _, _ => by simp
  | n + 1, u, hu, hnu => by
    have hnu_prev : (n : ℝ) * u < 1 := by
      have : ((n + 1 : ℕ) : ℝ) * u = (n : ℝ) * u + u := by push_cast; ring
      linarith
    have ih := higham_prod_bound n hu hnu_prev
    have hstep : (1 + u) * (1 - ((n + 1 : ℕ) : ℝ) * u) ≤ 1 - (n : ℝ) * u := by
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hsq : 0 ≤ ((n : ℝ) + 1) * u ^ 2 := by positivity
      nlinarith
    calc (1 + u) ^ (n + 1) * (1 - ((n + 1 : ℕ) : ℝ) * u)
        = (1 + u) ^ n * ((1 + u) * (1 - ((n + 1 : ℕ) : ℝ) * u)) := by rw [pow_succ]; ring
      _ ≤ (1 + u) ^ n * (1 - (n : ℝ) * u) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg (by linarith) n)
      _ ≤ 1 := ih

/-- **Higham Lemma 3.1:** `(1 + u)^n - 1 ≤ γ_n(u)` whenever `0 ≤ u` and `n u < 1`. -/
theorem higham_lemma_3_1 (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    (1 + u) ^ n - 1 ≤ highamGamma n u := by
  have hd : 0 < 1 - (n : ℝ) * u := sub_pos.mpr hnu
  unfold highamGamma
  rw [le_div_iff₀ hd]
  linarith [higham_prod_bound n hu hnu]

/-- Arbitrary binary summation tree (covers every sequential, pairwise, and parallel GPU
reduction schedule). -/
inductive SumTree (α : Type*)
  | leaf (val : α)
  | add (left right : SumTree α)

/-- Maximum addition depth of a binary summation tree. -/
def SumTree.depth {α : Type*} : SumTree α → ℕ
  | .leaf _ => 0
  | .add l r => max l.depth r.depth + 1

/-- Exact real sum of all leaves of a summation tree. -/
def SumTree.exactSum : SumTree ℝ → ℝ
  | .leaf x => x
  | .add l r => l.exactSum + r.exactSum

/-- Sum of absolute leaf magnitudes of a summation tree. -/
def SumTree.absSum : SumTree ℝ → ℝ
  | .leaf x => |x|
  | .add l r => l.absSum + r.absSum

theorem SumTree.absSum_nonneg : ∀ t : SumTree ℝ, 0 ≤ t.absSum
  | .leaf x => abs_nonneg x
  | .add l r => add_nonneg l.absSum_nonneg r.absSum_nonneg

/-- Standard IEEE-754 floating-point tree evaluation model with per-addition relative rounding
error at most `u`: `|fl(a + b) - (a + b)| ≤ u * |a + b|`. -/
inductive RoundedEval (u : ℝ) : SumTree ℝ → ℝ → Prop
  | leaf (x : ℝ) : RoundedEval u (.leaf x) x
  | add {l r : SumTree ℝ} {vl vr v : ℝ}
      (hl : RoundedEval u l vl) (hr : RoundedEval u r vr)
      (hfl : |v - (vl + vr)| ≤ u * |vl + vr|) :
      RoundedEval u (.add l r) v

theorem roundedEval_abs_le {u : ℝ} (hu : 0 ≤ u) :
    ∀ {t : SumTree ℝ} {v : ℝ}, RoundedEval u t v → |v| ≤ (1 + u) ^ t.depth * t.absSum
  | _, _, .leaf x => by simp [SumTree.depth, SumTree.absSum]
  | _, _, .add (l := l) (r := r) (vl := vl) (vr := vr) (v := v) hl hr hfl => by
    have ihl := roundedEval_abs_le hu hl
    have ihr := roundedEval_abs_le hu hr
    have h1u : 1 ≤ 1 + u := by linarith
    have hpl : (1 + u) ^ l.depth ≤ (1 + u) ^ max l.depth r.depth :=
      pow_le_pow_right₀ h1u (le_max_left _ _)
    have hpr : (1 + u) ^ r.depth ≤ (1 + u) ^ max l.depth r.depth :=
      pow_le_pow_right₀ h1u (le_max_right _ _)
    have hvl : |vl| ≤ (1 + u) ^ max l.depth r.depth * l.absSum :=
      le_trans ihl (mul_le_mul_of_nonneg_right hpl l.absSum_nonneg)
    have hvr : |vr| ≤ (1 + u) ^ max l.depth r.depth * r.absSum :=
      le_trans ihr (mul_le_mul_of_nonneg_right hpr r.absSum_nonneg)
    have hv : |v| ≤ (1 + u) * |vl + vr| := by
      have htri : |v| ≤ |v - (vl + vr)| + |vl + vr| := by
        simpa [sub_add_cancel] using abs_add_le (v - (vl + vr)) (vl + vr)
      linarith
    have habs : |vl + vr| ≤ |vl| + |vr| := abs_add_le vl vr
    simp only [SumTree.depth, SumTree.absSum, pow_succ]
    nlinarith

/-- Inductive IEEE-754 tree summation error bound in terms of `(1 + u)^depth - 1`. -/
theorem roundedEval_error_le_pow {u : ℝ} (hu : 0 ≤ u) :
    ∀ {t : SumTree ℝ} {v : ℝ}, RoundedEval u t v →
      |v - t.exactSum| ≤ ((1 + u) ^ t.depth - 1) * t.absSum
  | _, _, .leaf x => by simp [SumTree.depth, SumTree.exactSum, SumTree.absSum]
  | _, _, .add (l := l) (r := r) (vl := vl) (vr := vr) (v := v) hl hr hfl => by
    have ihl := roundedEval_error_le_pow hu hl
    have ihr := roundedEval_error_le_pow hu hr
    have habl := roundedEval_abs_le hu hl
    have habr := roundedEval_abs_le hu hr
    have h1u : 1 ≤ 1 + u := by linarith
    have hpl : (1 + u) ^ l.depth ≤ (1 + u) ^ max l.depth r.depth :=
      pow_le_pow_right₀ h1u (le_max_left _ _)
    have hpr : (1 + u) ^ r.depth ≤ (1 + u) ^ max l.depth r.depth :=
      pow_le_pow_right₀ h1u (le_max_right _ _)
    have hel : |vl - l.exactSum| ≤ ((1 + u) ^ max l.depth r.depth - 1) * l.absSum :=
      le_trans ihl (mul_le_mul_of_nonneg_right (by linarith) l.absSum_nonneg)
    have her : |vr - r.exactSum| ≤ ((1 + u) ^ max l.depth r.depth - 1) * r.absSum :=
      le_trans ihr (mul_le_mul_of_nonneg_right (by linarith) r.absSum_nonneg)
    have hvl : |vl| ≤ (1 + u) ^ max l.depth r.depth * l.absSum :=
      le_trans habl (mul_le_mul_of_nonneg_right hpl l.absSum_nonneg)
    have hvr : |vr| ≤ (1 + u) ^ max l.depth r.depth * r.absSum :=
      le_trans habr (mul_le_mul_of_nonneg_right hpr r.absSum_nonneg)
    have hsplit : |v - (l.exactSum + r.exactSum)| ≤
        |v - (vl + vr)| + |vl - l.exactSum| + |vr - r.exactSum| := by
      have h1 : v - (l.exactSum + r.exactSum) =
          (v - (vl + vr)) + ((vl - l.exactSum) + (vr - r.exactSum)) := by ring
      rw [h1]
      linarith [abs_add_le (v - (vl + vr)) ((vl - l.exactSum) + (vr - r.exactSum)),
        abs_add_le (vl - l.exactSum) (vr - r.exactSum)]
    have habs : |vl + vr| ≤ |vl| + |vr| := abs_add_le vl vr
    simp only [SumTree.depth, SumTree.exactSum, SumTree.absSum, pow_succ]
    nlinarith

/-- **Order-Independent Higham Summation Theorem:** for EVERY binary summation tree `t`
(any summation order or parallel reduction) with `(t.depth : ℝ) * u < 1`, every IEEE-754
rounded evaluation `v` satisfies `|v - t.exactSum| ≤ γ_{t.depth}(u) * t.absSum`. -/
theorem roundedEval_higham_bound {u : ℝ} (hu : 0 ≤ u) {t : SumTree ℝ} {v : ℝ}
    (hdu : (t.depth : ℝ) * u < 1) (heval : RoundedEval u t v) :
    |v - t.exactSum| ≤ highamGamma t.depth u * t.absSum :=
  le_trans (roundedEval_error_le_pow hu heval)
    (mul_le_mul_of_nonneg_right (higham_lemma_3_1 t.depth hu hdu) t.absSum_nonneg)

end HighamTree

section RoundingOnly

variable {ι : Type*}

/-- Higham order-independent summation rounding envelope for fan `(s, f)` at rate `γ`. -/
def HighamSumBound (s : Finset ι) (f : ι → ℝ) (γ flSum : ℝ) : Prop :=
  |flSum - fanMargin s f| ≤ γ * grossMass s f

theorem rounding_margin_lower_bound {s : Finset ι} {f : ι → ℝ} {γ flSum : ℝ}
    (hM : fanMargin s f ≠ 0) (hfl : HighamSumBound s f γ flSum) :
    fanMargin s f * (1 - γ * (2 * classShare s f - 1)) ≤ flSum := by
  unfold HighamSumBound at hfl
  rw [← kappa_eq_two_classShare_sub_one hM]
  have h1 : fanMargin s f - γ * grossMass s f ≤ flSum := by
    linarith [neg_abs_le (flSum - fanMargin s f)]
  have h2 : fanMargin s f * (1 - γ * kappa s f) = fanMargin s f - γ * grossMass s f := by
    unfold kappa
    field_simp [hM]
  linarith

/-- **Rounding-Only Safe Margin:** whenever `γ * (2 * CS - 1) < 1`, EVERY Higham-bounded
floating-point sum (across all summation orders) stays strictly positive (`0 < flSum`). -/
theorem rounding_only_safe_margin {s : Finset ι} {f : ι → ℝ} {γ flSum : ℝ}
    (hM : 0 < fanMargin s f) (hcond : γ * (2 * classShare s f - 1) < 1)
    (hfl : HighamSumBound s f γ flSum) :
    0 < flSum := by
  have hlow := rounding_margin_lower_bound hM.ne' hfl
  have hpos : 0 < fanMargin s f * (1 - γ * (2 * classShare s f - 1)) :=
    mul_pos hM (sub_pos.mpr hcond)
  linarith

/-- Order-independent binary-tree corollary: any summation tree `t` realizing fan `(s, f)`
(`t.exactSum = M`, `t.absSum = G`) preserves `0 < v` across EVERY IEEE-754 rounding trace
whenever `γ_{t.depth}(u) * (2 * CS - 1) < 1`. -/
theorem tree_rounding_safe_margin {s : Finset ι} {f : ι → ℝ} {u : ℝ} {t : SumTree ℝ} {v : ℝ}
    (hu : 0 ≤ u) (hdu : (t.depth : ℝ) * u < 1)
    (hexact : t.exactSum = fanMargin s f) (habs : t.absSum = grossMass s f)
    (hM : 0 < fanMargin s f) (hcond : highamGamma t.depth u * (2 * classShare s f - 1) < 1)
    (heval : RoundedEval u t v) :
    0 < v := by
  have hb : HighamSumBound s f (highamGamma t.depth u) v := by
    unfold HighamSumBound
    rw [← hexact, ← habs]
    exact roundedEval_higham_bound hu hdu heval
  exact rounding_only_safe_margin hM hcond hb

end RoundingOnly

end VerificationKernel.Foundations.Numerics.FloatCancellationFlipLaw

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic
import VerificationKernel.Kernel.Semantics.FiniteChannelScore

/-! # Finite-channel entropy inequalities and their symmetric attaining channels -/

set_option autoImplicit false

namespace VerificationKernel.Foundations.Emergence.SharpEntropyContinuity

open scoped BigOperators
open Finset
open VerificationKernel.Foundations.Emergence.AutoregressiveResponseRDT
open VerificationKernel.Foundations.Emergence.StochasticQIFResponseQuotient
open VerificationKernel.Foundations.Emergence.CausalEmergenceMultiscaleRDT

section Bridges

/-- `Real.qaryEntropy n ε = ε log (n - 1) + h(ε)` with the integer cast pushed to `ℝ`. -/
theorem qaryEntropy_eq_mul_log_add_binEntropy (n : ℕ) (ε : ℝ) :
    Real.qaryEntropy n ε = ε * Real.log ((n : ℝ) - 1) + Real.binEntropy ε := by
  unfold Real.qaryEntropy; push_cast; ring

/-- `h(ε) = -ε log ε - (1 - ε) log (1 - ε)` (Mathlib writes it with `log x⁻¹`). -/
theorem binEntropy_eq_neg_mul_log (ε : ℝ) :
    Real.binEntropy ε = -(ε * Real.log ε) - (1 - ε) * Real.log (1 - ε) := by
  unfold Real.binEntropy; rw [Real.log_inv, Real.log_inv]; ring

/-- The package's `shannonEnt` is the Fano file's `shannonEntropy` (same term). -/
theorem shannonEnt_eq_shannonEntropy {X : Type*} [Fintype X] (p : X → ℝ) :
    shannonEnt p = VerificationKernel.Foundations.Attention.LongContextAttentionDilution.shannonEntropy p := rfl

/-- The Fano file's `binaryEntropy` is Mathlib's `Real.binEntropy`. -/
theorem binaryEntropy_eq_binEntropy (t : ℝ) :
    VerificationKernel.Foundations.Attention.LongContextAttentionDilution.binaryEntropy t = Real.binEntropy t := by
  rw [binEntropy_eq_neg_mul_log]
  unfold VerificationKernel.Foundations.Attention.LongContextAttentionDilution.binaryEntropy; ring

/-- At the threshold `1 - 1/n` the `n`-ary entropy equals `log n`. -/
theorem qaryEntropy_one_sub_inv_eq_log {n : ℕ} (hn : 2 ≤ n) :
    Real.qaryEntropy n (1 - 1 / (n : ℝ)) = Real.log n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have h1 : (1 : ℝ) - 1 / n = (n - 1) / n := by field_simp
  rw [qaryEntropy_eq_mul_log_add_binEntropy, Real.binEntropy_one_sub, binEntropy_eq_neg_mul_log,
    h1, Real.log_div hn1.ne' hnpos.ne', one_div, Real.log_inv]
  field_simp
  ring

end Bridges

section Pointwise

/-- One-term Gibbs inequality `a log c - a log a ≤ c - a`: the singleton case of
`LongContextAttentionDilution.gibbs_sum_le`. -/
theorem mul_log_sub_mul_log_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    a * Real.log c - a * Real.log a ≤ c - a := by
  simpa using VerificationKernel.Foundations.Attention.LongContextAttentionDilution.gibbs_sum_le
    (Finset.univ : Finset Unit) (fun _ => a) (fun _ => c) (fun _ _ => ha) (fun _ _ => hc)

/-- Weighted two-point log-sum inequality (pointwise concavity of `-t log t` with weights
`1 - w, w`): `(m + b) log (m + b) + m log (1 - w) + b log w ≤ m log m + b log b`. -/
theorem mul_log_add_le_of_weights {m b w : ℝ} (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hw0 : 0 < w) (hw1 : w < 1) :
    (m + b) * Real.log (m + b) + m * Real.log (1 - w) + b * Real.log w ≤
      m * Real.log m + b * Real.log b := by
  rcases (add_nonneg hm hb).eq_or_lt with hs | hs
  · have hm0 : m = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst hm0; subst hb0; simp
  · have h1 := mul_log_sub_mul_log_le hm (mul_pos (sub_pos.2 hw1) hs)
    have h2 := mul_log_sub_mul_log_le hb (mul_pos hw0 hs)
    rw [Real.log_mul (sub_pos.2 hw1).ne' hs.ne'] at h1
    rw [Real.log_mul hw0.ne' hs.ne'] at h2
    nlinarith

end Pointwise

section Attainment

/-- **Witness, TV half.** For `n = |X| ≥ 2`, `x₀ : X` and `ε ≥ 0`, the vector
`p_ε = (1 - ε) at x₀, ε / (n - 1) elsewhere` is at TV distance exactly `ε` from `δ_{x₀}`. -/
theorem qaryWitness_tvDist_eq {X : Type*} [Fintype X] [DecidableEq X]
    (hn : 2 ≤ Fintype.card X) (x₀ : X) {ε : ℝ} (h0 : 0 ≤ ε) :
    tvDist (fun x => if x = x₀ then 1 - ε else ε / ((Fintype.card X : ℝ) - 1))
      (fun x => if x = x₀ then (1 : ℝ) else 0) = ε := by
  have hN1_pos : (0 : ℝ) < (Fintype.card X : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast hn
    linarith
  have hcard_erase : ((Finset.univ.erase x₀).card : ℝ) = (Fintype.card X : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card X), Nat.cast_one]
  have hrest : ∀ x ∈ Finset.univ.erase x₀,
      |(if x = x₀ then 1 - ε else ε / ((Fintype.card X : ℝ) - 1)) -
        (if x = x₀ then (1 : ℝ) else 0)| = ε / ((Fintype.card X : ℝ) - 1) := fun x hx => by
    rw [if_neg (Finset.ne_of_mem_erase hx), if_neg (Finset.ne_of_mem_erase hx), sub_zero,
      abs_of_nonneg (div_nonneg h0 hN1_pos.le)]
  unfold tvDist
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), Finset.sum_congr rfl hrest,
    Finset.sum_const, nsmul_eq_mul, hcard_erase]
  simp only [↓reduceIte]
  rw [show (1 - ε - 1 : ℝ) = -ε by ring, abs_neg, abs_of_nonneg h0]
  field_simp
  ring

/-- **Witness, entropy half (transported from `fano_entropy_attained`).** For `n = |X| ≥ 2` and
every `ε ≥ 0`, `H(p_ε) - H(δ_{x₀}) = qaryEntropy n ε`. The case `ε > 0` is
`LongContextAttentionDilution.fano_entropy_attained` at needle mass `1 - ε`. -/
theorem qaryWitness_entropy_gap_eq {X : Type*} [Fintype X] [DecidableEq X]
    (hn : 2 ≤ Fintype.card X) (x₀ : X) {ε : ℝ} (h0 : 0 ≤ ε) :
    shannonEnt (fun x => if x = x₀ then 1 - ε else ε / ((Fintype.card X : ℝ) - 1)) -
      shannonEnt (fun x => if x = x₀ then (1 : ℝ) else 0) = Real.qaryEntropy (Fintype.card X) ε := by
  rw [shannonEnt_dirac x₀, sub_zero]
  rcases h0.eq_or_lt with rfl | hpos
  · have hfun : (fun x => if x = x₀ then (1 : ℝ) - 0 else 0 / ((Fintype.card X : ℝ) - 1)) =
        fun x => if x = x₀ then (1 : ℝ) else 0 := funext fun x => by split_ifs <;> simp
    rw [hfun, shannonEnt_dirac, Real.qaryEntropy_zero]
  · have hfun : (fun x => if x = x₀ then 1 - ε else ε / ((Fintype.card X : ℝ) - 1)) =
        fun x => if x = x₀ then 1 - ε else (1 - (1 - ε)) / ((Fintype.card X : ℝ) - 1) :=
      funext fun x => by rw [sub_sub_cancel]
    rw [hfun, shannonEnt_eq_shannonEntropy,
      VerificationKernel.Foundations.Attention.LongContextAttentionDilution.fano_entropy_attained hn x₀
        (by linarith : 1 - ε < 1),
      binaryEntropy_eq_binEntropy, Real.binEntropy_one_sub, sub_sub_cancel,
      qaryEntropy_eq_mul_log_add_binEntropy]
    ring

/-- The witness `p_ε` is a probability vector for `0 ≤ ε ≤ 1`. -/
theorem qaryWitness_isProbDist {X : Type*} [Fintype X] [DecidableEq X]
    (hn : 2 ≤ Fintype.card X) (x₀ : X) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsProbDist (fun x => if x = x₀ then 1 - ε else ε / ((Fintype.card X : ℝ) - 1)) := by
  have hN1_pos : (0 : ℝ) < (Fintype.card X : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast hn
    linarith
  have hcard_erase : ((Finset.univ.erase x₀).card : ℝ) = (Fintype.card X : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card X), Nat.cast_one]
  refine ⟨fun x => ?_, ?_⟩
  · dsimp only
    split_ifs
    · linarith
    · exact div_nonneg h0 hN1_pos.le
  · have hrest : ∀ x ∈ Finset.univ.erase x₀,
        (if x = x₀ then 1 - ε else ε / ((Fintype.card X : ℝ) - 1)) =
          ε / ((Fintype.card X : ℝ) - 1) := fun x hx => if_neg (Finset.ne_of_mem_erase hx)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), Finset.sum_congr rfl hrest,
      Finset.sum_const, nsmul_eq_mul, hcard_erase]
    simp only [↓reduceIte]
    field_simp
    ring

/-- The Dirac vector `δ_{x₀}` is a probability vector. -/
theorem dirac_isProbDist {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) :
    IsProbDist (fun x => if x = x₀ then (1 : ℝ) else 0) :=
  ⟨fun x => by dsimp only; split_ifs <;> norm_num, by simp⟩

end Attainment

section Sharpness

/-- The identity channel `x ↦ δ_x`. -/
def idChannel (X : Type*) [DecidableEq X] : X → X → ℝ := fun x y => if y = x then 1 else 0

/-- The `n`-ary symmetric channel on `X` (`n = |X|`): keep the state with probability `1 - ε`,
move to each of the other `n - 1` states with probability `ε / (n - 1)`. -/
noncomputable def qarySymmetricChannel (X : Type*) [Fintype X] [DecidableEq X] (ε : ℝ) :
    X → X → ℝ :=
  fun x y => if y = x then 1 - ε else ε / ((Fintype.card X : ℝ) - 1)

/-- The identity channel is stochastic. -/
theorem idChannel_isStochasticChannel {X : Type*} [Fintype X] [DecidableEq X] :
    IsStochasticChannel (idChannel X) := fun x => dirac_isProbDist x

/-- The `n`-ary symmetric channel is stochastic for `0 ≤ ε ≤ 1`. -/
theorem qarySymmetricChannel_isStochasticChannel {X : Type*} [Fintype X] [DecidableEq X]
    (hn : 2 ≤ Fintype.card X) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsStochasticChannel (qarySymmetricChannel X ε) := fun x => qaryWitness_isProbDist hn x h0 h1

/-- Every row of the `n`-ary symmetric channel is at TV distance `ε` from the identity row. -/
theorem tvDist_idChannel_qarySymmetricChannel {X : Type*} [Fintype X] [DecidableEq X]
    (hn : 2 ≤ Fintype.card X) {ε : ℝ} (h0 : 0 ≤ ε) (x : X) :
    tvDist (idChannel X x) (qarySymmetricChannel X ε x) = ε := by
  rw [tvDist_symm]; exact qaryWitness_tvDist_eq hn x h0

/-- The `n`-ary symmetric channel has determinism `1 - qaryEntropy n ε / log n`. -/
theorem determinism_qarySymmetricChannel {X : Type*} [Fintype X] [DecidableEq X]
    (hn : 2 ≤ Fintype.card X) {ε : ℝ} (h0 : 0 ≤ ε) :
    determinism (qarySymmetricChannel X ε) =
      1 - Real.qaryEntropy (Fintype.card X) ε / Real.log (Fintype.card X : ℝ) := by
  have hrow : ∀ x : X, shannonEnt (qarySymmetricChannel X ε x) =
      Real.qaryEntropy (Fintype.card X) ε := fun x => by
    have h := qaryWitness_entropy_gap_eq hn x h0
    rw [shannonEnt_dirac, sub_zero] at h
    exact h
  have hn_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast (show 0 < Fintype.card X by omega)
  unfold determinism meanRowEnt
  rw [Finset.sum_congr rfl fun x _ => hrow x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    one_div, inv_mul_cancel_left₀ hn_pos.ne']

end Sharpness

end VerificationKernel.Foundations.Emergence.SharpEntropyContinuity

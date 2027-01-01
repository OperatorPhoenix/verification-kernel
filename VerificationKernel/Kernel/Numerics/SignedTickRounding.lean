import Mathlib.Tactic
import VerificationKernel.Kernel.Numerics.DoubleRounding

/-! # Sharp signed rounding error on a binary tick grid -/

namespace VerificationKernel.Foundations.Numerics.BitExactStandardModel

open VerificationKernel.Kernel

section Grid

variable (F : FloatFormat)

/-- Below the first rounding binade (`log2 n ≤ m`) the step is one. -/
theorem step_eq_one_of_log2_le {n : ℕ} (h : n.log2 ≤ F.mantissaBits) : F.step n = 1 := by
  unfold FloatFormat.step FloatFormat.shift
  rw [Nat.sub_eq_zero_of_le h, pow_zero]

theorem roundMag_of_log2_le {n : ℕ} (h : n.log2 ≤ F.mantissaBits) : F.roundMag n = n :=
  F.roundMag_exact (by rw [step_eq_one_of_log2_le F h]; exact one_dvd n)

theorem pow_mul_step {n : ℕ} (h : F.mantissaBits ≤ n.log2) :
    2 ^ F.mantissaBits * F.step n = 2 ^ n.log2 := by
  unfold FloatFormat.step FloatFormat.shift
  rw [← pow_add]
  congr 1
  omega

end Grid

section RelErr

variable (F : FloatFormat)

/-- The arithmetic core of (i) (lifted from swarm `F01-C3`): a quotient of at least `P` steps,
a remainder below the step and the nearest-even choice keep the error within `n / (2 P + 1)`. -/
theorem relErr_core {P s q r n R : ℕ} (hn : n = q * s + r) (hr : r < s) (hq : P ≤ q)
    (hR : R = (if s < 2 * r ∨ (s = 2 * r ∧ q % 2 = 1) then q + 1 else q) * s) :
    (2 * P + 1) * ((R : ℤ) - (n : ℤ)).natAbs ≤ n := by
  have hPq : P * s ≤ q * s := Nat.mul_le_mul_right s hq
  obtain ⟨e, he, he2, her⟩ : ∃ e : ℕ, ((R : ℤ) - (n : ℤ)).natAbs = e ∧ 2 * e ≤ s ∧ e ≤ r := by
    split_ifs at hR with hc
    · refine ⟨s - r, ?_, by omega, by omega⟩
      have e1 : R = q * s + s := by rw [hR]; ring
      generalize q * s = A at *
      omega
    · refine ⟨r, ?_, by omega, le_refl _⟩
      generalize q * s = A at *
      omega
  rw [he]
  have h3 : P * (2 * e) ≤ P * s := Nat.mul_le_mul_left P he2
  calc (2 * P + 1) * e = P * (2 * e) + e := by ring
    _ ≤ P * s + r := by omega
    _ ≤ q * s + r := by omega
    _ = n := hn.symm

/-- **(i) The sharp relative error, every binary format.** `(2^(m+1) + 1) * |RN(n) - n| ≤ n`: the
round-to-nearest-even error is at most `u/(1+u)` of the exact value, `u = 2^-(m+1)`. -/
theorem roundMag_relErr_sharp (n : ℕ) :
    (2 ^ (F.mantissaBits + 1) + 1) * ((F.roundMag n : ℤ) - n).natAbs ≤ n := by
  by_cases hm : n.log2 ≤ F.mantissaBits
  · rw [roundMag_of_log2_le F hm]; simp
  · have hm' : F.mantissaBits ≤ n.log2 := by omega
    have hn : n ≠ 0 := by
      rintro rfl
      rw [Nat.log2_zero] at hm
      exact hm (Nat.zero_le _)
    have hsp := F.step_pos n
    have hdm := Nat.div_add_mod' n (F.step n)
    have hr := Nat.mod_lt n hsp
    have hq : 2 ^ F.mantissaBits ≤ n / F.step n := by
      rw [Nat.le_div_iff_mul_le hsp, pow_mul_step F hm']
      exact Nat.log2_self_le hn
    have hR := F.roundMag_of_parts (n := n) (q := n / F.step n) (r := n % F.step n) hdm.symm hr
    rw [pow_succ, Nat.mul_comm (2 ^ F.mantissaBits) 2]
    exact relErr_core hdm.symm hr hq hR

end RelErr

section Signed

variable (F : FloatFormat)

/-- The signed round-to-nearest-even of an integer tick value (the value `FloatFormat.add?`
returns): the sign of `z` on the rounded magnitude. -/
def rn (z : ℤ) : ℤ := Binary32.signedMagnitude (decide (z < 0)) (F.roundMag z.natAbs)

theorem rn_of_nonneg {z : ℤ} (hz : 0 ≤ z) : rn F z = (F.roundMag z.natAbs : ℤ) := by
  simp [rn, Binary32.signedMagnitude, not_lt.mpr hz]

theorem rn_of_neg {z : ℤ} (hz : z < 0) : rn F z = -(F.roundMag z.natAbs : ℤ) := by
  simp [rn, Binary32.signedMagnitude, hz]

/-- The signed error is the magnitude error. -/
theorem natAbs_rn_sub (z : ℤ) :
    (rn F z - z).natAbs = ((F.roundMag z.natAbs : ℤ) - z.natAbs).natAbs := by
  rcases lt_or_ge z 0 with hz | hz
  · rw [rn_of_neg F hz]; omega
  · rw [rn_of_nonneg F hz]; omega

/-- **(i), signed.** `(2^(m+1) + 1) * |rn z - z| ≤ |z|`. -/
theorem rn_relErr (z : ℤ) :
    (2 ^ (F.mantissaBits + 1) + 1 : ℤ) * |rn F z - z| ≤ |z| := by
  have h := roundMag_relErr_sharp F z.natAbs
  rw [← natAbs_rn_sub F z] at h
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast h

/-- **(i) over the reals**: `|rn z - z| ≤ (1 / (2^(m+1) + 1)) * |z|`, the per-node hypothesis of
`FloatCancellationFlipLaw.RoundedEval` at the rate `u/(1+u)`. -/
theorem rn_relErr_real (z : ℤ) :
    |((rn F z : ℤ) : ℝ) - (z : ℝ)| ≤ 1 / ((2 : ℝ) ^ (F.mantissaBits + 1) + 1) * |(z : ℝ)| := by
  have h' : ((2 : ℝ) ^ (F.mantissaBits + 1) + 1) * |((rn F z : ℤ) : ℝ) - (z : ℝ)| ≤
      |(z : ℝ)| := by
    have h := rn_relErr F z
    exact_mod_cast h
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (F.mantissaBits + 1) + 1 := by positivity
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos]
  linarith [h']

end Signed

end VerificationKernel.Foundations.Numerics.BitExactStandardModel

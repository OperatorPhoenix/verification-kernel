import Mathlib.Tactic

/-! Finite binary32 addition as numerical integers in units of 2⁻¹⁴⁹.
Both signed zeros have value zero. Rounding uses the full exact integer sum,
an unbounded exponent and ties to even, followed by the finite-range test. -/
namespace VerificationKernel.Kernel.Binary32

def exponent (w : ℕ) : ℕ := w / 2^23 % 256
def significand (w : ℕ) : ℕ := (if exponent w = 0 then 0 else 2^23) + w % 2^23
def magnitude (w : ℕ) : ℕ := significand w * 2^(exponent w - 1)
def signedMagnitude (negative : Bool) (n : ℕ) : ℤ := if negative then -(n : ℤ) else n
def ticks (w : ℕ) : ℤ := signedMagnitude (decide (w / 2^31 % 2 = 1)) (magnitude w)
def finite (w : ℕ) : Prop := w < 2^32 ∧ exponent w < 255
instance (w : ℕ) : Decidable (finite w) := inferInstanceAs (Decidable (_ ∧ _))

def shift (n : ℕ) : ℕ := n.log2 - 23
def step (n : ℕ) : ℕ := 2^(shift n)
def roundMag (n : ℕ) : ℕ :=
  let s := step n
  let q := n / s
  let r := n % s
  (if s < 2*r ∨ (s = 2*r ∧ q % 2 = 1) then q + 1 else q) * s

/-- Successful result is the numerical value of the rounded word in ticks. -/
def add? (a b : ℕ) : Option ℤ :=
  if finite a ∧ finite b then
    let z := ticks a + ticks b
    let r := roundMag z.natAbs
    if r ≤ (2^24 - 1) * 2^253 then some (signedMagnitude (decide (z < 0)) r) else none
  else none

@[simp] theorem natAbs_signedMagnitude (negative : Bool) (n : ℕ) :
    (signedMagnitude negative n).natAbs = n := by cases negative <;> simp [signedMagnitude]

@[simp] theorem natAbs_ticks (w : ℕ) : (ticks w).natAbs = magnitude w := by simp [ticks]

theorem significand_lt (w : ℕ) : significand w < 2^24 := by
  have h := Nat.mod_lt w (by decide : 0 < 2^23)
  unfold significand
  split <;> omega

/-- A represented operand of large enough magnitude must be on the given grid. -/
theorem word_grid_of_large {g w : ℕ} (h : 2^(g+23) ≤ magnitude w) :
    2^g ∣ magnitude w := by
  have hg : g ≤ exponent w - 1 := by
    by_contra! hsmall
    have he : (exponent w - 1) + 24 ≤ g+23 := by omega
    have hlt := Nat.mul_lt_mul_of_pos_right (significand_lt w)
      (by positivity : 0 < 2^(exponent w - 1))
    rw [Nat.mul_comm (2^24), ← pow_add] at hlt
    exact (not_lt_of_ge h) (hlt.trans_le (Nat.pow_le_pow_right (by decide) he))
  exact (pow_dvd_pow 2 hg).trans (dvd_mul_left _ _)

theorem step_dvd_roundMag (n : ℕ) : step n ∣ roundMag n := by
  unfold roundMag
  exact dvd_mul_left _ _

theorem roundMag_exact {n : ℕ} (h : step n ∣ n) : roundMag n = n := by
  have hp : 0 < step n := by unfold step; positivity
  simp [roundMag, Nat.mod_eq_zero_of_dvd h, hp.ne', Nat.div_mul_cancel h]

/-- Coarsening preserves a common grid; refining fixes an on-grid input exactly. -/
theorem roundMag_preserves_grid {g n : ℕ} (h : 2^g ∣ n) : 2^g ∣ roundMag n := by
  by_cases hc : g ≤ shift n
  · exact (pow_dvd_pow 2 hc).trans (step_dvd_roundMag n)
  · have hs : step n ∣ n := (pow_dvd_pow 2 (le_of_not_ge hc)).trans h
    rwa [roundMag_exact hs]

theorem roundMag_grid_of_large {g n : ℕ} (h : 2^(g+23) ≤ n) : 2^g ∣ roundMag n := by
  have hn : n ≠ 0 := (lt_of_lt_of_le (by positivity) h).ne'
  have hlog := (Nat.le_log2 hn).2 h
  have hg : g ≤ shift n := by unfold shift; omega
  exact (pow_dvd_pow 2 hg).trans (step_dvd_roundMag n)

/-- A large final bias forces a common grid even when the exact sum is small. -/
theorem biased_sum_grid {g a b : ℕ} (hb : 2^(g+24) ≤ magnitude b) :
    2^g ∣ roundMag (ticks a + ticks b).natAbs := by
  let H := 2^(g+23)
  have h2 : H + H ≤ magnitude b := by
    simpa [H, show g+24 = (g+23)+1 by omega, pow_succ, Nat.mul_two] using hb
  by_cases hsum : H ≤ (ticks a + ticks b).natAbs
  · exact roundMag_grid_of_large hsum
  · have htri := Int.natAbs_add_le (ticks a + ticks b) (-ticks a)
    rw [show ticks a + ticks b + -ticks a = ticks b by abel] at htri
    simp only [Int.natAbs_neg, natAbs_ticks] at htri
    have ha : H ≤ magnitude a := by omega
    have hb' : H ≤ magnitude b := by omega
    have da : ((2^g : ℕ) : ℤ) ∣ ticks a :=
      Int.ofNat_dvd_left.mpr (by simpa only [natAbs_ticks] using word_grid_of_large ha)
    have db : ((2^g : ℕ) : ℤ) ∣ ticks b :=
      Int.ofNat_dvd_left.mpr (by simpa only [natAbs_ticks] using word_grid_of_large hb')
    exact roundMag_preserves_grid (Int.ofNat_dvd_left.mp (dvd_add da db))

theorem add_grid {g a b : ℕ} {z : ℤ} (hb : 2^(g+24) ≤ magnitude b)
    (hz : add? a b = some z) : ((2^g : ℕ) : ℤ) ∣ z := by
  unfold add? at hz
  split at hz <;> simp only [reduceCtorEq] at hz
  split at hz <;> simp only [Option.some.injEq, reduceCtorEq] at hz
  subst z
  exact Int.ofNat_dvd_left.mpr (by simpa using biased_sum_grid hb (a := a))

theorem roundMag_pos {n : ℕ} (hn : 0 < n) : 0 < roundMag n := by
  have hp : 0 < step n := by unfold step; positivity
  have hs : step n ≤ n :=
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le n.log2 23)).trans (Nat.log2_self_le hn.ne')
  have hq := Nat.div_pos hs hp
  unfold roundMag
  dsimp only
  split <;> apply Nat.mul_pos <;> omega

/-- A distinct pair of on-grid scores stays separated by at least one quantum
after rounding its positive difference. Overflow is above every finite cutoff. -/
theorem rounded_gap_ge {g : ℕ} {a b : ℤ} (ha : ((2^g : ℕ) : ℤ) ∣ a)
    (hb : ((2^g : ℕ) : ℤ) ∣ b) (hlt : a < b) : 2^g ≤ roundMag (b-a).natAbs := by
  have hd := Int.ofNat_dvd_left.mp (dvd_sub hb ha)
  have hp : 0 < (b-a).natAbs := Int.natAbs_pos.mpr (by omega)
  exact Nat.le_of_dvd (roundMag_pos hp) (roundMag_preserves_grid hd)

end VerificationKernel.Kernel.Binary32

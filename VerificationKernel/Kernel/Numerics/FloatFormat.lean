import Mathlib.Tactic
import VerificationKernel.Kernel.Numerics.Binary32Addition

/-! Binary floating formats as numerical integers in units of the least subnormal.
A word stores `mantissaBits` fraction bits, `expBits` exponent bits above them and a sign
bit above both; both signed zeros have value zero. The rounding (the full exact integer
sum, an unbounded exponent and ties to even) is the same for every format and is
`Binary32Addition`'s with 23 replaced by the fraction bits. The finite-range test and the
special encodings belong to each instance and are stated with it; no IEEE 754 operation
beyond this rounding is modelled. -/
namespace VerificationKernel.Kernel

/-- A binary layout: `mantissaBits` stored fraction bits and `expBits` exponent bits. -/
structure FloatFormat where
  mantissaBits : ℕ
  expBits : ℕ
  hmant : 0 < mantissaBits
  hexp : 1 < expBits

namespace FloatFormat

open Binary32 (signedMagnitude)

variable (F : FloatFormat)

def exponent (w : ℕ) : ℕ := w / 2^F.mantissaBits % 2^F.expBits
def significand (w : ℕ) : ℕ :=
  (if F.exponent w = 0 then 0 else 2^F.mantissaBits) + w % 2^F.mantissaBits
def magnitude (w : ℕ) : ℕ := F.significand w * 2^(F.exponent w - 1)
/-- The sign bit, immediately above the exponent field. -/
def signBit (w : ℕ) : ℕ := w / 2^(F.mantissaBits + F.expBits) % 2
def ticks (w : ℕ) : ℤ := signedMagnitude (decide (F.signBit w = 1)) (F.magnitude w)

def shift (n : ℕ) : ℕ := n.log2 - F.mantissaBits
def step (n : ℕ) : ℕ := 2^(F.shift n)
def roundMag (n : ℕ) : ℕ :=
  let s := F.step n
  let q := n / s
  let r := n % s
  (if s < 2*r ∨ (s = 2*r ∧ q % 2 = 1) then q + 1 else q) * s

/-- Addition under a format's own finite test and largest finite magnitude: a successful
result is the numerical value of the rounded word in ticks; `none` is every other outcome,
whose encoding (an infinity, a NaN or a saturation) this file does not model. -/
def add? (finite : ℕ → Prop) [DecidablePred finite] (maxMag : ℕ) (a b : ℕ) : Option ℤ :=
  if finite a ∧ finite b then
    let z := F.ticks a + F.ticks b
    let r := F.roundMag z.natAbs
    if r ≤ maxMag then some (signedMagnitude (decide (z < 0)) r) else none
  else none

/-! The rounding grid, for every format. -/

@[simp] theorem natAbs_ticks (w : ℕ) : (F.ticks w).natAbs = F.magnitude w := by simp [ticks]

theorem signBit_lt (w : ℕ) : F.signBit w < 2 := Nat.mod_lt _ (by decide)

theorem significand_lt (w : ℕ) : F.significand w < 2^(F.mantissaBits + 1) := by
  have h := Nat.mod_lt w (by positivity : 0 < 2^F.mantissaBits)
  have hp : 2^(F.mantissaBits + 1) = 2^F.mantissaBits * 2 := pow_succ 2 F.mantissaBits
  unfold significand
  split <;> omega

/-- A large magnitude fixes a lower bound on the stored exponent. -/
theorem exponent_ge_of_large {g w : ℕ} (h : 2^(g + F.mantissaBits) ≤ F.magnitude w) :
    g ≤ F.exponent w - 1 := by
  by_contra! hsmall
  have he : (F.exponent w - 1) + (F.mantissaBits + 1) ≤ g + F.mantissaBits := by omega
  have hlt := Nat.mul_lt_mul_of_pos_right (F.significand_lt w)
    (by positivity : 0 < 2^(F.exponent w - 1))
  rw [Nat.mul_comm (2^(F.mantissaBits + 1)), ← pow_add] at hlt
  exact (not_lt_of_ge h) (hlt.trans_le (Nat.pow_le_pow_right (by decide) he))

/-- A word of magnitude at least `2^mantissaBits` carries the implicit leading bit. -/
theorem significand_ge_of_large {g w : ℕ} (h : 2^(g + F.mantissaBits) ≤ F.magnitude w) :
    2^F.mantissaBits ≤ F.significand w := by
  have hm := Nat.mod_lt w (by positivity : 0 < 2^F.mantissaBits)
  have h2 : 2^F.mantissaBits ≤ 2^(g + F.mantissaBits) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold magnitude significand at h
  unfold significand
  split_ifs at h ⊢ with h0
  · rw [h0] at h
    simp only [zero_add, Nat.zero_sub, pow_zero, mul_one] at h
    omega
  · omega

/-- A represented operand of large enough magnitude must be on the given grid. -/
theorem word_grid_of_large {g w : ℕ} (h : 2^(g + F.mantissaBits) ≤ F.magnitude w) :
    2^g ∣ F.magnitude w :=
  (pow_dvd_pow 2 (F.exponent_ge_of_large h)).trans (dvd_mul_left _ _)

theorem step_pos (n : ℕ) : 0 < F.step n := by unfold step; positivity

theorem step_dvd_roundMag (n : ℕ) : F.step n ∣ F.roundMag n := by
  unfold roundMag
  exact dvd_mul_left _ _

theorem roundMag_exact {n : ℕ} (h : F.step n ∣ n) : F.roundMag n = n := by
  have hp := F.step_pos n
  simp [roundMag, Nat.mod_eq_zero_of_dvd h, hp.ne', Nat.div_mul_cancel h]

/-- Coarsening preserves a common grid; refining fixes an on-grid input exactly. -/
theorem roundMag_preserves_grid {g n : ℕ} (h : 2^g ∣ n) : 2^g ∣ F.roundMag n := by
  by_cases hc : g ≤ F.shift n
  · exact (pow_dvd_pow 2 hc).trans (F.step_dvd_roundMag n)
  · have hs : F.step n ∣ n := (pow_dvd_pow 2 (le_of_not_ge hc)).trans h
    rwa [F.roundMag_exact hs]

theorem roundMag_grid_of_large {g n : ℕ} (h : 2^(g + F.mantissaBits) ≤ n) :
    2^g ∣ F.roundMag n := by
  have hn : n ≠ 0 := (lt_of_lt_of_le (by positivity) h).ne'
  have hlog := (Nat.le_log2 hn).2 h
  have hg : g ≤ F.shift n := by unfold shift; omega
  exact (pow_dvd_pow 2 hg).trans (F.step_dvd_roundMag n)

/-- A large final bias forces a common grid even when the exact sum is small. -/
theorem biased_sum_grid {g a b : ℕ} (hb : 2^(g + F.mantissaBits + 1) ≤ F.magnitude b) :
    2^g ∣ F.roundMag (F.ticks a + F.ticks b).natAbs := by
  let H := 2^(g + F.mantissaBits)
  have h2 : H + H ≤ F.magnitude b := by
    simpa [H, pow_succ, Nat.mul_two] using hb
  by_cases hsum : H ≤ (F.ticks a + F.ticks b).natAbs
  · exact F.roundMag_grid_of_large hsum
  · have htri := Int.natAbs_add_le (F.ticks a + F.ticks b) (-F.ticks a)
    rw [show F.ticks a + F.ticks b + -F.ticks a = F.ticks b by abel] at htri
    simp only [Int.natAbs_neg, natAbs_ticks] at htri
    have ha : H ≤ F.magnitude a := by omega
    have hb' : H ≤ F.magnitude b := by omega
    have da : ((2^g : ℕ) : ℤ) ∣ F.ticks a :=
      Int.ofNat_dvd_left.mpr (by simpa only [natAbs_ticks] using F.word_grid_of_large ha)
    have db : ((2^g : ℕ) : ℤ) ∣ F.ticks b :=
      Int.ofNat_dvd_left.mpr (by simpa only [natAbs_ticks] using F.word_grid_of_large hb')
    exact F.roundMag_preserves_grid (Int.ofNat_dvd_left.mp (dvd_add da db))

theorem add_grid {finite : ℕ → Prop} [DecidablePred finite] {maxMag g a b : ℕ} {z : ℤ}
    (hb : 2^(g + F.mantissaBits + 1) ≤ F.magnitude b)
    (hz : F.add? finite maxMag a b = some z) : ((2^g : ℕ) : ℤ) ∣ z := by
  unfold add? at hz
  split at hz <;> simp only [reduceCtorEq] at hz
  split at hz <;> simp only [Option.some.injEq, reduceCtorEq] at hz
  subst z
  exact Int.ofNat_dvd_left.mpr (by simpa using F.biased_sum_grid hb (a := a))

theorem roundMag_pos {n : ℕ} (hn : 0 < n) : 0 < F.roundMag n := by
  have hp := F.step_pos n
  have hs : F.step n ≤ n :=
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le n.log2 F.mantissaBits)).trans
      (Nat.log2_self_le hn.ne')
  have hq := Nat.div_pos hs hp
  unfold roundMag
  dsimp only
  split <;> apply Nat.mul_pos <;> omega

/-- A distinct pair of on-grid scores stays separated by at least one quantum
after rounding its positive difference. -/
theorem rounded_gap_ge {g : ℕ} {a b : ℤ} (ha : ((2^g : ℕ) : ℤ) ∣ a)
    (hb : ((2^g : ℕ) : ℤ) ∣ b) (hlt : a < b) : 2^g ≤ F.roundMag (b-a).natAbs := by
  have hd := Int.ofNat_dvd_left.mp (dvd_sub hb ha)
  have hp : 0 < (b-a).natAbs := Int.natAbs_pos.mpr (by omega)
  exact Nat.le_of_dvd (F.roundMag_pos hp) (F.roundMag_preserves_grid hd)

/-! The rounding read off a quotient and a remainder, and the absorption laws. -/

/-- Inside one binade the step is that binade's spacing. -/
theorem step_of_binade {n E : ℕ} (hlo : 2^(F.mantissaBits + E) ≤ n)
    (hhi : n < 2^(F.mantissaBits + E + 1)) : F.step n = 2^E := by
  have hn : n ≠ 0 := (lt_of_lt_of_le (by positivity) hlo).ne'
  have h1 := (Nat.le_log2 hn).2 hlo
  have h2 := (Nat.log2_lt hn).2 hhi
  unfold step shift
  congr 1
  omega

theorem roundMag_of_parts {n q r : ℕ} (hn : n = q * F.step n + r) (hr : r < F.step n) :
    F.roundMag n =
      (if F.step n < 2*r ∨ (F.step n = 2*r ∧ q % 2 = 1) then q + 1 else q) * F.step n := by
  have hp := F.step_pos n
  unfold roundMag
  dsimp only
  generalize F.step n = s at hn hr hp ⊢
  subst hn
  have h1 : (q * s + r) / s = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right r q hp, Nat.div_eq_of_lt hr, Nat.zero_add]
  have h2 : (q * s + r) % s = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [h1, h2]

/-- A grid point less than half a step below the input is its rounded value. -/
theorem roundMag_eq_of_below {n x : ℕ} (hx : F.step n ∣ x) (hle : x ≤ n)
    (hnear : 2 * (n - x) < F.step n) : F.roundMag n = x := by
  obtain ⟨k, rfl⟩ := hx
  rw [F.roundMag_of_parts (q := k) (r := n - F.step n * k)
    (by rw [Nat.mul_comm k (F.step n)]; omega) (by omega)]
  rw [if_neg (by omega), Nat.mul_comm]

/-- A grid point at most half a step above the input is its rounded value, provided an
exact tie lands on an even multiple of the step. -/
theorem roundMag_eq_of_above {n x : ℕ} (hx : F.step n ∣ x) (hle : n ≤ x)
    (hnear : 2 * (x - n) ≤ F.step n) (htie : 2 * (x - n) = F.step n → x / F.step n % 2 = 0) :
    F.roundMag n = x := by
  rcases Nat.eq_or_lt_of_le hle with h | h
  · subst h
    exact F.roundMag_exact hx
  · have hp := F.step_pos n
    obtain ⟨k, rfl⟩ := hx
    rw [Nat.mul_div_cancel_left k hp] at htie
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp at h
      · omega⟩
    rw [Nat.mul_add, Nat.mul_one] at h hnear htie ⊢
    rw [F.roundMag_of_parts (q := j) (r := n - F.step n * j)
      (by rw [Nat.mul_comm j (F.step n)]; omega) (by omega)]
    by_cases ht : 2 * (F.step n * j + F.step n - n) = F.step n
    · have := htie ht
      rw [if_pos (by omega)]
      ring
    · rw [if_pos (by omega)]
      ring

/-- A small same-sign write vanishes below half the larger operand's spacing. -/
theorem absorb_add {S E B : ℕ} (hS : 2^F.mantissaBits ≤ S) (hSlt : S < 2^(F.mantissaBits + 1))
    (hB : 2 * B < 2^E) : F.roundMag (S * 2^E + B) = S * 2^E := by
  have hlo : 2^(F.mantissaBits + E) ≤ S * 2^E + B := by
    have := Nat.mul_le_mul_right (2^E) hS
    rw [pow_add]
    omega
  have hhi : S * 2^E + B < 2^(F.mantissaBits + E + 1) := by
    have h1 := Nat.mul_le_mul_right (2^E) (show S + 1 ≤ 2^(F.mantissaBits + 1) from hSlt)
    rw [add_mul, one_mul] at h1
    have h2 : 2^(F.mantissaBits + E + 1) = 2^(F.mantissaBits + 1) * 2^E := by ring
    rw [h2]
    omega
  have hs := F.step_of_binade hlo hhi
  apply F.roundMag_eq_of_below
  · rw [hs]
    exact dvd_mul_left _ _
  · omega
  · rw [hs]
    omega

/-- A small opposite-sign write vanishes at a quarter of the larger operand's spacing:
below a power of two the spacing halves, and the tie there goes to the even neighbour. -/
theorem absorb_sub {S k B : ℕ} (hS : 2^F.mantissaBits ≤ S) (hSlt : S < 2^(F.mantissaBits + 1))
    (hB : 2 * B ≤ 2^k) : F.roundMag (S * 2^(k+1) - B) = S * 2^(k+1) := by
  have hk : 0 < 2^k := by positivity
  have h2k : 2^(k+1) = 2^k * 2 := pow_succ 2 k
  have hmk : 2^k ≤ 2^(F.mantissaBits + k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hA : 2^(F.mantissaBits + k) * 2 ≤ S * 2^(k+1) := by
    have := Nat.mul_le_mul_right (2^(k+1)) hS
    have e : 2^(F.mantissaBits + k) * 2 = 2^F.mantissaBits * 2^(k+1) := by ring
    omega
  have hmk1 : 2^(F.mantissaBits + (k+1)) = 2^(F.mantissaBits + k) * 2 := by ring
  by_cases h : 2^(F.mantissaBits + (k+1)) ≤ S * 2^(k+1) - B
  · have hhi : S * 2^(k+1) - B < 2^(F.mantissaBits + (k+1) + 1) := by
      have h1 := Nat.mul_lt_mul_of_pos_right hSlt (by positivity : 0 < 2^(k+1))
      have e : 2^(F.mantissaBits + (k+1) + 1) = 2^(F.mantissaBits + 1) * 2^(k+1) := by ring
      omega
    have hs := F.step_of_binade h hhi
    apply F.roundMag_eq_of_above
    · rw [hs]
      exact dvd_mul_left _ _
    · omega
    · rw [hs]
      omega
    · intro ht
      rw [hs] at ht
      omega
  · rw [not_le] at h
    have hlo : 2^(F.mantissaBits + k) ≤ S * 2^(k+1) - B := by omega
    have hs := F.step_of_binade hlo (by rw [Nat.add_assoc]; exact h)
    apply F.roundMag_eq_of_above
    · rw [hs]
      exact Dvd.dvd.mul_left (pow_dvd_pow 2 (Nat.le_succ k)) S
    · omega
    · rw [hs]
      omega
    · intro _
      rw [hs, show S * 2^(k+1) = S * 2 * 2^k by ring, Nat.mul_div_cancel _ hk]
      omega

theorem natAbs_ticks_add_same {a b : ℕ} (h : F.signBit a = F.signBit b) :
    (F.ticks a + F.ticks b).natAbs = F.magnitude a + F.magnitude b := by
  unfold ticks
  rw [h]
  cases decide (F.signBit b = 1) <;> simp [signedMagnitude] <;> omega

theorem natAbs_ticks_add_ne {a b : ℕ} (h : F.signBit a ≠ F.signBit b)
    (hle : F.magnitude b ≤ F.magnitude a) :
    (F.ticks a + F.ticks b).natAbs = F.magnitude a - F.magnitude b := by
  have ha := F.signBit_lt a
  have hb := F.signBit_lt b
  unfold ticks
  rcases (by omega : (F.signBit a = 0 ∧ F.signBit b = 1) ∨ (F.signBit a = 1 ∧ F.signBit b = 0))
    with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, signedMagnitude] <;> omega

/-- SAME SIGN: a write of magnitude below `2^(g-1)` leaves an operand of magnitude at
least `2^(g + mantissaBits)` unchanged. -/
theorem absorption_same_sign (g a b : ℕ) (hg : 1 ≤ g)
    (ha : 2^(g + F.mantissaBits) ≤ F.magnitude a) (hb : F.magnitude b < 2^(g - 1))
    (hsign : F.signBit a = F.signBit b) :
    F.roundMag (F.ticks a + F.ticks b).natAbs = F.magnitude a := by
  rw [F.natAbs_ticks_add_same hsign]
  have hE := F.exponent_ge_of_large ha
  have hS := F.significand_ge_of_large ha
  have h2 : 2 * F.magnitude b < 2^(F.exponent a - 1) := by
    have e : 2^g = 2^(g-1) * 2 := by rw [← pow_succ]; congr 1; omega
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hE
    omega
  exact F.absorb_add hS (F.significand_lt a) h2

/-- ANY SIGN: a write of magnitude at most `2^(g-2)` leaves an operand of magnitude at
least `2^(g + mantissaBits)` unchanged; at equality the tie goes to that operand. -/
theorem absorption_any_sign (g a b : ℕ) (hg : 2 ≤ g)
    (ha : 2^(g + F.mantissaBits) ≤ F.magnitude a) (hb : F.magnitude b ≤ 2^(g - 2)) :
    F.roundMag (F.ticks a + F.ticks b).natAbs = F.magnitude a := by
  have hg4 : 2^g = 2^(g-2) * 4 := by
    rw [show (4 : ℕ) = 2^2 by norm_num, ← pow_add]
    congr 1
    omega
  by_cases hsign : F.signBit a = F.signBit b
  · apply F.absorption_same_sign g a b (by omega) ha _ hsign
    have e : 2^(g-1) = 2^(g-2) * 2 := by rw [← pow_succ]; congr 1; omega
    have hp : 0 < 2^(g-2) := by positivity
    omega
  · have hE := F.exponent_ge_of_large ha
    have hS := F.significand_ge_of_large ha
    have hgE : 2^g ≤ 2^(F.exponent a - 1) := Nat.pow_le_pow_right (by decide) hE
    have hBA : F.magnitude b ≤ F.magnitude a := by
      have : 2^(g-2) ≤ 2^(g + F.mantissaBits) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [F.natAbs_ticks_add_ne hsign hBA]
    obtain ⟨k, hk⟩ : ∃ k, F.exponent a - 1 = k + 1 := ⟨F.exponent a - 1 - 1, by omega⟩
    have hB : 2 * F.magnitude b ≤ 2^k := by
      have e : 2^(k+1) = 2^k * 2 := pow_succ 2 k
      rw [hk] at hgE
      omega
    have h := F.absorb_sub hS (F.significand_lt a) hB
    rw [← hk] at h
    exact h

/-! The instances. -/

def binary32 : FloatFormat := ⟨23, 8, by decide, by decide⟩
def bfloat16 : FloatFormat := ⟨7, 8, by decide, by decide⟩
def fp8_e4m3 : FloatFormat := ⟨3, 4, by decide, by decide⟩
def fp4_e2m1 : FloatFormat := ⟨1, 2, by decide, by decide⟩

/-- The exponent of the least subnormal under the bias `2^(expBits-1) - 1`: one tick is
`2^(-tickExp)` (149 for binary32, the kernel's `2^149`). -/
def tickExp : ℕ := 2^(F.expBits - 1) - 1 + F.mantissaBits - 1

/-- The finite test of a layout whose all-ones exponent field is not finite, as in
binary32 and bfloat16. The test only: what those words encode is not modelled. -/
def ieeeFinite (w : ℕ) : Prop :=
  w < 2^(1 + F.expBits + F.mantissaBits) ∧ F.exponent w < 2^F.expBits - 1
instance (w : ℕ) : Decidable (F.ieeeFinite w) := inferInstanceAs (Decidable (_ ∧ _))

def ieeeMaxMag : ℕ := (2^(F.mantissaBits + 1) - 1) * 2^(2^F.expBits - 3)
def ieeeMaxWord : ℕ := (2^F.expBits - 2) * 2^F.mantissaBits + (2^F.mantissaBits - 1)

theorem ieee_magnitude_le {w : ℕ} (h : F.ieeeFinite w) : F.magnitude w ≤ F.ieeeMaxMag := by
  have hs := F.significand_lt w
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by have := h.2; omega))

theorem ieee_max_attained :
    F.ieeeFinite F.ieeeMaxWord ∧ F.magnitude F.ieeeMaxWord = F.ieeeMaxMag := by
  have hP : 0 < 2^F.mantissaBits := by positivity
  have hQ : 4 ≤ 2^F.expBits := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) F.hexp
    simpa using this
  have hfrac : 2^F.mantissaBits - 1 < 2^F.mantissaBits := by omega
  have hdiv : F.ieeeMaxWord / 2^F.mantissaBits = 2^F.expBits - 2 := by
    unfold ieeeMaxWord
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hfrac, Nat.zero_add]
  have hmod : F.ieeeMaxWord % 2^F.mantissaBits = 2^F.mantissaBits - 1 := by
    unfold ieeeMaxWord
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hfrac]
  have hexp : F.exponent F.ieeeMaxWord = 2^F.expBits - 2 := by
    unfold exponent
    rw [hdiv, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, by omega⟩, ?_⟩
  · have h1 : (2^F.expBits - 2) * 2^F.mantissaBits =
        2^F.expBits * 2^F.mantissaBits - 2 * 2^F.mantissaBits := Nat.sub_mul _ _ _
    have h2 := Nat.mul_le_mul_right (2^F.mantissaBits) hQ
    have h3 : 2^(1 + F.expBits + F.mantissaBits) = 2 * (2^F.expBits * 2^F.mantissaBits) := by
      ring
    unfold ieeeMaxWord
    omega
  · unfold magnitude significand ieeeMaxMag
    rw [hexp, hmod, if_neg (by omega)]
    have e : 2^(F.mantissaBits + 1) = 2^F.mantissaBits * 2 := pow_succ 2 F.mantissaBits
    congr 1
    omega

/-! binary32: the bridge to the kernel's `VerificationKernel.Kernel.Binary32` definitions. -/

theorem binary32_exponent : binary32.exponent = Binary32.exponent := rfl
theorem binary32_significand : binary32.significand = Binary32.significand := rfl
theorem binary32_magnitude : binary32.magnitude = Binary32.magnitude := rfl
theorem binary32_signBit : binary32.signBit = fun w => w / 2^31 % 2 := rfl
theorem binary32_ticks : binary32.ticks = Binary32.ticks := rfl
theorem binary32_shift : binary32.shift = Binary32.shift := rfl
theorem binary32_step : binary32.step = Binary32.step := rfl
theorem binary32_roundMag : binary32.roundMag = Binary32.roundMag := rfl
theorem binary32_finite : binary32.ieeeFinite = Binary32.finite := rfl
theorem binary32_maxMag : binary32.ieeeMaxMag = (2^24 - 1) * 2^253 := by
  simp [ieeeMaxMag, binary32]
theorem binary32_tickExp : binary32.tickExp = 149 := by simp [tickExp, binary32]
theorem binary32_add? :
    binary32.add? binary32.ieeeFinite binary32.ieeeMaxMag = Binary32.add? := by
  funext a b
  rw [binary32_maxMag]
  rfl

theorem binary32_max_value :
    (binary32.ieeeMaxMag : ℚ) / 2^binary32.tickExp = (2^24 - 1) * 2^104 := by
  norm_num [ieeeMaxMag, tickExp, binary32]

/-- bfloat16 (1, 8, 7 bits): the binary32 exponent range with seven fraction bits. Its
largest finite value is `255 * 2^120 = (2 - 2^-7) * 2^127`. -/
theorem bfloat16_max_value :
    (bfloat16.ieeeMaxMag : ℚ) / 2^bfloat16.tickExp = 255 * 2^120 := by
  norm_num [ieeeMaxMag, tickExp, bfloat16]

/-- E4M3 (the OCP 8-bit E4M3 layout): no infinities, and the one pattern per sign with
every exponent and fraction bit set (`w % 2^7 = 127`) is its NaN. Every other word below
`2^8` is finite. -/
def fp8E4M3Finite (w : ℕ) : Prop := w < 2^8 ∧ w % 2^7 ≠ 2^7 - 1
instance (w : ℕ) : Decidable (fp8E4M3Finite w) := inferInstanceAs (Decidable (_ ∧ _))
def fp8E4M3MaxMag : ℕ := 14 * 2^14

theorem fp8_e4m3_magnitude_le {w : ℕ} (h : fp8E4M3Finite w) :
    fp8_e4m3.magnitude w ≤ fp8E4M3MaxMag := by
  have key : ∀ w, w < 2^8 → w % 2^7 ≠ 2^7 - 1 → fp8_e4m3.magnitude w ≤ 14 * 2^14 := by
    decide +kernel
  exact key w h.1 h.2

theorem fp8_e4m3_max_attained :
    fp8E4M3Finite 0x7e ∧ fp8_e4m3.magnitude 0x7e = fp8E4M3MaxMag := by
  decide

/-- The largest finite E4M3 value is 448 and the least subnormal is `2^-9`. -/
theorem fp8_e4m3_max_value : (fp8E4M3MaxMag : ℚ) / 2^fp8_e4m3.tickExp = 448 := by
  norm_num [fp8E4M3MaxMag, tickExp, fp8_e4m3]

/-- E2M1 (the OCP 4-bit E2M1 layout): no infinities and no NaN; every word below `2^4`
is finite. -/
def fp4E2M1Finite (w : ℕ) : Prop := w < 2^4
instance (w : ℕ) : Decidable (fp4E2M1Finite w) := inferInstanceAs (Decidable (_ < _))
def fp4E2M1MaxMag : ℕ := 3 * 2^2

theorem fp4_e2m1_magnitude_le {w : ℕ} (h : fp4E2M1Finite w) :
    fp4_e2m1.magnitude w ≤ fp4E2M1MaxMag := by
  have key : ∀ w, w < 2^4 → fp4_e2m1.magnitude w ≤ 3 * 2^2 := by decide
  exact key w h

theorem fp4_e2m1_max_attained : fp4E2M1Finite 7 ∧ fp4_e2m1.magnitude 7 = fp4E2M1MaxMag := by
  decide

/-- The largest finite E2M1 value is 6 and the least subnormal is `1/2`. -/
theorem fp4_e2m1_max_value : (fp4E2M1MaxMag : ℚ) / 2^fp4_e2m1.tickExp = 6 := by
  norm_num [fp4E2M1MaxMag, tickExp, fp4_e2m1]

/-- The generic any-sign law on E4M3 at its tie: word 32 (value 1/8 · 8 = 2^6 ticks) and
word `2^7 + 2` (2 ticks, opposite sign) sum to 62, a tie between 60 and 64 that goes to 64. -/
theorem fp8_e4m3_absorption_at_tie :
    fp8_e4m3.roundMag (fp8_e4m3.ticks 32 + fp8_e4m3.ticks (2^7 + 2)).natAbs =
      fp8_e4m3.magnitude 32 :=
  fp8_e4m3.absorption_any_sign 3 _ _ (by decide) (by decide) (by decide)

/-! The plan's half-spacing form fails wherever a subnormal 3 and an exponent field of 4
exist: just below a power of two the spacing halves. -/

theorem bfloat16_half_spacing_fails : ¬ ∀ g a b : ℕ, 1 ≤ g →
    2^(g + bfloat16.mantissaBits) ≤ bfloat16.magnitude a → bfloat16.magnitude b < 2^(g - 1) →
    bfloat16.roundMag (bfloat16.ticks a + bfloat16.ticks b).natAbs = bfloat16.magnitude a := by
  intro h
  exact absurd (h 3 (4 * 2^7) (2^15 + 3) (by decide) (by decide) (by decide)) (by decide)

theorem fp8_e4m3_half_spacing_fails : ¬ ∀ g a b : ℕ, 1 ≤ g →
    2^(g + fp8_e4m3.mantissaBits) ≤ fp8_e4m3.magnitude a → fp8_e4m3.magnitude b < 2^(g - 1) →
    fp8_e4m3.roundMag (fp8_e4m3.ticks a + fp8_e4m3.ticks b).natAbs = fp8_e4m3.magnitude a := by
  intro h
  exact absurd (h 3 (4 * 2^3) (2^7 + 3) (by decide) (by decide) (by decide)) (by decide)

end FloatFormat

namespace Binary32

/-- The plan's B3 form is false: `a = 0x02000000` (magnitude `2^26`), `b = 2^31 + 3`
(magnitude 3, opposite sign), `g = 3`. The sum `2^26 - 3` lies a binade down, where the
spacing is 4, and rounds to `2^26 - 4`. -/
theorem absorption_half_spacing_fails : ¬ ∀ g a b : ℕ, 1 ≤ g → 2^(g + 23) ≤ magnitude a →
    magnitude b < 2^(g - 1) → roundMag (ticks a + ticks b).natAbs = magnitude a := by
  intro h
  exact absurd (h 3 0x02000000 (2^31 + 3) (by decide) (by decide) (by decide)) (by decide)

theorem absorption_same_sign (g a b : ℕ) (hg : 1 ≤ g) (ha : 2 ^ (g + 23) ≤ magnitude a)
    (hb : magnitude b < 2 ^ (g - 1)) (hsign : a / 2 ^ 31 % 2 = b / 2 ^ 31 % 2) :
    roundMag (ticks a + ticks b).natAbs = magnitude a := by
  have h := FloatFormat.binary32.absorption_same_sign g a b hg
    (by rw [FloatFormat.binary32_magnitude]; exact ha)
    (by rw [FloatFormat.binary32_magnitude]; exact hb)
    (by rw [FloatFormat.binary32_signBit]; exact hsign)
  rwa [FloatFormat.binary32_roundMag, FloatFormat.binary32_ticks,
    FloatFormat.binary32_magnitude] at h

theorem absorption_any_sign (g a b : ℕ) (hg : 2 ≤ g) (ha : 2 ^ (g + 23) ≤ magnitude a)
    (hb : magnitude b ≤ 2 ^ (g - 2)) : roundMag (ticks a + ticks b).natAbs = magnitude a := by
  have h := FloatFormat.binary32.absorption_any_sign g a b hg
    (by rw [FloatFormat.binary32_magnitude]; exact ha)
    (by rw [FloatFormat.binary32_magnitude]; exact hb)
  rwa [FloatFormat.binary32_roundMag, FloatFormat.binary32_ticks,
    FloatFormat.binary32_magnitude] at h

/-- The same-sign bound is sharp: a write of exactly `2^(g-1)` is a tie, and an odd
significand rounds away. `a = 0x01000001` (magnitude `2^24 + 2`), `b = 1`, `g = 1`. -/
theorem absorption_same_sign_sharp : ¬ ∀ g a b : ℕ, 1 ≤ g → 2^(g + 23) ≤ magnitude a →
    magnitude b ≤ 2^(g - 1) → a / 2^31 % 2 = b / 2^31 % 2 →
    roundMag (ticks a + ticks b).natAbs = magnitude a := by
  intro h
  exact absurd (h 1 0x01000001 1 (by decide) (by decide) (by decide) (by decide)) (by decide)

/-- The any-sign law on each of its three branches, at the counter-case's operand `2^26`
and its neighbour `2^26 + 8`: a same-sign write; an opposite write inside the binade; and an
opposite write into the binade below, at the tie, where `2^26 - 2` goes back to `2^26` by
ties to even. -/
theorem absorption_any_sign_branches :
    roundMag (ticks 0x02000000 + ticks 2).natAbs = magnitude 0x02000000 ∧
    roundMag (ticks 0x02000001 + ticks (2^31 + 2)).natAbs = magnitude 0x02000001 ∧
    roundMag (ticks 0x02000000 + ticks (2^31 + 2)).natAbs = magnitude 0x02000000 :=
  ⟨absorption_any_sign 3 _ _ (by decide) (by decide) (by decide),
   absorption_any_sign 3 _ _ (by decide) (by decide) (by decide),
   absorption_any_sign 3 _ _ (by decide) (by decide) (by decide)⟩

/-- The same-sign law on the counter-case's pair with the signs agreed: `2^26 + 3` rounds to
`2^26`. -/
theorem absorption_same_sign_at_counter_pair :
    roundMag (ticks 0x02000000 + ticks 3).natAbs = magnitude 0x02000000 :=
  absorption_same_sign 3 _ _ (by decide) (by decide) (by decide) (by decide)

end Binary32

end VerificationKernel.Kernel

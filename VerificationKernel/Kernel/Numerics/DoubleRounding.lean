import VerificationKernel.Kernel.Numerics.FloatFormat
import VerificationKernel.Kernel.Numerics.Binary32Bridge

/-! Double rounding of one addition (Plan 3, PLAN_3R S-B3.1; lane P3F, 2026-11-22). An add of two words of a format with
`m` stored fraction bits, rounded first in a format with `M` fraction bits and then to `m`, is one correct rounding of the
exact sum whenever `2 m + 2 ≤ M` (precisions `p = m + 1`, `p' = M + 1`: `p' ≥ 2 p + 1`, the addition case of Figueroa's
innocuity bound; the plan's `p' ≥ 2 p + 2` is one bit inside it). The bound is sharp at bfloat16: a 16-bit intermediate
(`M = 2 m + 1`) fails (`double_round_sharp`). Both roundings are Plan 2's staged `FloatFormat.roundMag` (ties to even, an
unbounded exponent) on one integer grid; the first rounding is `Binary32Projection.project` through Plan 2's staged
`Binary32.project_int_eq_round`, which runs on `Binary32Rank.project_positive_cell`.

THE PROOF. Write the operands `X 2^a` and `Y 2^b` (`X, Y < 2^(m+1)`, `b ≤ a`) and `L = log2 N` of the exact sum `N`. If
`L ≤ b + M` the wide grid divides `N` and the first rounding is exact. Otherwise the small operand plus half the wide step is
at most `2^(L - m - 2)` (`two_pow_add_le`), the large operand is `S 2^(L - m)` or `S 2^(L - m + 1)` in normal form (for a sum it
cannot sit a binade down: `2^(L - m - 1)` divides it), and Plan 2's two absorption cells (`absorb_add`, `absorb_sub`) send both
the exact sum and its first rounding to that operand (`absorb_near`).

THE BOUNDARY (selector_exact.py's docstring, its items (2) and (3)). The claim is for ONE add of TWO words. A sum of three words
rounded through binary32 is not innocuous (`three_term_fails`: 1 + 2^-8 + 2^-40). Below binary32's normal range the
precision-8 rounding on binary32 ticks is not bfloat16's grid (`bfloat16_grid_off_normal`); the theorem does not meet that
region, because an inexact binary32 intermediate of two bfloat16 words is at least `2^24` ticks (`binary32_intermediate`). -/

namespace VerificationKernel.Kernel

namespace FloatFormat

variable (F : FloatFormat)

/-! ### The rounding: zero, its distance, its scaling -/

theorem roundMag_zero : F.roundMag 0 = 0 := F.roundMag_exact (dvd_zero _)

/-- `roundMag` moves its input by at most half its step. -/
theorem roundMag_near (n : ℕ) :
    2 * n ≤ 2 * F.roundMag n + F.step n ∧ 2 * F.roundMag n ≤ 2 * n + F.step n := by
  have hp := F.step_pos n
  have hdm := Nat.div_add_mod' n (F.step n)
  have hr := Nat.mod_lt n hp
  have e1 : (n / F.step n + 1) * F.step n = n / F.step n * F.step n + F.step n := by ring
  unfold roundMag
  dsimp only
  split_ifs <;> omega

theorem log2_mul_two_pow {n : ℕ} (hn : n ≠ 0) (k : ℕ) : (n * 2^k).log2 = n.log2 + k := by
  have hnk : n * 2^k ≠ 0 := Nat.mul_ne_zero hn (by positivity)
  apply le_antisymm
  · have hlt : n * 2^k < 2^(n.log2 + k + 1) :=
      calc n * 2^k < 2^(n.log2 + 1) * 2^k := Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by positivity)
        _ = 2^(n.log2 + k + 1) := by ring
    have := (Nat.log2_lt hnk).2 hlt
    omega
  · apply (Nat.le_log2 hnk).2
    calc 2^(n.log2 + k) = 2^n.log2 * 2^k := pow_add _ _ _
      _ ≤ n * 2^k := Nat.mul_le_mul_right _ (Nat.log2_self_le hn)

/-- **The rounding commutes with a power of two** (P3F-ROUND-SCALE at every format): the grid is the same at every scale. -/
theorem roundMag_scale (n k : ℕ) : F.roundMag (n * 2^k) = F.roundMag n * 2^k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [roundMag_zero]
  have hn0 : n ≠ 0 := hn.ne'
  have hlog := log2_mul_two_pow hn0 k
  have hk : 0 < 2^k := by positivity
  by_cases hm : F.mantissaBits ≤ n.log2
  · have hs : F.step (n * 2^k) = F.step n * 2^k := by
      unfold step shift
      rw [hlog, ← pow_add]
      congr 1
      omega
    have hp := F.step_pos n
    have hdm := Nat.div_add_mod' n (F.step n)
    have hr := Nat.mod_lt n hp
    have parts : n * 2^k = n / F.step n * F.step (n * 2^k) + n % F.step n * 2^k :=
      calc n * 2^k = (n / F.step n * F.step n + n % F.step n) * 2^k := by rw [hdm]
        _ = _ := by rw [hs]; ring
    have hr' : n % F.step n * 2^k < F.step (n * 2^k) := by
      rw [hs]; exact Nat.mul_lt_mul_of_pos_right hr hk
    rw [F.roundMag_of_parts parts hr', F.roundMag_of_parts (n := n) (q := n / F.step n) (r := n % F.step n) hdm.symm hr,
      hs]
    have c1 : F.step n * 2^k < 2 * (n % F.step n * 2^k) ↔ F.step n < 2 * (n % F.step n) := by
      rw [← mul_assoc]; exact Nat.mul_lt_mul_right hk
    have c2 : F.step n * 2^k = 2 * (n % F.step n * 2^k) ↔ F.step n = 2 * (n % F.step n) := by
      rw [← mul_assoc]; exact Nat.mul_left_inj hk.ne'
    simp only [c1, c2]
    split_ifs <;> ring
  · push Not at hm
    have h1 : F.roundMag n = n := F.roundMag_exact (by
      unfold step shift; rw [Nat.sub_eq_zero_of_le hm.le, pow_zero]; exact one_dvd n)
    have h2 : F.roundMag (n * 2^k) = n * 2^k := F.roundMag_exact (by
      unfold step shift; rw [hlog]
      exact Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) n)
    rw [h1, h2]

/-! ### Absorption on both sides, and the normal form -/

/-- **Both of Plan 2's absorption cells at once**: an input within a quarter step (`2^k`) of a normal-form value
`S 2^(k+2)`, on either side, rounds to it. -/
theorem absorb_near {S k n : ℕ} (hS : 2^F.mantissaBits ≤ S) (hSlt : S < 2^(F.mantissaBits + 1))
    (hlo : S * 2^(k+2) ≤ n + 2^k) (hhi : n ≤ S * 2^(k+2) + 2^k) : F.roundMag n = S * 2^(k+2) := by
  have h4 : 2^(k+2) = 4 * 2^k := by ring
  have h2 : 2^(k+1) = 2 * 2^k := by ring
  have hk : 0 < 2^k := by positivity
  rcases le_total (S * 2^(k+2)) n with h | h
  · obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le h
    exact F.absorb_add hS hSlt (by omega)
  · obtain ⟨B, hB⟩ := Nat.exists_eq_add_of_le h
    have e : n = S * 2^(k+2) - B := by omega
    rw [e]
    exact F.absorb_sub (k := k + 1) hS hSlt (by omega)

/-- A value `X 2^a` of at most `m + 1` significant bits in the binade `[2^L, 2^(L+1))`, `m ≤ L`, is `S 2^(L-m)` with
`2^m ≤ S < 2^(m+1)`. -/
theorem normal_form {m X a L : ℕ} (hX : X < 2^(m+1)) (hm : m ≤ L) (hlo : 2^L ≤ X * 2^a)
    (hhi : X * 2^a < 2^(L+1)) : ∃ S, X * 2^a = S * 2^(L-m) ∧ 2^m ≤ S ∧ S < 2^(m+1) := by
  have ha : L - m ≤ a := by
    by_contra h
    have hlt : X * 2^a < 2^L :=
      calc X * 2^a < 2^(m+1) * 2^a := Nat.mul_lt_mul_of_pos_right hX (by positivity)
        _ = 2^(m+1+a) := by rw [← pow_add]
        _ ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have e : X * 2^a = X * 2^(a - (L-m)) * 2^(L-m) := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ha]
  refine ⟨X * 2^(a - (L-m)), e, ?_, ?_⟩
  · have h : 2^m * 2^(L-m) ≤ X * 2^(a - (L-m)) * 2^(L-m) := by
      rw [← pow_add, Nat.add_sub_cancel' hm, ← e]; exact hlo
    exact Nat.le_of_mul_le_mul_right h (by positivity)
  · have h : X * 2^(a - (L-m)) * 2^(L-m) < 2^(m+1) * 2^(L-m) := by
      rw [← e, ← pow_add, show m + 1 + (L - m) = L + 1 by omega]; exact hhi
    exact (Nat.mul_lt_mul_right (by positivity)).1 h

theorem two_pow_add_le (b p q : ℕ) : 2^(b+p) + 2^(b+q) ≤ 2^(b+p+q) + 2^b := by
  have h1 : 1 ≤ 2^p := Nat.one_le_two_pow
  have h2 : 1 ≤ 2^q := Nat.one_le_two_pow
  have h : 2^p + 2^q ≤ 2^p * 2^q + 1 := by nlinarith
  calc 2^(b+p) + 2^(b+q) = 2^b * (2^p + 2^q) := by ring
    _ ≤ 2^b * (2^p * 2^q + 1) := Nat.mul_le_mul_left _ h
    _ = 2^(b+p+q) + 2^b := by ring

/-! ### Double rounding of one addition -/

/-- The core of the sum, the operand `Y 2^b` carrying the smaller exponent. -/
theorem double_round_add_le (G : FloatFormat) (hM : 2 * F.mantissaBits + 2 ≤ G.mantissaBits)
    {X Y a b : ℕ} (hX : X < 2^(F.mantissaBits + 1)) (hY : Y < 2^(F.mantissaBits + 1)) (hba : b ≤ a) :
    F.roundMag (G.roundMag (X * 2^a + Y * 2^b)) = F.roundMag (X * 2^a + Y * 2^b) := by
  obtain ⟨N, hN⟩ : ∃ N, X * 2^a + Y * 2^b = N := ⟨_, rfl⟩
  rw [hN]
  have hbN : 2^b ∣ N := hN ▸ dvd_add (Dvd.dvd.mul_left (pow_dvd_pow 2 hba) X) (dvd_mul_left _ _)
  by_cases hex : N.log2 ≤ b + G.mantissaBits
  · rw [G.roundMag_exact ((pow_dvd_pow 2 (by unfold shift; omega)).trans hbN)]
  push Not at hex
  obtain ⟨j, hj⟩ : ∃ j, N.log2 = b + G.mantissaBits + 1 + j := ⟨N.log2 - (b + G.mantissaBits + 1), by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, G.mantissaBits = 2 * F.mantissaBits + 2 + d :=
    ⟨G.mantissaBits - (2 * F.mantissaBits + 2), by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, k = b + j + F.mantissaBits + 1 + d := ⟨_, rfl⟩
  have hLk : N.log2 = k + F.mantissaBits + 2 := by omega
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [Nat.log2_zero] at hj
    omega
  have hlo : 2^(k + F.mantissaBits + 2) ≤ N := by rw [← hLk]; exact Nat.log2_self_le hN0
  have hhi : N < 2^(k + F.mantissaBits + 2 + 1) := by rw [← hLk]; exact Nat.lt_log2_self
  have hstep : G.step N = 2 * 2^(b+j) := by
    unfold step shift
    rw [hj, show b + G.mantissaBits + 1 + j - G.mantissaBits = b + j + 1 by omega, pow_succ]
    ring
  have hnear := G.roundMag_near N
  rw [hstep] at hnear
  have hy : Y * 2^b + 2^(b+j) ≤ 2^k := by
    have h1 : Y * 2^b + 2^b ≤ 2^(b + (F.mantissaBits + 1)) :=
      calc Y * 2^b + 2^b = (Y + 1) * 2^b := by ring
        _ ≤ 2^(F.mantissaBits + 1) * 2^b := Nat.mul_le_mul_right _ hY
        _ = 2^(b + (F.mantissaBits + 1)) := by ring
    have h2 := two_pow_add_le b (F.mantissaBits + 1) j
    have h3 : 2^(b + (F.mantissaBits + 1) + j) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hbj : 1 ≤ 2^(b+j) := Nat.one_le_two_pow
  -- The large operand sits in the binade of the sum: two to the (k+1) divides it otherwise.
  have hxL : 2^(k + F.mantissaBits + 2) ≤ X * 2^a := by
    by_contra hlt
    push Not at hlt
    have h2k : 2^(k + F.mantissaBits + 2) = 2 * 2^(k + F.mantissaBits + 1) := by ring
    have hkle : 2^k ≤ 2^(k + F.mantissaBits + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hka : k + 1 ≤ a := by
      by_contra hak
      push Not at hak
      have h1 : X * 2^a < 2^(k + F.mantissaBits + 1) :=
        calc X * 2^a < 2^(F.mantissaBits + 1) * 2^a := Nat.mul_lt_mul_of_pos_right hX (by positivity)
          _ = 2^(F.mantissaBits + 1 + a) := by rw [← pow_add]
          _ ≤ 2^(k + F.mantissaBits + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have e : X * 2^a = X * 2^(a - (k+1)) * 2^(k+1) := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hka]
    have h5 : 2^(F.mantissaBits + 1) * 2^(k+1) = 2^(k + F.mantissaBits + 2) := by
      rw [← pow_add]; congr 1; omega
    have hJ : X * 2^(a - (k+1)) < 2^(F.mantissaBits + 1) := by
      apply (Nat.mul_lt_mul_right (by positivity : 0 < 2^(k+1))).1
      rw [← e, h5]; exact hlt
    have h4 : (X * 2^(a - (k+1)) + 1) * 2^(k+1) ≤ 2^(F.mantissaBits + 1) * 2^(k+1) :=
      Nat.mul_le_mul_right _ hJ
    rw [add_mul, one_mul, ← e, h5] at h4
    have h6 : 2^(k+1) = 2 * 2^k := by ring
    omega
  obtain ⟨S, hS, hS1, hS2⟩ := normal_form hX (by omega : F.mantissaBits ≤ k + F.mantissaBits + 2) hxL
    (by omega : X * 2^a < 2^(k + F.mantissaBits + 2 + 1))
  rw [show k + F.mantissaBits + 2 - F.mantissaBits = k + 2 by omega] at hS
  rw [F.absorb_near (k := k) hS1 hS2 (n := G.roundMag N) (by omega) (by omega),
    F.absorb_near (k := k) hS1 hS2 (n := N) (by omega) (by omega)]

/-- The core of the difference, the subtrahend `Y 2^b` carrying the smaller exponent. -/
theorem double_round_sub_le (G : FloatFormat) (hM : 2 * F.mantissaBits + 2 ≤ G.mantissaBits)
    {X Y a b : ℕ} (hX : X < 2^(F.mantissaBits + 1)) (hY : Y < 2^(F.mantissaBits + 1)) (hba : b ≤ a)
    (hle : Y * 2^b ≤ X * 2^a) :
    F.roundMag (G.roundMag (X * 2^a - Y * 2^b)) = F.roundMag (X * 2^a - Y * 2^b) := by
  obtain ⟨N, hN⟩ : ∃ N, X * 2^a - Y * 2^b = N := ⟨_, rfl⟩
  rw [hN]
  have hbN : 2^b ∣ N := hN ▸ Nat.dvd_sub (Dvd.dvd.mul_left (pow_dvd_pow 2 hba) X) (dvd_mul_left _ _)
  by_cases hex : N.log2 ≤ b + G.mantissaBits
  · rw [G.roundMag_exact ((pow_dvd_pow 2 (by unfold shift; omega)).trans hbN)]
  push Not at hex
  obtain ⟨j, hj⟩ : ∃ j, N.log2 = b + G.mantissaBits + 1 + j := ⟨N.log2 - (b + G.mantissaBits + 1), by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, G.mantissaBits = 2 * F.mantissaBits + 2 + d :=
    ⟨G.mantissaBits - (2 * F.mantissaBits + 2), by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, k = b + j + F.mantissaBits + 1 + d := ⟨_, rfl⟩
  have hLk : N.log2 = k + F.mantissaBits + 2 := by omega
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [Nat.log2_zero] at hj
    omega
  have hlo : 2^(k + F.mantissaBits + 2) ≤ N := by rw [← hLk]; exact Nat.log2_self_le hN0
  have hhi : N < 2^(k + F.mantissaBits + 2 + 1) := by rw [← hLk]; exact Nat.lt_log2_self
  have hstep : G.step N = 2 * 2^(b+j) := by
    unfold step shift
    rw [hj, show b + G.mantissaBits + 1 + j - G.mantissaBits = b + j + 1 by omega, pow_succ]
    ring
  have hnear := G.roundMag_near N
  rw [hstep] at hnear
  have hy : Y * 2^b + 2^(b+j) ≤ 2^k := by
    have h1 : Y * 2^b + 2^b ≤ 2^(b + (F.mantissaBits + 1)) :=
      calc Y * 2^b + 2^b = (Y + 1) * 2^b := by ring
        _ ≤ 2^(F.mantissaBits + 1) * 2^b := Nat.mul_le_mul_right _ hY
        _ = 2^(b + (F.mantissaBits + 1)) := by ring
    have h2 := two_pow_add_le b (F.mantissaBits + 1) j
    have h3 : 2^(b + (F.mantissaBits + 1) + j) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hbj : 1 ≤ 2^(b+j) := Nat.one_le_two_pow
  have hxN : X * 2^a = N + Y * 2^b := by omega
  by_cases hx2 : X * 2^a < 2^(k + F.mantissaBits + 2 + 1)
  · obtain ⟨S, hS, hS1, hS2⟩ := normal_form hX (by omega : F.mantissaBits ≤ k + F.mantissaBits + 2)
      (by omega : 2^(k + F.mantissaBits + 2) ≤ X * 2^a) hx2
    rw [show k + F.mantissaBits + 2 - F.mantissaBits = k + 2 by omega] at hS
    rw [F.absorb_near (k := k) hS1 hS2 (n := G.roundMag N) (by omega) (by omega),
      F.absorb_near (k := k) hS1 hS2 (n := N) (by omega) (by omega)]
  · push Not at hx2
    -- the large operand is the power of two above the sum's binade: a quarter of its step is 2^(k+1)
    have h3 : 2^(k + F.mantissaBits + 2 + 1 + 1) = 2 * 2^(k + F.mantissaBits + 2 + 1) := by ring
    have hkle : 2^k ≤ 2^(k + F.mantissaBits + 2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨S, hS, hS1, hS2⟩ := normal_form hX (by omega : F.mantissaBits ≤ k + F.mantissaBits + 2 + 1) hx2
      (by omega)
    rw [show k + F.mantissaBits + 2 + 1 - F.mantissaBits = k + 1 + 2 by omega] at hS
    have hk1 : 2^(k+1) = 2 * 2^k := by ring
    rw [F.absorb_near (k := k + 1) hS1 hS2 (n := G.roundMag N) (by omega) (by omega),
      F.absorb_near (k := k + 1) hS1 hS2 (n := N) (by omega) (by omega)]

/-- **Double rounding of a sum is innocuous at `2 m + 2 ≤ M`** (P3F-DOUBLE-ROUND-ADD): two values of at most `m + 1`
significant bits, their exact sum rounded to `M` fraction bits and then to `m`, give the sum's one rounding to `m`. -/
theorem double_round_add (G : FloatFormat) (hM : 2 * F.mantissaBits + 2 ≤ G.mantissaBits)
    {X Y a b : ℕ} (hX : X < 2^(F.mantissaBits + 1)) (hY : Y < 2^(F.mantissaBits + 1)) :
    F.roundMag (G.roundMag (X * 2^a + Y * 2^b)) = F.roundMag (X * 2^a + Y * 2^b) := by
  rcases le_total b a with h | h
  · exact F.double_round_add_le G hM hX hY h
  · rw [add_comm]
    exact F.double_round_add_le G hM hY hX h

/-- **Double rounding of a difference is innocuous at `2 m + 2 ≤ M`** (P3F-DOUBLE-ROUND-SUB). Where the minuend carries the
smaller exponent the difference is on the wide grid and the first rounding is exact. -/
theorem double_round_sub (G : FloatFormat) (hM : 2 * F.mantissaBits + 2 ≤ G.mantissaBits)
    {X Y a b : ℕ} (hX : X < 2^(F.mantissaBits + 1)) (hY : Y < 2^(F.mantissaBits + 1))
    (hle : Y * 2^b ≤ X * 2^a) :
    F.roundMag (G.roundMag (X * 2^a - Y * 2^b)) = F.roundMag (X * 2^a - Y * 2^b) := by
  rcases le_total b a with h | h
  · exact F.double_round_sub_le G hM hX hY h hle
  · have h2a : 2^a ∣ X * 2^a - Y * 2^b :=
      Nat.dvd_sub (dvd_mul_left _ _) (Dvd.dvd.mul_left (pow_dvd_pow 2 h) Y)
    have hlt : X * 2^a - Y * 2^b < 2^(F.mantissaBits + 1 + a) :=
      lt_of_le_of_lt (Nat.sub_le _ _) (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right hX (by positivity))
    have hlog : (X * 2^a - Y * 2^b).log2 ≤ a + G.mantissaBits := by
      rcases Nat.eq_zero_or_pos (X * 2^a - Y * 2^b) with h0 | h0
      · rw [h0, Nat.log2_zero]; omega
      · have := (Nat.log2_lt h0.ne').2 hlt
        omega
    rw [G.roundMag_exact ((pow_dvd_pow 2 (by unfold shift; omega)).trans h2a)]

/-- **One add of two words, rounded through a wider format, is one correct rounding** (the word form): for words `a`, `b`
of `F`, the exact sum in ticks, read on a grid `2^k` times finer (the wider format's ticks), rounded by `G` and then by
`F`, is `F`'s own rounding of the sum, scaled. -/
theorem double_round_words (G : FloatFormat) (hM : 2 * F.mantissaBits + 2 ≤ G.mantissaBits) (k a b : ℕ) :
    F.roundMag (G.roundMag ((F.ticks a + F.ticks b).natAbs * 2^k)) =
      F.roundMag (F.ticks a + F.ticks b).natAbs * 2^k := by
  rw [← F.roundMag_scale]
  have rep : ∀ w, F.magnitude w * 2^k = F.significand w * 2^(F.exponent w - 1 + k) := fun w => by
    unfold magnitude; rw [mul_assoc, ← pow_add]
  have hs := F.significand_lt
  by_cases hsign : F.signBit a = F.signBit b
  · rw [F.natAbs_ticks_add_same hsign, add_mul, rep a, rep b]
    exact F.double_round_add G hM (hs a) (hs b)
  · rcases le_total (F.magnitude b) (F.magnitude a) with hle | hle
    · rw [F.natAbs_ticks_add_ne hsign hle, Nat.sub_mul, rep a, rep b]
      exact F.double_round_sub G hM (hs a) (hs b) (by rw [← rep a, ← rep b]; exact Nat.mul_le_mul_right _ hle)
    · rw [add_comm (F.ticks a), F.natAbs_ticks_add_ne (Ne.symm hsign) hle, Nat.sub_mul, rep a, rep b]
      exact F.double_round_sub G hM (hs b) (hs a) (by rw [← rep a, ← rep b]; exact Nat.mul_le_mul_right _ hle)

/-! ### bfloat16 through binary32 -/

theorem bfloat16_tickExp : bfloat16.tickExp = 133 := by simp [tickExp, bfloat16]

/-- **The served bfloat16 add is one rounding** (P3F-DOUBLE-ROUND-BF16-IN-BINARY32, S-B3.1): two bfloat16 words, their exact
sum in binary32 ticks (`2^16` per bfloat16 tick: `binary32_tickExp` 149, `bfloat16_tickExp` 133) rounded by binary32 and
then to bfloat16's eight bits, give bfloat16's own rounding of the sum (`FloatFormat.add?`'s value at `bfloat16`), in
binary32 ticks. -/
theorem bfloat16_add_through_binary32 (a b : ℕ) :
    bfloat16.roundMag (Binary32.roundMag ((bfloat16.ticks a + bfloat16.ticks b).natAbs * 2^16)) =
      bfloat16.roundMag (bfloat16.ticks a + bfloat16.ticks b).natAbs * 2^16 := by
  rw [← binary32_roundMag]
  exact bfloat16.double_round_words binary32 (by decide) 16 a b

/-- The first rounding is the kernel's real projection (`Binary32Projection.project`, through Plan 2's staged
`Binary32.project_int_eq_round`, whose cell rule is `Binary32Rank.project_positive_cell`): the binary32 intermediate of the
exact real sum of two bfloat16 words is the signed `Binary32.roundMag` of the sum's binary32 ticks, wherever it is finite. -/
theorem bfloat16_sum_project (a b : ℕ)
    (h : Binary32.roundMag ((bfloat16.ticks a + bfloat16.ticks b).natAbs * 2^16) ≤ (2^24-1)*2^253) :
    Binary32.project ((bfloat16.ticks a : ℝ) / 2^133 + (bfloat16.ticks b : ℝ) / 2^133) =
      ((Binary32.signedMagnitude (decide (bfloat16.ticks a + bfloat16.ticks b < 0))
        (Binary32.roundMag ((bfloat16.ticks a + bfloat16.ticks b).natAbs * 2^16)) : ℤ) : ℝ) / 2^149 := by
  have e : (bfloat16.ticks a : ℝ) / 2^133 + (bfloat16.ticks b : ℝ) / 2^133 =
      (((bfloat16.ticks a + bfloat16.ticks b) * 2^16 : ℤ) : ℝ) / 2^149 := by
    push_cast; ring
  have hz : ((bfloat16.ticks a + bfloat16.ticks b) * 2^16).natAbs =
      (bfloat16.ticks a + bfloat16.ticks b).natAbs * 2^16 := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
  have hs : decide ((bfloat16.ticks a + bfloat16.ticks b) * 2^16 < 0) =
      decide (bfloat16.ticks a + bfloat16.ticks b < 0) := by
    apply decide_eq_decide.mpr
    constructor <;> intro hlt <;> nlinarith
  rw [e, Binary32.project_int_eq_round _ (by rw [hz]; exact h), hz, hs]

/-- The binary32 intermediate of a bfloat16 sum is either the exact sum (below `2^24` ticks every integer is a binary32
value) or at least `2^24` ticks: an inexact intermediate is in binary32's normal range. -/
theorem binary32_intermediate (n : ℕ) :
    Binary32.roundMag (n * 2^16) = n * 2^16 ∨ 2^24 ≤ Binary32.roundMag (n * 2^16) := by
  by_cases h : n * 2^16 < 2^24
  · left
    exact Binary32.roundMag_exact (by unfold Binary32.step; rw [Binary32.shift_eq_zero h]; exact one_dvd _)
  · right
    push Not at h
    have hn0 : n * 2^16 ≠ 0 := by
      intro h0; rw [h0] at h; norm_num at h
    have hL : 24 ≤ (n * 2^16).log2 := (Nat.le_log2 hn0).2 h
    have hq : 2^23 ≤ n * 2^16 / Binary32.step (n * 2^16) := Binary32.le_div_step (le_trans (by norm_num) h)
    have hs : 2^1 ≤ Binary32.step (n * 2^16) :=
      Nat.pow_le_pow_right (by norm_num) (by unfold Binary32.shift; omega)
    have hm := Nat.mul_le_mul hq hs
    have e : (2:ℕ)^23 * 2^1 = 2^24 := by norm_num
    rw [e] at hm
    exact le_trans hm (Binary32.roundMag_ge (n * 2^16))

/-- In binary32's normal range (`2^23` ticks and above) bfloat16's step on binary32 ticks is a whole number of bfloat16
ticks: `bfloat16.roundMag` there chooses between bfloat16 values. -/
theorem bfloat16_step_dvd_of_normal {n : ℕ} (h : 2^23 ≤ n) : 2^16 ∣ bfloat16.step n := by
  have hn0 : n ≠ 0 := by
    intro h0; rw [h0] at h; norm_num at h
  have := (Nat.le_log2 hn0).2 h
  exact pow_dvd_pow 2 (show 16 ≤ n.log2 - 7 by omega)

/-- A closed instance (class object: the real formats) of `double_round_add` at the sharp counter-case's pair: through
binary32 the pair is innocuous. -/
theorem double_round_at_sharp_pair :
    bfloat16.roundMag (binary32.roundMag (129 * 2^9 + 255 * 2^0)) = bfloat16.roundMag (129 * 2^9 + 255 * 2^0) :=
  bfloat16.double_round_add binary32 (by decide) (by decide) (by decide)

/-! ### Where it stops (the planted cases that must fail) -/

/-- **The bound is sharp at bfloat16** (P3F-DOUBLE-ROUND-SHARP): a 16-bit intermediate (`M = 15 = 2 m + 1`) is not
innocuous. `129 · 2^9 + 255` rounds to `66304` at 16 bits (a tie, to even), a bfloat16 midpoint, which goes up to `66560`;
the exact sum rounds to `66048`. -/
theorem double_round_sharp : ¬ ∀ X Y a b : ℕ, X < 2^8 → Y < 2^8 →
    bfloat16.roundMag ((⟨15, 8, by decide, by decide⟩ : FloatFormat).roundMag (X * 2^a + Y * 2^b)) =
      bfloat16.roundMag (X * 2^a + Y * 2^b) := fun h =>
  absurd (h 129 255 9 0 (by decide) (by decide)) (by decide)

/-- PLAN_3R c5's MUST-FAIL in Lean (P3F-DOUBLE-ROUND-12BIT-FAILS): a 12-bit intermediate disagrees. `128 · 2^6 - 17` goes to
`8176` at 12 bits and then up to `8192`; the exact difference rounds to `8160`. -/
theorem double_round_twelve_bits_fails : ¬ ∀ X Y a b : ℕ, X < 2^8 → Y < 2^8 → Y * 2^b ≤ X * 2^a →
    bfloat16.roundMag ((⟨11, 8, by decide, by decide⟩ : FloatFormat).roundMag (X * 2^a - Y * 2^b)) =
      bfloat16.roundMag (X * 2^a - Y * 2^b) := fun h =>
  absurd (h 128 17 6 0 (by decide) (by decide) (by decide)) (by decide)

/-- **Not for a sum of three words** (P3F-THREE-TERM-FAILS; selector_exact's item (2)): `1 + 2^-8 + 2^-40` in binary32 ticks,
added in binary32 in order and then rounded to bfloat16, lands on the bfloat16 midpoint `1 + 2^-8` and goes to `1` by ties
to even; the exact sum rounds to `1 + 2^-7`. -/
theorem three_term_fails :
    bfloat16.roundMag (Binary32.roundMag (Binary32.roundMag (2^149 + 2^141) + 2^109)) ≠
      bfloat16.roundMag (2^149 + 2^141 + 2^109) := by decide

/-- **Off binary32's normal range the precision-8 rounding on binary32 ticks is not bfloat16's grid** (selector_exact's item
(3), its planted `129 · 2^-137`): it keeps `129 · 2^12` ticks, which is not a whole number of bfloat16 ticks (bfloat16 has
`2^-130` there). -/
theorem bfloat16_grid_off_normal : bfloat16.roundMag (129 * 2^12) = 129 * 2^12 ∧ ¬ 2^16 ∣ 129 * 2^12 := by decide

end FloatFormat

/-! ### The collided statements (plan3f/statements.json), each proved by the theorem above. The rounding is written out
there as `R p n` over `Nat.log2` (the 2.11.3 build has no `FloatFormat`); it is `FloatFormat.roundMag` at `p` fraction bits by
definition. -/

/-- P3F-DOUBLE-ROUND-ADD -/
theorem FloatFormat.double_round_add_expanded (m M X Y a b : ℕ) (hm : 0 < m) (hM : 2 * m + 2 ≤ M) (hX : X < 2 ^ (m + 1)) (hY : Y < 2 ^ (m + 1)) : let R : ℕ → ℕ → ℕ := fun p n => (if 2 ^ (n.log2 - p) < 2 * (n % 2 ^ (n.log2 - p)) ∨ (2 ^ (n.log2 - p) = 2 * (n % 2 ^ (n.log2 - p)) ∧ n / 2 ^ (n.log2 - p) % 2 = 1) then n / 2 ^ (n.log2 - p) + 1 else n / 2 ^ (n.log2 - p)) * 2 ^ (n.log2 - p); R m (R M (X * 2 ^ a + Y * 2 ^ b)) = R m (X * 2 ^ a + Y * 2 ^ b) := by
  intro R
  exact FloatFormat.double_round_add ⟨m, 2, hm, by decide⟩ ⟨M, 2, by omega, by decide⟩ hM hX hY

/-- P3F-DOUBLE-ROUND-SUB -/
theorem FloatFormat.double_round_sub_expanded (m M X Y a b : ℕ) (hm : 0 < m) (hM : 2 * m + 2 ≤ M) (hX : X < 2 ^ (m + 1)) (hY : Y < 2 ^ (m + 1)) (h : Y * 2 ^ b ≤ X * 2 ^ a) : let R : ℕ → ℕ → ℕ := fun p n => (if 2 ^ (n.log2 - p) < 2 * (n % 2 ^ (n.log2 - p)) ∨ (2 ^ (n.log2 - p) = 2 * (n % 2 ^ (n.log2 - p)) ∧ n / 2 ^ (n.log2 - p) % 2 = 1) then n / 2 ^ (n.log2 - p) + 1 else n / 2 ^ (n.log2 - p)) * 2 ^ (n.log2 - p); R m (R M (X * 2 ^ a - Y * 2 ^ b)) = R m (X * 2 ^ a - Y * 2 ^ b) := by
  intro R
  exact FloatFormat.double_round_sub ⟨m, 2, hm, by decide⟩ ⟨M, 2, by omega, by decide⟩ hM hX hY h

/-- P3F-DOUBLE-ROUND-BF16-IN-BINARY32 -/
theorem FloatFormat.binary32_bfloat16_rounding_expanded (X Y a b : ℕ) (hX : X < 2 ^ 8) (hY : Y < 2 ^ 8) : (fun n : ℕ => (if 2 ^ (n.log2 - 7) < 2 * (n % 2 ^ (n.log2 - 7)) ∨ (2 ^ (n.log2 - 7) = 2 * (n % 2 ^ (n.log2 - 7)) ∧ n / 2 ^ (n.log2 - 7) % 2 = 1) then n / 2 ^ (n.log2 - 7) + 1 else n / 2 ^ (n.log2 - 7)) * 2 ^ (n.log2 - 7)) (VerificationKernel.Kernel.Binary32.roundMag (X * 2 ^ a + Y * 2 ^ b)) = (fun n : ℕ => (if 2 ^ (n.log2 - 7) < 2 * (n % 2 ^ (n.log2 - 7)) ∨ (2 ^ (n.log2 - 7) = 2 * (n % 2 ^ (n.log2 - 7)) ∧ n / 2 ^ (n.log2 - 7) % 2 = 1) then n / 2 ^ (n.log2 - 7) + 1 else n / 2 ^ (n.log2 - 7)) * 2 ^ (n.log2 - 7)) (X * 2 ^ a + Y * 2 ^ b) := 
  FloatFormat.double_round_add FloatFormat.bfloat16 FloatFormat.binary32 (by decide) hX hY

/-- P3F-ROUND-SCALE -/
theorem FloatFormat.binary32_roundMag_scale (n k : ℕ) : VerificationKernel.Kernel.Binary32.roundMag (n * 2 ^ k) = VerificationKernel.Kernel.Binary32.roundMag n * 2 ^ k := 
  FloatFormat.binary32.roundMag_scale n k

/-- P3F-DOUBLE-ROUND-SHARP -/
example : ¬ ∀ X Y a b : ℕ, X < 2 ^ 8 → Y < 2 ^ 8 → (fun n : ℕ => (if 2 ^ (n.log2 - 7) < 2 * (n % 2 ^ (n.log2 - 7)) ∨ (2 ^ (n.log2 - 7) = 2 * (n % 2 ^ (n.log2 - 7)) ∧ n / 2 ^ (n.log2 - 7) % 2 = 1) then n / 2 ^ (n.log2 - 7) + 1 else n / 2 ^ (n.log2 - 7)) * 2 ^ (n.log2 - 7)) ((fun n : ℕ => (if 2 ^ (n.log2 - 15) < 2 * (n % 2 ^ (n.log2 - 15)) ∨ (2 ^ (n.log2 - 15) = 2 * (n % 2 ^ (n.log2 - 15)) ∧ n / 2 ^ (n.log2 - 15) % 2 = 1) then n / 2 ^ (n.log2 - 15) + 1 else n / 2 ^ (n.log2 - 15)) * 2 ^ (n.log2 - 15)) (X * 2 ^ a + Y * 2 ^ b)) = (fun n : ℕ => (if 2 ^ (n.log2 - 7) < 2 * (n % 2 ^ (n.log2 - 7)) ∨ (2 ^ (n.log2 - 7) = 2 * (n % 2 ^ (n.log2 - 7)) ∧ n / 2 ^ (n.log2 - 7) % 2 = 1) then n / 2 ^ (n.log2 - 7) + 1 else n / 2 ^ (n.log2 - 7)) * 2 ^ (n.log2 - 7)) (X * 2 ^ a + Y * 2 ^ b) := fun h =>
  absurd (h 129 255 9 0 (by decide) (by decide)) (by decide)

/-- P3F-DOUBLE-ROUND-12BIT-FAILS -/
example : ¬ ∀ X Y a b : ℕ, X < 2 ^ 8 → Y < 2 ^ 8 → Y * 2 ^ b ≤ X * 2 ^ a → (fun n : ℕ => (if 2 ^ (n.log2 - 7) < 2 * (n % 2 ^ (n.log2 - 7)) ∨ (2 ^ (n.log2 - 7) = 2 * (n % 2 ^ (n.log2 - 7)) ∧ n / 2 ^ (n.log2 - 7) % 2 = 1) then n / 2 ^ (n.log2 - 7) + 1 else n / 2 ^ (n.log2 - 7)) * 2 ^ (n.log2 - 7)) ((fun n : ℕ => (if 2 ^ (n.log2 - 11) < 2 * (n % 2 ^ (n.log2 - 11)) ∨ (2 ^ (n.log2 - 11) = 2 * (n % 2 ^ (n.log2 - 11)) ∧ n / 2 ^ (n.log2 - 11) % 2 = 1) then n / 2 ^ (n.log2 - 11) + 1 else n / 2 ^ (n.log2 - 11)) * 2 ^ (n.log2 - 11)) (X * 2 ^ a - Y * 2 ^ b)) = (fun n : ℕ => (if 2 ^ (n.log2 - 7) < 2 * (n % 2 ^ (n.log2 - 7)) ∨ (2 ^ (n.log2 - 7) = 2 * (n % 2 ^ (n.log2 - 7)) ∧ n / 2 ^ (n.log2 - 7) % 2 = 1) then n / 2 ^ (n.log2 - 7) + 1 else n / 2 ^ (n.log2 - 7)) * 2 ^ (n.log2 - 7)) (X * 2 ^ a - Y * 2 ^ b) := fun h =>
  absurd (h 128 17 6 0 (by decide) (by decide) (by decide)) (by decide)

/-- P3F-THREE-TERM-FAILS -/
example : (fun n : ℕ => (if 2 ^ (n.log2 - 7) < 2 * (n % 2 ^ (n.log2 - 7)) ∨ (2 ^ (n.log2 - 7) = 2 * (n % 2 ^ (n.log2 - 7)) ∧ n / 2 ^ (n.log2 - 7) % 2 = 1) then n / 2 ^ (n.log2 - 7) + 1 else n / 2 ^ (n.log2 - 7)) * 2 ^ (n.log2 - 7)) (VerificationKernel.Kernel.Binary32.roundMag (VerificationKernel.Kernel.Binary32.roundMag (2 ^ 149 + 2 ^ 141) + 2 ^ 109)) ≠ (fun n : ℕ => (if 2 ^ (n.log2 - 7) < 2 * (n % 2 ^ (n.log2 - 7)) ∨ (2 ^ (n.log2 - 7) = 2 * (n % 2 ^ (n.log2 - 7)) ∧ n / 2 ^ (n.log2 - 7) % 2 = 1) then n / 2 ^ (n.log2 - 7) + 1 else n / 2 ^ (n.log2 - 7)) * 2 ^ (n.log2 - 7)) (2 ^ 149 + 2 ^ 141 + 2 ^ 109) := 
  Nat.ne_of_beq_eq_false rfl


#print axioms FloatFormat.roundMag_zero
#print axioms FloatFormat.roundMag_near
#print axioms FloatFormat.log2_mul_two_pow
#print axioms FloatFormat.roundMag_scale
#print axioms FloatFormat.absorb_near
#print axioms FloatFormat.normal_form
#print axioms FloatFormat.two_pow_add_le
#print axioms FloatFormat.double_round_add_le
#print axioms FloatFormat.double_round_sub_le
#print axioms FloatFormat.double_round_add
#print axioms FloatFormat.double_round_sub
#print axioms FloatFormat.double_round_words
#print axioms FloatFormat.bfloat16_tickExp
#print axioms FloatFormat.bfloat16_add_through_binary32
#print axioms FloatFormat.bfloat16_sum_project
#print axioms FloatFormat.binary32_intermediate
#print axioms FloatFormat.bfloat16_step_dvd_of_normal
#print axioms FloatFormat.double_round_at_sharp_pair
#print axioms FloatFormat.double_round_sharp
#print axioms FloatFormat.double_round_twelve_bits_fails
#print axioms FloatFormat.three_term_fails
#print axioms FloatFormat.bfloat16_grid_off_normal

end VerificationKernel.Kernel

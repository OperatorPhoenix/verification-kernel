import VerificationKernel.Kernel.Numerics.Binary32Rank

/-! The two binary32 additions are one operation. `add?` rounds the exact
integer sum with `roundMag`; `project` takes the nearest finite word with an
even low bit at a tie. Every successful pair agrees, subnormal sums, a tie
carried into the next binade and the largest finite magnitude included. -/
namespace VerificationKernel.Kernel.Binary32

/-- The unsigned code of the finite word at or just below a magnitude on the
rounding grid of that magnitude. Its successor is the word just above. -/
def lowCode (n : ℕ) : ℕ := shift n * 2^23 + n / step n

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

/-- A code's magnitude read from its exponent field and its low 23 bits. -/
theorem magnitude_code {e m : ℕ} (he : e < 256) (hm : m < 2^23) :
    magnitude (e * 2^23 + m) = ((if e = 0 then 0 else 2^23) + m) * 2^(e-1) := by
  have hx : exponent (e * 2^23 + m) = e := by
    unfold exponent
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hm,
      Nat.zero_add, Nat.mod_eq_of_lt he]
  have hy : (e * 2^23 + m) % 2^23 = m := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  unfold magnitude significand
  rw [hx, hy]

/-- Every integer below the second binade is its own magnitude. -/
theorem magnitude_small {k : ℕ} (hk : k < 2^24) : magnitude k = k := by
  by_cases hs : k < 2^23
  · have h := magnitude_code (e := 0) (m := k) (by norm_num) hs
    simpa using h
  · have h := magnitude_code (e := 1) (m := k - 2^23) (by norm_num) (by omega)
    rw [show 1 * 2^23 + (k - 2^23) = k by omega] at h
    rw [h]
    simp only [one_ne_zero, if_false, Nat.sub_self, pow_zero, Nat.mul_one]
    omega

theorem shift_eq_zero {n : ℕ} (h : n < 2^24) : shift n = 0 := by
  unfold shift
  by_cases hn : n = 0
  · subst hn; rfl
  · have := (Nat.log2_lt hn).2 h
    omega

/-- The rounding quotient has at most 24 bits, and at least 24 from the first
normal binade on: it is a significand. -/
theorem div_step_lt (n : ℕ) : n / step n < 2^24 := by
  by_cases hn : n = 0
  · subst hn; simp
  have hlt : n < 2^(n.log2+1) := Nat.lt_log2_self
  have h : n < 2^24 * step n := by
    unfold step shift
    by_cases hL : n.log2 ≤ 23
    · rw [show n.log2 - 23 = 0 by omega, pow_zero, Nat.mul_one]
      exact hlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · rwa [← pow_add, show 24 + (n.log2 - 23) = n.log2 + 1 by omega]
  exact (Nat.div_lt_iff_lt_mul (step_pos n)).2 h

theorem le_div_step {n : ℕ} (h : 2^23 ≤ n) : 2^23 ≤ n / step n := by
  have hn : n ≠ 0 := by positivity
  have hL : 23 ≤ n.log2 := (Nat.le_log2 hn).2 h
  have hm : 2^23 * step n ≤ n := by
    unfold step shift
    rw [← pow_add, show 23 + (n.log2 - 23) = n.log2 by omega]
    exact Nat.log2_self_le hn
  exact (Nat.le_div_iff_mul_le (step_pos n)).2 hm

theorem lowCode_mod (n : ℕ) : lowCode n % 2 = n / step n % 2 := by
  unfold lowCode
  omega

theorem lowCode_lt {n : ℕ} (h : shift n ≤ 253) : lowCode n < 0x7f800000 := by
  have hq := div_step_lt n
  unfold lowCode
  omega

/-- The code below and its successor carry the two grid neighbours of the input,
across the subnormal seam and a binade change alike. -/
theorem magnitude_lowCode {n : ℕ} (h : shift n ≤ 253) :
    magnitude (lowCode n) = n / step n * step n := by
  by_cases hn : n < 2^23
  · have h0 : shift n = 0 := shift_eq_zero (by omega)
    have hs : step n = 1 := by simp [step, h0]
    rw [lowCode, h0, hs, Nat.div_one, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
    exact magnitude_small (by omega)
  · have hq1 := le_div_step (n := n) (by omega)
    have hq2 := div_step_lt n
    have hc : lowCode n = (shift n + 1) * 2^23 + (n / step n - 2^23) := by
      unfold lowCode; rw [Nat.add_mul]; omega
    rw [hc, magnitude_code (by omega) (by omega), if_neg (Nat.add_one_ne_zero _), Nat.add_sub_cancel,
      Nat.add_sub_of_le hq1]
    rfl

theorem magnitude_lowCode_succ {n : ℕ} (h : shift n ≤ 253) :
    magnitude (lowCode n + 1) = (n / step n + 1) * step n := by
  by_cases hn : n < 2^23
  · have h0 : shift n = 0 := shift_eq_zero (by omega)
    have hs : step n = 1 := by simp [step, h0]
    rw [lowCode, h0, hs, Nat.div_one, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
    exact magnitude_small (by omega)
  · have hq1 := le_div_step (n := n) (by omega)
    have hq2 := div_step_lt n
    by_cases hq : n / step n + 1 < 2^24
    · have hc : lowCode n + 1 = (shift n + 1) * 2^23 + (n / step n + 1 - 2^23) := by
        unfold lowCode; rw [Nat.add_mul]; omega
      rw [hc, magnitude_code (by omega) (by omega), if_neg (Nat.add_one_ne_zero _), Nat.add_sub_cancel,
        Nat.add_sub_of_le (by omega : 2^23 ≤ n / step n + 1)]
      rfl
    · have hq' : n / step n + 1 = 2^24 := by omega
      have hc : lowCode n + 1 = (shift n + 2) * 2^23 + 0 := by
        unfold lowCode; rw [Nat.add_mul]; omega
      rw [hc, magnitude_code (by omega) (by norm_num), hq']
      simp only [show shift n + 2 ≠ 0 by omega, if_false, Nat.add_zero,
        show shift n + 2 - 1 = shift n + 1 by omega, step]
      ring

theorem roundMag_ge (n : ℕ) : n / step n * step n ≤ roundMag n := by
  unfold roundMag
  dsimp only
  split
  · exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · exact le_rfl

theorem roundMag_eq_or (n : ℕ) :
    roundMag n = n / step n * step n ∨ roundMag n = (n / step n + 1) * step n := by
  unfold roundMag
  dsimp only
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `roundMag` read as the three comparisons of the projection's cell rule:
twice the input against the sum of the two neighbours, then the low code bit. -/
theorem roundMag_cases (n : ℕ) :
    roundMag n =
      if 2 * n < n / step n * step n + (n / step n + 1) * step n then n / step n * step n
      else if n / step n * step n + (n / step n + 1) * step n < 2 * n then (n / step n + 1) * step n
      else if lowCode n % 2 = 0 then n / step n * step n else (n / step n + 1) * step n := by
  have hs := step_pos n
  have hdm := Nat.div_add_mod' n (step n)
  have hr := Nat.mod_lt n hs
  have hl := lowCode_mod n
  have e1 : (n / step n + 1) * step n = n / step n * step n + step n := by ring
  unfold roundMag
  dsimp only
  split_ifs <;> omega

/-- A finite rounding never has a shift above that of the top binade. -/
theorem shift_le_of_roundMag {n : ℕ} (h : roundMag n ≤ (2^24-1)*2^253) : shift n ≤ 253 := by
  by_contra! hsh
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [shift] at hsh
  have hL : 23 ≤ n.log2 := by unfold shift at hsh; omega
  have hq := le_div_step ((Nat.pow_le_pow_right (by decide) hL).trans (Nat.log2_self_le hn0))
  have hst : 2^254 ≤ step n := Nat.pow_le_pow_right (by decide) hsh
  have hlow : 2^23 * 2^254 ≤ roundMag n := (Nat.mul_le_mul hq hst).trans (roundMag_ge n)
  have hmax : (2^24-1)*2^253 < 2^23 * 2^254 := by
    rw [show (2:ℕ)^23 * 2^254 = 2^24 * 2^253 by rw [← pow_add, ← pow_add]]
    exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  exact absurd h (not_le.mpr (hmax.trans_le hlow))

/-- The largest finite binary32 word. -/
def maxWord : FiniteWord := (false, ⟨0x7f7fffff, by decide⟩)

theorem realValue_false {k : ℕ} (hk : k < 0x7f800000) :
    realValue (false, ⟨k, hk⟩) = (magnitude k : ℝ) / 2^149 := by
  simp [realValue, wordTicks, signedMagnitude]

theorem realValue_true {k : ℕ} (hk : k < 0x7f800000) :
    realValue (true, ⟨k, hk⟩) = -((magnitude k : ℝ) / 2^149) := by
  rw [negative_value, realValue_false]

theorem realValue_maxWord : realValue maxWord = (((2^24-1)*2^253 : ℕ) : ℝ) / 2^149 := by
  have h : magnitude 0x7f7fffff = (2^24-1)*2^253 := by decide
  rw [maxWord, realValue_false, h]

theorem value_le_max (w : FiniteWord) : realValue w ≤ realValue maxWord :=
  (le_abs_self _).trans (by
    rw [abs_realValue]
    exact positive_value_strict.monotone (show w.2.val ≤ 0x7f7fffff by omega))

theorem neg_max_le_value (w : FiniteWord) : -realValue maxWord ≤ realValue w := by
  have h := (neg_abs_le (realValue w))
  rw [abs_realValue] at h
  exact (neg_le_neg (positive_value_strict.monotone (show w.2.val ≤ 0x7f7fffff by omega))).trans h

/-- The projection saturates: every input at or above the largest finite value
projects to it, and symmetrically below its negation. -/
theorem project_of_ge_max {x : ℝ} (h : realValue maxWord ≤ x) : project x = realValue maxWord :=
  le_antisymm (value_le_max _) (by simpa using project_monotone h)

theorem project_of_le_neg_max {x : ℝ} (h : x ≤ -realValue maxWord) :
    project x = -realValue maxWord := by
  have hneg : realValue (true, maxWord.2) = -realValue maxWord := negative_value _
  refine le_antisymm ?_ (neg_max_le_value _)
  rw [← hneg] at h ⊢
  simpa using project_monotone h

/-- Tick ratios over `2^149` compare as their natural numerators. -/
theorem natTicks_le_iff {a b : ℕ} : (a : ℝ) / 2^149 ≤ (b : ℝ) / 2^149 ↔ a ≤ b := by
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_le

theorem two_natTicks_lt_iff {n a b : ℕ} :
    2 * ((n : ℝ) / 2^149) < (a : ℝ) / 2^149 + (b : ℝ) / 2^149 ↔ 2 * n < a + b := by
  rw [← add_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)]
  norm_cast

theorem natTicks_lt_two_iff {n a b : ℕ} :
    (a : ℝ) / 2^149 + (b : ℝ) / 2^149 < 2 * ((n : ℝ) / 2^149) ↔ a + b < 2 * n := by
  rw [← add_div, ← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity)]
  norm_cast

theorem two_negTicks_lt_iff {n a b : ℕ} :
    2 * -((n : ℝ) / 2^149) < -((a : ℝ) / 2^149) + -((b : ℝ) / 2^149) ↔ a + b < 2 * n := by
  rw [mul_neg, ← neg_add, neg_lt_neg_iff]
  exact natTicks_lt_two_iff

theorem negTicks_lt_two_iff {n a b : ℕ} :
    -((a : ℝ) / 2^149) + -((b : ℝ) / 2^149) < 2 * -((n : ℝ) / 2^149) ↔ 2 * n < a + b := by
  rw [mul_neg, ← neg_add, neg_lt_neg_iff]
  exact two_natTicks_lt_iff

/-- On a nonnegative integer input of the finite range, the nearest-even
projection is the integer rounding, ties and the range edge included. -/
theorem project_nat_eq_roundMag {n : ℕ} (h : roundMag n ≤ (2^24-1)*2^253) :
    project ((n : ℝ) / 2^149) = (roundMag n : ℝ) / 2^149 := by
  have hsh := shift_le_of_roundMag h
  have hs := step_pos n
  have hdm := Nat.div_add_mod' n (step n)
  have hr := Nat.mod_lt n hs
  have e1 : (n / step n + 1) * step n = n / step n * step n + step n := by ring
  by_cases hi : lowCode n + 1 < 0x7f800000
  · have cell := project_positive_cell (lowCode n) hi ((n : ℝ) / 2^149)
    simp only [realValue_false, magnitude_lowCode hsh, magnitude_lowCode_succ hsh] at cell
    rw [cell (natTicks_le_iff.2 (by omega)) (natTicks_le_iff.2 (by omega)), roundMag_cases n]
    simp only [two_natTicks_lt_iff, natTicks_lt_two_iff]
    split_ifs <;> rfl
  · have hlt := lowCode_lt hsh
    have hq2 := div_step_lt n
    have hq : n / step n = 2^24 - 1 ∧ shift n = 253 := by unfold lowCode at hi hlt; omega
    have hst : step n = 2^253 := by simp [step, hq.2]
    have hR : roundMag n = (2^24-1)*2^253 := by
      rcases roundMag_eq_or n with hR | hR
      · rw [hR, hq.1, hst]
      · rw [hR, hq.1, hst] at h; norm_num at h
    have hqs : n / step n * step n = (2^24-1)*2^253 := by rw [hq.1, hst]
    rw [hR, ← realValue_maxWord]
    apply project_of_ge_max
    rw [realValue_maxWord]
    exact natTicks_le_iff.2 (by omega)

theorem project_neg_nat_eq_roundMag {n : ℕ} (h : roundMag n ≤ (2^24-1)*2^253) :
    project (-((n : ℝ) / 2^149)) = -((roundMag n : ℝ) / 2^149) := by
  have hsh := shift_le_of_roundMag h
  have hs := step_pos n
  have hdm := Nat.div_add_mod' n (step n)
  have hr := Nat.mod_lt n hs
  have e1 : (n / step n + 1) * step n = n / step n * step n + step n := by ring
  by_cases hi : lowCode n + 1 < 0x7f800000
  · have cell := project_negative_cell (lowCode n) hi (-((n : ℝ) / 2^149))
    simp only [realValue_true, magnitude_lowCode hsh, magnitude_lowCode_succ hsh] at cell
    rw [cell (neg_le_neg (natTicks_le_iff.2 (by omega))) (neg_le_neg (natTicks_le_iff.2 (by omega))),
      roundMag_cases n]
    simp only [two_negTicks_lt_iff, negTicks_lt_two_iff]
    split_ifs <;> first | rfl | omega
  · have hlt := lowCode_lt hsh
    have hq2 := div_step_lt n
    have hq : n / step n = 2^24 - 1 ∧ shift n = 253 := by unfold lowCode at hi hlt; omega
    have hst : step n = 2^253 := by simp [step, hq.2]
    have hR : roundMag n = (2^24-1)*2^253 := by
      rcases roundMag_eq_or n with hR | hR
      · rw [hR, hq.1, hst]
      · rw [hR, hq.1, hst] at h; norm_num at h
    have hqs : n / step n * step n = (2^24-1)*2^253 := by rw [hq.1, hst]
    rw [hR, ← realValue_maxWord]
    apply project_of_le_neg_max
    rw [realValue_maxWord]
    exact neg_le_neg (natTicks_le_iff.2 (by omega))

/-- The integer form: the projection of an exact sum in ticks is its signed
`roundMag` whenever that rounding is finite. -/
theorem project_int_eq_round (z : ℤ) (h : roundMag z.natAbs ≤ (2^24-1)*2^253) :
    project ((z : ℝ) / 2^149) =
      ((signedMagnitude (decide (z < 0)) (roundMag z.natAbs) : ℤ) : ℝ) / 2^149 := by
  by_cases hz : z < 0
  · have hz' : (z : ℝ) = -((z.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hz), neg_neg]
    rw [hz', neg_div, project_neg_nat_eq_roundMag h]
    simp [signedMagnitude, hz, neg_div]
  · have hz' : (z : ℝ) = ((z.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast not_lt.mp hz)]
    rw [hz', project_nat_eq_roundMag h]
    simp [signedMagnitude, hz]

/-- L1. The two binary32 additions agree on every successful word pair: the
nearest-even projection of the exact real sum is the word `add?` returns. -/
theorem add?_eq_project (a b : ℕ) (z : ℤ) (hz : add? a b = some z) :
    project ((ticks a : ℝ) / 2^149 + (ticks b : ℝ) / 2^149) = (z : ℝ) / 2^149 := by
  unfold add? at hz
  split at hz <;> simp only [reduceCtorEq] at hz
  split at hz <;> simp only [Option.some.injEq, reduceCtorEq] at hz
  rename_i hr
  subst z
  rw [← add_div, ← Int.cast_add]
  exact project_int_eq_round _ hr

theorem roundMag_low {n : ℕ} (h : 2 * (n % step n) < step n) :
    roundMag n = n / step n * step n := by
  unfold roundMag
  dsimp only
  rw [if_neg (by omega)]

theorem roundMag_high {n : ℕ} (h : step n ≤ 2 * (n % step n)) (hq : n / step n % 2 = 1) :
    roundMag n = (n / step n + 1) * step n := by
  unfold roundMag
  dsimp only
  rw [if_pos (by omega)]

/-- `roundMag` stays finite exactly below the overflow midpoint, the largest
finite magnitude plus half its spacing; the tie there rounds up and overflows. -/
theorem roundMag_le_max_iff (n : ℕ) :
    roundMag n ≤ (2^24-1)*2^253 ↔ n < (2^24-1)*2^253 + 2^252 := by
  have hs := step_pos n
  have hdm := Nat.div_add_mod' n (step n)
  have hr := Nat.mod_lt n hs
  have hq2 := div_step_lt n
  have hlt24 : n < 2^24 * step n := (Nat.div_lt_iff_lt_mul hs).1 hq2
  have h2 : (2:ℕ)^253 = 2 * 2^252 := by rw [← pow_succ']
  have hlow : 2^24 * 2^252 ≤ (2^24-1)*2^253 := by
    rw [h2, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by norm_num)
  have hcap : (2^24-1)*2^253 + 2^252 ≤ 2^24 * 2^253 := by
    have h3 : (2:ℕ)^252 ≤ 2^253 := Nat.pow_le_pow_right (by decide) (by decide)
    calc (2^24-1)*2^253 + 2^252 ≤ (2^24-1)*2^253 + 1*2^253 := by
          rw [Nat.one_mul]; exact Nat.add_le_add_left h3 _
      _ = (2^24-1+1)*2^253 := by rw [Nat.add_mul]
      _ = 2^24 * 2^253 := by norm_num
  have htop : (2^24-1)*2^253 < 2^24 * 2^253 :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  constructor
  · intro h
    have hsh := shift_le_of_roundMag h
    by_contra! hn
    have h253 : shift n = 253 := by
      by_contra hne
      have hst : step n ≤ 2^252 := Nat.pow_le_pow_right (by decide) (by omega)
      have := hlt24.trans_le ((Nat.mul_le_mul_left _ hst).trans hlow)
      omega
    have hst : step n = 2^253 := by simp [step, h253]
    have hq : n / step n = 2^24 - 1 := by
      refine le_antisymm (by omega) ((Nat.le_div_iff_mul_le hs).2 ?_)
      rw [hst]
      omega
    have hup := roundMag_high (n := n) (by rw [hq, hst] at hdm; rw [hst, h2]; omega)
      (by rw [hq]; norm_num)
    rw [hup, hq, hst, Nat.sub_add_cancel (by norm_num)] at h
    exact absurd h (not_le.mpr htop)
  · intro h
    have hsh : shift n ≤ 253 := by
      by_contra! hsh
      have hn0 : n ≠ 0 := by
        rintro rfl
        simp [shift] at hsh
      have hL : 24 ≤ n.log2 := by unfold shift at hsh; omega
      have h24 : 2^24 ≤ n := (Nat.pow_le_pow_right (by decide) hL).trans (Nat.log2_self_le hn0)
      have hq := le_div_step ((Nat.pow_le_pow_right (by decide) (by decide : 23 ≤ 24)).trans h24)
      have hst : 2^254 ≤ step n := Nat.pow_le_pow_right (by decide) hsh
      have hbig : 2^23 * 2^254 ≤ n := (Nat.mul_le_mul hq hst).trans (Nat.div_mul_le_self n (step n))
      rw [show (2:ℕ)^23 * 2^254 = 2^24 * 2^253 by rw [← pow_add, ← pow_add]] at hbig
      exact absurd h (not_lt.mpr (hcap.trans hbig))
    rcases Nat.lt_or_ge (shift n) 253 with h252 | h253
    · have hst : step n ≤ 2^252 := Nat.pow_le_pow_right (by decide) (by omega)
      have hup : (n / step n + 1) * step n ≤ 2^24 * 2^252 := Nat.mul_le_mul (by omega) hst
      rcases roundMag_eq_or n with hR | hR <;> rw [hR]
      · exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (hup.trans hlow)
      · exact hup.trans hlow
    · have hst : step n = 2^253 := by simp [step, show shift n = 253 by omega]
      by_cases hq : n / step n + 1 < 2^24
      · have hk : n / step n + 1 ≤ 2^24 - 1 := by omega
        have hM : (2^24-1) * step n = (2^24-1)*2^253 := by rw [hst]
        rcases roundMag_eq_or n with hR | hR <;> rw [hR, ← hM]
        · exact Nat.mul_le_mul_right _ (by omega)
        · exact Nat.mul_le_mul_right _ hk
      · have hq' : n / step n = 2^24 - 1 := by omega
        have hlo := roundMag_low (n := n) (by rw [hq', hst] at hdm; rw [hst, h2]; omega)
        rw [hlo, hq', hst]

theorem overflowMidpoint_ticks :
    ((((2^24-1)*2^253 + 2^252 : ℕ)) : ℝ) / 2^149 = overflowMidpoint := by
  norm_num [overflowMidpoint]

/-- L1 with its failure branch. For finite operands, `add?` overflows exactly when
the exact sum reaches the overflow midpoint, and otherwise returns the projection. -/
theorem add?_map_eq_finiteProjection (a b : ℕ) (ha : finite a) (hb : finite b) :
    (add? a b).map (fun z : ℤ => (z : ℝ) / 2^149) =
      finiteProjection ((ticks a : ℝ) / 2^149 + (ticks b : ℝ) / 2^149) := by
  have habs : |(ticks a : ℝ) / 2^149 + (ticks b : ℝ) / 2^149| =
      (((ticks a + ticks b).natAbs : ℕ) : ℝ) / 2^149 := by
    rw [← add_div, ← Int.cast_add, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149),
      Nat.cast_natAbs, Int.cast_abs]
  have hcmp : |(ticks a : ℝ) / 2^149 + (ticks b : ℝ) / 2^149| < overflowMidpoint ↔
      roundMag (ticks a + ticks b).natAbs ≤ (2^24-1)*2^253 := by
    rw [habs, ← overflowMidpoint_ticks, div_lt_div_iff_of_pos_right (by positivity), Nat.cast_lt,
      roundMag_le_max_iff]
  unfold finiteProjection
  by_cases hr : roundMag (ticks a + ticks b).natAbs ≤ (2^24-1)*2^253
  · have hz : add? a b = some (signedMagnitude (decide (ticks a + ticks b < 0))
        (roundMag (ticks a + ticks b).natAbs)) := by
      unfold add?
      rw [if_pos ⟨ha, hb⟩]
      dsimp only
      rw [if_pos hr]
    rw [if_pos (hcmp.2 hr), hz, Option.map_some, add?_eq_project a b _ hz]
  · have hz : add? a b = none := by
      unfold add?
      rw [if_pos ⟨ha, hb⟩]
      dsimp only
      rw [if_neg hr]
    rw [if_neg (fun h => hr (hcmp.1 h)), hz, Option.map_none]

end VerificationKernel.Kernel.Binary32


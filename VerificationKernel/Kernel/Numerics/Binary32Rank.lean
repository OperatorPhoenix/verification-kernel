import VerificationKernel.Kernel.Numerics.Binary32Projection

/-! Consecutive unsigned finite encodings certify an actual adjacent pair for
the real projection. This includes the subnormal seam and binade changes. -/
namespace VerificationKernel.Kernel.Binary32

private def extendedMagnitude (w : ℕ) : ℕ :=
  ((if w / 8388608 = 0 then 0 else 8388608) + w % 8388608) * 2^(w / 8388608 - 1)

private theorem extended_eq {w : ℕ} (hw : w < 0x7f800000) :
    magnitude w = extendedMagnitude w := by
  have he : exponent w = w / 8388608 := by
    change w / 8388608 % 256 = _
    exact Nat.mod_eq_of_lt (by omega)
  simp only [magnitude, significand, he, extendedMagnitude]
  rfl

private theorem extended_strict : StrictMono extendedMagnitude := by
  apply strictMono_nat_of_lt_succ
  intro w
  by_cases h : w % 8388608 + 1 < 8388608
  · have he : (w+1)/8388608 = w/8388608 := by omega
    have hf : (w+1)%8388608 = w%8388608 + 1 := by omega
    simp only [extendedMagnitude, he, hf]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  · have he : (w+1)/8388608 = w/8388608 + 1 := by omega
    have hf : (w+1)%8388608 = 0 := by omega
    have hf' : w%8388608 = 8388607 := by omega
    by_cases he0 : w / 8388608 = 0
    · norm_num [extendedMagnitude, he, hf, hf', he0]
    · have hpow : (2:ℕ)^(w/8388608) = 2^(w/8388608-1)*2 := by
        conv_lhs => rw [show w/8388608 = (w/8388608-1)+1 by omega]
        rw [pow_succ]
      simp only [extendedMagnitude, he, hf, hf', he0, ↓reduceIte, Nat.add_one_ne_zero,
        Nat.add_sub_cancel, Nat.add_zero]
      rw [hpow]
      have hpos : 0 < (2:ℕ)^(w/8388608-1) := by positivity
      omega

theorem unsigned_magnitude_strict : StrictMono (fun i : Fin 0x7f800000 => magnitude i.val) := by
  intro i j h
  change magnitude i.val < magnitude j.val
  rw [extended_eq i.isLt, extended_eq j.isLt]
  exact extended_strict h

theorem positive_value_strict : StrictMono (fun i : Fin 0x7f800000 => realValue (false,i)) := by
  intro i j h
  have hm := unsigned_magnitude_strict h
  change (magnitude i.val : ℝ) / 2^149 < (magnitude j.val : ℝ) / 2^149
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hm)

theorem positive_value_nonneg (i : Fin 0x7f800000) : 0 ≤ realValue (false,i) := by
  change 0 ≤ (magnitude i.val : ℝ) / 2^149
  positivity

theorem negative_value (i : Fin 0x7f800000) : realValue (true,i) = -realValue (false,i) := by
  simp [realValue, wordTicks, signedMagnitude, neg_div]

@[simp] theorem abs_realValue (w : FiniteWord) : |realValue w| = realValue (false,w.2) := by
  obtain ⟨sign, i⟩ := w
  cases sign <;> simp [negative_value, abs_of_nonneg (positive_value_nonneg i)]

theorem magnitude_rank_eq_of_value_eq {u v : FiniteWord} (h : realValue u = realValue v) :
    u.2 = v.2 :=
  positive_value_strict.injective (by simpa only [abs_realValue] using congrArg abs h)

theorem positive_adjacent (i : ℕ) (hi : i+1 < 0x7f800000) :
    Adjacent (false,⟨i, by omega⟩) (false,⟨i+1, hi⟩) := by
  constructor
  · exact positive_value_strict (by change i < i+1; omega)
  · rintro ⟨sign,k⟩
    cases sign with
    | true =>
      left
      rw [negative_value]
      exact (neg_nonpos.mpr (positive_value_nonneg k)).trans (positive_value_nonneg _)
    | false =>
      rcases le_or_gt k.val i with h | h
      · exact Or.inl (positive_value_strict.monotone h)
      · exact Or.inr (positive_value_strict.monotone (show i+1 ≤ k.val by omega))

/-- An exact positive midpoint can be read by code and parity alone. No
enumeration or analytic premise remains in this rule for a caller. -/
theorem positive_midpoint (i : ℕ) (hi : i+1 < 0x7f800000) :
    let lo : FiniteWord := (false,⟨i, by omega⟩)
    let up : FiniteWord := (false,⟨i+1,hi⟩)
    project ((realValue lo + realValue up)/2) = if i%2 = 0 then realValue lo else realValue up := by
  dsimp only
  by_cases h : i%2 = 0
  · rw [if_pos h]
    apply project_midpoint_of_left_even (positive_adjacent i hi) h
    intro w he
    have hw := congrArg Fin.val (magnitude_rank_eq_of_value_eq he)
    change w.2.val % 2 ≠ 0
    change w.2.val = i+1 at hw
    omega
  · rw [if_neg h]
    apply project_midpoint_of_right_even (positive_adjacent i hi) (show (i+1)%2 = 0 by omega)
    intro w he
    have hw := congrArg Fin.val (magnitude_rank_eq_of_value_eq he)
    change w.2.val % 2 ≠ 0
    change w.2.val = i at hw
    omega

def flipSign (w : FiniteWord) : FiniteWord := (!w.1, w.2)

@[simp] theorem realValue_flipSign (w : FiniteWord) : realValue (flipSign w) = -realValue w := by
  obtain ⟨sign,i⟩ := w
  cases sign <;> simp [flipSign, negative_value]

theorem Adjacent.flip {l r : FiniteWord} (adj : Adjacent l r) :
    Adjacent (flipSign r) (flipSign l) := by
  constructor
  · simpa using neg_lt_neg adj.lt
  · intro v
    rcases adj.outside (flipSign v) with h | h <;> simp only [realValue_flipSign] at h ⊢
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-- The midpoint equality can be supplied for either orientation of a pair.
Every interior value now needs only two exact comparisons to read its store. -/
theorem project_in_bracket {l r : FiniteWord} (adj : Adjacent l r) {x : ℝ}
    (lo : realValue l ≤ x) (hi : x ≤ realValue r) :
    project x = if 2*x < realValue l + realValue r then realValue l
      else if realValue l + realValue r < 2*x then realValue r
      else project ((realValue l + realValue r)/2) := by
  have lp : realValue l ≤ project x := by simpa using project_monotone lo
  have pr : project x ≤ realValue r := by simpa using project_monotone hi
  have edge : project x = realValue l ∨ project x = realValue r := by
    rcases adj.outside (nearestWord x) with hl | hr
    · exact Or.inl (le_antisymm hl lp)
    · exact Or.inr (le_antisymm pr hr)
  split
  · rename_i hx
    rcases edge with h | h
    · exact h
    · have hn := (nearestWord_spec x).1 l
      change (project x - x)^2 ≤ _ at hn
      rw [h] at hn
      nlinarith [mul_pos (sub_pos.mpr adj.lt) (sub_pos.mpr hx)]
  · split
    · rename_i hx
      rcases edge with h | h
      · have hn := (nearestWord_spec x).1 r
        change (project x - x)^2 ≤ _ at hn
        rw [h] at hn
        nlinarith [mul_pos (sub_pos.mpr adj.lt) (sub_pos.mpr hx)]
      · exact h
    · congr 1
      linarith

theorem negative_midpoint (i : ℕ) (hi : i+1 < 0x7f800000) :
    let more : FiniteWord := (true,⟨i+1,hi⟩)
    let less : FiniteWord := (true,⟨i, by omega⟩)
    project ((realValue more + realValue less)/2) = if i%2 = 0 then realValue less else realValue more := by
  dsimp only
  have adj := (positive_adjacent i hi).flip
  by_cases h : i%2 = 0
  · rw [if_pos h]
    apply project_midpoint_of_right_even adj h
    intro w he
    have hw := congrArg Fin.val (magnitude_rank_eq_of_value_eq he)
    change w.2.val % 2 ≠ 0
    change w.2.val = i+1 at hw
    omega
  · rw [if_neg h]
    apply project_midpoint_of_left_even adj (show (i+1)%2 = 0 by omega)
    intro w he
    have hw := congrArg Fin.val (magnitude_rank_eq_of_value_eq he)
    change w.2.val % 2 ≠ 0
    change w.2.val = i at hw
    omega

/-- Read any finite interior bracketing pair by comparing twice the original
real input with the sum of the adjacent values. The even low bit owns equality. -/
theorem project_positive_cell (i : ℕ) (hi : i+1 < 0x7f800000) (x : ℝ) :
    let lo : FiniteWord := (false,⟨i, by omega⟩)
    let up : FiniteWord := (false,⟨i+1,hi⟩)
    realValue lo ≤ x → x ≤ realValue up →
    project x = if 2*x < realValue lo + realValue up then realValue lo
      else if realValue lo + realValue up < 2*x then realValue up
      else if i%2 = 0 then realValue lo else realValue up := by
  intro lo up hl hu
  have h := project_in_bracket (positive_adjacent i hi) hl hu
  rw [positive_midpoint i hi] at h
  exact h

theorem project_negative_cell (i : ℕ) (hi : i+1 < 0x7f800000) (x : ℝ) :
    let lo : FiniteWord := (true,⟨i+1,hi⟩)
    let up : FiniteWord := (true,⟨i,by omega⟩)
    realValue lo ≤ x → x ≤ realValue up →
    project x = if 2*x < realValue lo + realValue up then realValue lo
      else if realValue lo + realValue up < 2*x then realValue up
      else if i%2 = 0 then realValue up else realValue lo := by
  intro lo up hl hu
  have h := project_in_bracket (positive_adjacent i hi).flip hl hu
  change project x = if 2*x < realValue lo + realValue up then realValue lo
    else if realValue lo + realValue up < 2*x then realValue up
    else project ((realValue lo + realValue up)/2) at h
  rw [negative_midpoint i hi] at h
  exact h

/-- Midway from the largest finite word to the even next binade at 2^128.
The latter lies outside binary32. A tie there takes the overflowing branch. -/
noncomputable def overflowMidpoint : ℝ := 2^128 - 2^103

theorem overflowMidpoint_eq :
    (realValue (false,⟨0x7f7fffff, by decide⟩) + 2^128)/2 = overflowMidpoint := by
  have h : wordTicks (false,⟨0x7f7fffff, by decide⟩) = (2^24-1 : ℤ)*2^253 := by decide
  norm_num [overflowMidpoint, realValue, h]

noncomputable def finiteProjection (x : ℝ) : Option ℝ :=
  if |x| < overflowMidpoint then some (project x) else none

/-- Finite endpoints certify both the value *and* the absence of an interior
overflow. The closed endpoint observations here are the actual finite branch. -/
theorem finiteProjection_brackets {l x r L R : ℝ} (hl : finiteProjection l = some L)
    (hr : finiteProjection r = some R) (hlx : l ≤ x) (hxr : x ≤ r) :
    ∃ X, finiteProjection x = some X ∧ L ≤ X ∧ X ≤ R := by
  unfold finiteProjection at hl hr
  split at hl <;> simp only [Option.some.injEq, reduceCtorEq] at hl
  rename_i left
  split at hr <;> simp only [Option.some.injEq, reduceCtorEq] at hr
  rename_i right
  have hx : |x| < overflowMidpoint :=
    abs_lt.mpr ⟨(abs_lt.mp left).1.trans_le hlx, hxr.trans_lt (abs_lt.mp right).2⟩
  exact ⟨project x, by simp [finiteProjection, hx],
    hl ▸ project_monotone hlx, hr ▸ project_monotone hxr⟩

end VerificationKernel.Kernel.Binary32

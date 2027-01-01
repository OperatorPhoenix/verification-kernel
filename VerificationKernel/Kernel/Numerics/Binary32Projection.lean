import VerificationKernel.Kernel.Numerics.Binary32Addition
import Mathlib.Data.NNReal.Basic

open scoped NNReal

/-! Real nearest-even projection onto the actual finite binary32 values. The
total map saturates outside the finite range. That extension is for interval
order; an overflowing IEEE operation retains its own nonfinite outcome. -/
namespace VerificationKernel.Kernel.Binary32

/-- Sign and unsigned magnitude encoding, stopping immediately before +infinity. -/
abbrev FiniteWord := Bool × Fin 0x7f800000

def wordTicks (w : FiniteWord) : ℤ := signedMagnitude w.1 (magnitude w.2.val)
noncomputable def realValue (w : FiniteWord) : ℝ := (wordTicks w : ℝ) / 2^149
def evenSignificand (w : FiniteWord) : Prop := w.2.val % 2 = 0

def Nearest (x : ℝ) (w : FiniteWord) : Prop :=
  ∀ v, (realValue w - x)^2 ≤ (realValue v - x)^2

theorem nearest_exists (x : ℝ) : ∃ w, Nearest x w := by
  obtain ⟨w, _, hw⟩ := Finset.exists_min_image (Finset.univ : Finset FiniteWord)
    (fun w => (realValue w - x)^2) Finset.univ_nonempty
  exact ⟨w, fun v => hw v (Finset.mem_univ v)⟩

/-- Select a nearest value, preferring an even low significand bit whenever
one of the minimizing encodings has it. The signed zeros have equal value. -/
theorem nearestEven_exists (x : ℝ) : ∃ w, Nearest x w ∧
    ((∃ v, Nearest x v ∧ evenSignificand v) → evenSignificand w) := by
  classical
  by_cases h : ∃ v, Nearest x v ∧ evenSignificand v
  · obtain ⟨v, hv, he⟩ := h
    exact ⟨v, hv, fun _ => he⟩
  · obtain ⟨w, hw⟩ := nearest_exists x
    exact ⟨w, hw, fun he => False.elim (h he)⟩

noncomputable def nearestWord (x : ℝ) : FiniteWord := Classical.choose (nearestEven_exists x)
noncomputable def project (x : ℝ) : ℝ := realValue (nearestWord x)

theorem nearestWord_spec (x : ℝ) : Nearest x (nearestWord x) ∧
    ((∃ v, Nearest x v ∧ evenSignificand v) → evenSignificand (nearestWord x)) :=
  Classical.choose_spec (nearestEven_exists x)

/-- Two minimizing inequalities rule out a reversed pair. The statement also
applies to different floating formats and deterministic ties at a single input. -/
theorem nearest_selector_monotone {α : Type*} (value : α → ℝ) (choose : ℝ → α)
    (hne : ∀ x w, (value (choose x) - x)^2 ≤ (value w - x)^2) :
    Monotone (fun x => value (choose x)) := by
  intro x y hxy
  rcases hxy.lt_or_eq with h | rfl
  · by_contra! hrev
    have h₁ := hne x (choose y)
    have h₂ := hne y (choose x)
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hrev)]
  · exact le_rfl

theorem project_monotone : Monotone project :=
  nearest_selector_monotone realValue nearestWord (fun x => (nearestWord_spec x).1)

@[simp] theorem project_fixes_word (w : FiniteWord) : project (realValue w) = realValue w := by
  have h := (nearestWord_spec (realValue w)).1 w
  change (project (realValue w) - realValue w)^2 ≤ (realValue w - realValue w)^2 at h
  have hz : (project (realValue w) - realValue w)^2 = 0 :=
    le_antisymm (by simpa using h) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- A reusable midpoint certificate requests only adjacent representable
values and their parity. No global enumeration appears in the caller. -/
structure Adjacent (l r : FiniteWord) : Prop where
  lt : realValue l < realValue r
  outside : ∀ v, realValue v ≤ realValue l ∨ realValue r ≤ realValue v

theorem nearest_midpoint_iff {l r : FiniteWord} (adj : Adjacent l r) (w : FiniteWord) :
    Nearest ((realValue l + realValue r)/2) w ↔ realValue w = realValue l ∨ realValue w = realValue r := by
  constructor
  · intro h
    have hw := h l
    rcases adj.outside w with hl | hr
    · left
      by_contra hne
      have hlt := lt_of_le_of_ne hl hne
      nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (hlt.trans adj.lt))]
    · right
      by_contra hne
      have hlt := lt_of_le_of_ne hr (Ne.symm hne)
      nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (adj.lt.trans hlt))]
  · intro h v
    rcases adj.outside v with hv | hv
    · have hp := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (hv.trans adj.lt.le))
      rcases h with h | h <;> rw [h] <;> nlinarith
    · have hp := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (adj.lt.le.trans hv))
      rcases h with h | h <;> rw [h] <;> nlinarith

theorem project_midpoint_of_left_even {l r : FiniteWord} (adj : Adjacent l r)
    (hl : evenSignificand l) (hr : ∀ w, realValue w = realValue r → ¬ evenSignificand w) :
    project ((realValue l + realValue r)/2) = realValue l := by
  let x := (realValue l + realValue r)/2
  obtain ⟨hn, he⟩ := nearestWord_spec x
  have hlmin : Nearest x l := (nearest_midpoint_iff adj l).mpr (Or.inl rfl)
  rcases (nearest_midpoint_iff adj _).mp hn with h | h
  · exact h
  · exact False.elim ((hr _ h) (he ⟨l, hlmin, hl⟩))

theorem project_midpoint_of_right_even {l r : FiniteWord} (adj : Adjacent l r)
    (hr : evenSignificand r) (hl : ∀ w, realValue w = realValue l → ¬ evenSignificand w) :
    project ((realValue l + realValue r)/2) = realValue r := by
  let x := (realValue l + realValue r)/2
  obtain ⟨hn, he⟩ := nearestWord_spec x
  have hrmin : Nearest x r := (nearest_midpoint_iff adj r).mpr (Or.inr rfl)
  rcases (nearest_midpoint_iff adj _).mp hn with h | h
  · exact False.elim ((hl _ h) (he ⟨r, hrmin, hr⟩))
  · exact h

def zeroWord : FiniteWord := (false, ⟨0, by decide⟩)
def oneWord : FiniteWord := (false, ⟨0x3f800000, by decide⟩)

@[simp] theorem realValue_zeroWord : realValue zeroWord = 0 := by
  have h : wordTicks zeroWord = 0 := by decide
  simp [realValue, h]

@[simp] theorem realValue_oneWord : realValue oneWord = 1 := by
  have h : wordTicks oneWord = (2 : ℤ)^149 := by decide
  norm_num [realValue, h]

@[simp] theorem project_zero : project 0 = 0 := by simpa using project_fixes_word zeroWord
@[simp] theorem project_one : project 1 = 1 := by simpa using project_fixes_word oneWord

/-- The native sigmoid word schedule after its exponential call. An overflowing
positive exponential produces zero. Both finite arithmetic stores are rounded.
The caller owes the nonnegative-or-positive-infinite exponential interface. -/
noncomputable def sigmoidAfterExp (mass : Option ℝ≥0) : ℝ :=
  match mass with
  | none => 0
  | some m => project (1 / project (1 + (m : ℝ)))

theorem sigmoidAfterExp_range (mass : Option ℝ≥0) :
    0 ≤ sigmoidAfterExp mass ∧ sigmoidAfterExp mass ≤ 1 := by
  cases mass with
  | none => simp [sigmoidAfterExp]
  | some m =>
    have hm : (1 : ℝ) ≤ 1 + (m : ℝ) := by linarith [m.property]
    have hd : (1 : ℝ) ≤ project (1 + (m : ℝ)) := by simpa using project_monotone hm
    have hpos : 0 < project (1 + (m : ℝ)) := lt_of_lt_of_le zero_lt_one hd
    have hlo : 0 ≤ 1 / project (1 + (m : ℝ)) := (one_div_pos.mpr hpos).le
    have hhi : 1 / project (1 + (m : ℝ)) ≤ 1 := (div_le_iff₀ hpos).mpr (by simpa using hd)
    exact ⟨by simpa [sigmoidAfterExp] using project_monotone hlo,
           by simpa [sigmoidAfterExp] using project_monotone hhi⟩

end VerificationKernel.Kernel.Binary32

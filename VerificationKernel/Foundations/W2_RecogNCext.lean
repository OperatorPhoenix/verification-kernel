import Mathlib

/-!
W2_RECOG (A13-Opus FULL derivation swarm, wave 2, stage DERIVE, 2026-11-14). UNREAD BY FABLE.

THEOREM NC, the monotone-chain comparison, in the abstract form the recognizer R-NC needs.

* `nearest_mono`: ANY nearest-point rounding onto ANY set of rationals is monotone, whatever its tie rule.
  IEEE 754 binary64 round-to-nearest-even on the finite range is one such rounding (onto the finite binary64
  values), so this is the dialect content of Lemma M; no binary64 model is needed for the monotonicity.
* `chain_monoOrAnti`: a chain of steps v ↦ r (v ∘ c) with fixed constants c (add, multiply, divide, subtract
  from, max/min with a constant), each followed by a nearest rounding, is monotone or antitone in v.
  No sign premise on the constants: the sign fixes the direction, never the existence.
* `cut_of_mono` / `cut_of_anti`: a comparison of a monotone or antitone function of a natural number with any
  constant is a CUT: an up-set [t, ∞) or a down-set [0, t) (both include the empty and the full set).
* `theorem_NC`: the composition: on every fiber, a comparison whose operand is a chain over one natural-number
  coordinate that occurs once is a cut in that coordinate.
* `theorem_NC_int`: the same over ℤ (derived coordinates such as a = c3 - 20 c1 or D = T - F).
* `parity_not_cut`: the criterion IsCut fails on a planted non-monotone predicate (planted both ways).
* `round_isNearest`: a non-identity inhabitant of `IsNearest` (rounding to the integers), so the premise is
  not hollow.
-/

namespace W2RecogB

/-- `r` is a nearest-point rounding onto `S`: it lands in `S` and no point of `S` is strictly closer. -/
def IsNearest (S : Set ℚ) (r : ℚ → ℚ) : Prop :=
  ∀ y, r y ∈ S ∧ ∀ s ∈ S, |y - r y| ≤ |y - s|

/-- Any nearest-point rounding is monotone (any tie rule). -/
theorem nearest_mono {S : Set ℚ} {r : ℚ → ℚ} (h : IsNearest S r) : Monotone r := by
  intro y1 y2 hle
  by_contra hlt
  push Not at hlt
  obtain ⟨h1S, h1⟩ := h y1
  obtain ⟨h2S, h2⟩ := h y2
  have a := (sq_le_sq).mpr (h1 (r y2) h2S)
  have b := (sq_le_sq).mpr (h2 (r y1) h1S)
  have e1 : r y2 + r y1 ≤ 2 * y1 := by nlinarith
  have e2 : 2 * y2 ≤ r y2 + r y1 := by nlinarith
  have hy : y1 = y2 := by linarith
  rw [hy] at hlt
  exact lt_irrefl _ hlt

/-- The steps of a binary64 chain with a fiber constant `c`. -/
inductive Step
  | addC (c : ℚ)
  | mulC (c : ℚ)
  | divC (c : ℚ)
  | csub (c : ℚ)
  | maxC (c : ℚ)
  | minC (c : ℚ)

/-- One step's realized value: the exact operation, then the rounding (max/min are exact). -/
def Step.eval (r : ℚ → ℚ) : Step → ℚ → ℚ
  | .addC c, v => r (v + c)
  | .mulC c, v => r (v * c)
  | .divC c, v => r (v / c)
  | .csub c, v => r (c - v)
  | .maxC c, v => max v c
  | .minC c, v => min v c

def MonoOrAnti (f : ℚ → ℚ) : Prop := Monotone f ∨ Antitone f

theorem step_monoOrAnti {S : Set ℚ} {r : ℚ → ℚ} (h : IsNearest S r) (s : Step) :
    MonoOrAnti (s.eval r) := by
  have hr := nearest_mono h
  cases s with
  | addC c =>
    left; intro a b hab; exact hr (by linarith)
  | mulC c =>
    rcases le_total 0 c with hc | hc
    · left; intro a b hab; exact hr (mul_le_mul_of_nonneg_right hab hc)
    · right; intro a b hab; exact hr (mul_le_mul_of_nonpos_right hab hc)
  | divC c =>
    rcases le_total 0 c with hc | hc
    · left; intro a b hab; exact hr (div_le_div_of_nonneg_right hab hc)
    · right; intro a b hab
      show r (b / c) ≤ r (a / c)
      apply hr
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right hab (inv_nonpos.mpr hc)
  | csub c =>
    right; intro a b hab; exact hr (by linarith)
  | maxC c =>
    left; intro a b hab; exact max_le_max hab le_rfl
  | minC c =>
    left; intro a b hab; exact min_le_min hab le_rfl

/-- A chain: steps applied left to right. -/
def evalChain (r : ℚ → ℚ) : List Step → ℚ → ℚ
  | [], v => v
  | s :: ss, v => evalChain r ss (s.eval r v)

theorem chain_monoOrAnti {S : Set ℚ} {r : ℚ → ℚ} (h : IsNearest S r) :
    ∀ ss : List Step, MonoOrAnti (evalChain r ss)
  | [] => Or.inl (fun _ _ hab => hab)
  | s :: ss => by
    have ih := chain_monoOrAnti h ss
    have hs := step_monoOrAnti h s
    show MonoOrAnti (fun v => evalChain r ss (s.eval r v))
    rcases ih with ih | ih <;> rcases hs with hs | hs
    · exact Or.inl (ih.comp hs)
    · exact Or.inr (ih.comp_antitone hs)
    · exact Or.inr (ih.comp_monotone hs)
    · exact Or.inl (ih.comp hs)

/-- A cut of the naturals: an up-set [t, ∞) or a down-set [0, t). -/
def IsCut (P : ℕ → Prop) : Prop :=
  (∃ t, ∀ n, P n ↔ t ≤ n) ∨ (∃ t, ∀ n, P n ↔ n < t)

theorem cut_of_upset {P : ℕ → Prop} (hP : ∀ m n, m ≤ n → P m → P n) : IsCut P := by
  classical
  by_cases h : ∃ n, P n
  · left
    exact ⟨Nat.find h, fun n => ⟨fun hn => Nat.find_min' h hn,
      fun hn => hP _ _ hn (Nat.find_spec h)⟩⟩
  · right
    exact ⟨0, fun n => ⟨fun hn => (h ⟨n, hn⟩).elim, fun hn => absurd hn (Nat.not_lt_zero _)⟩⟩

theorem cut_of_downset {P : ℕ → Prop} (hP : ∀ m n, m ≤ n → P n → P m) : IsCut P := by
  classical
  by_cases h : ∃ n, ¬ P n
  · right
    refine ⟨Nat.find h, fun n => ⟨fun hn => ?_, fun hn => ?_⟩⟩
    · by_contra hc
      push Not at hc
      exact (Nat.find_spec h) (hP _ _ hc hn)
    · by_contra hc
      exact (Nat.find_min h hn) hc
  · left
    push Not at h
    exact ⟨0, fun n => ⟨fun _ => Nat.zero_le _, fun _ => h n⟩⟩

/-- The four comparison forms of the source: `value ≥ σ`, `value > σ`, `value ≤ σ`, `value < σ`. -/
inductive Cmp
  | ge | gt | le | lt

def Cmp.holds : Cmp → ℚ → ℚ → Prop
  | .ge, v, σ => σ ≤ v
  | .gt, v, σ => σ < v
  | .le, v, σ => v ≤ σ
  | .lt, v, σ => v < σ

theorem cut_of_mono {f : ℕ → ℚ} (hf : Monotone f) (c : Cmp) (σ : ℚ) :
    IsCut (fun n => c.holds (f n) σ) := by
  cases c with
  | ge => exact cut_of_upset (fun m n hmn hm => le_trans hm (hf hmn))
  | gt => exact cut_of_upset (fun m n hmn hm => lt_of_lt_of_le hm (hf hmn))
  | le => exact cut_of_downset (fun m n hmn hn => le_trans (hf hmn) hn)
  | lt => exact cut_of_downset (fun m n hmn hn => lt_of_le_of_lt (hf hmn) hn)

theorem cut_of_anti {f : ℕ → ℚ} (hf : Antitone f) (c : Cmp) (σ : ℚ) :
    IsCut (fun n => c.holds (f n) σ) := by
  cases c with
  | ge => exact cut_of_downset (fun m n hmn hn => le_trans hn (hf hmn))
  | gt => exact cut_of_downset (fun m n hmn hn => lt_of_lt_of_le hn (hf hmn))
  | le => exact cut_of_upset (fun m n hmn hm => le_trans (hf hmn) hm)
  | lt => exact cut_of_upset (fun m n hmn hm => lt_of_le_of_lt (hf hmn) hm)

/-- THEOREM NC. On a fiber (every other leaf fixed into the chain's constants), a comparison of a binary64
chain over one natural coordinate `n` (entering by its exact value, or by a rounded conversion, which is the
step `addC 0`) with a constant `σ` is a cut in `n`. -/
theorem theorem_NC {S : Set ℚ} {r : ℚ → ℚ} (h : IsNearest S r) (ss : List Step) (c : Cmp) (σ : ℚ) :
    IsCut (fun n : ℕ => c.holds (evalChain r ss (n : ℚ)) σ) := by
  have hcast : Monotone (fun n : ℕ => (n : ℚ)) := fun a b hab => by show (a : ℚ) ≤ (b : ℚ); exact_mod_cast hab
  rcases chain_monoOrAnti h ss with hm | ha
  · exact cut_of_mono (hm.comp hcast) c σ
  · exact cut_of_anti (ha.comp_monotone hcast) c σ

/-- The ℤ form, for derived coordinates. A predicate on ℤ is an up-set, a down-set, or (here) given by a
monotone/antitone comparison; we state the up-set case: it is empty, all of ℤ, or [t, ∞). -/
def IsUpCutZ (P : ℤ → Prop) : Prop :=
  (∀ z, ¬ P z) ∨ (∀ z, P z) ∨ (∃ t, ∀ z, P z ↔ t ≤ z)

theorem upcutZ_of_upset {P : ℤ → Prop} (hP : ∀ m n, m ≤ n → P m → P n) : IsUpCutZ P := by
  classical
  by_cases hne : ∃ z, P z
  · by_cases hall : ∀ z, P z
    · exact Or.inr (Or.inl hall)
    · push Not at hall
      obtain ⟨b, hb⟩ := hall
      have hbdd : ∃ lb : ℤ, ∀ z, P z → lb ≤ z := ⟨b, fun z hz => by
        by_contra hc; push Not at hc; exact hb (hP _ _ hc.le hz)⟩
      obtain ⟨t, ht, hmin⟩ := Int.exists_least_of_bdd hbdd hne
      exact Or.inr (Or.inr ⟨t, fun z => ⟨fun hz => hmin z hz, fun hz => hP _ _ hz ht⟩⟩)
  · push Not at hne
    exact Or.inl hne

theorem theorem_NC_int {S : Set ℚ} {r : ℚ → ℚ} (h : IsNearest S r) (ss : List Step) (σ : ℚ)
    (hm : Monotone (evalChain r ss)) :
    IsUpCutZ (fun z : ℤ => σ ≤ evalChain r ss (z : ℚ)) := by
  have hcast : Monotone (fun z : ℤ => (z : ℚ)) := fun a b hab => by show (a : ℚ) ≤ (b : ℚ); exact_mod_cast hab
  exact upcutZ_of_upset (fun m n hmn hm' => le_trans hm' ((hm.comp hcast) hmn))

/-- The criterion is not hollow: a planted non-monotone predicate is not a cut. -/
theorem parity_not_cut : ¬ IsCut (fun n => n % 2 = 1) := by
  rintro (⟨t, ht⟩ | ⟨t, ht⟩)
  · -- up-set: both 2t+1 (odd, ≥ t) and 2t+2 (even, ≥ t) would be in it
    have h1 := (ht (2 * t + 2)).mpr (by omega)
    omega
  · -- down-set: 1 is odd, so 1 < t; then 0 < t gives 0 odd
    have h1 := (ht 1).mp (by norm_num)
    have h0 := (ht 0).mpr (by omega)
    norm_num at h0

/-- A non-identity inhabitant of the rounding premise: rounding to the nearest integer. -/
theorem round_isNearest : IsNearest (Set.range (fun z : ℤ => (z : ℚ))) (fun y => ((round y : ℤ) : ℚ)) := by
  intro y
  refine ⟨⟨round y, rfl⟩, ?_⟩
  rintro s ⟨z, rfl⟩
  exact round_le y z

/-- And the identity onto ℚ (the exact reading) is the degenerate inhabitant. -/
theorem id_isNearest : IsNearest Set.univ (fun y => y) := by
  intro y
  exact ⟨Set.mem_univ _, fun s _ => by simp⟩

/-- Non-vacuity on a concrete rounded chain: with rounding to integers, n ↦ round(round(n / 3) * 2) ≥ 4 is the
cut n ≥ 5 (n = 4: round(4/3) = 1, 2 < 4; n = 5: round(5/3) = 2, 4 ≥ 4). Checked at the two sides. -/
example : (((round ((((round ((4 : ℚ) / 3) : ℤ) : ℚ) * 2)) : ℤ) : ℚ) < 4) := by norm_num [round_eq]
example : (4 : ℚ) ≤ (((round ((((round ((5 : ℚ) / 3) : ℤ) : ℚ) * 2)) : ℤ) : ℚ)) := by norm_num [round_eq]


/-! ## W2_RECOG BREAK additions (A13-Opus wave 2, stage BREAK, 2026-11-14). UNBROKEN.
R-NC accepts a cut coordinate on the RIGHT of a division ("Div(right)"), e.g. S in N/S, position in
z / max(1, p/4), D in F / (D * rho). The DERIVE Lean has no such step. These close that gap under a
positivity premise, and plant both ways that the premise (and a guard-free piece structure) is needed. -/

/-- The reciprocal step v ↦ r (c / v) on positive inputs is antitone when c ≥ 0. -/
theorem recip_anti {S : Set ℚ} {r : ℚ → ℚ} (h : IsNearest S r) {c : ℚ} (hc : 0 ≤ c) {a b : ℚ}
    (ha : 0 < a) (hab : a ≤ b) : r (c / b) ≤ r (c / a) := by
  apply nearest_mono h
  have hb : 0 < b := lt_of_lt_of_le ha hab
  gcongr

/-- ... and monotone when c ≤ 0. -/
theorem recip_mono {S : Set ℚ} {r : ℚ → ℚ} (h : IsNearest S r) {c : ℚ} (hc : c ≤ 0) {a b : ℚ}
    (ha : 0 < a) (hab : a ≤ b) : r (c / a) ≤ r (c / b) := by
  apply nearest_mono h
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hnc : 0 ≤ -c := by linarith
  have h1 : (-c) / b ≤ (-c) / a := by gcongr
  rw [neg_div, neg_div] at h1
  linarith

/-- THEOREM NC with a reciprocal step: an inner chain over the natural coordinate, kept positive on
every n, then v ↦ r (c0 / v), then an outer chain, compared with a constant: a cut in n. -/
theorem theorem_NC_recip {S : Set ℚ} {r : ℚ → ℚ} (h : IsNearest S r)
    (inner outer : List Step) (c0 : ℚ) (cmp : Cmp) (σ : ℚ)
    (hpos : ∀ n : ℕ, 0 < evalChain r inner (n : ℚ)) :
    IsCut (fun n : ℕ => cmp.holds (evalChain r outer (r (c0 / evalChain r inner (n : ℚ)))) σ) := by
  have hcast : Monotone (fun n : ℕ => (n : ℚ)) := fun a b hab => by
    show (a : ℚ) ≤ (b : ℚ); exact_mod_cast hab
  have hg : Monotone (fun n : ℕ => evalChain r inner (n : ℚ)) ∨
      Antitone (fun n : ℕ => evalChain r inner (n : ℚ)) := by
    rcases chain_monoOrAnti h inner with hm | ha
    · exact Or.inl (hm.comp hcast)
    · exact Or.inr (ha.comp_monotone hcast)
  have hk : Monotone (fun n : ℕ => r (c0 / evalChain r inner (n : ℚ))) ∨
      Antitone (fun n : ℕ => r (c0 / evalChain r inner (n : ℚ))) := by
    rcases le_total 0 c0 with hc | hc <;> rcases hg with hg | hg
    · right; intro m n hmn; exact recip_anti h hc (hpos m) (hg hmn)
    · left; intro m n hmn; exact recip_anti h hc (hpos n) (hg hmn)
    · left; intro m n hmn; exact recip_mono h hc (hpos m) (hg hmn)
    · right; intro m n hmn; exact recip_mono h hc (hpos n) (hg hmn)
  rcases chain_monoOrAnti h outer with ho | ho <;> rcases hk with hk | hk
  · exact cut_of_mono (ho.comp hk) cmp σ
  · exact cut_of_anti (ho.comp_antitone hk) cmp σ
  · exact cut_of_anti (ho.comp_monotone hk) cmp σ
  · exact cut_of_mono (ho.comp hk) cmp σ

/-- Planted: without the positivity premise a reciprocal comparison is not a cut (R-NC's `recip_unguarded`
plant, which R-NC accepts as CHAIN). Lean's x / 0 = 0; Python raises there. -/
theorem recip_unguarded_not_cut : ¬ IsCut (fun n : ℕ => (1/2 : ℚ) < 3 / ((n : ℚ) - 5)) := by
  rintro (⟨t, ht⟩ | ⟨t, ht⟩)
  · have h6 := (ht 6).mp (by norm_num)
    have h11 := (ht 11).mpr (by omega)
    norm_num at h11
  · have h6 := (ht 6).mp (by norm_num)
    have h0 := (ht 0).mpr (by omega)
    norm_num at h0

/-- Planted: a piece guard on the cut variable breaks the composition (R-NC's `plateau` plant and the
shape of chardet's distribution value: SURE_NO = 0.01 while F ≤ 3, then F / (D·ρ)). -/
def plateau (n : ℕ) : ℚ := if n ≤ 3 then 1/100 else (n : ℚ) / 60000

theorem plateau_not_cut : ¬ IsCut (fun n => (1/200 : ℚ) < plateau n) := by
  rintro (⟨t, ht⟩ | ⟨t, ht⟩)
  · have h0 := (ht 0).mp (by norm_num [plateau])
    have h4 := (ht 4).mpr (by omega)
    norm_num [plateau] at h4
  · have h400 := (ht 400).mp (by norm_num [plateau])
    have h4 := (ht 4).mpr (by omega)
    norm_num [plateau] at h4

/-- The single-byte cap (r ≥ 1 ↦ 0.99) composed with a rival σ in (0.99, 1): the first-strict-maximum cell is
the conjunction of two cuts in the coordinate (an interval [N⁺, N_cap)), the shape witnessed natively by W2. -/
theorem cap_cell_two_cuts {f : ℕ → ℚ} (hf : Monotone f) {σ : ℚ} (hσ : 99/100 < σ) :
    (∀ n, (σ < (if 1 ≤ f n then (99/100 : ℚ) else f n)) ↔ (σ < f n ∧ f n < 1)) ∧
    IsCut (fun n => σ < f n) ∧ IsCut (fun n => f n < 1) := by
  refine ⟨fun n => ?_, cut_of_mono hf Cmp.gt σ, cut_of_mono hf Cmp.lt 1⟩
  by_cases h : 1 ≤ f n
  · rw [if_pos h]
    constructor
    · intro h1
      exact absurd h1 (not_lt.mpr hσ.le)
    · rintro ⟨_, h2⟩
      exact absurd h2 (not_lt.mpr h)
  · rw [if_neg h]
    exact ⟨fun h1 => ⟨h1, not_le.mp h⟩, fun h1 => h1.1⟩

end W2RecogB

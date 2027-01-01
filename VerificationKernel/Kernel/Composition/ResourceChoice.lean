import VerificationKernel.Kernel.Semantics.Simulation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Resource Choice

Execute feasible resource plans and fold the complete affine-price alternatives with their native tie rule.
-/

section

/-! A generic safe attaining execution for a downward-closed resource family.
The target is fixed during an invocation. These are source action contracts,
not an inference from a terminal optimum to safe execution. -/
namespace VerificationKernel.Mechanics.Recovered.ResourceExecution

variable {J : Type*} [DecidableEq J]
abbrev State (J : Type*) := Finset J × Finset J

def rank (X : Finset J) (s : State J) : ℕ :=
  (s.1 \ X).card + (X \ s.1).card + (s.2 ∩ X).card

def Closed (F : Finset J → Prop) : Prop :=
  ∀ ⦃Q T⦄, Q ⊆ T → F T → F Q

inductive Step (F : Finset J → Prop) (X : Finset J) : State J → State J → Prop
  | release (Q B : Finset J) (i : J) (hq : i ∈ Q) (hx : i ∉ X) :
      Step F X (Q,B) (Q.erase i,B)
  | prepare (Q B : Finset J) (i : J) (hx : i ∈ X) (hq : i ∉ Q)
      (safe : F (insert i Q)) : Step F X (Q,B) (insert i Q,B)
  | process (Q B : Finset J) (i : J) (hb : i ∈ B) (hx : i ∈ X)
      (hq : i ∈ Q) : Step F X (Q,B) (Q,B.erase i)

theorem safe_step {F : Finset J → Prop} (hf : Closed F) {X : Finset J}
    {s t : State J} (hs : F s.1) (h : Step F X s t) : F t.1 := by
  cases h with
  | release Q B i hq hx => exact hf (Finset.erase_subset i Q) hs
  | prepare Q B i hx hq safe => exact safe
  | process Q B i hb hx hq => exact hs

theorem release_rank (Q B X : Finset J) (i : J) (hq : i ∈ Q) (hx : i ∉ X) :
    rank X (Q.erase i,B) + 1 = rank X (Q,B) := by
  have h₁ : Q.erase i \ X = (Q \ X).erase i := by ext a; simp; tauto
  have h₂ : X \ Q.erase i = X \ Q := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨ha,h⟩; exact ⟨ha, fun haq => h ⟨by intro e; subst a; exact hx ha,haq⟩⟩
    · rintro ⟨ha,h⟩; exact ⟨ha, fun hq => h hq.2⟩
  have hcard := Finset.card_erase_add_one (s := Q \ X) (a := i)
    (Finset.mem_sdiff.mpr ⟨hq,hx⟩)
  simp only [rank, h₁, h₂]
  omega

theorem prepare_rank (Q B X : Finset J) (i : J) (hx : i ∈ X) (hq : i ∉ Q) :
    rank X (insert i Q,B) + 1 = rank X (Q,B) := by
  have h₁ : insert i Q \ X = Q \ X := by ext a; simp; aesop
  have h₂ : X \ insert i Q = (X \ Q).erase i := by ext a; simp; tauto
  have hcard := Finset.card_erase_add_one (s := X \ Q) (a := i)
    (Finset.mem_sdiff.mpr ⟨hx,hq⟩)
  simp only [rank, h₁, h₂]
  omega

theorem process_rank (Q B X : Finset J) (i : J) (hb : i ∈ B) (hx : i ∈ X) :
    rank X (Q,B.erase i) + 1 = rank X (Q,B) := by
  have h₁ : B.erase i ∩ X = (B ∩ X).erase i := by ext a; simp
  have hcard := Finset.card_erase_add_one (s := B ∩ X) (a := i)
    (Finset.mem_inter.mpr ⟨hb,hx⟩)
  simp only [rank, h₁]
  omega

theorem unit_drop {F : Finset J → Prop} {X : Finset J} {s t : State J}
    (h : Step F X s t) : rank X t + 1 = rank X s := by
  cases h with
  | release Q B i hq hx => exact release_rank Q B X i hq hx
  | prepare Q B i hx hq safe => exact prepare_rank Q B X i hx hq
  | process Q B i hb hx hq => exact process_rank Q B X i hb hx

theorem progress {F : Finset J → Prop} (hf : Closed F) {X : Finset J}
    (hx : F X) (s : State J) (h : 0 < rank X s) : ∃ t, Step F X s t := by
  rcases s with ⟨Q,B⟩
  by_cases he : Q \ X = ∅
  · have hsub : Q ⊆ X := Finset.sdiff_eq_empty_iff_subset.mp he
    by_cases hm : X \ Q = ∅
    · have eq : Q = X := Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hm)
      have hc : 0 < (B ∩ X).card := by simpa [rank, he, hm] using h
      obtain ⟨i,hi⟩ := Finset.card_pos.mp hc
      exact ⟨(Q,B.erase i), Step.process Q B i (Finset.mem_inter.mp hi).1
        (Finset.mem_inter.mp hi).2 (eq ▸ (Finset.mem_inter.mp hi).2)⟩
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hm
      obtain ⟨hix,hiq⟩ := Finset.mem_sdiff.mp hi
      have hs : insert i Q ⊆ X := Finset.insert_subset hix hsub
      exact ⟨(insert i Q,B), Step.prepare Q B i hix hiq (hf hs hx)⟩
  · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨hiq,hix⟩ := Finset.mem_sdiff.mp hi
    exact ⟨(Q.erase i,B), Step.release Q B i hiq hix⟩

theorem zero_iff (X : Finset J) (s : State J) :
    rank X s = 0 ↔ s.1 = X ∧ Disjoint s.2 X := by
  rcases s with ⟨Q,B⟩
  change (Q \ X).card + (X \ Q).card + (B ∩ X).card = 0 ↔ Q = X ∧ Disjoint B X
  constructor
  · intro h
    have hq : (Q \ X).card = 0 := by omega
    have hx : (X \ Q).card = 0 := by omega
    have hb : (B ∩ X).card = 0 := by omega
    exact ⟨Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hq))
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hx)),
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hb)⟩
  · rintro ⟨hq,hb⟩
    simp [hq, Finset.disjoint_iff_inter_eq_empty.mp hb]

theorem unselected_preserved {F : Finset J → Prop} {X : Finset J} {s t : State J}
    (h : Step F X s t) : t.2 \ X = s.2 \ X := by
  cases h with
  | release => rfl
  | prepare => rfl
  | process Q B i hb hx hq => ext a; simp; aesop

theorem reaches_terminal {F : Finset J → Prop} (hf : Closed F) {X : Finset J}
    (hx : F X) (s : State J) :
    ∃ t, Relation.ReflTransGen (Step F X) s t ∧ rank X t = 0 := by
  have aux : ∀ n, ∀ s : State J, rank X s = n →
      ∃ t, Relation.ReflTransGen (Step F X) s t ∧ rank X t = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs
      by_cases hn : n = 0
      · exact ⟨s, Relation.ReflTransGen.refl, hs.trans hn⟩
      · obtain ⟨u,hu⟩ := progress hf hx s (by omega)
        have hd := unit_drop hu
        obtain ⟨t,ht,hz⟩ := ih (rank X u) (by omega) u rfl
        exact ⟨t, ht.head hu, hz⟩
  exact aux (rank X s) s rfl

theorem path_safe {F : Finset J → Prop} (hf : Closed F) {X : Finset J}
    {s t : State J} (h : Relation.ReflTransGen (Step F X) s t) (hs : F s.1) : F t.1 := by
  induction h with
  | refl => exact hs
  | @tail b c _ hstep ih => exact safe_step hf ih hstep

theorem path_unselected {F : Finset J → Prop} {X : Finset J}
    {s t : State J} (h : Relation.ReflTransGen (Step F X) s t) : t.2 \ X = s.2 \ X := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (unselected_preserved hstep).trans ih

theorem terminal_image {F : Finset J → Prop} {X : Finset J} {s t : State J}
    (h : Relation.ReflTransGen (Step F X) s t) (hz : rank X t = 0) :
    t = (X, s.2 \ X) := by
  obtain ⟨hq,hb⟩ := (zero_iff X t).mp hz
  have he := path_unselected h
  have hdiff : t.2 \ X = t.2 := Finset.sdiff_eq_self_iff_disjoint.mpr hb
  exact Prod.ext hq (hdiff.symm.trans he)

end VerificationKernel.Mechanics.Recovered.ResourceExecution

end

section

/-! The exact incentive boundary for non-idling on the complete finite carrier.
The collective interaction vanishes at empty and singleton selections; it is
otherwise unrestricted. Actual native tie correspondence is separately bound. -/
namespace VerificationKernel.Mechanics.Recovered.ResourcePlanning
open scoped BigOperators

variable {J : Type*} [DecidableEq J]

def work (Q X : Finset J) : ℕ := (Q \ X).card + (X \ Q).card + X.card
def cost (Q X : Finset J) (r : J → ℝ) (K : Finset J → ℝ) : ℝ :=
  (work Q X : ℝ) - ∑ i ∈ X, r i + K X
def Eligible (F : Finset J → Prop) (B X : Finset J) : Prop := F X ∧ X ⊆ B
def Minimum (F : Finset J → Prop) (B Q X : Finset J)
    (r : J → ℝ) (K : Finset J → ℝ) : Prop :=
  ∀ Y, Eligible F B Y → cost Q X r K ≤ cost Q Y r K

theorem work_empty (Q : Finset J) : work Q ∅ = Q.card := by simp [work]

theorem work_singleton_absent (Q : Finset J) (i : J) (h : i ∉ Q) :
    work Q {i} = Q.card + 2 := by
  have he : Q \ {i} = Q := by ext a; simp; aesop
  have hs : ({i} : Finset J) \ Q = {i} := by ext a; simp; aesop
  simp [work, he, hs]

theorem work_singleton_present (Q : Finset J) (i : J) (h : i ∈ Q) :
    work Q {i} = Q.card := by
  have he : Q \ {i} = Q.erase i := by ext a; simp; tauto
  have hs : ({i} : Finset J) \ Q = ∅ := by ext a; simp; aesop
  have hc := Finset.card_erase_add_one h
  simpa [work, he, hs] using hc

theorem singleton_margin (Q : Finset J) (i : J) (r : J → ℝ) (K : Finset J → ℝ)
    (h₀ : K ∅ = 0) (h₁ : K {i} = 0) :
    cost Q {i} r K - cost Q ∅ r K = 2 - 2*(if i ∈ Q then 1 else 0) - r i := by
  by_cases h : i ∈ Q
  · simp [cost, work_empty, work_singleton_present Q i h, h₀, h₁, h]
  · simp [cost, work_empty, work_singleton_absent Q i h, h₀, h₁, h]
    ring

theorem nonempty_selected (F : Finset J → Prop) (B Q X : Finset J)
    (r : J → ℝ) (K : Finset J → ℝ) (hf : ∀ i, F {i})
    (hb : B.Nonempty) (hr : ∀ i, 2 < r i)
    (h₀ : K ∅ = 0) (h₁ : ∀ i, K {i} = 0)
    (hm : Minimum F B Q X r K) : X.Nonempty := by
  by_contra hn
  have hx : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨i,hi⟩ := hb
  have hmin := hm {i} ⟨hf i, Finset.singleton_subset_iff.mpr hi⟩
  rw [hx] at hmin
  have he := singleton_margin Q i r K h₀ (h₁ i)
  have hri := hr i
  by_cases hq : i ∈ Q <;> simp only [hq, if_true, if_false] at he <;> linarith

theorem cold_singleton_idle (F : Finset J → Prop) (i : J)
    (r : J → ℝ) (K : Finset J → ℝ) (hr : r i ≤ 2)
    (h₀ : K ∅ = 0) (h₁ : K {i} = 0) :
    Minimum F {i} ∅ ∅ r K := by
  intro Y hy
  rcases Finset.subset_singleton_iff.mp hy.2 with he | he
  · subst Y; exact le_rfl
  · subst Y
    have h := singleton_margin (∅ : Finset J) i r K h₀ h₁
    simp at h
    linarith

theorem uniform_progress_iff (F : Finset J → Prop) (r : J → ℝ)
    (K : Finset J → ℝ) (hf₀ : F ∅) (hf₁ : ∀ i, F {i})
    (h₀ : K ∅ = 0) (h₁ : ∀ i, K {i} = 0) :
    (∀ Q B X, F Q → B.Nonempty → Eligible F B X →
      Minimum F B Q X r K → X.Nonempty) ↔ ∀ i, 2 < r i := by
  constructor
  · intro h i
    by_contra hn
    have hi : r i ≤ 2 := le_of_not_gt hn
    have hc := h ∅ {i} ∅ hf₀ (Finset.singleton_nonempty i)
      ⟨hf₀, Finset.empty_subset _⟩ (cold_singleton_idle F i r K hi h₀ (h₁ i))
    exact Finset.not_nonempty_empty hc
  · intro hr Q B X _ hb _ hm
    exact nonempty_selected F B Q X r K hf₁ hb hr h₀ h₁ hm

theorem selected_rank (Q B X : Finset J) (hx : X ⊆ B) :
    ResourceExecution.rank X (Q,B) = work Q X := by
  have hi : B ∩ X = X := Finset.inter_eq_right.mpr hx
  simp [ResourceExecution.rank, work, hi]

theorem enclosing_minimum {Z : Type*} (F : Finset J → Prop) (B Q X : Finset J)
    (z : Z) (r : Z → J → ℝ) (K : Z → Finset J → ℝ) (L : Z → ℝ)
    (h : ∀ w Y, Eligible F B Y →
      cost Q X (r z) (K z) + L z ≤ cost Q Y (r w) (K w) + L w) :
    Minimum F B Q X (r z) (K z) := by
  intro Y hy
  have hm := h z Y hy
  linarith

theorem enclosing_progress {Z : Type*} (F : Finset J → Prop) (B Q X : Finset J)
    (z : Z) (r : Z → J → ℝ) (K : Z → Finset J → ℝ) (L : Z → ℝ)
    (hf : ∀ i, F {i}) (hb : B.Nonempty) (hr : ∀ w i, 2 < r w i)
    (h₀ : ∀ w, K w ∅ = 0) (h₁ : ∀ w i, K w {i} = 0)
    (h : ∀ w Y, Eligible F B Y →
      cost Q X (r z) (K z) + L z ≤ cost Q Y (r w) (K w) + L w) :
    X.Nonempty :=
  nonempty_selected F B Q X (r z) (K z) hf hb (hr z) (h₀ z) (h₁ z)
    (enclosing_minimum F B Q X z r K L h)

end VerificationKernel.Mechanics.Recovered.ResourcePlanning

end

section

/-! Complete fields need not vanish on singleton choices. Extract their actual
singleton responses, retain the baseline, and reuse CRC's progress comparison.
The extraction is an exact identity, not a change to native evaluation order. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentChoice
open scoped BigOperators
open ResourcePlanning
variable {J : Type*} [DecidableEq J]

def singletonLoad (K : Finset J → ℝ) (i : J) : ℝ := K {i}-K ∅
def effectiveReward (r : J → ℝ) (K : Finset J → ℝ) (i : J) : ℝ := r i-singletonLoad K i
def collectiveRest (K : Finset J → ℝ) (X : Finset J) : ℝ :=
  K X-K ∅-∑ i ∈ X, singletonLoad K i

omit [DecidableEq J] in
theorem rest_empty (K : Finset J → ℝ) : collectiveRest K ∅ = 0 := by simp [collectiveRest]

omit [DecidableEq J] in
theorem rest_singleton (K : Finset J → ℝ) (i : J) : collectiveRest K {i} = 0 := by
  simp [collectiveRest, singletonLoad]

theorem complete_field_decomposition (Q X : Finset J) (r : J → ℝ) (K : Finset J → ℝ) :
    cost Q X r K = cost Q X (effectiveReward r K) (collectiveRest K) + K ∅ := by
  simp only [cost, effectiveReward, collectiveRest, Finset.sum_sub_distrib]
  ring

theorem complete_singleton_margin (Q : Finset J) (i : J)
    (r : J → ℝ) (K : Finset J → ℝ) :
    cost Q {i} r K-cost Q ∅ r K =
      2-2*(if i ∈ Q then 1 else 0)-effectiveReward r K i := by
  rw [complete_field_decomposition Q {i}, complete_field_decomposition Q ∅]
  have h := singleton_margin Q i (effectiveReward r K) (collectiveRest K)
    (rest_empty K) (rest_singleton K i)
  linarith

/-- One actually eligible improving singleton suffices; unavailable records
need not acquire a false feasible-singleton contract. All rivals remain in the
minimum premise. -/
theorem available_progress (F : Finset J → Prop) (B Q X : Finset J)
    (r : J → ℝ) (K : Finset J → ℝ)
    (available : ∃ i ∈ B, F {i} ∧ 2 < effectiveReward r K i)
    (minimum : Minimum F B Q X r K) : X.Nonempty := by
  by_contra hn
  have hx := Finset.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨i,hi,hf,hr⟩ := available
  have hm := minimum {i} ⟨hf,Finset.singleton_subset_iff.mpr hi⟩
  rw [hx] at hm
  have hd := complete_singleton_margin Q i r K
  by_cases hq : i ∈ Q <;> simp only [hq,if_true,if_false] at hd <;> linarith

/-- A complete native minimum cannot be idle when an admitted singleton beats
it by more than the retained one-sided arithmetic contact. This is a bounded
native consequence, not equality of real/native fields. -/
theorem native_available_progress (F : Finset J → Prop) (B Q X : Finset J)
    (r : J → ℝ) (K native : Finset J → ℝ) (delta : J → ℝ)
    (available : ∃ i ∈ B, F {i} ∧ 2+delta i < effectiveReward r K i)
    (contact : ∀ i ∈ B, F {i} →
      cost Q ∅ r K-cost Q {i} r K-delta i ≤ native ∅-native {i})
    (minimum : ∀ Y, Eligible F B Y → native X ≤ native Y) : X.Nonempty := by
  by_contra hn
  have hx := Finset.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨i,hi,hf,hr⟩ := available
  have hm := minimum {i} ⟨hf,Finset.singleton_subset_iff.mpr hi⟩
  rw [hx] at hm
  have hc := contact i hi hf
  have hd := complete_singleton_margin Q i r K
  by_cases hq : i ∈ Q <;> simp only [hq,if_true,if_false] at hd <;> linarith

theorem uniform_progress_complete_field (F : Finset J → Prop) (r : J → ℝ)
    (K : Finset J → ℝ) (hf₀ : F ∅) (hf₁ : ∀ i, F {i}) :
    (∀ Q B X, F Q → B.Nonempty → Eligible F B X → Minimum F B Q X r K → X.Nonempty) ↔
      ∀ i, 2 < effectiveReward r K i := by
  have h := uniform_progress_iff F (effectiveReward r K) (collectiveRest K) hf₀ hf₁
    (rest_empty K) (rest_singleton K)
  have he : ∀ Q B X, Minimum F B Q X r K ↔
      Minimum F B Q X (effectiveReward r K) (collectiveRest K) := by
    intro Q B X
    unfold Minimum
    constructor <;> intro hm Y hy
    · have a := hm Y hy
      rw [complete_field_decomposition Q X, complete_field_decomposition Q Y] at a
      linarith
    · rw [complete_field_decomposition Q X, complete_field_decomposition Q Y]
      have ha := hm Y hy
      linarith
  simp_rw [he]
  exact h

/-- The baseline can depend on the outer context: it belongs in the outer
response even though it cancels in each fixed-context singleton comparison. -/
theorem enclosing_baseline {Z : Type*} (Q X : Finset J) (z : Z)
    (r : Z → J → ℝ) (K : Z → Finset J → ℝ) (L : Z → ℝ) :
    cost Q X (r z) (K z)+L z =
      cost Q X (effectiveReward (r z) (K z)) (collectiveRest (K z))+(K z ∅+L z) := by
  rw [complete_field_decomposition]
  ring

end VerificationKernel.Mechanics.Recovered.ComponentChoice

end

section

/-! Complete first-minimum selection by compositional prefix state.
The values may be the actual native scores; no real/native equality is assumed.
Every rejected candidate remains protected by the prefix invariant. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentChoiceFold

def Prefix (score : ℕ → ℝ) (eligible : ℕ → Prop) (n : ℕ) : Option ℕ → Prop
  | none => ∀ i < n, ¬ eligible i
  | some k => k < n ∧ eligible k ∧
      (∀ i < n, eligible i → score k ≤ score i) ∧
      (∀ i < n, eligible i → score k = score i → k ≤ i)

/-- A first minimum defeats earlier eligible indices strictly and later ones weakly. -/
theorem prefix_some_iff (score : ℕ → ℝ) (eligible : ℕ → Prop) (n a : ℕ) :
    Prefix score eligible n (some a) ↔ a < n ∧ eligible a ∧
      (∀ b < n, eligible b → b < a → score a < score b) ∧
      (∀ b < n, eligible b → a ≤ b → score a ≤ score b) := by
  constructor
  · rintro ⟨ha, he, best, first⟩
    refine ⟨ha, he, ?_, fun b hb eb _ => best b hb eb⟩
    intro b hb eb before
    exact lt_of_le_of_ne (best b hb eb) fun tie => before.not_ge (first b hb eb tie)
  · rintro ⟨ha, he, earlier, later⟩
    refine ⟨ha, he, ?_, ?_⟩
    · intro b hb eb
      exact (lt_or_ge b a).elim (fun h => (earlier b hb eb h).le) (later b hb eb)
    · intro b hb eb tie
      exact Nat.le_of_not_gt fun h => (earlier b hb eb h).ne tie

noncomputable def step (score : ℕ → ℝ) (eligible : ℕ → Prop) [DecidablePred eligible]
    (n : ℕ) (q : Option ℕ) : Option ℕ :=
  if eligible n then
    match q with
    | none => some n
    | some k => if score k ≤ score n then some k else some n
  else q

theorem empty_prefix (score : ℕ → ℝ) (eligible : ℕ → Prop) :
    Prefix score eligible 0 none := by
  intro i hi
  omega

theorem step_preserves (score : ℕ → ℝ) (eligible : ℕ → Prop)
    [DecidablePred eligible] (n : ℕ) (q : Option ℕ)
    (h : Prefix score eligible n q) :
    Prefix score eligible (n+1) (step score eligible n q) := by
  by_cases hn : eligible n
  · cases q with
    | none =>
      simp only [step, hn, if_true, Prefix]
      refine ⟨by omega, True.intro, ?_, ?_⟩
      · intro i hi he
        by_cases hin : i < n
        · exact False.elim (h i hin he)
        · have : i = n := by omega
          subst i
          exact le_refl _
      · intro i hi he _
        by_cases hin : i < n
        · exact False.elim (h i hin he)
        · omega
    | some k =>
      rcases h with ⟨hk,hke,hm,ht⟩
      by_cases hkn : score k ≤ score n
      · simp only [step, hn, hkn, if_true, Prefix]
        refine ⟨by omega,hke,?_,?_⟩
        · intro i hi he
          by_cases hin : i < n
          · exact hm i hin he
          · have : i = n := by omega
            simpa [this] using hkn
        · intro i hi he heq
          by_cases hin : i < n
          · exact ht i hin he heq
          · omega
      · simp only [step, hn, hkn, if_true, if_false, Prefix]
        refine ⟨by omega,True.intro,?_,?_⟩
        · intro i hi he
          by_cases hin : i < n
          · exact (le_of_lt (lt_of_not_ge hkn)).trans (hm i hin he)
          · have : i = n := by omega
            subst i
            exact le_refl _
        · intro i hi he heq
          by_cases hin : i < n
          · have hh := hm i hin he
            have hh' := lt_of_not_ge hkn
            linarith
          · omega
  · cases q with
    | none =>
      simp only [step, hn, if_false, Prefix]
      intro i hi he
      by_cases hin : i < n
      · exact h i hin he
      · have : i = n := by omega
        exact hn (this ▸ he)
    | some k =>
      rcases h with ⟨hk,hke,hm,ht⟩
      simp only [step, hn, if_false, Prefix]
      refine ⟨by omega,hke,?_,?_⟩
      · intro i hi he
        have hin : i < n := by
          by_contra hh
          have : i = n := by omega
          exact hn (this ▸ he)
        exact hm i hin he
      · intro i hi he heq
        have hin : i < n := by
          by_contra hh
          have : i = n := by omega
          exact hn (this ▸ he)
        exact ht i hin he heq

noncomputable def run (score : ℕ → ℝ) (eligible : ℕ → Prop) [DecidablePred eligible] : ℕ → Option ℕ
  | 0 => none
  | n+1 => step score eligible n (run score eligible n)

theorem complete_first_minimum (score : ℕ → ℝ) (eligible : ℕ → Prop)
    [DecidablePred eligible] (n : ℕ) : Prefix score eligible n (run score eligible n) := by
  induction n with
  | zero => exact empty_prefix score eligible
  | succ n ih => exact step_preserves score eligible n _ ih

theorem attained_when_eligible (score : ℕ → ℝ) (eligible : ℕ → Prop)
    [DecidablePred eligible] (n : ℕ) (h : ∃ i < n, eligible i) :
    ∃ k, run score eligible n = some k := by
  have hp := complete_first_minimum score eligible n
  cases hq : run score eligible n with
  | none =>
    rw [hq] at hp
    obtain ⟨i,hi,he⟩ := h
    exact False.elim (hp i hi he)
  | some k => exact ⟨k,rfl⟩

end VerificationKernel.Mechanics.Recovered.ComponentChoiceFold

end

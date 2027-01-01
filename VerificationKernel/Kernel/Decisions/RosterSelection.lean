import VerificationKernel.Kernel.Decisions.PluralityBackfill
import VerificationKernel.Kernel.Discovery.Observation

/-! Strict plurality on a common original, eligible displays, and selection by observations. -/

namespace VerificationKernel.Mechanics.Recovered.RosterSelection

open scoped BigOperators
open PluralityBackfill

section Coalition
variable {X I K : Type*} [DecidableEq I] [DecidableEq K]

/-- The signed contribution of one ballot to the margin of gold over a rival. -/
def ballotMargin (g r : K) (b : Option K) : ℤ :=
  (if b = some g then 1 else 0) - (if b = some r then 1 else 0)

/-- Evaluate both sets of ballots at the same original before taking their difference. -/
theorem coalition_margin (x : X) (g : K) (roster changed : Finset I)
    (old new : X → I → Option K) (r : K) :
    (∑ i ∈ roster, ballotMargin g r (if i ∈ changed then new x i else old x i)) =
      (∑ i ∈ roster, ballotMargin g r (old x i)) +
        ∑ i ∈ roster, if i ∈ changed then ballotMargin g r (new x i) - ballotMargin g r (old x i) else 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ changed <;> simp [h]

/-- A coalition repairs a failed all-rival comparison exactly when every updated margin is positive. -/
theorem coalition_swing_iff (x : X) (g : K) (roster changed : Finset I) (old new : X → I → Option K) :
    let m := fun (f : I → Option K) r => ∑ i ∈ roster, ballotMargin g r (f i)
    let delta := fun r => ∑ i ∈ roster,
      if i ∈ changed then ballotMargin g r (new x i) - ballotMargin g r (old x i) else 0
    let wins := fun f => ∀ r, r ≠ g → 0 < m f r
    (¬wins (old x) ∧ wins (fun i => if i ∈ changed then new x i else old x i)) ↔
      (∃ r, r ≠ g ∧ m (old x) r ≤ 0) ∧ ∀ r, r ≠ g → 0 < m (old x) r + delta r := by
  dsimp only
  constructor
  · rintro ⟨h, win⟩
    push Not at h
    refine ⟨h, ?_⟩
    intro r hr
    rw [← coalition_margin x g roster changed old new r]
    exact win r hr
  · rintro ⟨⟨r, hr, hm⟩, win⟩
    refine ⟨fun h => (not_lt_of_ge hm) (h r hr), ?_⟩
    intro s hs
    rw [coalition_margin]
    exact win s hs

end Coalition

section SingleSlot
variable {K : Type*} [DecidableEq K]

/-- Count the other slots first. The positive-gold test covers an empty ballot or singleton option space. -/
theorem single_slot_winners (C : K → ℕ) (g : K) :
    let n := fun (b : Option K) (r : K) => C r + (if b = some r then 1 else 0)
    let win := fun b => 0 < n b g ∧ ∀ r, r ≠ g → n b r < n b g
    (win (some g) ↔ ∀ r, r ≠ g → C r ≤ C g) ∧
    (win none ↔ 0 < C g ∧ ∀ r, r ≠ g → C r < C g) ∧
    ∀ u, u ≠ g → (win (some u) ↔ 0 < C g ∧ C u + 1 < C g ∧ ∀ r, r ≠ g → r ≠ u → C r < C g) := by
  dsimp only
  constructor
  · constructor
    · intro h
      exact (gold_pass_iff C g).mp h.2
    · intro h
      exact ⟨by simp, (gold_pass_iff C g).mpr h⟩
  · constructor
    · simp
    · intro u hu
      constructor
      · rintro ⟨a,b⟩
        refine ⟨by simpa [hu] using a, by simpa [hu] using b u hu, ?_⟩
        intro r hr hru
        simpa [hu, Ne.symm hru] using b r hr
      · rintro ⟨a,b,c⟩
        refine ⟨by simpa [hu] using a, ?_⟩
        intro r hr
        by_cases he : u = r
        · subst r
          simpa [hu] using b
        · simpa [hu, he] using c r hr (Ne.symm he)

end SingleSlot

section Display
variable {C : Type*} [DecidableEq C]

/-- Filtering whole eligible classes commutes with stable first occurrence, even with a nonempty seen list. -/
theorem filter_first_classes (xs : List (Option C)) (keep : C → Bool) (seen : List C) :
    firstClasses (seen.filter keep) (xs.filter (fun v => v.elim false keep)) = (firstClasses seen xs).filter keep := by
  induction xs generalizing seen with
  | nil => simp [firstClasses]
  | cons v vs ih =>
    cases v with
    | none => simp [firstClasses, ih]
    | some c =>
      cases hk : keep c <;> by_cases h : c ∈ seen <;> simp_all [firstClasses]
      · rw [← ih seen, ← ih (c :: seen)]
        simp [hk]
      · simpa [hk] using ih (c :: seen)

/-- Additional eligible slots equal the smaller of free capacity and the eligible distinct tail. -/
theorem eligible_class_budget (xs : List (Option C)) (keep : C → Bool) (k : ℕ) :
    let ranked := firstClasses [] xs
    let prior := ((ranked.take k).filter keep).length
    let tail := ((ranked.drop k).filter keep).length
    let after := ((ranked.filter keep).take k).length
    after = prior + min (k-prior) tail ∧ (prior < after ↔ prior < k ∧ 0 < tail) := by
  dsimp only
  generalize firstClasses [] xs = d
  have hl : ((d.take k).filter keep).length ≤ k :=
    le_trans (List.length_filter_le ..) (by simp)
  have hparts : (d.filter keep).length = ((d.take k).filter keep).length + ((d.drop k).filter keep).length := by
    calc
      _ = (((d.take k) ++ (d.drop k)).filter keep).length :=
        congrArg (fun l => (List.filter keep l).length) (List.take_append_drop k d).symm
      _ = _ := by rw [List.filter_append, List.length_append]
  simp only [List.length_take]
  omega

end Display

/-- A selector exists precisely when every attained observation has one recipe valid throughout its fibre. -/
theorem policy_exists_iff {X O R : Type*} [Nonempty R] (obs : X → O) (admissible : X → R → Prop) :
    (∃ policy : O → R, ∀ x, admissible x (policy (obs x))) ↔
    ∀ o ∈ Set.range obs, ∃ r, ∀ x, obs x = o → admissible x r := by
  classical
  constructor
  · rintro ⟨f,h⟩ o _
    refine ⟨f o, ?_⟩
    intro x hx
    simpa [← hx] using h x
  · intro h
    let f (o : O) : R :=
      if ho : o ∈ Set.range obs then Classical.choose (h o ho) else Classical.choice inferInstance
    refine ⟨f, ?_⟩
    intro x
    have hx : obs x ∈ Set.range obs := ⟨x, rfl⟩
    simpa [f, hx] using (Classical.choose_spec (h (obs x) hx) x rfl)

/-- A site can name a residual, attention source, or consumer read. One ballot is allowed per visit. -/
structure DynamicRoster (V S : Type*) [DecidableEq V] [DecidableEq S] where
  sites : Finset (V × S)
  positive : 1 ≤ sites.card
  budget : sites.card ≤ 10
  oneSite : Set.InjOn Prod.fst (↑sites : Set (V × S))

/-- Retaining a nonempty subset preserves both the display budget and uniqueness of visit addresses. -/
def DynamicRoster.retain {V S : Type*} [DecidableEq V] [DecidableEq S] (R : DynamicRoster V S)
    (keep : Finset (V × S)) (sub : keep ⊆ R.sites) (positive : 1 ≤ keep.card) : DynamicRoster V S where
  sites := keep
  positive := positive
  budget := (Finset.card_le_card sub).trans R.budget
  oneSite := R.oneSite.mono (by exact_mod_cast sub)

section Drop
variable {I K : Type*} [DecidableEq I] [DecidableEq K]

def ballotCount (b : I → Option K) (R : Finset I) (c : K) : ℕ :=
  ∑ i ∈ R, if b i = some c then 1 else 0

def rosterWins (b : I → Option K) (R : Finset I) (g : K) : Prop :=
  0 < ballotCount b R g ∧ ∀ r, r ≠ g → ballotCount b R r < ballotCount b R g

theorem drop_count (R D : Finset I) (b : I → Option K) (c : K) (sub : D ⊆ R) :
    ballotCount b (R \ D) c + ballotCount b D c = ballotCount b R c := by
  unfold ballotCount
  exact Finset.sum_sdiff sub

/-- Removing visits repairs a loss exactly when gold survives and every deficit is discharged. -/
theorem drop_advantage_iff (R D : Finset I) (b : I → Option K) (g : K) (sub : D ⊆ R) :
    (¬ rosterWins b R g ∧ rosterWins b (R \ D) g) ↔
      ¬ rosterWins b R g ∧ ballotCount b D g < ballotCount b R g ∧
      ∀ r, r ≠ g → ballotCount b R r + ballotCount b D g < ballotCount b R g + ballotCount b D r := by
  have hg := drop_count R D b g sub
  constructor
  · rintro ⟨loss, pos, win⟩
    refine ⟨loss, by omega, fun r hr => ?_⟩
    have h := win r hr
    have hc := drop_count R D b r sub
    omega
  · rintro ⟨loss, pos, win⟩
    refine ⟨loss, (show 0 < ballotCount b (R \ D) g by omega), fun r hr => ?_⟩
    have h := win r hr
    have hc := drop_count R D b r sub
    omega

/-- In a two-class tie, removing one rival ballot leaves an odd cast total and a strict gold lead. -/
theorem binary_tie_drop (gold rival : ℕ) (tie : gold = rival) (positive : 0 < gold) :
    rival - 1 < gold ∧ Odd (gold + (rival - 1)) := by
  refine ⟨by omega, gold-1, ?_⟩
  omega

end Drop

section Rival
variable {K : Type*}

/-- A positive rival cap is strictly lowered exactly when all its maximizers lose a ballot. -/
theorem rival_cap_drops_iff (g : K) (before dropped : K → ℕ) (cap : ℕ) (pos : 0 < cap)
    (bounded : ∀ r, r ≠ g → before r ≤ cap) :
    (∀ r, r ≠ g → before r - dropped r < cap) ↔
    ∀ r, r ≠ g → before r = cap → 0 < dropped r := by
  constructor
  · intro h r hr he
    have h' := h r hr
    omega
  · intro h r hr
    have hb := bounded r hr
    by_cases hit : before r = cap
    · have hd := h r hr hit
      omega
    · omega

/-- Dropping no gold preserves every strict lead; lowering a positive cap needs a debit at every top rival. -/
theorem dedup_preserves_lead (g : K) (before dropped : K → ℕ) (cap : ℕ) (pos : 0 < cap)
    (bounded : ∀ r, r ≠ g → before r ≤ cap) (gold : dropped g = 0)
    (hit : ∀ r, r ≠ g → before r = cap → 0 < dropped r) :
    before g - dropped g = before g ∧
    (∀ r, r ≠ g → before r - dropped r < cap) ∧
    ∀ r, before r < before g → before r - dropped r < before g - dropped g := by
  refine ⟨by simp [gold], (rival_cap_drops_iff g before dropped cap pos bounded).2 hit, ?_⟩
  intro r h
  rw [gold, Nat.sub_zero]
  exact lt_of_le_of_lt (Nat.sub_le ..) h

/-- In a ballot-homogeneous cluster one representative retains one vote and removes exactly m-1 copies. -/
theorem cluster_debit {C : Type*} [DecidableEq K] (clusters : Finset C) (mult : C → ℕ)
    (vote : C → Option K) (c : K) (positive : ∀ i ∈ clusters, 1 ≤ mult i) :
    (∑ i ∈ clusters, if vote i = some c then mult i else 0) =
    (∑ i ∈ clusters, if vote i = some c then 1 else 0) +
    (∑ i ∈ clusters, if vote i = some c then mult i - 1 else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hp := positive i hi
  by_cases h : vote i = some c
  · simp [h]
    omega
  · simp [h]

/-- A common positive multiplicity preserves every strict winner, even for arbitrary abstention. -/
theorem proportional_counts_iff (g : K) (original reduced : K → ℕ) (m : ℕ) (pos : 0 < m)
    (scale : ∀ c, original c = m * reduced c) :
    (0 < original g ∧ ∀ r, r ≠ g → original r < original g) ↔
    (0 < reduced g ∧ ∀ r, r ≠ g → reduced r < reduced g) := by
  simp only [scale, Nat.mul_lt_mul_left pos, Nat.mul_pos_iff_of_pos_left pos]

end Rival

/-- All families share one native policy exactly when each joint fibre admits one common action. -/
theorem cross_family_policy_iff {F O R : Type*} {X : F → Type*} [Nonempty R]
    (obs : (f : F) → X f → O) (ok : (f : F) → X f → R → Prop) :
    (∃ choose : O → R, ∀ f x, ok f x (choose (obs f x))) ↔
      ∀ o, (∃ f x, obs f x = o) → ∃ r, ∀ f x, obs f x = o → ok f x r := by
  let observe : (Sigma X) → O := fun z => obs z.1 z.2
  let admit : (Sigma X) → R → Prop := fun z => ok z.1 z.2
  have h := policy_exists_iff observe admit
  constructor
  · rintro ⟨select, valid⟩ o ⟨f,x,hx⟩
    exact ⟨select o, fun f' x' eq => eq ▸ valid f' x'⟩
  · intro all
    obtain ⟨select,valid⟩ := h.2 (by
      rintro o ⟨⟨f,x⟩, hx⟩
      obtain ⟨r,hr⟩ := all o ⟨f,x,hx⟩
      exact ⟨r, fun z hz => hr z.1 z.2 hz⟩)
    exact ⟨select, fun f x => valid ⟨f,x⟩⟩

/-- A declared equivalence on native observations makes every admissible re-rendering share a decision. -/
theorem render_invariant {X O R : Type*} (obs : X → O) (render : Setoid O)
    (select : Quotient render → R) (a b : X) (equiv : render.r (obs a) (obs b)) :
    select (Quotient.mk render (obs a)) = select (Quotient.mk render (obs b)) :=
  congrArg select (Quotient.sound equiv)

/-- Quotienting by declared native rendering equivalences gives the joint-family admission test. -/
theorem invariant_family_policy_iff {F O R : Type*} {X : F → Type*} [Nonempty R]
    (obs : (f : F) → X f → O) (render : Setoid O) (ok : (f : F) → X f → R → Prop) :
    (∃ select : Quotient render → R, ∀ f x, ok f x (select (Quotient.mk render (obs f x)))) ↔
    ∀ o, (∃ f x, Quotient.mk render (obs f x) = o) →
      ∃ r, ∀ f x, Quotient.mk render (obs f x) = o → ok f x r :=
  cross_family_policy_iff (fun f x => Quotient.mk render (obs f x)) ok

/-- A variable roster can retain a single gold site. This is a pointwise oracle for fixed ballots. -/
theorem dynamic_ceiling_iff {V S K : Type*} [DecidableEq V] [DecidableEq S] [DecidableEq K]
    (available : Finset (V × S)) (b : V × S → Option K) (g : K) :
    (∃ T : Finset (V × S), T ⊆ available ∧ 1 ≤ T.card ∧ T.card ≤ 10 ∧
      Set.InjOn Prod.fst (↑T : Set (V × S)) ∧ 0 < (T.filter (fun i => b i = some g)).card ∧
      ∀ c, c ≠ g → (T.filter (fun i => b i = some c)).card < (T.filter (fun i => b i = some g)).card) ↔
    ∃ i ∈ available, b i = some g := by
  constructor
  · rintro ⟨T, sub, _, _, _, pos, _⟩
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    exact ⟨i, sub (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i, hi, gold⟩
    have singleton_filter (c : K) :
        ({i} : Finset (V × S)).filter (fun j => b j = some c) =
          if g = c then {i} else ∅ := by
      split_ifs with h
      · subst c
        ext j
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact And.left
        · rintro rfl
          exact ⟨rfl, gold⟩
      · ext j
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl,hj⟩
        exact h (Option.some.inj (gold.symm.trans hj))
    refine ⟨{i}, by simpa using hi, by simp, by simp, ?_, by simp [singleton_filter], ?_⟩
    · intro x hx y hy _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact hx.trans hy.symm
    · intro c hc
      simp [singleton_filter, Ne.symm hc]

end VerificationKernel.Mechanics.Recovered.RosterSelection

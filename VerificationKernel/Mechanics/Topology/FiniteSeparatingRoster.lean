import VerificationKernel.Mechanics.Topology.CompleteBoundedFutureLaw.GrammarAndFutureClosure
import Mathlib.SetTheory.Cardinal.Finite

/-! # A sharp common roster for finite realized observation profiles

The same set of coordinates distinguishes every pair of different profiles. The
bound counts coordinates and depends only on the number of realized profiles;
the original state space, experiment family and value spaces may be infinite.
-/

namespace VerificationKernel.Mechanics.Topology.FiniteSeparatingRoster

variable {I : Type*} {V : I → Type*}

/-- Selected coordinates distinguish all the members of a table of complete profiles. -/
def Separates (s : Finset I) (profiles : Finset (∀ i, V i)) : Prop :=
  ∀ x ∈ profiles, ∀ y ∈ profiles, (∀ i ∈ s, x i = y i) → x = y

private theorem separates_insert_profile [DecidableEq (∀ i, V i)]
    {s : Finset I} {profiles : Finset (∀ i, V i)} {p : ∀ i, V i}
    (hold : Separates s profiles)
    (hnew : ∀ y ∈ profiles, (∀ i ∈ s, p i = y i) → p = y) :
    Separates s (insert p profiles) := by
  intro x hx y hy hagree
  simp only [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · rfl
    · exact hnew y hy hagree
  · rcases hy with rfl | hy
    · exact (hnew x hx (fun i hi => (hagree i hi).symm)).symm
    · exact hold x hx y hy hagree

/-- On a finite table of distinct complete profiles one can keep at most one fewer
coordinates than profiles. Adding a profile can create at most one collision with
the old table, since the old coordinates already distinguish it. -/
theorem finite_profiles_separating_roster (profiles : Finset (∀ i, V i)) :
    ∃ s : Finset I, s.card ≤ profiles.card - 1 ∧ Separates s profiles := by
  classical
  induction profiles using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp [Separates]⟩
  | @insert p profiles hp ih =>
    obtain ⟨s, hcard, hsep⟩ := ih
    rw [Finset.card_insert_of_notMem hp]
    by_cases hcollision : ∃ q ∈ profiles, ∀ i ∈ s, p i = q i
    · obtain ⟨q, hq, hagree⟩ := hcollision
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by
        by_contra! h
        exact hne (funext h)
      refine ⟨insert i s, ?_, separates_insert_profile ?_ ?_⟩
      · have := Finset.card_pos.mpr ⟨q, hq⟩
        have := Finset.card_insert_le i s
        omega
      · intro x hx y hy h
        exact hsep x hx y hy (fun j hj => h j (Finset.mem_insert_of_mem hj))
      · intro y hy h
        have hqy : q = y := hsep q hq y hy fun j hj =>
          (hagree j hj).symm.trans (h j (Finset.mem_insert_of_mem hj))
        subst y
        exact (hi (h i (Finset.mem_insert_self ..))).elim
    · refine ⟨s, by omega, separates_insert_profile hsep ?_⟩
      intro y hy h
      exact (hcollision ⟨y, hy, h⟩).elim

/-- A single preset roster recovers exactly the full observation equivalence, even
when infinitely many raw states realize the same profile. -/
theorem common_separating_roster {X : Type*} (q : (i : I) → X → V i)
    [Finite (Set.range (fun x => fun i => q i x))] :
    ∃ s : Finset I, s.card ≤ Nat.card (Set.range (fun x => fun i => q i x)) - 1 ∧
      ∀ x y : X, (∀ i ∈ s, q i x = q i y) ↔ ∀ i, q i x = q i y := by
  classical
  let profiles := Set.range (fun x => fun i => q i x)
  letI : Fintype profiles := Fintype.ofFinite _
  obtain ⟨s, hcard, hsep⟩ := finite_profiles_separating_roster profiles.toFinset
  refine ⟨s, ?_, fun x y => ⟨fun h => ?_, fun h i _ => h i⟩⟩
  · simpa [profiles, Nat.card_eq_fintype_card] using hcard
  · have mem (z : X) : (fun i => q i z) ∈ profiles.toFinset :=
      Set.mem_toFinset.mpr ⟨z, rfl⟩
    exact congrFun (hsep _ (mem x) _ (mem y) h)

/-- For the all-zero profile and one singleton indicator per index, every index
is necessary. Thus the uniform upper bound of one fewer probe is attained. -/
theorem singleton_probe_roster_lower_bound (n : ℕ) (s : Finset (Fin n))
    (hs : ∀ x y : Option (Fin n), (∀ i ∈ s, (x = some i ↔ y = some i)) → x = y) :
    n ≤ s.card := by
  have hall : ∀ i, i ∈ s := by
    intro i
    by_contra hi
    have h := hs none (some i) (by
      intro j hj
      have hne : i ≠ j := fun e => hi (e ▸ hj)
      simp [hne])
    cases h
  simpa using Finset.card_le_card (show (Finset.univ : Finset (Fin n)) ⊆ s from fun i _ => hall i)

open CompleteBoundedFutureLaw

/-- For the bounded-future grammar each selected probe consists of one legal word
and one output at its target. Only the number of distinct realized profiles must
be finite. -/
theorem future_atom_separating_roster (G : TotalTypedGrammar) (O : BoundedRealOutputs G)
    (c : G.Color)
    [Finite (Set.range (fun x : G.State c => fun a : FutureAtom G O c =>
      futureAtomFunction G O a (discretize x)))] :
    ∃ s : Finset (FutureAtom G O c),
      s.card ≤ Nat.card (Set.range (fun x : G.State c => fun a : FutureAtom G O c =>
        futureAtomFunction G O a (discretize x))) - 1 ∧
      ∀ x y : G.State c,
        (∀ a ∈ s, futureAtomFunction G O a (discretize x) = futureAtomFunction G O a (discretize y)) ↔
          ∀ a, futureAtomFunction G O a (discretize x) = futureAtomFunction G O a (discretize y) :=
  common_separating_roster (fun a x => futureAtomFunction G O a (discretize x))

end VerificationKernel.Mechanics.Topology.FiniteSeparatingRoster

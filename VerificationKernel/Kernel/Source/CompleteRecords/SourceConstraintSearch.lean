import VerificationKernel.Kernel.Decisions.NativeMargins

/-!
# Source constraint search, retained reads, and exclusion certificates

Boundary projections (`Projection`), disjoint first-difference clause partitions
(`FirstDifference`), branch-and-contract `Exclusion` certificates, retained-field read
accounts (`retainedRead`), and weighted/residual exclusion lemmas (`SourceConstraintSearch`).
-/

section

namespace VerificationKernel.Mechanics.Recovered.SourceConstraintSearch
variable {X B : Type*}

def Projection (P : X → Prop) (D : Set X) (boundary : X → B) : Set B :=
  {b | ∃ x ∈ D, P x ∧ boundary x = b}

/-- Contract a shared assignment domain without losing any source solution. -/
theorem projection_of_contraction (P : X → Prop) (D E : Set X)
    (boundary : X → B) (inside : E ⊆ D)
    (keep : ∀ x ∈ D, P x → x ∈ E) :
    Projection P D boundary = Projection P E boundary :=
  Set.ext fun _ =>
    ⟨fun ⟨x, hx, hp, hb⟩ => ⟨x, keep x hx hp, hp, hb⟩,
     fun ⟨x, hx, hp, hb⟩ => ⟨x, inside hx, hp, hb⟩⟩

/-- The first failed test partitions the complement of a forbidden conjunction. -/
def FirstDifference : List (X → Prop) → ℕ → X → Prop
  | [], _, _ => False
  | p :: _, 0, x => ¬ p x
  | p :: ps, n + 1, x => p x ∧ FirstDifference ps n x

theorem first_difference_iff (tests : List (X → Prop)) (x : X) :
    (∃ i, FirstDifference tests i x) ↔ ¬ ∀ p ∈ tests, p x := by
  induction tests with
  | nil => simp [FirstDifference]
  | cons p ps ih =>
    constructor
    · rintro ⟨i, hi⟩ hall
      cases i with
      | zero => exact hi (hall p (by simp))
      | succ i => exact (ih.mp ⟨i, hi.2⟩) fun q hq => hall q (List.mem_cons_of_mem p hq)
    · intro h
      by_cases hp : p x
      · have ht : ¬ ∀ q ∈ ps, q x := fun ht =>
          h fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ hp) (ht q)
        obtain ⟨i, hi⟩ := ih.mpr ht
        exact ⟨i + 1, hp, hi⟩
      · exact ⟨0, hp⟩

theorem first_difference_unique {tests : List (X → Prop)} {x : X} {i j : ℕ}
    (hi : FirstDifference tests i x) (hj : FirstDifference tests j x) : i = j := by
  induction tests generalizing i j with
  | nil => exact hi.elim
  | cons _ _ ih =>
    cases i <;> cases j
    · rfl
    · exact (hi hj.1).elim
    · exact (hj hi.1).elim
    · exact congrArg Nat.succ (ih hi.2 hj.2)

theorem first_difference_lt {tests : List (X → Prop)} {x : X} {i : ℕ}
    (hi : FirstDifference tests i x) : i < tests.length := by
  induction tests generalizing i with
  | nil => exact hi.elim
  | cons _ _ ih =>
    cases i with
    | zero => simp
    | succ i => exact Nat.succ_lt_succ (ih hi.2)

/-- Disjoint first-difference decomposition of an acquired clause exclusion. -/
theorem acquired_clause_projection (P : X → Prop) (D : Set X) (boundary : X → B)
    (tests : List (X → Prop))
    (exclude : ∀ x ∈ D, P x → ¬ ∀ p ∈ tests, p x) :
    Projection P D boundary =
      ⋃ i, Projection P {x | x ∈ D ∧ FirstDifference tests i x} boundary :=
  Set.ext fun _ =>
    ⟨fun ⟨x, hx, hp, hb⟩ =>
        let ⟨i, hi⟩ := (first_difference_iff tests x).mpr (exclude x hx hp)
        Set.mem_iUnion.mpr ⟨i, x, ⟨hx, hi⟩, hp, hb⟩,
      fun h => let ⟨_, x, hx, hp, hb⟩ := Set.mem_iUnion.mp h; ⟨x, hx.1, hp, hb⟩⟩

/-- Branch-and-contract exclusion tree covering both sides of every split. -/
inductive Exclusion (P : X → Prop) : Set X → Prop
  | conflict {D : Set X} (check : ∀ x ∈ D, ¬ P x) : Exclusion P D
  | contract {D E : Set X} (keep : ∀ x ∈ D, P x → x ∈ E)
      (child : Exclusion P E) : Exclusion P D
  | split {D : Set X} (test : X → Prop)
      (left : Exclusion P {x | x ∈ D ∧ test x})
      (right : Exclusion P {x | x ∈ D ∧ ¬ test x}) : Exclusion P D

theorem Exclusion.sound {P : X → Prop} {D : Set X}
    (certificate : Exclusion P D) : ∀ x ∈ D, ¬ P x := by
  induction certificate with
  | conflict check => exact check
  | contract keep _ ih => exact fun x hx hp => ih x (keep x hx hp) hp
  | split test _ _ ihl ihr =>
    intro x hx hp
    by_cases ht : test x
    · exact ihl x ⟨hx, ht⟩ hp
    · exact ihr x ⟨hx, ht⟩ hp

/-- Nonnegative combination of admitted rows yields a boundary inequality. -/
theorem weighted_boundary_consequence {I : Type*} (s : Finset I) (P : X → Prop)
    (D : Set X) (boundary : X → B) (row : I → X → ℝ) (weight : I → ℝ)
    (cut : B → ℝ) (positive : ∀ i ∈ s, 0 ≤ weight i)
    (admission : ∀ x ∈ D, P x → ∀ i ∈ s, 0 ≤ row i x)
    (upper : ∀ x ∈ D, ∑ i ∈ s, weight i * row i x ≤ cut (boundary x)) :
    ∀ x ∈ D, P x → 0 ≤ cut (boundary x) := fun x hx hp =>
  le_trans (Finset.sum_nonneg fun i hi => mul_nonneg (positive i hi) (admission x hx hp i hi))
    (upper x hx)

/-- Retain selected jointly assigned fields and upper-bound the omitted fields. -/
def retainedRead {I : Type*} [DecidableEq I] (s keep : Finset I)
    (constant : ℝ) (field upper : I → ℝ) : ℝ :=
  constant + ∑ i ∈ s, if i ∈ keep then field i else upper i

theorem retained_read_congr {I : Type*} [DecidableEq I] (s keep : Finset I)
    (constant : ℝ) (field other upper : I → ℝ)
    (same : ∀ i ∈ s, i ∈ keep → field i = other i) :
    retainedRead s keep constant field upper = retainedRead s keep constant other upper := by
  unfold retainedRead; congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  split_ifs with hk
  · exact same i hi hk
  · rfl

/-- Exact projection slack between the full sum and a retained read. -/
theorem retained_read_account {I : Type*} [DecidableEq I] (s keep : Finset I)
    (constant : ℝ) (field upper : I → ℝ) :
    retainedRead s keep constant field upper =
      (constant + ∑ i ∈ s, field i) +
      ∑ i ∈ s, if i ∈ keep then 0 else upper i - field i := by
  unfold retainedRead
  rw [add_assoc, ← Finset.sum_add_distrib]
  exact congrArg (constant + ·) (Finset.sum_congr rfl fun i _ => by by_cases hk : i ∈ keep <;> simp [hk])

/-- Rebinding additional coordinates removes exactly their projection deficits. -/
theorem retained_read_difference {I : Type*} [DecidableEq I]
    (s keep more : Finset I) (constant : ℝ) (field upper : I → ℝ)
    (included : keep ⊆ more) :
    retainedRead s keep constant field upper - retainedRead s more constant field upper =
      ∑ i ∈ s, if i ∈ more ∧ i ∉ keep then upper i - field i else 0 := by
  unfold retainedRead
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hk : i ∈ keep
  · simp [hk, included hk]
  · by_cases hm : i ∈ more <;> simp [hk, hm]

/-- Monotonicity of retained reads under enlarging the kept coordinate set. -/
theorem retained_read_antitone {I : Type*} [DecidableEq I]
    (s keep more : Finset I) (constant : ℝ) (field upper : I → ℝ)
    (included : keep ⊆ more) (bounds : ∀ i ∈ s, field i ≤ upper i) :
    retainedRead s more constant field upper ≤ retainedRead s keep constant field upper := by
  apply sub_nonneg.mp
  rw [retained_read_difference s keep more constant field upper included]
  exact Finset.sum_nonneg fun i hi => by split_ifs; exact sub_nonneg.mpr (bounds i hi); exact le_rfl

/-- A negative retained read excludes `P x`. -/
theorem retained_read_exclusion {I : Type*} [DecidableEq I]
    (s keep : Finset I) (constant : ℝ) (field : I → X → ℝ) (upper : I → ℝ)
    (P : X → Prop) (D : Set X)
    (consequence : ∀ x ∈ D, P x → 0 ≤ constant + ∑ i ∈ s, field i x)
    (bounds : ∀ x ∈ D, ∀ i ∈ s, field i x ≤ upper i)
    (x : X) (hx : x ∈ D)
    (negative : retainedRead s keep constant (fun i => field i x) upper < 0) : ¬ P x := by
  intro hp
  have account := retained_read_account s keep constant (fun i => field i x) upper
  have slack : 0 ≤ ∑ i ∈ s, if i ∈ keep then 0 else upper i - field i x :=
    Finset.sum_nonneg fun i hi => by split_ifs; exact le_rfl; exact sub_nonneg.mpr (bounds x hx i hi)
  have h := consequence x hx hp
  linarith

/-- Strict weighted boundary consequence preserving strictness. -/
theorem weighted_strict_boundary_consequence {I : Type*} (s : Finset I)
    (P : X → Prop) (D : Set X) (boundary : X → B)
    (row : I → X → ℝ) (weight : I → ℝ) (cut : B → ℝ)
    (positive : ∀ i ∈ s, 0 ≤ weight i)
    (admission : ∀ x ∈ D, P x → ∀ i ∈ s, 0 ≤ row i x)
    (strict : ∀ x ∈ D, P x → ∃ i ∈ s, 0 < weight i * row i x)
    (upper : ∀ x ∈ D, ∑ i ∈ s, weight i * row i x ≤ cut (boundary x)) :
    ∀ x ∈ D, P x → 0 < cut (boundary x) := fun x hx hp =>
  let ⟨_, hi, hpos⟩ := strict x hx hp
  lt_of_lt_of_le hpos <| le_trans
    (Finset.single_le_sum (fun j hj => mul_nonneg (positive j hj) (admission x hx hp j hj)) hi)
    (upper x hx)

/-- Conjoining a proved boundary condition preserves the original projection. -/
theorem boundary_cut_refinement (P : X → Prop) (D : Set X) (boundary : X → B)
    (condition : B → Prop) (admission : ∀ x ∈ D, P x → condition (boundary x)) :
    Projection P D boundary =
      Projection P {x | x ∈ D ∧ condition (boundary x)} boundary :=
  projection_of_contraction P D _ boundary (fun _ hx => hx.1)
    (fun x hx hp => ⟨hx, admission x hx hp⟩)

/-- Weighted strictly-negative upper support yields an `Exclusion` certificate. -/
theorem weighted_exclusion {I : Type*} (s : Finset I) (P : X → Prop)
    (D : Set X) (row : I → X → ℝ) (weight : I → ℝ)
    (positive : ∀ i ∈ s, 0 ≤ weight i)
    (admission : ∀ x ∈ D, P x → ∀ i ∈ s, 0 ≤ row i x)
    (upper : ∀ x ∈ D, ∑ i ∈ s, weight i * row i x < 0) : Exclusion P D :=
  .conflict fun x hx hp =>
    (not_lt_of_ge (Finset.sum_nonneg fun i hi => mul_nonneg (positive i hi) (admission x hx hp i hi)))
      (upper x hx)

/-- Exact quadratic identity for negative-part weights. -/
theorem negative_part_weighted (r : ℝ) : max 0 (-r) * r = -(max 0 (-r)) ^ 2 := by
  by_cases h : 0 ≤ r
  · rw [max_eq_left (neg_nonpos.mpr h)]; ring
  · rw [max_eq_right (le_of_lt (neg_pos.mpr (lt_of_not_ge h)))]; ring

/-- Probe-nominated residual support exclusion. -/
theorem residual_support_exclusion {I : Type*} (s : Finset I) (P : X → Prop)
    (D : Set X) (row : I → X → ℝ) (probe : X) (gap : ℝ)
    (admission : ∀ x ∈ D, P x → ∀ i ∈ s, 0 ≤ row i x)
    (upper : ∀ x ∈ D, ∑ i ∈ s, max 0 (-row i probe) * (row i x - row i probe) ≤ gap)
    (deficit : gap < ∑ i ∈ s, (max 0 (-row i probe)) ^ 2) : Exclusion P D := by
  refine weighted_exclusion s P D row (fun i => max 0 (-row i probe))
    (fun _ _ => le_max_left _ _) admission fun x hx => ?_
  have identity : (∑ i ∈ s, max 0 (-row i probe) * row i x) =
      (∑ i ∈ s, max 0 (-row i probe) * (row i x - row i probe)) -
      ∑ i ∈ s, (max 0 (-row i probe)) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by have := negative_part_weighted (row i probe); nlinarith
  rw [identity]
  exact sub_neg.mpr (lt_of_le_of_lt (upper x hx) deficit)

/-- Positively weighted strict condition excludes a nonpositive upper support. -/
theorem weighted_strict_exclusion {I : Type*} (s : Finset I) (P : X → Prop)
    (D : Set X) (row : I → X → ℝ) (weight : I → ℝ)
    (positive : ∀ i ∈ s, 0 ≤ weight i)
    (admission : ∀ x ∈ D, P x → ∀ i ∈ s, 0 ≤ row i x)
    (strict : ∀ x ∈ D, P x → ∃ i ∈ s, 0 < weight i * row i x)
    (upper : ∀ x ∈ D, ∑ i ∈ s, weight i * row i x ≤ 0) : Exclusion P D :=
  .conflict fun x hx hp =>
    let ⟨_, hi, hpos⟩ := strict x hx hp
    (not_lt_of_ge <| le_trans
      (Finset.single_le_sum (fun j hj => mul_nonneg (positive j hj) (admission x hx hp j hj)) hi)
      (upper x hx)) hpos

theorem source_exclusion {P R : X → Prop} {D : Set X}
    (admission : ∀ x ∈ D, P x → R x) (certificate : Exclusion R D) : ∀ x ∈ D, ¬ P x :=
  fun x hx hp => certificate.sound x hx (admission x hx hp)

theorem cover_of_exclusion {I : Type*} {P : X → Prop} {D : Set X}
    (chart : I → X → Prop)
    (certificate : Exclusion (fun x => P x ∧ ¬ ∃ i, chart i x) D) :
    ∀ x ∈ D, P x → ∃ i, chart i x := fun x hx hp => by_contra fun h => certificate.sound x hx ⟨hp, h⟩

/-- Two-copy exclusion certifies observation sufficiency on `summary`. -/
theorem sufficient_of_exclusion {S O : Type*} (P : X → Prop)
    (D : Set X) (summary : X → S) (observation : X → O)
    (certificate : Exclusion
      (fun xy : X × X => P xy.1 ∧ P xy.2 ∧
        summary xy.1 = summary xy.2 ∧ observation xy.1 ≠ observation xy.2)
      (D ×ˢ D)) :
    ∀ x ∈ D, ∀ y ∈ D, P x → P y →
      summary x = summary y → observation x = observation y :=
  fun x hx y hy hp hq hs => by_contra fun h => certificate.sound (x, y) ⟨hx, hy⟩ ⟨hp, hq, hs, h⟩

end VerificationKernel.Mechanics.Recovered.SourceConstraintSearch
end

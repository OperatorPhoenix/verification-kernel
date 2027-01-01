import Mathlib

/-!
# BOX lane (A13-Opus, REPAIR): the grain hierarchy of certificate floors

The difficult box's difference row reads a rounding term `Phi x = ∑ i, a x i` over the source's rounding operations `i`, at
each original `x`, with the reference rows fixed. A certificate of a GRAIN groups the operations (by element, by store, or all
together) and bounds each group's signed sum by its own constant, valid on a region. Four facts, for every finite nonempty
set `T` of originals inside the region:

* `floor_le_charge`: a group certificate valid on `T` pays at least the group FLOOR `∑ k, max_{x ∈ T} A x k`
  (the BREAK lane's `signed_charge_ge` is the finest grain, one group per operation).
* `sup_sum_le` and `coarsen_le`: coarsening the grouping lowers the floor; the joint floor `max_{x ∈ T} Phi x` is the least.
  So per operation ≥ per element ≥ per store ≥ joint, at every `T`.
* `anchored_floor`: the floor of the anchored (secant) form, which charges `A x k - A x0 k` against a fixed anchor `x0`, is
  the plain floor less the anchor's read. The obstruction moves with the anchor; it does not vanish.
* `no_certificate_below_floor`: when a grain's floor over `T` reaches the budget, no certificate of that grain valid on `T`
  is under the budget.

Planted pair: two points with opposite errors on two operations. The per-operation floor is `1/2` and the joint floor `0`, so
the hierarchy is strict, and at one point every grain's floor is the point's signed read.
-/

namespace Grain

open Finset

variable {ι κ X : Type*}

/-- Any group-interval certificate valid at every point of `T` pays at least the group floor. -/
theorem floor_le_charge (G : Finset κ) (T : Finset X) (hT : T.Nonempty) (A : X → κ → ℚ) (u : κ → ℚ)
    (h : ∀ x ∈ T, ∀ k ∈ G, A x k ≤ u k) :
    ∑ k ∈ G, T.sup' hT (fun x => A x k) ≤ ∑ k ∈ G, u k := by
  apply Finset.sum_le_sum
  intro k hk
  exact Finset.sup'_le _ _ (fun x hx => h x hx k hk)

/-- The supremum of a finite sum is at most the sum of the suprema: the joint floor is under any grouped floor. -/
theorem sup_sum_le (S : Finset ι) (T : Finset X) (hT : T.Nonempty) (a : X → ι → ℚ) :
    T.sup' hT (fun x => ∑ i ∈ S, a x i) ≤ ∑ i ∈ S, T.sup' hT (fun x => a x i) := by
  apply Finset.sup'_le
  intro x hx
  apply Finset.sum_le_sum
  intro i _
  exact Finset.le_sup' (fun y => a y i) hx

/-- Coarsening lowers the floor: group the parts `i` by `p i`; the coarse floor is at most the fine floor. -/
theorem coarsen_le [DecidableEq κ] (S : Finset ι) (p : ι → κ) (T : Finset X) (hT : T.Nonempty) (a : X → ι → ℚ) :
    ∑ k ∈ S.image p, T.sup' hT (fun x => ∑ i ∈ S.filter (fun i => p i = k), a x i)
      ≤ ∑ i ∈ S, T.sup' hT (fun x => a x i) := by
  calc ∑ k ∈ S.image p, T.sup' hT (fun x => ∑ i ∈ S.filter (fun i => p i = k), a x i)
      ≤ ∑ k ∈ S.image p, ∑ i ∈ S.filter (fun i => p i = k), T.sup' hT (fun x => a x i) := by
        apply Finset.sum_le_sum
        intro k _
        exact sup_sum_le _ T hT a
    _ = ∑ i ∈ S, T.sup' hT (fun x => a x i) :=
        Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem p hi) _

/-- A constant shift passes through the supremum. -/
theorem sup'_sub_const (T : Finset X) (hT : T.Nonempty) (f : X → ℚ) (c : ℚ) :
    T.sup' hT (fun x => f x - c) = T.sup' hT f - c := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    have := Finset.le_sup' f hx
    linarith
  · have h : T.sup' hT f ≤ T.sup' hT (fun x => f x - c) + c := by
      apply Finset.sup'_le
      intro x hx
      have := Finset.le_sup' (fun y => f y - c) hx
      linarith
    linarith

/-- The anchored (secant) form's floor is the plain floor less the anchor's read. -/
theorem anchored_floor (G : Finset κ) (T : Finset X) (hT : T.Nonempty) (A : X → κ → ℚ) (x0 : X) :
    ∑ k ∈ G, T.sup' hT (fun x => A x k - A x0 k) = ∑ k ∈ G, T.sup' hT (fun x => A x k) - ∑ k ∈ G, A x0 k := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  exact sup'_sub_const T hT (fun x => A x k) (A x0 k)

/-- When a grain's floor over `T` reaches the budget, no certificate of that grain valid on `T` is under it. -/
theorem no_certificate_below_floor (G : Finset κ) (T : Finset X) (hT : T.Nonempty) (A : X → κ → ℚ) (u : κ → ℚ)
    (β : ℚ) (hβ : β ≤ ∑ k ∈ G, T.sup' hT (fun x => A x k)) (h : ∀ x ∈ T, ∀ k ∈ G, A x k ≤ u k) :
    β ≤ ∑ k ∈ G, u k :=
  le_trans hβ (floor_le_charge G T hT A u h)

/-- At one point every grain's floor is the point's signed read. -/
theorem singleton_floor (G : Finset κ) (x : X) (A : X → κ → ℚ) :
    ∑ k ∈ G, ({x} : Finset X).sup' (Finset.singleton_nonempty x) (fun y => A y k) = ∑ k ∈ G, A x k := by
  simp

/-- The planted contributions: two points `0, 1`, two operations, errors `±1/4` with opposite signs. -/
def pl (x i : ℕ) : ℚ := if i = 0 then (if x = 0 then 1/4 else -1/4) else (if x = 0 then -1/4 else 1/4)

/-- Planted, the fine grain: the per-operation floor over both points is `1/2`. -/
example : ∑ i ∈ Finset.range 2, ({0, 1} : Finset ℕ).sup' ⟨0, by simp⟩ (fun x => pl x i) = 1/2 := by
  simp [Finset.sum_range_succ, Finset.sup'_insert, pl]; norm_num

/-- Planted, the joint grain: the joint floor over the same points is `0`; the hierarchy is strict. -/
example : ({0, 1} : Finset ℕ).sup' ⟨0, by simp⟩ (fun x => ∑ i ∈ Finset.range 2, pl x i) = 0 := by
  simp [Finset.sum_range_succ, Finset.sup'_insert, pl]; norm_num

/-- Planted, failing: the per-operation floor is NOT under the joint value `0`. -/
example : ¬ (∑ i ∈ Finset.range 2, ({0, 1} : Finset ℕ).sup' ⟨0, by simp⟩ (fun x => pl x i) ≤ 0) := by
  simp [Finset.sum_range_succ, Finset.sup'_insert, pl]; norm_num

end Grain

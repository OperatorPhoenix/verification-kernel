import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Algebra Witnesses

Concrete counterexamples establish which premises of the general algebraic laws are needed.
-/

section

/-! Adversarial witnesses for the frozen GL wording; not source-model runs. -/
namespace VerificationKernel.Mechanics.Recovered.GeneralLawControls
open Finset

/-- Fiber constancy is vacuous on Empty, but a map out of Unit to Empty
cannot be supplied. The existing owner's Nonempty codomain premise matters. -/
theorem empty_fiber_counterexample :
    (∀ x y : Empty, (Empty.elim x : Unit) = Empty.elim y →
      (Empty.elim x : Empty) = Empty.elim y) ∧ ¬ Nonempty (Unit → Empty) := by
  constructor
  · intro x; exact Empty.elim x
  · rintro ⟨h⟩; exact Empty.elim (h ())

/-- Every finite subfamily of convex rays (n,infinity) intersects. -/
theorem helly_finite_subfamilies (s : Finset ℕ) :
    ∃ x : ℝ, ∀ n ∈ s, (n : ℝ) < x := by
  refine ⟨(∑ n ∈ s, (n : ℝ)) + 1, ?_⟩
  intro n hn
  have h : (n : ℝ) ≤ ∑ n ∈ s, (n : ℝ) :=
    single_le_sum (fun i _ => Nat.cast_nonneg i) hn
  linarith

theorem helly_full_family_empty : ¬ ∃ x : ℝ, ∀ n : ℕ, (n : ℝ) < x := by
  rintro ⟨x, hx⟩
  obtain ⟨n, hn⟩ := exists_nat_gt x
  linarith [hx n]

/-- Upper support 1 is not attained on x<1. A one-field join has zero slack
by definition, so zero supremum slack cannot force an attained maximizer. -/
theorem nonattained_support :
    IsLUB (Set.Iio (1 : ℝ)) 1 ∧ ¬ ∃ x ∈ Set.Iio (1 : ℝ), x=1 := by
  refine ⟨isLUB_Iio, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact (lt_irrefl (1 : ℝ)) hx

/-- N6 is false if its symbol r is permitted to be a negative radius. -/
theorem negative_radius_counterexample :
    ((0 : ℝ)-0)^2 ≤ (-1 : ℝ)^2 ∧ ¬ ((0 : ℝ)-(-1) ≤ 0 ∧ 0 ≤ 0+(-1)) := by
  norm_num

/-- An efficient additive account need not be a dividend allocation. -/
theorem efficient_account_not_gauge :
    (1 : ℝ) + (-1) = 0 ∧ ∀ a : Bool → ℝ, (∑ b, a b * (0 : ℝ)) ≠ 1 := by
  constructor
  · norm_num
  · intro a; simp

/-- Summary sufficiency for a constant future consumer does not force this
particular summary's transitions to be well-defined. Congruence is stronger. -/
def summary (s : Bool × Bool) : Bool := s.1
def step (s : Bool × Bool) : Bool × Bool := (s.2, s.2)
def observation (_ : Bool × Bool) : Bool := false
theorem sufficient_not_congruent :
    (∀ s n, observation (step^[n] s) = false) ∧
    summary (false,false) = summary (false,true) ∧
    summary (step (false,false)) ≠ summary (step (false,true)) := by
  simp [observation, summary, step]

/-- Two positive radii on the same centered ray x=(t,-t), with epsilon 1,
readout row (1/2,-1/2), and output bias -1/2. Clearing the positive
denominator is sound at each point; dropping radius is not. -/
theorem normalized_ray_changes_decision :
    (5/12 : ℝ) / Real.sqrt ((5/12 : ℝ)^2 + 1) - 1/2 = -3/26 ∧
    (3/4 : ℝ) / Real.sqrt ((3/4 : ℝ)^2 + 1) - 1/2 = 1/10 := by
  have h1 : (5/12 : ℝ)^2 + 1 = (13/12 : ℝ)^2 := by norm_num
  have h2 : (3/4 : ℝ)^2 + 1 = (5/4 : ℝ)^2 := by norm_num
  rw [h1, h2, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  norm_num

end VerificationKernel.Mechanics.Recovered.GeneralLawControls

end

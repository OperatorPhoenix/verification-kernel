import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interaction

Finite differences on the same assignments reconstruct the joint field. Linear combinations and admissible gauges act on those dividends.
-/

section

/-!
## Finite interaction accounts and deciding conditions

Theorems for a declared finite product and an arbitrary real margin on it.
References are finite probability weights on original members. They are not
interpolated neural inputs. No native arithmetic or source binding is assumed.
-/

namespace VerificationKernel.Mechanics.Recovered.Deciding

set_option autoImplicit false

noncomputable section

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The anchored mixed difference (Boolean Möbius coefficient). -/
def interaction (g : Finset ι → ℝ) (T : Finset ι) : ℝ :=
  ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * g U

theorem interaction_insert (g : Finset ι → ℝ) (T : Finset ι) (i : ι)
    (hi : i ∉ T) :
    interaction g (insert i T) =
      interaction (fun U => g (insert i U)) T - interaction g T := by
  unfold interaction
  rw [sum_powerset_insert hi, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro U hU
  have hUT : U ⊆ T := mem_powerset.mp hU
  have hiU : i ∉ U := fun h => hi (hUT h)
  have hcard : U.card ≤ T.card := card_le_card hUT
  rw [card_insert_of_notMem hi, card_insert_of_notMem hiU]
  rw [show T.card + 1 - U.card = T.card - U.card + 1 by omega]
  rw [show T.card + 1 - (U.card + 1) = T.card - U.card by omega]
  rw [pow_succ]
  ring

theorem interaction_singleton (g : Finset ι → ℝ) (i : ι) :
    interaction g {i} = g {i} - g ∅ := by
  change interaction g (insert i ∅) = _
  rw [interaction_insert g ∅ i (by simp)]
  simp [interaction]

/-- The two-factor dividend uses the same four values as the general finite difference. -/
theorem interaction_pair (g : Finset ι → ℝ) {i j : ι} (distinct : i ≠ j) :
    interaction g {i, j} = g {i, j} - g {i} - g {j} + g ∅ := by
  rw [interaction_insert g {j} i (by simpa using distinct), interaction_singleton,
    interaction_singleton]
  simp only [insert_empty_eq]
  ring

/-- Subtracting any sum of a row effect and a column effect preserves the four-corner change. -/
theorem four_corner_sub_additive {A : Type*} [AddCommGroup A]
    (base left right both l₀ l₁ r₀ r₁ : A) :
    both-left-right+base =
      (both-(l₁+r₁)) - (left-(l₁+r₀)) - (right-(l₀+r₁)) + (base-(l₀+r₀)) := by
  abel

/-- Exact inversion: all interactions owned by S sum to the value on S. -/
theorem sum_interaction (g : Finset ι → ℝ) (S : Finset ι) :
    ∑ T ∈ S.powerset, interaction g T = g S := by
  induction S using Finset.induction_on generalizing g with
  | empty => simp [interaction]
  | @insert i S hi ih =>
      rw [sum_powerset_insert hi]
      calc
        _ = ∑ T ∈ S.powerset, interaction (fun U => g (insert i U)) T := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro T hT
          have hiT : i ∉ T := fun h => hi ((mem_powerset.mp hT) h)
          rw [interaction_insert g T i hiT]
          ring
        _ = g (insert i S) := ih _

omit [DecidableEq ι] in
/-- Mixed differences commute with a weighted sum, without dropping a shared reference. -/
theorem interaction_weighted {B : Type*} (s : Finset B) (w : B → ℝ)
    (g : B → Finset ι → ℝ) (T : Finset ι) :
    interaction (fun U => ∑ b ∈ s, w b * g b U) T =
      ∑ b ∈ s, w b * interaction (g b) T := by
  simp only [interaction, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro U hU
  ring

/-- A finite reference distribution, including point references and zero weights. -/
structure Reference (B : Type*) [Fintype B] where
  weight : B → ℝ
  nonneg : ∀ b, 0 ≤ weight b
  normalized : ∑ b, weight b = 1

namespace Reference

variable {B : Type*} [Fintype B]

noncomputable def point (b : B) : Reference B := by
  classical
  exact ⟨fun y => if y = b then 1 else 0, by intro y; split_ifs <;> norm_num, by simp⟩

def average (μ : Reference B) (h : B → ℝ) : ℝ := ∑ b, μ.weight b * h b

@[simp] theorem average_point (b : B) (h : B → ℝ) : (point b).average h = h b := by
  classical
  simp [average, point]

@[simp] theorem average_const (μ : Reference B) (r : ℝ) : μ.average (fun _ => r) = r := by
  rw [average, ← sum_mul, μ.normalized, one_mul]

theorem average_mono (μ : Reference B) {h k : B → ℝ} (hle : ∀ b, h b ≤ k b) :
    μ.average h ≤ μ.average k :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hle b) (μ.nonneg b)

theorem average_pos (μ : Reference B) {h : B → ℝ} (hpos : ∀ b, 0 < h b) :
    0 < μ.average h := by
  have hw : ∃ b, 0 < μ.weight b := by
    by_contra hn
    push Not at hn
    have hz : ∑ b, μ.weight b ≤ 0 := sum_nonpos fun b _ => hn b
    rw [μ.normalized] at hz
    norm_num at hz
  obtain ⟨b, hb⟩ := hw
  exact sum_pos' (fun y _ => mul_nonneg (μ.nonneg y) (hpos y).le)
    ⟨b, mem_univ b, mul_pos hb (hpos b)⟩

theorem average_add (μ : Reference B) (h k : B → ℝ) :
    μ.average (fun b => h b + k b) = μ.average h + μ.average k := by
  simp [average, mul_add, sum_add_distrib]

theorem average_sum {C : Type*} (μ : Reference B) (s : Finset C) (h : C → B → ℝ) :
    μ.average (fun b => ∑ c ∈ s, h c b) = ∑ c ∈ s, μ.average (h c) := by
  simp only [average, mul_sum]
  rw [sum_comm]

theorem average_gt (μ : Reference B) {h : B → ℝ} {r : ℝ} (hgt : ∀ b, r < h b) :
    r < μ.average h := by
  have hp := μ.average_pos (h := fun b => h b - r) (fun b => sub_pos.mpr (hgt b))
  have he : μ.average (fun b => h b - r) = μ.average h - r := by
    simp only [average, mul_sub, sum_sub_distrib, ← sum_mul, μ.normalized, one_mul]
  rw [he] at hp
  exact sub_pos.mp hp

/-- Concavity of the negative part, proved directly for every finite reference. -/
theorem average_min_le (μ : Reference B) (h : B → ℝ) :
    μ.average (fun b => min 0 (h b)) ≤ min 0 (μ.average h) := by
  apply le_min
  · simpa using μ.average_mono (fun b => min_le_left (0 : ℝ) (h b))
  · exact μ.average_mono (fun b => min_le_right (0 : ℝ) (h b))

end Reference

omit [DecidableEq ι] in
theorem interaction_average {B : Type*} [Fintype B] (μ : Reference B)
    (g : B → Finset ι → ℝ) (T : Finset ι) :
    interaction (fun U => μ.average (fun b => g b U)) T =
      μ.average (fun b => interaction (g b) T) :=
  interaction_weighted univ μ.weight g T

section Allocation

variable [Fintype ι]

/-- Coalitions meeting both the selected factors and their complement. -/
def mixed (S : Finset ι) : Finset (Finset ι) :=
  univ.powerset.filter fun T => ¬T ⊆ S ∧ ¬Disjoint T S

/-- Includes the reference and all internally owned coalitions. -/
def lower (g : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  g S + ∑ T ∈ mixed S, min 0 (interaction g T)

/-- Each mixed coalition assigns a fraction of its dividend to the selected set. -/
def allocation (g : Finset ι → ℝ) (S : Finset ι) (share : Finset ι → ℝ) : ℝ :=
  g S + ∑ T ∈ mixed S, share T * interaction g T

theorem lower_le_value (g : Finset ι → ℝ) (S : Finset ι) : lower g S ≤ g S := by
  have hn : ∑ T ∈ mixed S, min 0 (interaction g T) ≤ 0 :=
    sum_nonpos fun T _ => min_le_left _ _
  exact add_le_of_nonpos_right hn

/-- The lower bound applies to every allowed division of each mixed dividend. -/
theorem lower_le_allocation (g : Finset ι → ℝ) (S : Finset ι) (share : Finset ι → ℝ)
    (hs : ∀ T ∈ mixed S, 0 ≤ share T ∧ share T ≤ 1) : lower g S ≤ allocation g S share := by
  apply add_le_add (le_refl _)
  apply sum_le_sum
  intro T hT
  by_cases ha : 0 ≤ interaction g T
  · rw [min_eq_left ha]
    exact mul_nonneg (hs T hT).1 ha
  · have ha' : interaction g T ≤ 0 := (lt_of_not_ge ha).le
    rw [min_eq_right ha']
    simpa using mul_le_mul_of_nonpos_right (hs T hT).2 ha'

def extremeAllocation (g : Finset ι → ℝ) (T : Finset ι) : ℝ :=
  if interaction g T ≤ 0 then 1 else 0

omit [DecidableEq ι] [Fintype ι] in
theorem extremeAllocation_range (g : Finset ι → ℝ) (T : Finset ι) :
    0 ≤ extremeAllocation g T ∧ extremeAllocation g T ≤ 1 := by
  unfold extremeAllocation
  split_ifs <;> norm_num

/-- The bound is attained, not merely a valid inequality. -/
theorem extremeAllocation_attains (g : Finset ι → ℝ) (S : Finset ι) :
    allocation g S (extremeAllocation g) = lower g S := by
  unfold allocation lower
  congr 1
  apply sum_congr rfl
  intro T hT
  by_cases ha : interaction g T ≤ 0
  · simp [extremeAllocation, ha]
  · simp [extremeAllocation, ha, min_eq_left (lt_of_not_ge ha).le]

/-- Checking the attained lower bound is exactly checking every admitted mixed share. -/
theorem lower_iff_all_allocations (g : Finset ι → ℝ) (S : Finset ι) (r : ℝ) :
    r < lower g S ↔ ∀ share : Finset ι → ℝ,
      (∀ T ∈ mixed S, 0 ≤ share T ∧ share T ≤ 1) → r < allocation g S share := by
  constructor
  · intro h share hs
    exact h.trans_le (lower_le_allocation g S share hs)
  · intro h
    simpa only [extremeAllocation_attains] using
      h (extremeAllocation g) (fun T _ => extremeAllocation_range g T)

/-- Every reference lower bound dominates the mean of its point-reference bounds. -/
theorem lower_average {B : Type*} [Fintype B] (μ : Reference B)
    (g : B → Finset ι → ℝ) (S : Finset ι) :
    μ.average (fun b => lower (g b) S) ≤ lower (fun U => μ.average (fun b => g b U)) S := by
  unfold lower
  rw [Reference.average_add, Reference.average_sum]
  apply add_le_add (le_refl _)
  apply sum_le_sum
  intro T hT
  rw [interaction_average]
  exact μ.average_min_le (fun b => interaction (g b) T)

/-- Checking all point references is equivalent to checking every finite reference distribution. -/
theorem lower_all_references_iff {B : Type*} [Fintype B] (g : B → Finset ι → ℝ)
    (S : Finset ι) (r : ℝ) :
    (∀ μ : Reference B, r < lower (fun U => μ.average (fun b => g b U)) S) ↔
      ∀ b, r < lower (g b) S := by
  constructor
  · intro h b
    simpa only [Reference.average_point] using h (Reference.point b)
  · intro h μ
    exact (μ.average_gt h).trans_le (lower_average μ g S)

/-- A worst reference actually exists among the original members. -/
theorem exists_point_minimum {B : Type*} [Fintype B] [Nonempty B]
    (g : B → Finset ι → ℝ) (S : Finset ι) :
    ∃ b, ∀ μ : Reference B,
      lower (g b) S ≤ lower (fun U => μ.average (fun y => g y U)) S := by
  obtain ⟨b, _, hb⟩ := exists_min_image univ (fun y => lower (g y) S) univ_nonempty
  refine ⟨b, fun μ => ?_⟩
  have ha : lower (g b) S ≤ μ.average (fun y => lower (g y) S) := by
    simpa using μ.average_mono (fun y => hb y (mem_univ y))
  exact ha.trans (lower_average μ g S)

end Allocation

section Source

variable {A : ι → Type*}

/-- One original assignment, with selected coordinates replaced by the observed assignment. -/
def hybrid (S : Finset ι) (x b : ∀ i, A i) : ∀ i, A i :=
  fun i => if i ∈ S then x i else b i

def Agrees (S : Finset ι) (x y : ∀ i, A i) : Prop := ∀ i ∈ S, y i = x i

theorem hybrid_agrees (S : Finset ι) (x b : ∀ i, A i) : Agrees S x (hybrid S x b) := by
  intro i hi
  simp [hybrid, hi]

theorem hybrid_eq_of_agrees (S : Finset ι) (x y : ∀ i, A i) (h : Agrees S x y) :
    hybrid S x y = y := by
  funext i
  by_cases hi : i ∈ S
  · simp [hybrid, hi, h i hi]
  · simp [hybrid, hi]

variable [Fintype ι]

@[simp] theorem hybrid_univ (x b : ∀ i, A i) : hybrid univ x b = x := by
  funext i
  simp [hybrid]

variable [∀ i, Fintype (A i)]

/-- The owned quantity is a mean of actual admitted hybrid assignments. -/
def owned (μ : Reference (∀ i, A i)) (f : (∀ i, A i) → ℝ) (x : ∀ i, A i)
    (S : Finset ι) : ℝ := μ.average (fun b => f (hybrid S x b))

theorem owned_interactions (μ : Reference (∀ i, A i)) (f : (∀ i, A i) → ℝ)
    (x : ∀ i, A i) (S : Finset ι) :
    ∑ T ∈ S.powerset, interaction (owned μ f x) T = owned μ f x S :=
  sum_interaction _ _

/-- The complete interaction account reconstructs the original margin exactly. -/
theorem complete_reconstruction (μ : Reference (∀ i, A i)) (f : (∀ i, A i) → ℝ)
    (x : ∀ i, A i) :
    ∑ T ∈ (univ : Finset ι).powerset, interaction (owned μ f x) T = f x := by
  rw [sum_interaction]
  simp [owned]

/-- A strict observation contract on all completions; orient f before using it for a decision. -/
def Sufficient (f : (∀ i, A i) → ℝ) (x : ∀ i, A i) (S : Finset ι) (r : ℝ) : Prop :=
  ∀ y, Agrees S x y → r < f y

/-- Fixing S suffices exactly when every reference's owned value clears the threshold. -/
theorem sufficient_iff_all_references (f : (∀ i, A i) → ℝ) (x : ∀ i, A i)
    (S : Finset ι) (r : ℝ) :
    Sufficient f x S r ↔ ∀ μ : Reference (∀ i, A i), r < owned μ f x S := by
  constructor
  · intro h μ
    exact μ.average_gt (fun b => h _ (hybrid_agrees S x b))
  · intro h y hy
    have hp := h (Reference.point y)
    simpa [owned, hybrid_eq_of_agrees S x y hy] using hp

omit [DecidableEq ι] [Fintype ι] [∀ i, Fintype (A i)] in
/-- More retained coordinates preserve sufficiency, with the same margin contract. -/
theorem sufficient_mono (f : (∀ i, A i) → ℝ) (x : ∀ i, A i)
    {S T : Finset ι} {r : ℝ} (hST : S ⊆ T) (h : Sufficient f x S r) :
    Sufficient f x T r := by
  intro y hy
  exact h y (fun i hi => hy i (hST hi))

/-- Reference-inclusive attribution robustness; distinct from sufficiency. -/
def Robust (f : (∀ i, A i) → ℝ) (x : ∀ i, A i) (S : Finset ι) (r : ℝ) : Prop :=
  ∀ μ : Reference (∀ i, A i), r < lower (owned μ f x) S

theorem robust_iff_point_references (f : (∀ i, A i) → ℝ) (x : ∀ i, A i)
    (S : Finset ι) (r : ℝ) :
    Robust f x S r ↔ ∀ b, r < lower (fun U => f (hybrid U x b)) S :=
  lower_all_references_iff (fun b U => f (hybrid U x b)) S r

theorem robust_implies_sufficient (f : (∀ i, A i) → ℝ) (x : ∀ i, A i)
    (S : Finset ι) (r : ℝ) (h : Robust f x S r) : Sufficient f x S r := by
  rw [sufficient_iff_all_references]
  intro μ
  exact (h μ).trans_le (lower_le_value (owned μ f x) S)

end Source

end

end VerificationKernel.Mechanics.Recovered.Deciding

namespace VerificationKernel.Mechanics.Recovered.DecidingComposition
open Finset Deciding
variable {ι : Type*}

theorem interaction_add (g h : Finset ι → ℝ) (T : Finset ι) :
    interaction (fun U => g U + h U) T = interaction g T + interaction h T := by
  simp [interaction, mul_add, sum_add_distrib]

theorem interaction_sub (g h : Finset ι → ℝ) (T : Finset ι) :
    interaction (fun U => g U - h U) T = interaction g T - interaction h T := by
  simp [interaction, mul_sub, sum_sub_distrib]

/-- Each corner has coefficient of absolute value one. This is an algebraic
bound on the declared face, with no reachability or arithmetic premise. -/
theorem interaction_abs_le (g : Finset ι → ℝ) (T : Finset ι) :
    |interaction g T| ≤ ∑ U ∈ T.powerset, |g U| := by
  simpa only [interaction, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
    (Finset.abs_sum_le_sum_abs (fun U => (-1 : ℝ) ^ (T.card-U.card) * g U) T.powerset)

/-- Different corners may have different complete error allowances. -/
theorem interaction_error_bound (g h width : Finset ι → ℝ) (T : Finset ι)
    (contact : ∀ U ⊆ T, |g U-h U| ≤ width U) :
    |interaction g T-interaction h T| ≤ ∑ U ∈ T.powerset, width U := by
  rw [← interaction_sub]
  exact (interaction_abs_le _ T).trans
    (sum_le_sum fun U hU => contact U (mem_powerset.mp hU))

/-- A uniform corner allowance is amplified by the number of corners. -/
theorem interaction_error_uniform (g h : Finset ι → ℝ) (T : Finset ι) (ε : ℝ)
    (contact : ∀ U ⊆ T, |g U-h U| ≤ ε) :
    |interaction g T-interaction h T| ≤ (2 : ℝ)^T.card * ε := by
  simpa [card_powerset] using interaction_error_bound g h (fun _ => ε) T contact

/-- A retained field's interaction minus its complete corner-contact budget is
a lower bound for the source interaction. The positive part handles a budget
which obscures the signal; no contact width is asserted by this theorem. -/
theorem interaction_lower_of_contacts (g retained width : Finset ι → ℝ) (T : Finset ι)
    (contact : ∀ U ⊆ T, |retained U-g U| ≤ width U) :
    max 0 (|interaction retained T|-∑ U ∈ T.powerset, width U) ≤ |interaction g T| := by
  have bound := interaction_error_bound retained g width T contact
  have triangle : |interaction retained T| ≤
      |interaction retained T-interaction g T|+|interaction g T| := by
    simpa only [sub_add_cancel] using
      abs_add_le (interaction retained T-interaction g T) (interaction g T)
  exact max_le (abs_nonneg _) (by linarith)

/-- Some corner pays at least the interaction discrepancy divided by its extent.
The empty face is allowed and has one corner. -/
theorem interaction_corner_error (g h : Finset ι → ℝ) (T : Finset ι) :
    ∃ U ⊆ T, |interaction g T-interaction h T| / (2 : ℝ)^T.card ≤ |g U-h U| := by
  classical
  obtain ⟨U, hU, largest⟩ := T.powerset.exists_max_image (fun U => |g U-h U|)
    ⟨∅, mem_powerset.mpr (empty_subset T)⟩
  have bound := interaction_error_uniform g h T |g U-h U|
    (fun V hV => largest V (mem_powerset.mpr hV))
  exact ⟨U, mem_powerset.mp hU, (div_le_iff₀ (by positivity)).mpr (by
    simpa only [mul_comm] using bound)⟩

/-- The four-corner bound is the two-switch instance of the finite error law. -/
theorem four_corner_error_bound (f h width : Bool → Bool → ℝ)
    (contact : ∀ i j, |f i j-h i j| ≤ width i j) :
    |(f true true-f true false-f false true+f false false) -
      (h true true-h true false-h false true+h false false)| ≤
      width true true+width true false+width false true+width false false := by
  classical
  let lift (v : Bool → Bool → ℝ) (U : Finset Bool) := v (true ∈ U) (false ∈ U)
  have bound := interaction_error_bound (lift f) (lift h) (lift width) {true, false}
    (fun U _ => contact (true ∈ U) (false ∈ U))
  rw [interaction_pair _ (by decide : true ≠ false),
    interaction_pair _ (by decide : true ≠ false)] at bound
  rw [show ({true, false} : Finset Bool).powerset =
    {∅, {true}, {false}, {true, false}} by decide] at bound
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    at bound
  simpa [lift, add_comm, add_left_comm, add_assoc] using bound

variable [DecidableEq ι]

/-- A component which ignores one switch has no interaction containing that switch.
Only the subsets of this specified face are needed. -/
theorem interaction_zero_of_independent (g : Finset ι → ℝ) (T : Finset ι) (i : ι)
    (hi : i ∉ T) (ignore : ∀ U ⊆ T, g (insert i U) = g U) :
    interaction g (insert i T) = 0 := by
  rw [interaction_insert g T i hi]
  have same : interaction (fun U => g (insert i U)) T = interaction g T := by
    unfold interaction
    apply sum_congr rfl
    intro U hU
    exact congrArg (fun z => (-1 : ℝ) ^ (T.card-U.card) * z) (ignore U (mem_powerset.mp hU))
  rw [same, sub_self]

/-- Removing an already explained component preserves every mixed dependency
containing a switch that component ignores. -/
theorem interaction_sub_independent (g h : Finset ι → ℝ) (T : Finset ι) (i : ι)
    (hi : i ∉ T) (ignore : ∀ U ⊆ T, h (insert i U) = h U) :
    interaction (fun U => g U-h U) (insert i T) = interaction g (insert i T) := by
  rw [interaction_sub, interaction_zero_of_independent h T i hi ignore, sub_zero]

/-- An entire library of lower-order explanations can be removed without changing
the retained interaction. Different components may ignore different switches. -/
theorem interaction_sub_lower_order {B : Type*} (parts : Finset B)
    (g : Finset ι → ℝ) (h : B → Finset ι → ℝ) (T : Finset ι)
    (lower_order : ∀ b ∈ parts, ∃ i ∈ T, ∀ U ⊆ T.erase i, h b (insert i U) = h b U) :
    interaction (fun U => g U - ∑ b ∈ parts, h b U) T = interaction g T := by
  rw [interaction_sub]
  have linear := interaction_weighted parts (fun _ => (1 : ℝ)) h T
  simp only [one_mul] at linear
  rw [linear]
  have zero : (∑ b ∈ parts, interaction (h b) T) = 0 := by
    apply sum_eq_zero
    intro b hb
    obtain ⟨i, hi, ignore⟩ := lower_order b hb
    rw [← insert_erase hi]
    exact interaction_zero_of_independent _ _ i (by simp) ignore
  rw [zero, sub_zero]

/-- No sum of lower-order components can fit below the interaction's full
corner-error budget. Every independence premise is on this same face. -/
theorem lower_order_error_bound {B : Type*} (parts : Finset B)
    (g : Finset ι → ℝ) (h : B → Finset ι → ℝ) (T : Finset ι) (width : Finset ι → ℝ)
    (lower_order : ∀ b ∈ parts, ∃ i ∈ T, ∀ U ⊆ T.erase i, h b (insert i U) = h b U)
    (contact : ∀ U ⊆ T, |g U-∑ b ∈ parts, h b U| ≤ width U) :
    |interaction g T| ≤ ∑ U ∈ T.powerset, width U := by
  have bound := interaction_error_bound g (fun U => ∑ b ∈ parts, h b U) width T contact
  rwa [← interaction_sub, interaction_sub_lower_order parts g h T lower_order] at bound

/-- A quantitative obstruction to the entire lower-order explanation class. -/
theorem lower_order_corner_error {B : Type*} (parts : Finset B)
    (g : Finset ι → ℝ) (h : B → Finset ι → ℝ) (T : Finset ι)
    (lower_order : ∀ b ∈ parts, ∃ i ∈ T, ∀ U ⊆ T.erase i, h b (insert i U) = h b U) :
    ∃ U ⊆ T, |interaction g T| / (2 : ℝ)^T.card ≤ |g U-∑ b ∈ parts, h b U| := by
  have bound := interaction_corner_error g (fun U => ∑ b ∈ parts, h b U) T
  rwa [← interaction_sub, interaction_sub_lower_order parts g h T lower_order] at bound

/-- Every lower-order explanation pays the interaction remaining after the
retained read's contacts. Arithmetic uncertainty and approximation error are
different quantities on the same declared face. -/
theorem lower_order_corner_error_of_contacts {B : Type*} (parts : Finset B)
    (g retained width : Finset ι → ℝ) (h : B → Finset ι → ℝ) (T : Finset ι)
    (contact : ∀ U ⊆ T, |retained U-g U| ≤ width U)
    (lower_order : ∀ b ∈ parts, ∃ i ∈ T, ∀ U ⊆ T.erase i, h b (insert i U) = h b U) :
    ∃ U ⊆ T, max 0 (|interaction retained T|-∑ V ∈ T.powerset, width V) /
      (2 : ℝ)^T.card ≤ |g U-∑ b ∈ parts, h b U| := by
  obtain ⟨U, hU, error⟩ := lower_order_corner_error parts g h T lower_order
  exact ⟨U, hU, (div_le_div_of_nonneg_right
    (interaction_lower_of_contacts g retained width T contact) (by positivity)).trans error⟩

theorem interaction_const_nonempty (c : ℝ) (T : Finset ι) (hT : T.Nonempty) :
    interaction (fun _ => c) T = 0 := by
  obtain ⟨i, hi⟩ := hT
  rw [← insert_erase hi]
  exact interaction_zero_of_independent _ _ i (by simp) (fun _ _ => rfl)

end VerificationKernel.Mechanics.Recovered.DecidingComposition

end

section

/-! Grain-free dividend allocation. Mobius reconstruction remains owned by
Deciding.sum_interaction. This file supplies normalized gauge efficiency,
the exact closed interval of one member, and an explicit gauge completion.
Real scalars are required: a bare abelian group does not admit real shares. -/
namespace VerificationKernel.Mechanics.Recovered.GeneralLawGauge
open Finset
noncomputable section
variable {I T : Type*} [Fintype I] [Fintype T]

theorem efficiency (d : T → ℝ) (a : T → I → ℝ)
    (ha : ∀ t, ∑ i, a t i = 1) :
    (∑ i, ∑ t, a t i * d t) = ∑ t, d t := by
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_mul, ha, one_mul]

def coordinate (b : ℝ) (d s : T → ℝ) : ℝ := b + ∑ t, s t * d t
def lower (b : ℝ) (d : T → ℝ) : ℝ := b + ∑ t, min 0 (d t)
def upper (b : ℝ) (d : T → ℝ) : ℝ := b + ∑ t, max 0 (d t)
def lowShare (d : T → ℝ) (t : T) : ℝ := if d t < 0 then 1 else 0
def highShare (d : T → ℝ) (t : T) : ℝ := if d t < 0 then 0 else 1

omit [Fintype T] in
theorem lowShare_valid (d : T → ℝ) (t : T) : 0 ≤ lowShare d t ∧ lowShare d t ≤ 1 := by
  unfold lowShare; split_ifs <;> norm_num
omit [Fintype T] in
theorem highShare_valid (d : T → ℝ) (t : T) : 0 ≤ highShare d t ∧ highShare d t ≤ 1 := by
  unfold highShare; split_ifs <;> norm_num

theorem coordinate_bounds (b : ℝ) (d s : T → ℝ)
    (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1) :
    lower b d ≤ coordinate b d s ∧ coordinate b d s ≤ upper b d := by
  have h : ∀ t, min 0 (d t) ≤ s t * d t ∧ s t * d t ≤ max 0 (d t) := by
    intro t
    by_cases hd : 0 ≤ d t
    · rw [min_eq_left hd, max_eq_right hd]
      constructor
      · exact mul_nonneg (hs t).1 hd
      · nlinarith [(hs t).2]
    · have hn := le_of_lt (lt_of_not_ge hd)
      rw [min_eq_right hn, max_eq_left hn]
      constructor <;> nlinarith [(hs t).1, (hs t).2]
  constructor
  · exact add_le_add le_rfl (sum_le_sum (fun t _ => (h t).1))
  · exact add_le_add le_rfl (sum_le_sum (fun t _ => (h t).2))

theorem lowShare_attains (b : ℝ) (d : T → ℝ) : coordinate b d (lowShare d) = lower b d := by
  unfold coordinate lower
  congr 1
  apply sum_congr rfl
  intro t _
  by_cases h : d t < 0
  · simp [lowShare, h, min_eq_right h.le]
  · simp [lowShare, h, min_eq_left (le_of_not_gt h)]

theorem highShare_attains (b : ℝ) (d : T → ℝ) : coordinate b d (highShare d) = upper b d := by
  unfold coordinate upper
  congr 1
  apply sum_congr rfl
  intro t _
  by_cases h : d t < 0
  · simp [highShare, h, max_eq_left h.le]
  · simp [highShare, h, max_eq_right (le_of_not_gt h)]

theorem interpolate (b : ℝ) (d s z : T → ℝ) (q : ℝ) :
    coordinate b d (fun t => (1-q)*s t+q*z t) =
      (1-q)*coordinate b d s + q*coordinate b d z := by
  unfold coordinate
  simp_rw [add_mul, mul_assoc]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  ring

/-- Every interior value, as well as the two extreme values, is attained. -/
theorem coordinate_range_iff (b : ℝ) (d : T → ℝ) (v : ℝ) :
    (∃ s, (∀ t, 0 ≤ s t ∧ s t ≤ 1) ∧ coordinate b d s = v) ↔
      lower b d ≤ v ∧ v ≤ upper b d := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact coordinate_bounds b d s hs
  · intro hv
    by_cases he : upper b d = lower b d
    · refine ⟨lowShare d, lowShare_valid d, ?_⟩
      rw [lowShare_attains]
      linarith
    · have hd : 0 < upper b d - lower b d := by
        have h := (coordinate_bounds b d (lowShare d) (lowShare_valid d))
        rw [lowShare_attains] at h
        exact sub_pos.mpr (lt_of_le_of_ne h.2 (Ne.symm he))
      let q := (v-lower b d)/(upper b d-lower b d)
      have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hv.1) hd.le
      have hq1 : q ≤ 1 := (div_le_one hd).mpr (by linarith)
      refine ⟨fun t => (1-q)*lowShare d t+q*highShare d t, ?_, ?_⟩
      · intro t
        have hl := lowShare_valid d t
        have hh := highShare_valid d t
        constructor
        · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq1) hl.1) (mul_nonneg hq0 hh.1)
        · nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hl.2),
            mul_nonneg hq0 (sub_nonneg.mpr hh.2)]
      · rw [interpolate, lowShare_attains, highShare_attains]
        dsimp [q]
        field_simp
        nlinarith

variable [DecidableEq I]

/-- Each non-singleton incident dividend may allocate an arbitrary share to
the distinguished member and the rest to any other member of that coalition.
This discharges the otherwise hidden compatibility of the coordinate cube
with complete normalized gauges. Singleton dividends are the fixed offset. -/
def completeShare (i : I) (other : T → I) (s : T → ℝ) (t : T) (j : I) : ℝ :=
  (if j=i then s t else 0) + (if j=other t then 1-s t else 0)

omit [Fintype T] in
theorem completeShare_normalized (i : I) (other : T → I) (s : T → ℝ) (t : T) :
    ∑ j, completeShare i other s t j = 1 := by
  simp [completeShare, sum_add_distrib]

omit [Fintype I] [Fintype T] in
theorem completeShare_at_member (i : I) (other : T → I) (s : T → ℝ)
    (h : ∀ t, other t ≠ i) (t : T) : completeShare i other s t i = s t := by
  simp [completeShare, Ne.symm (h t)]

omit [Fintype I] [Fintype T] in
theorem completeShare_nonneg (i : I) (other : T → I) (s : T → ℝ)
    (hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1) (t : T) (j : I) :
    0 ≤ completeShare i other s t j := by
  unfold completeShare
  split_ifs <;> linarith [(hs t).1, (hs t).2]

omit [Fintype I] [Fintype T] in
theorem completeShare_supported (i : I) (other : T → I) (s : T → ℝ)
    (members : T → Finset I) (hi : ∀ t, i ∈ members t)
    (ho : ∀ t, other t ∈ members t) (t : T) (j : I) (hj : j ∉ members t) :
    completeShare i other s t j = 0 := by
  have hji : j ≠ i := fun h => hj (h ▸ hi t)
  have hjo : j ≠ other t := fun h => hj (h ▸ ho t)
  simp [completeShare, hji, hjo]

/-- Complete gauge, not merely an independently chosen vector of shares.
T indexes the non-singleton coalitions incident on i; b is its singleton
dividend. Nonincident coalitions can retain any valid allocation unchanged. -/
theorem gauge_member_range_iff (i : I) (other : T → I) (members : T → Finset I)
    (hi : ∀ t, i ∈ members t) (ho : ∀ t, other t ∈ members t)
    (hne : ∀ t, other t ≠ i) (b : ℝ) (d : T → ℝ) (v : ℝ) :
    (∃ a : T → I → ℝ,
      (∀ t j, 0 ≤ a t j) ∧ (∀ t, ∑ j, a t j = 1) ∧
      (∀ t j, j ∉ members t → a t j = 0) ∧
      b + ∑ t, a t i * d t = v) ↔ lower b d ≤ v ∧ v ≤ upper b d := by
  constructor
  · rintro ⟨a, hp, hn, _, hv⟩
    apply (coordinate_range_iff b d v).mp
    refine ⟨fun t => a t i, ?_, hv⟩
    intro t
    refine ⟨hp t i, ?_⟩
    have h := single_le_sum (fun j (_ : j ∈ univ) => hp t j) (mem_univ i)
    rw [hn] at h
    exact h
  · intro hv
    obtain ⟨s, hs, he⟩ := (coordinate_range_iff b d v).mpr hv
    refine ⟨completeShare i other s, completeShare_nonneg i other s hs,
      completeShare_normalized i other s, completeShare_supported i other s members hi ho, ?_⟩
    simpa only [coordinate, completeShare_at_member i other s hne] using he

end
end VerificationKernel.Mechanics.Recovered.GeneralLawGauge

end

import VerificationKernel.Kernel.Algebra.Interaction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic

/-!
# Internal Communication

Separate direct and mediated internal writes, then determine where a joint interaction forms.
-/

section

/-! Complete accumulation of localBound adjoint residuals on a finite acyclic
coordinate graph. An actual source binding must include every edge and its
shared aliases. All sums here are real; numerical evaluation adds contacts. -/
namespace VerificationKernel.Mechanics.Recovered.AdjointResidualSweep
open Finset

/-- Subtraction of the exact and computed adjoint equations. -/
theorem residual_identity {I : Type*} (s : Finset I) (L h g : I → ℝ)
    (seed exact computed : ℝ) (hh : exact = seed + ∑ i ∈ s, L i * h i) :
    exact-computed = (seed + ∑ i ∈ s, L i * g i - computed) +
      ∑ i ∈ s, L i * (h i-g i) := by
  rw [hh]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Reverse topological order: each node reads previously bounded nodes.
The source graph can be scalarized without changing shared edge identities. -/
theorem complete_enclosure (delta rho localBound envelope : ℕ → ℝ)
    (L A : ℕ → ℕ → ℝ)
    (identity : ∀ n, delta n = rho n + ∑ k ∈ range n, L n k * delta k)
    (recurrence : ∀ n, envelope n = localBound n + ∑ k ∈ range n, A n k * envelope k)
    (hr : ∀ n, |rho n| ≤ localBound n)
    (hA : ∀ n k, k < n → |L n k| ≤ A n k) :
    ∀ n, |delta n| ≤ envelope n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [identity n, recurrence n]
      calc _ ≤ |rho n| + |∑ k ∈ range n, L n k * delta k| := abs_add_le _ _
        _ ≤ localBound n + ∑ k ∈ range n, |L n k * delta k| :=
          add_le_add (hr n) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ localBound n + ∑ k ∈ range n, A n k * envelope k := by
          apply add_le_add le_rfl
          apply Finset.sum_le_sum
          intro k hk
          have hkn : k < n := mem_range.mp hk
          rw [abs_mul]
          exact mul_le_mul (hA n k hkn) (ih k hkn) (abs_nonneg _)
            ((abs_nonneg _).trans (hA n k hkn))

/-- A zero localBound residual at the input is not zero accumulated error. -/
theorem local_zero_not_total_zero : (0 : ℝ) + 1 * 1 = 1 ∧ (0 : ℝ) < 1 := by norm_num

end VerificationKernel.Mechanics.Recovered.AdjointResidualSweep

end

section

namespace VerificationKernel.Mechanics.Recovered.InternalRouteCommunication
noncomputable section
open Module

variable {V W U : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]

/-- Read only the direct coordinate of a jointly attainable algebraic route pair. -/
def directView (D : V →ₗ[ℝ] W) (M : V →ₗ[ℝ] U) : (D.prod M).range →ₗ[ℝ] W :=
  (LinearMap.fst ℝ W U).comp (D.prod M).range.subtype

theorem directView_range (D : V →ₗ[ℝ] W) (M : V →ₗ[ℝ] U) :
    (directView D M).range = D.range := by
  ext y
  constructor
  · rintro ⟨⟨p, x, hx⟩, hp⟩
    exact ⟨x, by simpa [directView, ← hx] using hp⟩
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(D.prod M) x, x, rfl⟩, rfl⟩

/-- Exactly the jointly visible signals invisible on the direct route. Their second
coordinate is their entire remaining information. This is rank-nullity on the joint range. -/
theorem mediated_only_rank [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ U]
    (D : V →ₗ[ℝ] W) (M : V →ₗ[ℝ] U) :
    finrank ℝ D.range + finrank ℝ (directView D M).ker = finrank ℝ (D.prod M).range := by
  have h := (directView D M).finrank_range_add_finrank_ker
  rwa [directView_range] at h

theorem invisible_iff (D : V →ₗ[ℝ] W) (M : V →ₗ[ℝ] U) (u : U) :
    (∃ x, D x = 0 ∧ M x = u) ↔ (0,u) ∈ (D.prod M).range := by
  constructor
  · rintro ⟨x,h,k⟩
    exact ⟨x, Prod.ext h k⟩
  · rintro ⟨x,h⟩
    exact ⟨x, congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem cancelled_rank [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (D M : V →ₗ[ℝ] W) :
    finrank ℝ (D+M).range + finrank ℝ (directView (D+M) D).ker = finrank ℝ (D.prod M).range := by
  have k : ((D+M).prod D).ker = (D.prod M).ker := by
    ext x
    change ((D x + M x, D x) = (0,0)) ↔ ((D x, M x) = (0,0))
    constructor
    · intro h
      have d : D x = 0 := congrArg Prod.snd h
      have s : D x + M x = 0 := congrArg Prod.fst h
      exact Prod.ext d (by simpa [d] using s)
    · intro h
      have d : D x = 0 := congrArg Prod.fst h
      have m : M x = 0 := congrArg Prod.snd h
      simp [d,m]
  have h₁ := ((D+M).prod D).finrank_range_add_finrank_ker
  have h₂ := (D.prod M).finrank_range_add_finrank_ker
  rw [k] at h₁
  have rankEq : finrank ℝ ((D+M).prod D).range = finrank ℝ (D.prod M).range := by omega
  exact (mediated_only_rank (D+M) D).trans rankEq

/-- Releasing two intervening components is additive at this internal observer precisely
when its two-switch interaction vanishes. This is the two-coordinate R2 identity. -/
theorem internal_releases_additive_iff {A : Type*} [AddCommGroup A] (base left right both : A) :
    both - base = (left-base) + (right-base) ↔ both - left - right + base = 0 := by
  have gap : both - left - right + base = (both-base) - ((left-base)+(right-base)) := by abel
  rw [gap, sub_eq_zero]

end
end VerificationKernel.Mechanics.Recovered.InternalRouteCommunication

end

section

namespace VerificationKernel.Mechanics.Recovered.InternalInteractionFormation
noncomputable section

def R (x : ℝ) := max x 0

def mixed (a b c d : ℝ) := d-b-c+a

theorem common_write (h₀ h₁ p₀ p₁ g₀ g₁ gF s₀ s₁ sF : ℝ) :
    mixed (h₀+p₀*gF+sF) (h₁+p₁*gF+sF) (h₀+p₀*g₀+s₀) (h₁+p₁*g₁+s₁) =
      ((p₀+p₁)/2)*(g₁-g₀) + (s₁-s₀) + (p₁-p₀)*((g₀+g₁)/2-gF) := by
  unfold mixed
  ring

theorem separate_creation (u b c h : ℝ) :
    mixed (R u) (R (u+b)) (R (u+c)) (R (u+b+c+h)) =
      (R (u+b+c+h)-R (u+b+c)) + mixed (R u) (R (u+b)) (R (u+c)) (R (u+b+c)) := by
  unfold mixed
  ring

def overlap (u b c : ℝ) :=
  max 0 (min (max u (u+b)) (max (-c) 0) - max (min u (u+b)) (min (-c) 0))

set_option maxHeartbeats 1200000 in
/-- Both orientations use the same intersection in threshold space. A zero-length
intersection contributes zero for either sign convention at an equality. -/
theorem signed_overlap (u b c : ℝ) :
    mixed (R u) (R (u+b)) (R (u+c)) (R (u+b+c)) =
    (if 0 ≤ b then (if 0 ≤ c then 1 else -1) else (if 0 ≤ c then -1 else 1)) * overlap u b c := by
  by_cases hb : 0 ≤ b <;> by_cases hc : 0 ≤ c
  · have hx : u ≤ u+b := by linarith
    have hy : -c ≤ 0 := by linarith
    simp only [hb,hc,if_true,one_mul,mixed,R,overlap,max_eq_right hx,min_eq_left hx,max_eq_right hy,min_eq_left hy]
    simp only [max_def,min_def]
    split_ifs <;> linarith
  · have hx : u ≤ u+b := by linarith
    have hy : 0 ≤ -c := by linarith
    simp only [hb,hc,if_true,if_false,neg_one_mul,mixed,R,overlap,max_eq_right hx,min_eq_left hx,max_eq_left hy,min_eq_right hy]
    simp only [max_def,min_def]
    split_ifs <;> linarith
  · have hx : u+b ≤ u := by linarith
    have hy : -c ≤ 0 := by linarith
    simp only [hb,hc,if_true,if_false,neg_one_mul,mixed,R,overlap,max_eq_left hx,min_eq_right hx,max_eq_right hy,min_eq_left hy]
    simp only [max_def,min_def]
    split_ifs <;> linarith
  · have hx : u+b ≤ u := by linarith
    have hy : 0 ≤ -c := by linarith
    simp only [hb,hc,if_false,one_mul,mixed,R,overlap,max_eq_left hx,min_eq_right hx,max_eq_left hy,min_eq_right hy]
    simp only [max_def,min_def]
    split_ifs <;> linarith

theorem source_bound (a b c lower fourth upper : ℝ)
    (bounds : lower ≤ fourth ∧ fourth ≤ upper) :
    R lower - (R b + R c - R a) ≤ mixed (R a) (R b) (R c) (R fourth) ∧
    mixed (R a) (R b) (R c) (R fourth) ≤ R upper - (R b + R c - R a) := by
  have hl := max_le_max_right (0:ℝ) bounds.1
  have hu := max_le_max_right (0:ℝ) bounds.2
  unfold R mixed
  constructor <;> linarith

/-- Three actual responses set the price at which the joint preparation changes sign. -/
theorem positive_price (joint price : ℝ) (hp : 0 < price) :
    (0 < R joint-price ↔ price < joint) ∧
    (R joint-price < 0 ↔ joint < price) ∧
    (R joint-price = 0 ↔ joint = price) := by
  by_cases h : 0 ≤ joint
  · rw [show R joint = joint by exact max_eq_left h]
    exact ⟨by constructor <;> intro a <;> linarith,
      by constructor <;> intro a <;> linarith, by constructor <;> intro a <;> linarith⟩
  · have h' : joint < 0 := lt_of_not_ge h
    rw [show R joint = 0 by exact max_eq_right h'.le]
    exact ⟨by constructor <;> intro a <;> linarith,
      by constructor <;> intro a <;> linarith, by constructor <;> intro a <;> linarith⟩

end
end VerificationKernel.Mechanics.Recovered.InternalInteractionFormation

end

namespace VerificationKernel.Mechanics.Recovered.InternalRouteCommunication
open Module

/-- Two copies of the receiving space limit the stacked read. With both ceiling
witnesses, the directions visible only indirectly are limited by the receiver
and by the slack left after the direct read. -/
theorem saturated_mediated_capacity {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (D M : V →ₗ[ℝ] W) (send receive : ℕ)
    (hd : finrank ℝ D.range = min send receive)
    (hs : finrank ℝ (D.prod M).range = min send (2*receive)) :
    finrank ℝ (directView D M).ker = min receive (send - receive) := by
  have h := mediated_only_rank D M
  rw [hd, hs] at h
  simp only [min_def] at h ⊢
  split_ifs at * <;> omega

/-- Sites in a separating cut can have different monotone orientations. Equality
of both endpoint fields makes every deterministic later observation constant
throughout the interval. The index can name both pulse endpoints and all sites. -/
theorem same_cut_on_interval {X V I B : Type*} [LinearOrder X] [PartialOrder V]
    (field : I → X → V) (read : (I → V) → B) {l t u : X}
    (lt' : l ≤ t) (tu : t ≤ u)
    (orient : ∀ i, MonotoneOn (field i) (Set.Icc l u) ∨ AntitoneOn (field i) (Set.Icc l u))
    (same : ∀ i, field i l = field i u) :
    read (fun i => field i t) = read (fun i => field i l) := by
  apply congrArg read
  funext i
  have hl : l ∈ Set.Icc l u := ⟨le_rfl, lt'.trans tu⟩
  have ht : t ∈ Set.Icc l u := ⟨lt', tu⟩
  have hu : u ∈ Set.Icc l u := ⟨lt'.trans tu, le_rfl⟩
  rcases orient i with h | h
  · exact le_antisymm ((h ht hu tu).trans_eq (same i).symm) (h hl ht lt')
  · exact le_antisymm (h hl ht lt') ((same i).le.trans (h ht hu tu))

end VerificationKernel.Mechanics.Recovered.InternalRouteCommunication

namespace VerificationKernel.Mechanics.Recovered.OrderedNativeReturn

/-- A local preimage for one addition composes in reverse program order. The
user instantiation includes the final bias and starts from a rectified word cut. -/
theorem pullback_suffix {X T C : Type*} (step : X → T → X) (pull : T → C → C)
    (inside : C → X → Prop)
    (one : ∀ a v h, inside (pull a v) h ↔ inside v (step h a))
    (suffix : List T) (q : C) (h : X) :
    inside (suffix.foldr pull q) h ↔ inside q (suffix.foldl step h) := by
  induction suffix generalizing h with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldr_cons, List.foldl_cons]
    exact (one a _ h).trans (ih (step h a))

/-- Pulling both edges of one output word through the common suffix selects
its exact earlier state cell, including native ties. -/
theorem exact_suffix_word {X T C O : Type*} [LinearOrder O]
    (step : X → T → X) (pull : T → C → C) (inside : C → X → Prop)
    (one : ∀ a v h, inside (pull a v) h ↔ inside v (step h a))
    (read : X → O) (target : O) (below atMost : C)
    (lo : ∀ x, inside below x ↔ read x < target)
    (hi : ∀ x, inside atMost x ↔ read x ≤ target) (w : List T) (h : X) :
    read (w.foldl step h) = target ↔
      ¬ inside (w.foldr pull below) h ∧ inside (w.foldr pull atMost) h := by
  rw [pullback_suffix step pull inside one, pullback_suffix step pull inside one, lo, hi, not_lt]
  exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩

/-- Both prepared prefixes and both suffixes come from one original. A cut
depending on the right return is pulled through the left suffix, retaining
the local native/preimage premise. No nonnegative or rectified output is
assumed. `compares` may include strict tie ownership and finite-return guards;
the theorem does not assert independent realizability of the prepared ports. -/
theorem shared_suffix_comparison {U X T C : Type*}
    (step : X → T → X) (pull : T → C → C) (inside : C → X → Prop)
    (one : ∀ a v h, inside (pull a v) h ↔ inside v (step h a))
    (compares : X → X → Prop) (cut : X → C)
    (terminal : ∀ right left, inside (cut right) left ↔ compares left right)
    (left right : U → X) (leftTail rightTail : U → List T) (u : U) :
    compares ((leftTail u).foldl step (left u)) ((rightTail u).foldl step (right u)) ↔
      inside ((leftTail u).foldr pull (cut ((rightTail u).foldl step (right u)))) (left u) := by
  rw [pullback_suffix step pull inside one, terminal]

end VerificationKernel.Mechanics.Recovered.OrderedNativeReturn

namespace VerificationKernel.Mechanics.Recovered.SharedNativeThreshold

/-- Reversing a source suffix preserves the strict positive cut as well as the
owned weak cut. The one-store native preimage remains an explicit premise. -/
theorem positive_suffix {X T C : Type*} (step : X → T → X) (pull : T → C → C)
    (inside : C → X → Prop)
    (one : ∀ a v h, inside (pull a v) h ↔ inside v (step h a))
    (read : X → ℝ) (zeroCut : C) (terminal : ∀ x, inside zeroCut x ↔ read x ≤ 0)
    (suffix : List T) (h : X) :
    0 < read (suffix.foldl step h) ↔ ¬ inside (suffix.foldr pull zeroCut) h := by
  rw [OrderedNativeReturn.pullback_suffix step pull inside one, terminal, not_le]

/-- Commuting the two operands of each numerical addition does not reassociate
the stores. This is precisely the source update to which the suffix is applied. -/
theorem shared_offset_order (R : ℝ → ℝ) (b m x : ℝ) :
    R (x + R (m + b)) = ([m, x].foldl (fun a v => R (a + v)) b) := by
  simp only [List.foldl_cons, List.foldl_nil]
  rw [add_comm m b, add_comm x]

/-- All site conditions refer to one shared offset, never independent copies.
This equivalence does not claim every conditional offset has a source preimage. -/
theorem mask_iff {I K : Type*} [LinearOrder K]
    (response : I → ℝ) (cut : I → K) (b : K) (active : I → Prop)
    (binding : ∀ i, 0 < response i ↔ cut i < b) :
    (∀ i, 0 < response i ↔ active i) ↔
      (∀ i, active i → cut i < b) ∧ (∀ i, ¬active i → b ≤ cut i) := by
  constructor
  · intro h
    constructor
    · intro i hi
      exact (binding i).mp ((h i).mpr hi)
    · intro i hi
      exact le_of_not_gt (fun hb => hi ((h i).mp ((binding i).mpr hb)))
  · rintro ⟨yes, no⟩ i
    constructor
    · intro hi
      by_contra hn
      exact (not_lt_of_ge (no i hn)) ((binding i).mp hi)
    · intro hi
      exact (binding i).mpr (yes i hi)

/-- An active larger threshold and inactive smaller threshold cannot come from
the common-offset source. A separate interval box can contain this false mask. -/
theorem ordered_activity {I K : Type*} [LinearOrder K]
    (response : I → ℝ) (cut : I → K) (b : K)
    (binding : ∀ i, 0 < response i ↔ cut i < b)
    {i j : I} (order : cut i ≤ cut j) (active : 0 < response j) :
    0 < response i :=
  (binding i).mpr (lt_of_le_of_lt order ((binding j).mp active))

/-- Equal threshold words force the same activity. They need not give equal
response values, scores or future state. -/
theorem equal_cut_activity {I K : Type*} [LinearOrder K]
    (response : I → ℝ) (cut : I → K) (b : K)
    (binding : ∀ i, 0 < response i ↔ cut i < b)
    {i j : I} (same : cut i = cut j) :
    (0 < response i ↔ 0 < response j) := by
  rw [binding i, binding j, same]

/-- A complete mask is constant between two offsets with the same mask, under
the same conditional field. This says nothing about independently varied fields. -/
theorem cell_activity {I K : Type*} [LinearOrder K]
    (response : I → K → ℝ) (cut : I → K)
    (binding : ∀ i b, 0 < response i b ↔ cut i < b)
    {lo b hi : K} (low : lo ≤ b) (high : b ≤ hi)
    (same : ∀ i, 0 < response i lo ↔ 0 < response i hi) :
    ∀ i, 0 < response i b ↔ 0 < response i lo := by
  intro i
  constructor
  · intro h
    apply (same i).mpr
    exact (binding i hi).mpr (lt_of_lt_of_le ((binding i b).mp h) high)
  · intro h
    exact (binding i b).mpr (lt_of_lt_of_le ((binding i lo).mp h) low)

/-- The threshold is a selector for the original signed argument. Values are
retained; the mask alone is not a sufficient numerical or successor state. -/
theorem response_expansion {K : Type*} [LinearOrder K]
    (z y : ℝ) (cut b : K) (response : y = max z 0)
    (binding : 0 < y ↔ cut < b) : y = if cut < b then z else 0 := by
  by_cases h : cut < b
  · rw [if_pos h]
    have hy := binding.mpr h
    rw [response] at hy
    have hz : 0 < z := by simpa only [lt_max_iff, lt_self_iff_false, or_false] using hy
    exact response.trans (max_eq_left hz.le)
  · rw [if_neg h]
    have hy : y ≤ 0 := le_of_not_gt (fun hy => h (binding.mp hy))
    have hn : 0 ≤ y := response.symm ▸ le_max_right z 0
    exact le_antisymm hy hn

end VerificationKernel.Mechanics.Recovered.SharedNativeThreshold

namespace VerificationKernel.Mechanics.Recovered.SharedNativeThreshold

/-- A positive learned factor pulls a native precursor cut back without
changing its open/closed endpoint. The store's RNE edge is a separate premise. -/
theorem positive_product_cut (p g q : ℝ) (closed : Prop) (hp : 0 < p) :
    (p*g < q ∨ (closed ∧ p*g=q)) ↔
      (g < q/p ∨ (closed ∧ g=q/p)) := by
  have eq : p*g=q ↔ g=q/p := by
    constructor
    · intro h; apply (eq_div_iff (ne_of_gt hp)).mpr; simpa [mul_comm] using h
    · intro h; have he := (eq_div_iff (ne_of_gt hp)).mp h; simpa [mul_comm] using he
  rw [eq]
  have lt : p*g<q ↔ g<q/p := by
    rw [lt_div_iff₀ hp]; rw [mul_comm]
  rw [lt]

/-- A negative learned factor reverses the cut. It does not turn an open
native tie into a closed one. Zero factors are handled without division. -/
theorem negative_product_cut (p g q : ℝ) (closed : Prop) (hp : p < 0) :
    (p*g < q ∨ (closed ∧ p*g=q)) ↔
      (q/p < g ∨ (closed ∧ g=q/p)) := by
  have eq : p*g=q ↔ g=q/p := by
    constructor
    · intro h; apply (eq_div_iff (ne_of_lt hp)).mpr; simpa [mul_comm] using h
    · intro h; have he := (eq_div_iff (ne_of_lt hp)).mp h; simpa [mul_comm] using he
  rw [eq]
  have lt : p*g<q ↔ q/p<g := by
    rw [div_lt_iff_of_neg hp]; rw [mul_comm]
  rw [lt]

/-- Every requested site's interval is imposed on the same gain. This
equivalence applies equally to numerical rank cuts and real carriers. -/
theorem gain_fiber_iff {I K : Type*} [LinearOrder K]
    (holds : I → Prop) (lo hi : I → K) (g : K)
    (binding : ∀ i, holds i ↔ lo i ≤ g ∧ g ≤ hi i) :
    (∀ i, holds i) ↔ (∀ i, lo i ≤ g) ∧ (∀ i, g ≤ hi i) := by
  constructor
  · intro h; exact ⟨fun i => ((binding i).mp (h i)).1,
                    fun i => ((binding i).mp (h i)).2⟩
  · rintro ⟨lower, upper⟩ i
    exact (binding i).mpr ⟨lower i, upper i⟩

/-- One pair of incompatible site requirements excludes the entire shared
gain fiber. It does not assert that a nonempty fiber has an original preimage. -/
theorem gain_fiber_conflict {I K : Type*} [LinearOrder K]
    (holds : I → Prop) (lo hi : I → K) (g : K)
    (binding : ∀ i, holds i ↔ lo i ≤ g ∧ g ≤ hi i)
    {i j : I} (conflict : hi j < lo i) : ¬ ∀ k, holds k := by
  intro h
  have bounds := (gain_fiber_iff holds lo hi g binding).mp h
  exact (not_lt_of_ge (le_trans (bounds.1 i) (bounds.2 j))) conflict

end VerificationKernel.Mechanics.Recovered.SharedNativeThreshold

namespace VerificationKernel.Mechanics.Recovered.OrderedNativeReturn

/-- The numerical rectifier inverse keeps all negative predecessors only
when zero belongs to the target. Activity alone is not this relation. -/
theorem rectified_target_iff (z lo hi : ℝ) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) :
    (lo ≤ max z 0 ∧ max z 0 ≤ hi) ↔
      (lo = 0 ∨ lo ≤ z) ∧ z ≤ hi := by
  constructor
  · rintro ⟨hl, hh⟩
    refine ⟨?_, (le_max_left z 0).trans hh⟩
    by_cases hz : 0 ≤ z
    · exact Or.inr (by simpa only [max_eq_left hz] using hl)
    · left
      have hz' : z ≤ 0 := le_of_not_ge hz
      have : lo ≤ 0 := by simpa only [max_eq_right hz'] using hl
      exact le_antisymm this hlo
  · rintro ⟨hl, hh⟩
    refine ⟨?_, max_le hh hhi⟩
    rcases hl with rfl | hl
    · exact le_max_right z 0
    · exact hl.trans (le_max_left z 0)

/-- Compose the already-owned suffix inverse with a fixed prefix and a
single variable product. A repeated original inside the suffix would need
its own joint binding; this statement never makes it an independent copy. -/
theorem prepared_coordinate_preimage {X T W C : Type*}
    (step : X → T → X) (pull : T → C → C) (inside : C → X → Prop)
    (one : ∀ a v h, inside (pull a v) h ↔ inside v (step h a))
    (mul : W → X → X) (pullMul : W → C → C)
    (oneMul : ∀ w v h, inside (pullMul w v) h ↔ inside v (mul w h))
    (join : X → X → X) (pullPrefix : X → C → C)
    (onePrefix : ∀ p v h, inside (pullPrefix p v) h ↔ inside v (join p h))
    (w : W) (pre x : X) (suffix : List T) (target : C) :
    inside (pullMul w (pullPrefix pre (suffix.foldr pull target))) x ↔
      inside target (suffix.foldl step (join pre (mul w x))) := by
  rw [oneMul, onePrefix, pullback_suffix step pull inside one]

/-- Intersect exact row preimages on one actual original constructor. The
limiting rows are attained extrema, not independent internal assignments. -/
theorem original_slice_iff {I K X : Type*} [LinearOrder K]
    (original : K → X) (holds : I → X → Prop) (lo hi : I → K)
    (binding : ∀ i t, holds i (original t) ↔ lo i ≤ t ∧ t ≤ hi i)
    (l u : I) (greatest : ∀ i, lo i ≤ lo l) (least : ∀ i, hi u ≤ hi i)
    (t : K) : (∀ i, holds i (original t)) ↔ lo l ≤ t ∧ t ≤ hi u := by
  rw [SharedNativeThreshold.gain_fiber_iff (fun i => holds i (original t)) lo hi t
    (fun i => binding i t)]
  exact ⟨fun h => ⟨h.1 l, h.2 u⟩,
    fun h => ⟨fun i => (greatest i).trans h.1, fun i => h.2.trans (least i)⟩⟩

/-- A nonempty intersection constructs an original; its lower limiting row
is a witness. A reversed pair excludes every original on this entire slice. -/
theorem original_slice_exists {I K X : Type*} [LinearOrder K]
    (original : K → X) (holds : I → X → Prop) (lo hi : I → K)
    (binding : ∀ i t, holds i (original t) ↔ lo i ≤ t ∧ t ≤ hi i)
    (l u : I) (greatest : ∀ i, lo i ≤ lo l) (least : ∀ i, hi u ≤ hi i) :
    (∃ t, ∀ i, holds i (original t)) ↔ lo l ≤ hi u := by
  simp_rw [original_slice_iff original holds lo hi binding l u greatest least]
  exact ⟨fun ⟨_, h⟩ => h.1.trans h.2, fun h => ⟨lo l, le_rfl, h⟩⟩

/-- Keep all other original coordinates as one shared context. Exact interval
elimination preserves its entire projected region, not only sampled contexts. -/
theorem contextual_original_region {I K U X : Type*} [LinearOrder K]
    (original : U → K → X) (holds : I → X → Prop) (lo hi : U → I → K)
    (binding : ∀ u i t, holds i (original u t) ↔ lo u i ≤ t ∧ t ≤ hi u i)
    (l r : U → I) (greatest : ∀ u i, lo u i ≤ lo u (l u))
    (least : ∀ u i, hi u (r u) ≤ hi u i) :
    {u | ∃ t, ∀ i, holds i (original u t)} = {u | lo u (l u) ≤ hi u (r u)} := by
  ext u
  exact original_slice_exists (original u) holds (lo u) (hi u) (binding u)
    (l u) (r u) (greatest u) (least u)

/-- A source-specific absorbing refusal persists through the remaining row.
The IEEE addition law is an explicit premise; not every primitive has it. -/
theorem absorbing_suffix {X T : Type*} (step : X → T → X) (good : X → Prop)
    (absorbs : ∀ x a, ¬good x → ¬good (step x a)) (tail : List T)
    (x : X) (bad : ¬good x) : ¬good (tail.foldl step x) := by
  induction tail generalizing x with
  | nil => exact bad
  | cons a rest ih => exact ih (step x a) (absorbs x a bad)

end VerificationKernel.Mechanics.Recovered.OrderedNativeReturn

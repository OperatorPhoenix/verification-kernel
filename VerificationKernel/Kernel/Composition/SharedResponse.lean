import VerificationKernel.Kernel.Algebra.Extrema
import VerificationKernel.Kernel.Algebra.Interaction
import VerificationKernel.Kernel.Semantics.Simulation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Monoid.OrderDual
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Response

Compute the complete minimizing relation under shared loads and separate only offsets constant in the relevant boundary.
-/

section

/-! Complete minimizing relations under additive boundary loads. Arbitrary
real loads are mathematical tests, not a native arithmetic admission. -/
namespace VerificationKernel.Mechanics.Recovered.LoadedResponse

noncomputable section
variable {B : Type*}

def Minimizes (f : B → ℝ) (b : B) : Prop := ∀ x, f b ≤ f x
def SameMinima (f g : B → ℝ) : Prop := ∀ b, Minimizes f b ↔ Minimizes g b
def LoadedEquivalent (f g : B → ℝ) : Prop :=
  ∀ L : B → ℝ, SameMinima (fun b => f b + L b) (fun b => g b + L b)

theorem offset_preserves_minima (f g : B → ℝ) (c : ℝ)
    (h : ∀ b, g b = f b + c) : SameMinima f g := by
  intro b
  constructor <;> intro hm x
  · rw [h b, h x]
    have hx := hm x
    linarith
  · have hx := hm x
    rw [h b, h x] at hx
    exact (add_le_add_iff_right c).mp hx

theorem offset_loaded (f g : B → ℝ) (c : ℝ)
    (h : ∀ b, g b = f b + c) : LoadedEquivalent f g := by
  intro L
  apply offset_preserves_minima _ _ c
  intro b
  rw [h b]
  ring

/-- Flattening one profile makes every feasible boundary a minimizer, so
preserving all ties forces the difference profile to be constant. -/
theorem loaded_iff_offset [Nonempty B] (f g : B → ℝ) :
    LoadedEquivalent f g ↔ ∃ c, ∀ b, g b = f b + c := by
  constructor
  · intro h
    obtain ⟨b0⟩ := ‹Nonempty B›
    have hall : ∀ b, Minimizes (fun x => g x - f x) b := by
      intro b
      have hm : Minimizes (fun x => f x + -f x) b := by intro x; simp
      simpa only [sub_eq_add_neg] using (h (fun x => -f x) b).mp hm
    refine ⟨g b0 - f b0, fun b => ?_⟩
    have h1 := hall b b0
    have h2 := hall b0 b
    linarith
  · rintro ⟨c, hc⟩
    exact offset_loaded f g c hc

/-- If an absolute-value consumer also observes one boundary, no offset remains. -/
theorem loaded_and_anchor_iff (f g : B → ℝ) (b0 : B) :
    (LoadedEquivalent f g ∧ g b0 = f b0) ↔ g = f := by
  letI : Nonempty B := ⟨b0⟩
  constructor
  · rintro ⟨hl, ha⟩
    obtain ⟨c, hc⟩ := (loaded_iff_offset f g).mp hl
    have hz : c = 0 := by have h := hc b0; linarith
    funext b
    simpa [hz] using hc b
  · intro he
    subst g
    exact ⟨offset_loaded f f 0 (by simp), rfl⟩

/-- Contextual composition on the same shared boundary adds the unobserved offsets. -/
theorem sum_offset {I : Type*} (S : Finset I) (f g : I → B → ℝ) (c : I → ℝ)
    (h : ∀ i ∈ S, ∀ b, g i b = f i b + c i) :
    ∀ b, (∑ i ∈ S, g i b) = (∑ i ∈ S, f i b) + ∑ i ∈ S, c i := by
  intro b
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i hi => h i hi b)

theorem sum_loaded {I : Type*} (S : Finset I) (f g : I → B → ℝ) (c : I → ℝ)
    (h : ∀ i ∈ S, ∀ b, g i b = f i b + c i) :
    LoadedEquivalent (fun b => ∑ i ∈ S, f i b) (fun b => ∑ i ∈ S, g i b) :=
  offset_loaded _ _ _ (sum_offset S f g c h)

def gap (f : Bool → ℝ) : ℝ := f true - f false
def choose (f : Bool → ℝ) : Bool := if f true < f false then true else false

/-- The RDT boundary, including the declared preference for false at ties. -/
theorem choose_loaded_iff (f L : Bool → ℝ) :
    choose (fun b => f b + L b) = true ↔ gap f + gap L < 0 := by
  simp only [choose, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
  dsimp [gap]
  constructor <;> intro h <;> linarith

theorem choose_loaded_tie (f L : Bool → ℝ) (h : gap f + gap L = 0) :
    choose (fun b => f b + L b) = false := by
  have hn : ¬ f true + L true < f false + L false := by dsimp [gap] at h; linarith
  simp [choose, hn]

theorem choose_minimizes (f : Bool → ℝ) : Minimizes f (choose f) := by
  intro b
  dsimp [choose]
  split_ifs with h
  · cases b
    · exact le_of_lt h
    · exact le_rfl
  · cases b
    · exact le_rfl
    · exact le_of_not_gt h

/-- Fixed tie policy exposes the same decision under a constant profile shift. -/
theorem choose_offset (f g : Bool → ℝ) (c : ℝ) (h : ∀ b, g b = f b + c) :
    choose g = choose f := by
  simp only [choose, h, add_lt_add_iff_right]

theorem choose_false_iff_minimizes (f : Bool → ℝ) :
    choose f = false ↔ Minimizes f false := by
  have hm : Minimizes f false ↔ f false ≤ f true := by
    constructor
    · exact fun h => h true
    · intro h b
      cases b
      · exact le_rfl
      · exact h
  rw [hm]
  simp [choose, not_lt]

theorem choose_congruent (f g : Bool → ℝ) (h : SameMinima f g) :
    choose f = choose g := by
  have hh : choose f = false ↔ choose g = false :=
    (choose_false_iff_minimizes f).trans ((h false).trans (choose_false_iff_minimizes g).symm)
  cases hf : choose f <;> cases hg : choose g <;> simp_all

/-- Isolated equal choices do not specify the loaded characteristic. -/
theorem isolated_choice_not_loaded :
    let f : Bool → ℝ := fun b => if b then 1 else 0
    let g : Bool → ℝ := fun b => if b then 2 else 0
    let L : Bool → ℝ := fun b => if b then -(3/2 : ℝ) else 0
    choose f = choose g ∧
    choose (fun b => f b + L b) ≠ choose (fun b => g b + L b) := by
  norm_num [choose]

end
end VerificationKernel.Mechanics.Recovered.LoadedResponse

end

section

/-! Shared-carrier reconciliation and its exact interaction account.
The source input, persistent state and feasible carrier are held fixed.
No assertion about native execution, a changing feasible set, or learned sources.
-/
namespace VerificationKernel.Mechanics.Recovered.ComponentInteraction

open Finset
noncomputable section
variable {I B : Type*} [DecidableEq I]

def cost (E : I → B → ℝ) (S : Finset I) (b : B) : ℝ := ∑ i ∈ S, E i b

/-- Explicit attained-minimum interface; finite nonempty carriers provide it,
but the proofs also cover infinite carriers when these premises are supplied. -/
structure Response (E : I → B → ℝ) (F : Finset I → ℝ) : Prop where
  lower : ∀ S b, F S ≤ cost E S b
  attained : ∀ S, ∃ b, cost E S b = F S

def gap (F : Finset I → ℝ) (S : Finset I) : ℝ := F S - ∑ i ∈ S, F {i}

omit [DecidableEq I] in
theorem finite_response_exists [Fintype B] [Nonempty B] (E : I → B → ℝ) :
    ∃ F, Response E F := by
  classical
  have hm : ∀ S : Finset I, ∃ b, ∀ x, cost E S b ≤ cost E S x := by
    intro S
    obtain ⟨b, _, hb⟩ := exists_min_image univ (cost E S) univ_nonempty
    exact ⟨b, fun x => hb x (mem_univ x)⟩
  choose b hb using hm
  exact ⟨fun S => cost E S (b S), ⟨hb, fun S => ⟨b S, rfl⟩⟩⟩

omit [DecidableEq I] in
theorem response_empty {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) : F ∅ = 0 := by
  obtain ⟨b, hb⟩ := h.attained ∅
  simpa [cost] using hb.symm

omit [DecidableEq I] in
theorem singleton_lower {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (i : I) (b : B) : F {i} ≤ E i b := by
  simpa [cost] using h.lower {i} b

omit [DecidableEq I] in
theorem gap_nonneg {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (S : Finset I) : 0 ≤ gap F S := by
  obtain ⟨b, hb⟩ := h.attained S
  have hl := sum_le_sum (fun i (_ : i ∈ S) => singleton_lower h i b)
  dsimp [gap]
  rw [← hb]
  exact sub_nonneg.mpr hl

omit [DecidableEq I] in
/-- Reverse the order in the attained-sum law to apply it to component costs. -/
theorem gap_zero_iff {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (S : Finset I) :
    gap F S = 0 ↔ ∃ b, ∀ i ∈ S, E i b = F {i} := by
  have least : IsLeast (Set.range (cost E S)) (F S) :=
    ⟨h.attained S, by rintro _ ⟨b, rfl⟩; exact h.lower S b⟩
  rw [gap, sub_eq_zero]
  apply GeneralLawExtrema.attained_sum_eq_bound_iff (A := ℝᵒᵈ)
    S (fun i b => OrderDual.toDual (E i b)) (fun i => OrderDual.toDual (F {i}))
  · exact fun b i _ => singleton_lower h i b
  · exact least

theorem low_order_sum (F : Finset I → ℝ) (S : Finset I) (h0 : F ∅ = 0) :
    ∑ T ∈ S.powerset.filter (fun T => T.card ≤ 1), Deciding.interaction F T =
      ∑ i ∈ S, F {i} := by
  have he : S.powerset.filter (fun T => T.card ≤ 1) =
      insert ∅ (S.image (fun i => ({i} : Finset I))) := by
    ext T
    simp only [mem_filter, mem_powerset, mem_insert, mem_image]
    constructor
    · rintro ⟨hTS, hc⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with hz | ho
      · exact Or.inl (card_eq_zero.mp hz)
      · obtain ⟨i, rfl⟩ := card_eq_one.mp ho
        exact Or.inr ⟨i, hTS (by simp), rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · simp
      · exact ⟨singleton_subset_iff.mpr hi, by simp⟩
  rw [he, sum_insert (by simp)]
  have hi : Set.InjOn (fun i : I => ({i} : Finset I)) ↑S := by
    intro i _ j _ hij
    simpa using hij
  rw [sum_image hi]
  have hz : Deciding.interaction F ∅ = 0 := by simp [Deciding.interaction, h0]
  simp only [hz, zero_add, Deciding.interaction_singleton, h0, sub_zero]

/-- The new bridge: reconciliation is exactly the sum of dividends of order
at least two, with Mobius inversion reused from Deciding. -/
theorem gap_eq_higher_interactions (F : Finset I → ℝ) (S : Finset I)
    (h0 : F ∅ = 0) :
    gap F S = ∑ T ∈ S.powerset.filter (fun T => 2 ≤ T.card),
      Deciding.interaction F T := by
  have hp := sum_filter_add_sum_filter_not S.powerset
    (fun T : Finset I => T.card ≤ 1) (Deciding.interaction F)
  rw [low_order_sum F S h0, Deciding.sum_interaction F S] at hp
  have he : S.powerset.filter (fun T => ¬ T.card ≤ 1) =
      S.powerset.filter (fun T => 2 ≤ T.card) := by
    congr 1
    funext T
    exact propext (by omega)
  rw [he] at hp
  dsimp [gap]
  linarith

theorem response_gap_eq_higher {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (S : Finset I) :
    gap F S = ∑ T ∈ S.powerset.filter (fun T => 2 ≤ T.card),
      Deciding.interaction F T := gap_eq_higher_interactions F S (response_empty h)

section ArbitraryOrder
variable [Fintype I] [Nonempty I]

def oneHot (i b : I) : ℝ := if i = b then 1 else 0
def fullOnly (S : Finset I) : ℝ := if S = univ then 1 else 0

omit [Fintype I] [Nonempty I] in
theorem oneHot_cost (S : Finset I) (b : I) :
    cost oneHot S b = if b ∈ S then 1 else 0 := by
  classical
  simp [cost, oneHot]

theorem oneHot_response : Response (oneHot : I → I → ℝ) fullOnly := by
  classical
  constructor
  · intro S b
    rw [oneHot_cost]
    by_cases hS : S = univ
    · simp [fullOnly, hS]
    · simp only [fullOnly, if_neg hS]
      split_ifs <;> norm_num
  · intro S
    by_cases hS : S = univ
    · obtain ⟨b⟩ := ‹Nonempty I›
      exact ⟨b, by simp [oneHot_cost, fullOnly, hS]⟩
    · have hex : ∃ b, b ∉ S := by
        by_contra hn
        push Not at hn
        exact hS (eq_univ_of_forall hn)
      obtain ⟨b, hb⟩ := hex
      exact ⟨b, by simp [oneHot_cost, fullOnly, hS, hb]⟩

omit [Nonempty I] in
theorem proper_response_zero (S : Finset I) (hS : S ≠ univ) :
    fullOnly S = 0 := by simp [fullOnly, hS]

omit [Nonempty I] in
theorem proper_interaction_zero (T : Finset I) (hT : T ≠ univ) :
    Deciding.interaction (fullOnly : Finset I → ℝ) T = 0 := by
  apply sum_eq_zero
  intro U hU
  have hUT := mem_powerset.mp hU
  have hU' : U ≠ univ := by
    intro he
    exact hT (eq_univ_of_forall (fun i => hUT (by simp [he])))
  simp [fullOnly, hU']

omit [Nonempty I] in
theorem full_interaction_one :
    Deciding.interaction (fullOnly : Finset I → ℝ) univ = 1 := by
  unfold Deciding.interaction
  rw [sum_eq_single univ]
  · simp [fullOnly]
  · intro U _ hU
    simp [fullOnly, hU]
  · simp

/-- Every proper subassembly is compatible; the full family alone pays one. -/
theorem arbitrary_order_witness :
    Response (oneHot : I → I → ℝ) fullOnly ∧
    (∀ T : Finset I, T ≠ univ → fullOnly T = 0 ∧ Deciding.interaction fullOnly T = 0) ∧
    fullOnly (univ : Finset I) = 1 ∧ Deciding.interaction fullOnly (univ : Finset I) = 1 := by
  refine ⟨oneHot_response, ?_, by simp [fullOnly], full_interaction_one⟩
  exact fun T hT => ⟨proper_response_zero T hT, proper_interaction_zero T hT⟩

end ArbitraryOrder

/- A separate exact control: higher-order dividends need not be nonnegative.
One component prefers true, and two prefer false on the same binary boundary. -/
def conflictField (i : Fin 3) (b : Bool) : ℝ :=
  if b then (if i = 0 then 0 else 1) else (if i = 0 then 1 else 0)

def conflictResponse (S : Finset (Fin 3)) : ℝ :=
  min (cost conflictField S false) (cost conflictField S true)

theorem conflict_is_response : Response conflictField conflictResponse := by
  constructor
  · intro S b
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  · intro S
    by_cases h : cost conflictField S false ≤ cost conflictField S true
    · exact ⟨false, (min_eq_left h).symm⟩
    · exact ⟨true, (min_eq_right (le_of_not_ge h)).symm⟩

theorem negative_dividend_with_positive_gap :
    Deciding.interaction conflictResponse {(0 : Fin 3), 1, 2} = -1 ∧
    gap conflictResponse {(0 : Fin 3), 1, 2} = 1 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [Deciding.interaction_insert, Deciding.interaction_singleton,
    conflictResponse, conflictField, cost, gap, h01, h02, h12, Ne.symm h01,
    Ne.symm h02, Ne.symm h12]

end
end VerificationKernel.Mechanics.Recovered.ComponentInteraction

end

section

/-! Contributor-wise offsets on one fixed shared boundary. Constants may depend
on parameters held fixed here, but not on a boundary choice being compared. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentOffsets
open Finset ComponentInteraction
noncomputable section
variable {I B : Type*} [DecidableEq I]

def offsets (c : I → ℝ) (S : Finset I) : ℝ := ∑ i ∈ S, c i
def shifted (F : Finset I → ℝ) (c : I → ℝ) (S : Finset I) : ℝ := F S + offsets c S
def shiftedField (E : I → B → ℝ) (c : I → ℝ) (i : I) (b : B) : ℝ := E i b + c i

omit [DecidableEq I] in
theorem cost_shift (E : I → B → ℝ) (c : I → ℝ) (S : Finset I) (b : B) :
    cost (shiftedField E c) S b = cost E S b + offsets c S :=
  LoadedResponse.sum_offset S E (shiftedField E c) c (fun _ _ _ => rfl) b

theorem response_shift {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (c : I → ℝ) : Response (shiftedField E c) (shifted F c) := by
  constructor
  · intro S b
    rw [cost_shift]
    exact add_le_add (h.lower S b) le_rfl
  · intro S
    obtain ⟨b, hb⟩ := h.attained S
    exact ⟨b, by rw [cost_shift, hb]; rfl⟩

omit [DecidableEq I] in
theorem response_unique {E : I → B → ℝ} {F G : Finset I → ℝ}
    (hf : Response E F) (hg : Response E G) : F = G := by
  funext S
  obtain ⟨b, hb⟩ := hf.attained S
  obtain ⟨x, hx⟩ := hg.attained S
  apply le_antisymm
  · simpa only [hx] using hf.lower S x
  · simpa only [hb] using hg.lower S b

theorem response_value_shift {E : I → B → ℝ} {F G : Finset I → ℝ}
    (h : Response E F) (c : I → ℝ) (hg : Response (shiftedField E c) G) :
    G = shifted F c := response_unique hg (response_shift h c)

theorem loaded_cost_shift (E : I → B → ℝ) (c : I → ℝ) (S : Finset I) :
    LoadedResponse.LoadedEquivalent (cost E S) (cost (shiftedField E c) S) :=
  LoadedResponse.offset_loaded _ _ (offsets c S) (cost_shift E c S)

omit [DecidableEq I] in
theorem gap_shift (F : Finset I → ℝ) (c : I → ℝ) (S : Finset I) :
    gap (shifted F c) S = gap F S := by
  simp only [gap, shifted, offsets, sum_singleton, sum_add_distrib]
  ring

omit [DecidableEq I] in
theorem successive_shifts (F : Finset I → ℝ) (c d : I → ℝ) :
    shifted (shifted F c) d = shifted F (fun i => c i + d i) := by
  funext S
  simp only [shifted, offsets, sum_add_distrib]
  ring

omit [DecidableEq I] in
theorem interaction_add (F G : Finset I → ℝ) (T : Finset I) :
    Deciding.interaction (fun S => F S + G S) T =
      Deciding.interaction F T + Deciding.interaction G T :=
  DecidingComposition.interaction_add F G T

omit [DecidableEq I] in
theorem interaction_congr_on (F G : Finset I → ℝ) (T : Finset I)
    (h : ∀ U ⊆ T, F U = G U) : Deciding.interaction F T = Deciding.interaction G T := by
  apply sum_congr rfl
  intro U hU
  rw [h U (mem_powerset.mp hU)]

theorem interaction_constant_nonempty (c : ℝ) (T : Finset I) (hne : T.Nonempty) :
    Deciding.interaction (fun _ => c) T = 0 :=
  DecidingComposition.interaction_const_nonempty c T hne

theorem modular_higher_zero (c : I → ℝ) (T : Finset I) (hc : 2 ≤ T.card) :
    Deciding.interaction (offsets c) T = 0 := by
  obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < T.card)
  have hn : (T.erase i).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hi]
    omega
  have he : Deciding.interaction (fun U => offsets c (insert i U)) (T.erase i) =
      Deciding.interaction (fun U => c i + offsets c U) (T.erase i) := by
    apply interaction_congr_on
    intro U hU
    have hiU : i ∉ U := fun hx => (notMem_erase i T) (hU hx)
    simp [offsets, sum_insert hiU]
  rw [← insert_erase hi, Deciding.interaction_insert _ _ _ (notMem_erase i T), he]
  rw [interaction_add, interaction_constant_nonempty _ _ hn]
  ring

/-- Each higher-order coefficient, not only their total, survives a modular shift. -/
theorem interaction_shift_higher (F : Finset I → ℝ) (c : I → ℝ)
    (T : Finset I) (hc : 2 ≤ T.card) :
    Deciding.interaction (shifted F c) T = Deciding.interaction F T := by
  change Deciding.interaction (fun S => F S + offsets c S) T = _
  rw [interaction_add, modular_higher_zero c T hc, add_zero]

omit [DecidableEq I] in
theorem gap_as_shift (F : Finset I → ℝ) :
    gap F = shifted F (fun i => -F {i}) := by
  funext S
  simp [gap, shifted, offsets, sum_neg_distrib, sub_eq_add_neg]

theorem interaction_gap_higher (F : Finset I → ℝ) (T : Finset I) (hc : 2 ≤ T.card) :
    Deciding.interaction (gap F) T = Deciding.interaction F T := by
  rw [gap_as_shift]
  exact interaction_shift_higher F _ T hc

theorem interaction_gap_small (F : Finset I → ℝ) (h0 : F ∅ = 0)
    (T : Finset I) (hc : T.card ≤ 1) : Deciding.interaction (gap F) T = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with hz | ho
  · have he := card_eq_zero.mp hz
    subst T
    simp [Deciding.interaction, gap, h0]
  · obtain ⟨i, rfl⟩ := card_eq_one.mp ho
    rw [Deciding.interaction_singleton]
    simp [gap, h0]

theorem interaction_gap (F : Finset I → ℝ) (h0 : F ∅ = 0) (T : Finset I) :
    Deciding.interaction (gap F) T =
      if 2 ≤ T.card then Deciding.interaction F T else 0 := by
  split_ifs with hc
  · exact interaction_gap_higher F T hc
  · exact interaction_gap_small F h0 T (by omega)

end
end VerificationKernel.Mechanics.Recovered.ComponentOffsets

end

section

/-! Boundary responses become reusable stateful components only with selected
update commutation and an invariant. Full traces are obtained from the owned
WordSimulation theorem, not reproved by a second induction. -/
namespace VerificationKernel.Mechanics.Recovered.ResponseContinuation

open LoadedResponse
noncomputable section

variable {B Q R E P : Type*}

/-- A common tie policy whose choice depends only on the entire minimizer set.
Existence is a premise (e.g. a nonempty finite ordered boundary), not supplied
for an arbitrary infinite or unbounded profile. -/
structure Selection (B : Type*) where
  pick : (B → ℝ) → B
  sound : ∀ f, Minimizes f (pick f)
  congruent : ∀ f g, SameMinima f g → pick f = pick g

structure Component (Q E B P : Type*) where
  response : Q → E → B → ℝ
  update : Q → E → B → Q
  observe : Q → P

def boolSelection : Selection Bool where
  pick := choose
  sound := choose_minimizes
  congruent := choose_congruent

def machine (C : Component Q E B P) (s : Selection B) (L : E → B → ℝ) :
    Transducer Q E B P where
  step q e := C.update q e (s.pick (fun b => C.response q e b + L e b))
  out q e := s.pick (fun b => C.response q e b + L e b)
  obs := C.observe

theorem machine_minimizes (C : Component Q E B P) (s : Selection B)
    (L : E → B → ℝ) (q : Q) (e : E) :
    Minimizes (fun b => C.response q e b + L e b) ((machine C s L).out q e) :=
  s.sound _

theorem decisions_equal (C : Component Q E B P) (D : Component R E B P)
    (s : Selection B) (L : E → B → ℝ) (q : Q) (r : R)
    (e : E) (c : ℝ) (hp : ∀ b, D.response r e b = C.response q e b + c) :
    (machine C s L).out q e = (machine D s L).out r e := by
  apply s.congruent
  exact offset_loaded (C.response q e) (D.response r e) c hp (L e)

/-- The new bridge supplies a word-simulation instance from the response law
and the actual selected successor. No equality of unobserved scores is asserted. -/
def simulation (C : Component Q E B P) (D : Component R E B P)
    (s : Selection B) (L : E → B → ℝ) (Inv : Q → Prop) (image : Q → R)
    (c : Q → E → ℝ)
    (hp : ∀ q e, Inv q → ∀ b, D.response (image q) e b = C.response q e b + c q e)
    (hi : ∀ q e, Inv q → Inv ((machine C s L).step q e))
    (hu : ∀ q e, Inv q →
      image (C.update q e ((machine C s L).out q e)) =
        D.update (image q) e ((machine C s L).out q e))
    (ho : ∀ q, Inv q → C.observe q = D.observe (image q)) :
    WordSimulation (machine C s L) (machine D s L) where
  Inv := Inv
  image := image
  word e := [e]
  protect p := [p]
  inv_step := hi
  image_step := by
    intro q e hq
    have hd := decisions_equal C D s L q (image q) e (c q e) (hp q e hq)
    simp only [Transducer.run_cons, Transducer.run_nil]
    change image (C.update q e ((machine C s L).out q e)) =
      D.update (image q) e ((machine D s L).out (image q) e)
    rw [← hd]
    exact hu q e hq
  protect_step := by
    intro q e hq
    have hd := decisions_equal C D s L q (image q) e (c q e) (hp q e hq)
    have ht : image ((machine C s L).step q e) = (machine D s L).step (image q) e := by
      change image (C.update q e ((machine C s L).out q e)) =
        D.update (image q) e ((machine D s L).out (image q) e)
      rw [← hd]
      exact hu q e hq
    simp only [Transducer.trace_cons, Transducer.trace_nil]
    have hh := ho _ (hi q e hq)
    change C.observe ((machine C s L).step q e) =
      D.observe (image ((machine C s L).step q e)) at hh
    rw [ht] at hh
    exact congrArg List.singleton (Prod.ext hd hh)

/-- Whole finite protected futures follow by reusing WordSimulation.trace. -/
theorem complete_trace (C : Component Q E B P) (D : Component R E B P)
    (s : Selection B) (L : E → B → ℝ) (Inv : Q → Prop) (image : Q → R)
    (c : Q → E → ℝ)
    (hp : ∀ q e, Inv q → ∀ b, D.response (image q) e b = C.response q e b + c q e)
    (hi : ∀ q e, Inv q → Inv ((machine C s L).step q e))
    (hu : ∀ q e, Inv q →
      image (C.update q e ((machine C s L).out q e)) =
        D.update (image q) e ((machine C s L).out q e))
    (ho : ∀ q, Inv q → C.observe q = D.observe (image q))
    (q : Q) (w : List E) (hq : Inv q) :
    (machine C s L).fullTrace q w = (machine D s L).fullTrace (image q) w := by
  have ht := (simulation C D s L Inv image c hp hi hu ho).trace q w hq
  simp [simulation] at ht
  exact Prod.ext (ho q hq) ht

/-- Robust attribution sign is an immediate corollary of the owned exact gauge
interval. The allowed shares must extend to the complete supported gauge. -/
theorem gauge_positive_iff {T : Type*} [Fintype T] (b : ℝ) (d : T → ℝ) :
    (∀ s : T → ℝ, (∀ t, 0 ≤ s t ∧ s t ≤ 1) →
      0 < GeneralLawGauge.coordinate b d s) ↔ 0 < GeneralLawGauge.lower b d := by
  constructor
  · intro h
    have hl := h (GeneralLawGauge.lowShare d) (GeneralLawGauge.lowShare_valid d)
    simpa only [GeneralLawGauge.lowShare_attains] using hl
  · intro h s hs
    exact lt_of_lt_of_le h (GeneralLawGauge.coordinate_bounds b d s hs).1

theorem gauge_negative_iff {T : Type*} [Fintype T] (b : ℝ) (d : T → ℝ) :
    (∀ s : T → ℝ, (∀ t, 0 ≤ s t ∧ s t ≤ 1) →
      GeneralLawGauge.coordinate b d s < 0) ↔ GeneralLawGauge.upper b d < 0 := by
  constructor
  · intro h
    have hh := h (GeneralLawGauge.highShare d) (GeneralLawGauge.highShare_valid d)
    simpa only [GeneralLawGauge.highShare_attains] using hh
  · intro h s hs
    exact lt_of_le_of_lt (GeneralLawGauge.coordinate_bounds b d s hs).2 h

/-- Even equality of every present response does not remove the update premise.
These are mathematical transducers, not claims about the published PCELL. -/
def memoryControl (next : Bool) : Component Bool Unit Bool Bool where
  response q _ b := if b = q then 0 else 1
  update _ _ _ := next
  observe := id

theorem equal_profiles_different_futures :
    (∀ q e b, (memoryControl true).response q e b = (memoryControl false).response q e b) ∧
    (machine (memoryControl true) boolSelection (fun _ _ => 0)).out false () =
      (machine (memoryControl false) boolSelection (fun _ _ => 0)).out false () ∧
    (machine (memoryControl true) boolSelection (fun _ _ => 0)).trace false [(), ()] ≠
      (machine (memoryControl false) boolSelection (fun _ _ => 0)).trace false [(), ()] := by
  norm_num [machine, memoryControl, boolSelection, choose, Transducer.trace]

end
end VerificationKernel.Mechanics.Recovered.ResponseContinuation

end

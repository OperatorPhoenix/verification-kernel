import VerificationKernel.Kernel.Composition.SharedResponse
import VerificationKernel.Kernel.Decisions.Coupling

/-!
# Reconciliation

Promote child responses on a shared carrier, account for disagreement and characterize minimal incompatible assemblies.
-/

section

/-! Reconciliation on disjoint partitions and the already-owned grouping tree.
Every group retains the SAME boundary argument; no private copies are optimized.
The generic tree, Mobius expansion and exact-once ownership remain owned by
CouplingHierarchy. This file specializes them to attained component responses. -/
namespace VerificationKernel.Mechanics.Recovered.RecursiveReconciliation
open Finset ComponentInteraction ComponentOffsets CouplingHierarchy
noncomputable section
variable {I G B : Type*} [DecidableEq I] [DecidableEq G]

def groupField (E : I → B → ℝ) (blocks : G → Finset I) (g : G) (b : B) : ℝ :=
  cost E (blocks g) b
def groupResponse (F : Finset I → ℝ) (blocks : G → Finset I) (U : Finset G) : ℝ :=
  F (U.biUnion blocks)

omit [DecidableEq G] in
theorem cost_grouped (E : I → B → ℝ) (blocks : G → Finset I)
    (hd : ∀ j k, j ≠ k → Disjoint (blocks j) (blocks k)) (U : Finset G) (b : B) :
    cost (groupField E blocks) U b = cost E (U.biUnion blocks) b := by
  unfold cost groupField
  exact (sum_biUnion (fun j _ k _ h => hd j k h)).symm

theorem grouped_response {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (blocks : G → Finset I)
    (hd : ∀ j k, j ≠ k → Disjoint (blocks j) (blocks k)) :
    Response (groupField E blocks) (groupResponse F blocks) := by
  constructor
  · intro U b
    rw [cost_grouped E blocks hd]
    exact h.lower (U.biUnion blocks) b
  · intro U
    obtain ⟨b, hb⟩ := h.attained (U.biUnion blocks)
    exact ⟨b, by rw [cost_grouped E blocks hd]; exact hb⟩

theorem partition_account (F : Finset I → ℝ) (blocks : G → Finset I)
    (hd : ∀ j k, j ≠ k → Disjoint (blocks j) (blocks k)) (U : Finset G) :
    gap F (U.biUnion blocks) =
      (∑ g ∈ U, gap F (blocks g)) + gap (groupResponse F blocks) U := by
  have hs : (∑ i ∈ U.biUnion blocks, F {i}) = ∑ g ∈ U, ∑ i ∈ blocks g, F {i} :=
    sum_biUnion (fun j _ k _ h => hd j k h)
  simp only [gap, groupResponse, singleton_biUnion, sum_sub_distrib]
  rw [hs]
  ring

theorem grouped_gap_nonneg {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (blocks : G → Finset I)
    (hd : ∀ j k, j ≠ k → Disjoint (blocks j) (blocks k)) (U : Finset G) :
    0 ≤ gap (groupResponse F blocks) U := gap_nonneg (grouped_response h blocks hd) U

theorem grouped_gap_zero_iff {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (blocks : G → Finset I)
    (hd : ∀ j k, j ≠ k → Disjoint (blocks j) (blocks k)) (U : Finset G) :
    gap (groupResponse F blocks) U = 0 ↔
      ∃ b, ∀ g ∈ U, cost E (blocks g) b = F (blocks g) := by
  simpa only [groupField, groupResponse, singleton_biUnion] using
    gap_zero_iff (grouped_response h blocks hd) U

omit [DecidableEq G] in
/-- Grouping and modular offset transport commute. -/
theorem grouped_shift (F : Finset I → ℝ) (c : I → ℝ) (blocks : G → Finset I)
    (hd : ∀ j k, j ≠ k → Disjoint (blocks j) (blocks k)) :
    groupResponse (shifted F c) blocks =
      shifted (groupResponse F blocks) (fun g => offsets c (blocks g)) := by
  funext U
  simp only [groupResponse, shifted, offsets]
  rw [sum_biUnion (fun j _ k _ h => hd j k h)]

theorem grouped_gap_shift (F : Finset I → ℝ) (c : I → ℝ) (blocks : G → Finset I)
    (hd : ∀ j k, j ≠ k → Disjoint (blocks j) (blocks k)) (U : Finset G) :
    gap (groupResponse (shifted F c) blocks) U = gap (groupResponse F blocks) U := by
  rw [grouped_shift F c blocks hd, gap_shift]

def joinCost (F : Finset I → ℝ) (L R : Finset I) : ℝ := F (L ∪ R) - F L - F R

theorem join_cost_nonneg {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (L R : Finset I) (hd : Disjoint L R) : 0 ≤ joinCost F L R := by
  obtain ⟨b, hb⟩ := h.attained (L ∪ R)
  have hL := h.lower L b
  have hR := h.lower R b
  have hc : cost E (L ∪ R) b = cost E L b + cost E R b := sum_union hd
  rw [hc] at hb
  dsimp [joinCost]
  linarith

/-- The owned hierarchy is applied to Gamma itself; no new tree is introduced. -/
def account {S : Finset I} (t : Tree I S) (F : Finset I → ℝ) : Component t → ℝ :=
  value t (gap F)

theorem account_leaf (F : Finset I → ℝ) (h0 : F ∅ = 0) (S : Finset I) :
    account (.leaf S) F () = gap F S := by
  change gap F S - gap F ∅ = gap F S
  simp [gap, h0]

theorem account_join (F : Finset I → ℝ) (h0 : F ∅ = 0)
    {L R : Finset I} (hd : Disjoint L R) (l : Tree I L) (r : Tree I R) :
    account (.join hd l r) F (Sum.inr (Sum.inr ())) = joinCost F L R := by
  change gap F (L ∪ R) - gap F L - gap F R + gap F ∅ = joinCost F L R
  simp only [gap, joinCost, sum_union hd, sum_empty, h0]
  ring

theorem account_total (F : Finset I → ℝ) (h0 : F ∅ = 0)
    {S : Finset I} (t : Tree I S) : ∑ k, account t F k = gap F S := by
  have hz : gap F ∅ = 0 := by simp [gap, h0]
  simpa only [account, hz, sub_zero] using sum_components t (gap F)

theorem same_root_account (F : Finset I → ℝ) {S : Finset I} (t u : Tree I S) :
    (∑ k, account t F k) = ∑ k, account u F k := same_root_same_total t u (gap F)

theorem account_nonneg {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) {S : Finset I} (t : Tree I S) : ∀ k, 0 ≤ account t F k := by
  induction t with
  | leaf S =>
      intro k
      cases k
      rw [account_leaf F (response_empty h)]
      exact gap_nonneg h S
  | @join L R hd l r ihL ihR =>
      intro k
      cases k with
      | inl k => exact ihL k
      | inr k =>
          cases k with
          | inl k => exact ihR k
          | inr k =>
              cases k
              rw [account_join F (response_empty h)]
              exact join_cost_nonneg h L R hd

theorem gap_zero_iff_zero_nodes {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) {S : Finset I} (t : Tree I S) :
    gap F S = 0 ↔ ∀ k, account t F k = 0 := by
  rw [← account_total F (response_empty h) t]
  simpa using sum_eq_zero_iff_of_nonneg (s := univ) (fun k _ => account_nonneg h t k)

theorem account_shift (F : Finset I → ℝ) (c : I → ℝ)
    {S : Finset I} (t : Tree I S) (k : Component t) :
    account t (shifted F c) k = account t F k := by
  have he : gap (shifted F c) = gap F := funext (gap_shift F c)
  simp only [account, he]

/-- The fine coefficients carried by each node are precisely its owned
order-two-or-higher dividends of the original response. -/
theorem account_higher_expansion (F : Finset I → ℝ) (h0 : F ∅ = 0)
    {S : Finset I} (t : Tree I S) (k : Component t) :
    account t F k =
      ∑ U ∈ (ownedCoalitions t k).filter (fun U => 2 ≤ U.card), Deciding.interaction F U := by
  unfold account
  rw [component_expansion]
  simp only [sum_filter]
  exact sum_congr rfl (fun U _ => interaction_gap F h0 U)

theorem higher_interaction_owned_once {S : Finset I} (t : Tree I S)
    (U : Finset I) (hc : 2 ≤ U.card) (hU : U ⊆ S) :
    (∑ k, if U ∈ (ownedCoalitions t k).filter (fun U => 2 ≤ U.card) then (1 : ℕ) else 0) = 1 := by
  have hn : U ≠ ∅ := by intro he; rw [he, card_empty] at hc; omega
  simpa only [mem_filter, hc, and_true] using nonempty_interaction_owned_once t U hn hU

end
end VerificationKernel.Mechanics.Recovered.RecursiveReconciliation

end

section

/-! A child offset constant in its eliminated boundary may vary over the parent
port. Promotion carries this function, and all-load substitution at the parent
holds exactly when the TOTAL carried offset is constant on the parent carrier.
State updates and native correspondence retain their separately owned premises. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentPromotion
open Finset ComponentInteraction ComponentOffsets
noncomputable section
variable {I Z : Type*} [DecidableEq I]

def promoted (F : Z → Finset I → ℝ) (S : Finset I) (z : Z) : ℝ := F z S
def shiftedFamily (F : Z → Finset I → ℝ) (c : Z → I → ℝ) (z : Z) : Finset I → ℝ :=
  shifted (F z) (c z)
def carriedOffset (c : Z → I → ℝ) (S : Finset I) (z : Z) : ℝ := offsets (c z) S

theorem family_responses_shift {B : Z → Type*} (E : ∀ z, I → B z → ℝ) (F : Z → Finset I → ℝ)
    (h : ∀ z, Response (E z) (F z)) (c : Z → I → ℝ) :
    ∀ z, Response (shiftedField (E z) (c z)) (shiftedFamily F c z) :=
  fun z => response_shift (h z) (c z)

theorem promoted_profile_shift (F : Z → Finset I → ℝ) (c : Z → I → ℝ) (S : Finset I) :
    ∀ z, promoted (shiftedFamily F c) S z = promoted F S z + carriedOffset c S z :=
  fun _ => rfl

/-- This parent equivalence is strictly about its declared outer boundary. -/
theorem promotion_loaded_iff [Nonempty Z]
    (F : Z → Finset I → ℝ) (c : Z → I → ℝ) (S : Finset I) :
    LoadedResponse.LoadedEquivalent (promoted F S) (promoted (shiftedFamily F c) S) ↔
      ∃ k, ∀ z, carriedOffset c S z = k := by
  rw [LoadedResponse.loaded_iff_offset]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, fun z => ?_⟩
    have h := hk z
    rw [promoted_profile_shift] at h
    linarith
  · rintro ⟨k, hk⟩
    exact ⟨k, fun z => by rw [promoted_profile_shift, hk z]⟩

/-- Source-contract version: supplied attained-response premises for original
and shifted fields identify the carried parent function by uniqueness. This
theorem does not itself acquire or authenticate a numerical source. -/
theorem admitted_promotion_iff [Nonempty Z] {B : Z → Type*}
    (E : ∀ z, I → B z → ℝ) (F G : Z → Finset I → ℝ) (c : Z → I → ℝ)
    (hf : ∀ z, Response (E z) (F z))
    (hg : ∀ z, Response (shiftedField (E z) (c z)) (G z)) (S : Finset I) :
    LoadedResponse.LoadedEquivalent (promoted F S) (promoted G S) ↔
      ∃ k, ∀ z, carriedOffset c S z = k := by
  have he : G = shiftedFamily F c :=
    funext (fun z => response_value_shift (hf z) (c z) (hg z))
  rw [he]
  exact promotion_loaded_iff F c S

theorem promoted_response_offset (F : Z → Finset I → ℝ) (c : Z → I → ℝ)
    (S : Finset I) (k : ℝ) (hk : ∀ z, carriedOffset c S z = k) :
    ∀ z, promoted (shiftedFamily F c) S z = promoted F S z + k := by
  intro z
  rw [promoted_profile_shift, hk z]

/-- The shared sound tie selector can consume the promoted substitution. The
owned continuation theorem still requires actual selected-update commutation. -/
theorem promoted_selection (F : Z → Finset I → ℝ) (c : Z → I → ℝ)
    (S : Finset I) (k : ℝ) (hk : ∀ z, carriedOffset c S z = k)
    (select : ResponseContinuation.Selection Z) (L : Z → ℝ) :
    select.pick (fun z => promoted F S z + L z) =
      select.pick (fun z => promoted (shiftedFamily F c) S z + L z) := by
  apply select.congruent
  exact LoadedResponse.offset_loaded _ _ k (promoted_response_offset F c S k hk) L

/-- A nonconstant offset may instead be carried into the external load with its
opposite sign. This is an exact joint-score identity, not permission to alter
a source or to drop a separately observed field. -/
theorem compensated_scores (F : Z → Finset I → ℝ) (c : Z → I → ℝ)
    (S : Finset I) (L : Z → ℝ) :
    (fun z => promoted (shiftedFamily F c) S z + (L z - carriedOffset c S z)) =
      (fun z => promoted F S z + L z) := by
  funext z
  rw [promoted_profile_shift]
  ring

/-- Different child offsets can cancel; constancy of each one is unnecessary. -/
theorem opposite_offsets_cancel (F : Z → Finset Bool → ℝ) (a : Z → ℝ) :
    promoted (shiftedFamily F (fun z i => if i then a z else -a z)) univ =
      promoted F univ := by
  funext z
  rw [promoted_profile_shift]
  have hu : (univ : Finset Bool) = {false, true} := by decide
  simp [carriedOffset, offsets, hu]

def zeroFields (_ : Bool) (_ _ : Unit) : ℝ := 0
def zeroResponse (_ : Bool) (_ : Finset Unit) : ℝ := 0
def flipOffset (z : Bool) (_ : Unit) : ℝ := if z then -1 else 0

/-- Permanent control: inner all-load equivalence and unchanged reconciliation
do not license erasing an offset that varies on the parent's decision boundary. -/
theorem inner_equivalence_outer_change :
    (∀ z, Response (zeroFields z) (zeroResponse z)) ∧
    (∀ z, LoadedResponse.LoadedEquivalent (cost (zeroFields z) {()})
      (cost (shiftedField (zeroFields z) (flipOffset z)) {()})) ∧
    (∀ z, gap (shiftedFamily zeroResponse flipOffset z) {()} = gap (zeroResponse z) {()}) ∧
    LoadedResponse.choose (promoted zeroResponse {()}) = false ∧
    LoadedResponse.choose (promoted (shiftedFamily zeroResponse flipOffset) {()}) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z
    constructor
    · intro S b
      simp [zeroResponse, zeroFields, cost]
    · intro S
      exact ⟨(), by simp [zeroResponse, zeroFields, cost]⟩
  · intro z
    exact loaded_cost_shift (zeroFields z) (flipOffset z) {()}
  · intro z
    exact gap_shift (zeroResponse z) (flipOffset z) {()}
  · norm_num [LoadedResponse.choose, promoted, zeroResponse]
  · norm_num [LoadedResponse.choose, promoted, shiftedFamily, shifted, zeroResponse,
      offsets, flipOffset]

end
end VerificationKernel.Mechanics.Recovered.ComponentPromotion

end

section

/-! Independent minima plus reconciliation on a common admitted carrier.
The normalization changes no attaining assignment. The hierarchy is the owned
one; its expansion here also accounts for every outer rival and external load.
These real identities alone supply neither a cheaper evaluator nor a native
implementation or an actual state update. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentBaseline
open Finset ComponentInteraction ComponentOffsets RecursiveReconciliation
noncomputable section
variable {I B Z : Type*} [DecidableEq I]

def baseline (F : Finset I → ℝ) (S : Finset I) : ℝ := offsets (fun i => F {i}) S
def regret (E : I → B → ℝ) (F : Finset I → ℝ) : I → B → ℝ :=
  shiftedField E (fun i => -F {i})

omit [DecidableEq I] in
theorem regret_nonneg {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (i : I) (b : B) : 0 ≤ regret E F i b := by
  have hl := singleton_lower h i b
  change 0 ≤ E i b + -F {i}
  linarith

omit [DecidableEq I] in
theorem cost_regret (E : I → B → ℝ) (F : Finset I → ℝ) (S : Finset I) (b : B) :
    cost (regret E F) S b = cost E S b - baseline F S := by
  rw [regret, cost_shift]
  simp [baseline, offsets, sum_neg_distrib, sub_eq_add_neg]

theorem regret_response {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) : Response (regret E F) (gap F) := by
  rw [gap_as_shift]
  exact response_shift h (fun i => -F {i})

omit [DecidableEq I] in
theorem regret_attainer_iff (E : I → B → ℝ) (F : Finset I → ℝ)
    (S : Finset I) (b : B) :
    cost (regret E F) S b = gap F S ↔ cost E S b = F S := by
  rw [cost_regret]
  change cost E S b - baseline F S = F S - baseline F S ↔ _
  exact sub_left_inj

theorem regret_loaded (E : I → B → ℝ) (F : Finset I → ℝ) (S : Finset I) :
    LoadedResponse.LoadedEquivalent (cost E S) (cost (regret E F) S) :=
  loaded_cost_shift E (fun i => -F {i}) S

omit [DecidableEq I] in
theorem baseline_plus_gap (F : Finset I → ℝ) (S : Finset I) :
    F S = baseline F S + gap F S := by
  simp only [baseline, offsets, gap]
  ring

theorem baseline_plus_hierarchy (F : Finset I → ℝ) (h0 : F ∅ = 0)
    {S : Finset I} (t : CouplingHierarchy.Tree I S) :
    F S = baseline F S + ∑ k, account t F k := by
  rw [account_total F h0 t]
  exact baseline_plus_gap F S

omit [DecidableEq I] in
theorem loaded_profile (F : Z → Finset I → ℝ) (S : Finset I) (L : Z → ℝ) :
    (fun z => ComponentPromotion.promoted F S z + L z) =
      (fun z => baseline (F z) S + gap (F z) S + L z) := by
  funext z
  rw [← baseline_plus_gap]
  rfl

omit [DecidableEq I] in
theorem loaded_rival_difference (F : Z → Finset I → ℝ) (S : Finset I)
    (L : Z → ℝ) (z r : Z) :
    (F z S + L z) - (F r S + L r) =
      (baseline (F z) S - baseline (F r) S) +
      (gap (F z) S - gap (F r) S) + (L z - L r) := by
  have hz := baseline_plus_gap (F z) S
  have hr := baseline_plus_gap (F r) S
  linarith

theorem hierarchy_rival_difference (F : Z → Finset I → ℝ) (h0 : ∀ z, F z ∅ = 0)
    {S : Finset I} (t : CouplingHierarchy.Tree I S) (L : Z → ℝ) (z r : Z) :
    (F z S + L z) - (F r S + L r) =
      (baseline (F z) S - baseline (F r) S) +
      (∑ k : CouplingHierarchy.Component t, (account t (F z) k - account t (F r) k)) +
      (L z - L r) := by
  rw [sum_sub_distrib, account_total (F z) (h0 z), account_total (F r) (h0 r)]
  exact loaded_rival_difference F S L z r

omit [DecidableEq I] in
theorem loaded_relation (F : Z → Finset I → ℝ) (S : Finset I) :
    LoadedResponse.LoadedEquivalent (ComponentPromotion.promoted F S)
      (fun z => baseline (F z) S + gap (F z) S) := by
  apply LoadedResponse.offset_loaded _ _ 0
  intro z
  rw [← baseline_plus_gap, add_zero]
  rfl

omit [DecidableEq I] in
theorem selected_decision (F : Z → Finset I → ℝ) (S : Finset I)
    (select : ResponseContinuation.Selection Z) (L : Z → ℝ) :
    select.pick (fun z => ComponentPromotion.promoted F S z + L z) =
      select.pick (fun z => baseline (F z) S + gap (F z) S + L z) := by
  rw [loaded_profile]

end
end VerificationKernel.Mechanics.Recovered.ComponentBaseline

end

section

/-! Zero reconciliation is hereditary on one fixed carrier: the common attainer
serves every subassembly. The resulting modularity kills every included higher
installation dividend. Pointwise use over an admitted outer family preserves
its full response. It does not flatten a still-live boundary under loading. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentCompatibility
open Finset ComponentInteraction ComponentOffsets ComponentBaseline
noncomputable section
variable {I B Z : Type*} [DecidableEq I]

theorem zero_gap_subset {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) {S T : Finset I} (hz : gap F S = 0) (hTS : T ⊆ S) :
    gap F T = 0 := by
  obtain ⟨b, hb⟩ := (gap_zero_iff h S).mp hz
  exact (gap_zero_iff h T).mpr ⟨b, fun i hi => hb i (hTS hi)⟩

theorem zero_gap_modular {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) {S : Finset I} (hz : gap F S = 0) :
    ∀ T ⊆ S, F T = baseline F T := by
  intro T hTS
  have ht := zero_gap_subset h hz hTS
  simpa only [ht, add_zero] using baseline_plus_gap F T

theorem zero_gap_iff_modular {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (S : Finset I) :
    gap F S = 0 ↔ ∀ T ⊆ S, F T = baseline F T := by
  constructor
  · exact zero_gap_modular h
  · intro hm
    have hs := hm S (Subset.refl S)
    have hd := baseline_plus_gap F S
    linarith

theorem zero_gap_higher_zero {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) {S : Finset I} (hz : gap F S = 0)
    (U : Finset I) (hUS : U ⊆ S) (hc : 2 ≤ U.card) :
    Deciding.interaction F U = 0 := by
  have he : Deciding.interaction F U =
      Deciding.interaction (offsets (fun i => F {i})) U := by
    apply interaction_congr_on
    intro T hTU
    exact zero_gap_modular h hz T (hTU.trans hUS)
  rw [he]
  exact modular_higher_zero _ U hc

/-- This equivalence uses a shared attained response, not an arbitrary set
function whose signed coefficients could cancel to a zero total. -/
theorem zero_gap_iff_higher_zero {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (S : Finset I) :
    gap F S = 0 ↔ ∀ U ⊆ S, 2 ≤ U.card → Deciding.interaction F U = 0 := by
  constructor
  · intro hz U hUS hc
    exact zero_gap_higher_zero h hz U hUS hc
  · intro hd
    rw [response_gap_eq_higher h S]
    apply sum_eq_zero
    intro U hU
    obtain ⟨hUS, hc⟩ := mem_filter.mp hU
    exact hd U (mem_powerset.mp hUS) hc

theorem nonzero_dividend_positive_gap {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (S U : Finset I) (hUS : U ⊆ S) (hc : 2 ≤ U.card)
    (hn : Deciding.interaction F U ≠ 0) : 0 < gap F S := by
  have hz : gap F S ≠ 0 := fun he => hn (zero_gap_higher_zero h he U hUS hc)
  exact lt_of_le_of_ne (gap_nonneg h S) (Ne.symm hz)

/-- The carrier may vary with the outer port. All contributors at each port
must still share that port's admitted carrier and response contract. -/
theorem zero_family_profile {B : Z → Type*} (E : ∀ z, I → B z → ℝ)
    (F : Z → Finset I → ℝ) (hf : ∀ z, Response (E z) (F z)) (S : Finset I)
    (hz : ∀ z, gap (F z) S = 0) :
    ComponentPromotion.promoted F S = (fun z => baseline (F z) S) := by
  funext z
  exact zero_gap_modular (hf z) (hz z) S (Subset.refl S)

theorem zero_family_loaded {B : Z → Type*} (E : ∀ z, I → B z → ℝ)
    (F : Z → Finset I → ℝ) (hf : ∀ z, Response (E z) (F z)) (S : Finset I)
    (hz : ∀ z, gap (F z) S = 0) :
    LoadedResponse.LoadedEquivalent (ComponentPromotion.promoted F S)
      (fun z => baseline (F z) S) := by
  apply LoadedResponse.offset_loaded _ _ 0
  intro z
  rw [zero_family_profile E F hf S hz, add_zero]

theorem zero_family_selected {B : Z → Type*} (E : ∀ z, I → B z → ℝ)
    (F : Z → Finset I → ℝ) (hf : ∀ z, Response (E z) (F z)) (S : Finset I)
    (hz : ∀ z, gap (F z) S = 0)
    (select : ResponseContinuation.Selection Z) (L : Z → ℝ) :
    select.pick (fun z => ComponentPromotion.promoted F S z + L z) =
      select.pick (fun z => baseline (F z) S + L z) := by
  rw [zero_family_profile E F hf S hz]

/-- Existence of simultaneous inner attainers is preserved. This is not an
algorithm for acquiring them, an update rule, or a native realization. -/
theorem zero_family_witnesses {B : Z → Type*} (E : ∀ z, I → B z → ℝ)
    (F : Z → Finset I → ℝ) (hf : ∀ z, Response (E z) (F z)) (S : Finset I)
    (hz : ∀ z, gap (F z) S = 0) :
    ∀ z, ∃ b : B z, ∀ i ∈ S, E z i b = F z {i} :=
  fun z => (gap_zero_iff (hf z) S).mp (hz z)

def controlField (_ : Bool) (b : Bool) : ℝ := if b then 1 else 0
def controlResponse (_ : Finset Bool) : ℝ := 0
def controlLoad (b : Bool) : ℝ := if b then -1 else 0

/-- Formal refusal control: two compatible contributors still have a nonflat
live response. Replacing it by its scalar optimum before loading reverses the
decision even though reconciliation is zero for every subassembly. -/
theorem zero_does_not_flatten_live_boundary :
    Response controlField controlResponse ∧
    (∀ S, gap controlResponse S = 0) ∧
    LoadedResponse.choose (fun b => cost controlField univ b + controlLoad b) = false ∧
    LoadedResponse.choose (fun b => controlResponse univ + controlLoad b) = true := by
  have hu : (univ : Finset Bool) = {false, true} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro S b
      change 0 ≤ ∑ i ∈ S, controlField i b
      apply sum_nonneg
      intro i hi
      cases b <;> norm_num [controlField]
    · intro S
      exact ⟨false, by simp [cost, controlField, controlResponse]⟩
  · intro S
    simp [gap, controlResponse]
  · norm_num [LoadedResponse.choose, cost, controlField, controlLoad, hu]
  · norm_num [LoadedResponse.choose, controlResponse, controlLoad]

end
end VerificationKernel.Mechanics.Recovered.ComponentCompatibility

end

section

/-! Reconciliation as contributors are added on one fixed shared carrier.
The exact increment reuses the owned join account. Monotonicity is about this
scalar installation gap, not about individual concessions, decisions or time.
The final two-planner control is a real mathematical illustration, not a model
experiment or a new source-admission contract. -/
namespace VerificationKernel.Mechanics.Recovered.ReconciliationGrowth
open Finset ComponentInteraction RecursiveReconciliation ComponentBaseline
noncomputable section
variable {I B : Type*} [DecidableEq I]

theorem gap_union_account (F : Finset I → ℝ) (L R : Finset I)
    (hd : Disjoint L R) :
    gap F (L ∪ R) = gap F L + gap F R + joinCost F L R := by
  simp only [gap, joinCost, sum_union hd]
  ring

theorem gap_increment (F : Finset I → ℝ) (T S : Finset I) (hTS : T ⊆ S) :
    gap F S - gap F T = gap F (S \ T) + joinCost F T (S \ T) := by
  have hd : Disjoint T (S \ T) := disjoint_sdiff_self_right
  have hu : T ∪ (S \ T) = S := union_sdiff_of_subset hTS
  have he := gap_union_account F T (S \ T) hd
  rw [hu] at he
  linarith

theorem gap_monotone {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) : Monotone (gap F) := by
  intro T S hTS
  have he := gap_increment F T S hTS
  have hr := gap_nonneg h (S \ T)
  have hd : Disjoint T (S \ T) := disjoint_sdiff_self_right
  have hj := join_cost_nonneg h T (S \ T) hd
  linarith

theorem positive_persists {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) {T S : Finset I} (hTS : T ⊆ S) (hp : 0 < gap F T) :
    0 < gap F S := lt_of_lt_of_le hp (gap_monotone h hTS)

/-- An equal total after addition requires both zero internal cost for the new
group and zero additional join cost with the original group. -/
theorem equal_gap_iff {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (T S : Finset I) (hTS : T ⊆ S) :
    gap F S = gap F T ↔ gap F (S \ T) = 0 ∧ joinCost F T (S \ T) = 0 := by
  have he := gap_increment F T S hTS
  have hr := gap_nonneg h (S \ T)
  have hd : Disjoint T (S \ T) := disjoint_sdiff_self_right
  have hj := join_cost_nonneg h T (S \ T) hd
  constructor
  · intro hz
    constructor <;> linarith
  · rintro ⟨hrz, hjz⟩
    linarith

theorem insert_increment (F : Finset I → ℝ) (S : Finset I) (i : I) (hi : i ∉ S) :
    gap F (insert i S) - gap F S = joinCost F S {i} := by
  have hd : Disjoint S {i} := disjoint_singleton_right.mpr hi
  have he := gap_union_account F S {i} hd
  have hs : gap F {i} = 0 := by simp [gap]
  rw [hs, union_singleton] at he
  linarith

def plannerField (z i b : Bool) : ℝ :=
  if z then (if b then 4 else 1) else (if i = b then 0 else 6)

def plannerResponse (z : Bool) (S : Finset Bool) : ℝ :=
  min (cost (plannerField z) S false) (cost (plannerField z) S true)

theorem planner_response (z : Bool) : Response (plannerField z) (plannerResponse z) := by
  constructor
  · intro S b
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  · intro S
    by_cases hc : cost (plannerField z) S false ≤ cost (plannerField z) S true
    · exact ⟨false, (min_eq_left hc).symm⟩
    · exact ⟨true, (min_eq_right (le_of_not_ge hc)).symm⟩

/-- Each planner separately prefers plan false. Their shared schedule instead
selects plan true. Every value quoted in the illustrative table is asserted. -/
theorem planner_collective_choice :
    (∀ z, Response (plannerField z) (plannerResponse z)) ∧
    baseline (plannerResponse false) univ = 0 ∧
    gap (plannerResponse false) univ = 6 ∧
    plannerResponse false univ = 6 ∧
    baseline (plannerResponse true) univ = 2 ∧
    gap (plannerResponse true) univ = 0 ∧
    plannerResponse true univ = 2 ∧
    (∀ i, LoadedResponse.choose (fun z => plannerResponse z {i}) = false) ∧
    LoadedResponse.choose (fun z => plannerResponse z univ) = true := by
  have hu : (univ : Finset Bool) = {false, true} := by decide
  refine ⟨planner_response, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try (norm_num [baseline, ComponentOffsets.offsets, gap, plannerResponse,
    cost, plannerField, LoadedResponse.choose, hu])

end
end VerificationKernel.Mechanics.Recovered.ReconciliationGrowth

end

section

/-! Minimal incompatible assemblies at a fixed shared attained response.
Their complete finite catalogue determines zero versus positive reconciliation,
not the magnitude, live response, chosen witness or subsequent state. A catalogue
is reusable only under its explicit soundness and completeness contract. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentObstructions
open Finset ComponentInteraction ComponentOffsets ComponentCompatibility ReconciliationGrowth
noncomputable section
variable {I B X : Type*} [DecidableEq I]

def MinimalConflict (F : Finset I → ℝ) (S : Finset I) : Prop :=
  0 < gap F S ∧ ∀ T ⊂ S, gap F T = 0

def CompleteCatalogue (F : Finset I → ℝ) (A : Finset I)
    (C : Finset (Finset I)) : Prop :=
  ∀ T, T ∈ C ↔ T ⊆ A ∧ MinimalConflict F T

omit [DecidableEq I] in
/-- Minimality is by inclusion, not a claim that every minimal group has the
same or the globally smallest cardinality. Cardinality just supplies existence. -/
theorem exists_minimal_conflict {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (S : Finset I) (hp : 0 < gap F S) :
    ∃ T ⊆ S, MinimalConflict F T := by
  classical
  let P := S.powerset.filter (fun T => 0 < gap F T)
  have hP : P.Nonempty := ⟨S, by simp [P, hp]⟩
  obtain ⟨T, hT, hmin⟩ := exists_min_image P Finset.card hP
  have hTS : T ⊆ S := mem_powerset.mp (mem_filter.mp hT).1
  refine ⟨T, hTS, (mem_filter.mp hT).2, ?_⟩
  intro U hUT
  by_contra hn
  have hpos : 0 < gap F U := lt_of_le_of_ne (gap_nonneg h U) (Ne.symm hn)
  have hUP : U ∈ P := mem_filter.mpr ⟨mem_powerset.mpr (hUT.le.trans hTS), hpos⟩
  have hc := hmin U hUP
  have hlt := card_lt_card hUT
  omega

theorem positive_iff_contains_minimal {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (S : Finset I) :
    0 < gap F S ↔ ∃ T ⊆ S, MinimalConflict F T := by
  constructor
  · exact exists_minimal_conflict h S
  · rintro ⟨T, hTS, hT⟩
    exact positive_persists h hTS hT.1

theorem compatible_iff_no_minimal {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (S : Finset I) :
    gap F S = 0 ↔ ∀ T ⊆ S, ¬MinimalConflict F T := by
  constructor
  · intro hz T hTS hT
    have ht := zero_gap_subset h hz hTS
    linarith [hT.1]
  · intro hn
    by_contra hz
    have hp : 0 < gap F S := lt_of_le_of_ne (gap_nonneg h S) (Ne.symm hz)
    obtain ⟨T, hTS, hT⟩ := exists_minimal_conflict h S hp
    exact hn T hTS hT

omit [DecidableEq I] in
theorem minimal_card_at_least_two {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) {S : Finset I} (hm : MinimalConflict F S) : 2 ≤ S.card := by
  by_contra hn
  have hc : S.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with he | ho
  · have hs : S = ∅ := card_eq_zero.mp he
    subst S
    have hz : gap F ∅ = 0 := by simp [gap, response_empty h]
    linarith [hm.1]
  · obtain ⟨i, rfl⟩ := card_eq_one.mp ho
    have hz : gap F {i} = 0 := by simp [gap]
    linarith [hm.1]

omit [DecidableEq I] in
theorem minimal_antichain (F : Finset I → ℝ) {S T : Finset I}
    (hs : MinimalConflict F S) (ht : MinimalConflict F T) (hST : S ⊆ T) : S = T := by
  by_contra hn
  have hz := ht.2 S (Finset.ssubset_iff_subset_ne.mpr ⟨hST, hn⟩)
  linarith [hs.1]

/-- A positive root and compatible immediate deletions certify every proper
subassembly, by the owned hereditary-zero theorem. -/
theorem minimal_iff_deletions {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) (S : Finset I) :
    MinimalConflict F S ↔ 0 < gap F S ∧ ∀ i ∈ S, gap F (S.erase i) = 0 := by
  constructor
  · rintro ⟨hp, hm⟩
    exact ⟨hp, fun i hi => hm (S.erase i) (erase_ssubset hi)⟩
  · rintro ⟨hp, hd⟩
    refine ⟨hp, ?_⟩
    intro T hTS
    obtain ⟨i, hi, hTer⟩ := ssubset_iff_exists_subset_erase.mp hTS
    exact zero_gap_subset h (hd i hi) hTer

/-- A minimal incompatible assembly concentrates its reconciliation in its
full-group dividend. Every proper group's gap is zero by definition. -/
theorem minimal_dividend_eq_gap {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) {S : Finset I} (hm : MinimalConflict F S) :
    Deciding.interaction F S = gap F S := by
  rw [← interaction_gap_higher F S (minimal_card_at_least_two h hm)]
  unfold Deciding.interaction
  rw [sum_eq_single S]
  · simp
  · intro U hU hne
    have hz := hm.2 U (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hU, hne⟩)
    simp [hz]
  · simp

theorem minimal_dividend_positive {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) {S : Finset I} (hm : MinimalConflict F S) :
    0 < Deciding.interaction F S := by
  rw [minimal_dividend_eq_gap h hm]
  exact hm.1

omit [DecidableEq I] in
/-- This finite mathematical existence does not provide a numerical decision
procedure for arbitrary real predicates or an efficient acquisition algorithm. -/
theorem complete_catalogue_exists (F : Finset I → ℝ) (A : Finset I) :
    ∃ C, CompleteCatalogue F A C := by
  classical
  refine ⟨A.powerset.filter (MinimalConflict F), ?_⟩
  intro T
  simp

omit [DecidableEq I] in
theorem complete_catalogue_unique (F : Finset I → ℝ) (A : Finset I)
    {C D : Finset (Finset I)} (hc : CompleteCatalogue F A C)
    (hd : CompleteCatalogue F A D) : C = D := by
  ext T
  rw [hc T, hd T]

omit [DecidableEq I] in
theorem catalogue_antichain {F : Finset I → ℝ} {A : Finset I}
    {C : Finset (Finset I)} (hc : CompleteCatalogue F A C)
    {S T : Finset I} (hs : S ∈ C) (ht : T ∈ C) (hST : S ⊆ T) : S = T :=
  minimal_antichain F ((hc S).mp hs).2 ((hc T).mp ht).2 hST

theorem catalogue_compatibility {E : I → B → ℝ} {F : Finset I → ℝ}
    (h : Response E F) {A : Finset I} {C : Finset (Finset I)}
    (hc : CompleteCatalogue F A C) (S : Finset I) (hSA : S ⊆ A) :
    gap F S = 0 ↔ ∀ T ∈ C, ¬T ⊆ S := by
  rw [compatible_iff_no_minimal h S]
  constructor
  · intro hn T hTC hTS
    exact hn T hTS ((hc T).mp hTC).2
  · intro hn T hTS hT
    exact hn T ((hc T).mpr ⟨hTS.trans hSA, hT⟩) hTS

/-- A fixed catalogue may be reused over a context family only when both its
source response and sound-and-complete classification hold throughout the guard. -/
theorem guarded_catalogue {B : X → Type*} (E : ∀ x, I → B x → ℝ)
    (F : X → Finset I → ℝ) (G : X → Prop) (A : Finset I) (C : Finset (Finset I))
    (hf : ∀ x, G x → Response (E x) (F x))
    (hc : ∀ x, G x → CompleteCatalogue (F x) A C) :
    ∀ x, G x → ∀ S ⊆ A, (gap (F x) S = 0 ↔ ∀ T ∈ C, ¬T ⊆ S) := by
  intro x hx S hSA
  exact catalogue_compatibility (hf x hx) (hc x hx) S hSA

/-- The already-owned one-hot construction realizes a minimal incompatible
group of any finite size at least two. Pairwise checking has no general closure. -/
theorem arbitrary_order_minimal [Fintype I] [Nonempty I] (hc : 2 ≤ Fintype.card I) :
    Response (oneHot : I → I → ℝ) fullOnly ∧
    MinimalConflict (fullOnly : Finset I → ℝ) univ ∧
    Deciding.interaction (fullOnly : Finset I → ℝ) univ = 1 := by
  have hsingle : ∀ i : I, ({i} : Finset I) ≠ univ := by
    intro i he
    have hcard := congrArg Finset.card he
    simp only [card_singleton, card_univ] at hcard
    omega
  have hg : ∀ T : Finset I, gap fullOnly T = fullOnly T := by
    intro T
    simp [gap, fullOnly, hsingle]
  refine ⟨oneHot_response, ?_, full_interaction_one⟩
  constructor
  · rw [hg]
    norm_num [fullOnly]
  · intro T hT
    rw [hg]
    exact proper_response_zero T (Finset.ssubset_iff_subset_ne.mp hT).2

end
end VerificationKernel.Mechanics.Recovered.ComponentObstructions

end

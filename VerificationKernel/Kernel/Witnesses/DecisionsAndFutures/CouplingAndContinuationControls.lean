import VerificationKernel.Kernel.Witnesses.DecisionsAndFutures.CompositionContractControls
import VerificationKernel.Kernel.Decisions.Coupling

/-!
# Decisions And Futures — CouplingAndContinuationControls

Exact controls for coupling native composition contracts and certified continuation traces.
-/

section

/-! Exact mathematical controls of the composition contracts.
These are not model observations or newly acquired native-runtime accounts. -/
namespace VerificationKernel.Mechanics.Calibration.CouplingNativeControls
open Finset VerificationKernel.Mechanics.Recovered VerificationKernel.Mechanics.Recovered.Deciding
open VerificationKernel.Mechanics.Recovered.DecidingComposition SourceCeiling
open DecidingControls (observed base first)
open CompositionContractControls (bit secondPart oppositeParts)
noncomputable section

def curved (x : Bool → ℝ) : ℝ := 5 + (x false)^2 + 3 * x true + x false * x true
def anchor : Bool → ℝ := fun _ => 2
def leftLaw (x : Bool → ℝ) : ℝ := (x false)^2 + 2 * x false - 8
def rightLaw (x : Bool → ℝ) : ℝ := 5 * x true - 10
def couplingLaw (x : Bool → ℝ) : ℝ := (x false - 2) * (x true - 2)

theorem real_modulation (x : Bool → ℝ) :
    contextModulation curved anchor first x = -couplingLaw x := by
  simp [contextModulation, sourceDrop, localDrop, curved, anchor, first, hybrid, couplingLaw]; ring

theorem complete_real_reconstruction (x : Bool → ℝ) :
    curved x = 19 + leftLaw x + rightLaw x + couplingLaw x := by
  rw [exact_coupling_decomposition curved anchor x first, real_modulation]
  simp [anchoredAssembly, assembleSlices, curved, anchor, first, hybrid, leftLaw, rightLaw]; ring

/-- Any normalized side-dependent presentation is forced to be this one. -/
theorem real_decomposition_unique (left right coupling : (Bool → ℝ) → ℝ)
    (hleft : ∀ x y, Agrees first x y → left x = left y)
    (hright : ∀ x y, Agrees (univ \ first) x y → right x = right y)
    (hl0 : left anchor = 0) (hr0 : right anchor = 0)
    (hkS : ∀ b, coupling (hybrid first anchor b) = 0)
    (hkT : ∀ b, coupling (hybrid (univ \ first) anchor b) = 0)
    (hexpand : ∀ b, curved b = curved anchor + left b + right b + coupling b) :
    left = leftLaw ∧ right = rightLaw ∧ coupling = couplingLaw := by
  obtain ⟨hL, hR, hK⟩ := normalized_decomposition_unique curved anchor first left right coupling
    hleft hright hl0 hr0 hkS hkT hexpand
  exact ⟨by rw [hL]; funext _; simp [curved, anchor, first, hybrid, leftLaw]; ring,
    by rw [hR]; funext _; simp [curved, anchor, first, hybrid, rightLaw]; ring,
    by rw [hK]; funext _; rw [real_modulation]; ring⟩

theorem full_fine_account_retained (x : Bool → ℝ) :
    blockCoefficient (cutMap first) (interaction (account curved anchor x)) {true, false} =
      couplingLaw x := by
  rw [← coupling_eq_fine_interactions, real_modulation]; ring

theorem degenerate_cuts (f : (Bool → ℝ) → ℝ) (c b : Bool → ℝ) :
    contextModulation f c ∅ b = 0 ∧ contextModulation f c univ b = 0 := by
  constructor <;> simp only [contextModulation, sourceDrop, localDrop,
    sdiff_empty, sdiff_self, bot_eq_empty, hybrid_empty, hybrid_univ, sub_self]

def signedFields (j : Bool) : (Bool → Bool) → ℝ :=
  contextModulation (oppositeParts j) observed first

theorem separate_group_budget : groupingBudget id signedFields observed = 1 := by
  have hg : ∀ j, groupedField id signedFields j = signedFields j := fun j =>
    funext fun _ => by cases j <;> simp [groupedField, blockPreimage, sum_filter]
  simp only [groupingBudget, hg, Fintype.sum_bool]
  simpa only [signedFields, show oppositeParts false = secondPart from rfl,
    show oppositeParts true = (fun x => -secondPart x) from rfl, add_comm] using
    CompositionContractControls.signed_field_cancellation.2

theorem merged_group_budget : groupingBudget (fun _ : Bool => ()) signedFields observed = 0 := by
  have hz : (fun x => ∑ j, signedFields j x) = (fun _ => (0 : ℝ)) :=
    funext fun _ => by simp [signedFields, oppositeParts, contextModulation, sourceDrop, localDrop]
  rw [groupingBudget_one, hz, finiteMaximum_const]

theorem merging_strictly_improves :
    groupingBudget (fun _ : Bool => ()) signedFields observed <
      groupingBudget id signedFields observed := by
  rw [merged_group_budget, separate_group_budget]; norm_num

/-- An unused group contributes zero; surjectivity is not silently required. -/
theorem unused_group_budget :
    groupingBudget (fun _ : Bool => false) signedFields observed = 0 := by
  have hg : ∀ j, groupedField (fun _ : Bool => false) signedFields j = (fun _ => (0 : ℝ)) := fun j =>
    funext fun _ => by cases j <;> simp [groupedField, blockPreimage, signedFields, oppositeParts,
      contextModulation, sourceDrop, localDrop]
  simp [groupingBudget, hg]

theorem empty_contribution_budget :
    groupingBudget (G := Bool) (X := Bool) (fun x : Empty => nomatch x)
      (fun x : Empty => nomatch x) false = (0 : ℝ) := by
  have hg : ∀ j : Bool, groupedField (fun x : Empty => nomatch x)
      (fun x : Empty => nomatch x) j = (fun _ : Bool => (0 : ℝ)) := fun _ =>
    funext fun _ => by simp [groupedField, blockPreimage]
  simp [groupingBudget, hg]

/-- A true zero-gap result is not a zero-modulation replacement contract. -/
theorem zero_gap_does_not_license_omission :
    certificateGap secondPart observed first = 0 ∧
    anchoredAssembly secondPart observed first base = 1 ∧
    secondPart base = 0 ∧ contextModulation secondPart observed first base = 1 :=
  ⟨CompositionContractControls.second_values.2.2.2,
   by norm_num [anchoredAssembly, assembleSlices, secondPart, bit, first, observed, base, hybrid],
   by norm_num [secondPart, bit, base],
   CompositionContractControls.witness_modulation_and_headroom.1⟩

def rivalMargin (k : Fin 3) (x : Bool → Bool) : ℝ :=
  (if k = 1 then 3 else 5 / 2) - bit (x false) * bit (x true)
def nativeScores (k : Fin 3) : ℝ := if k = 0 then 3 / 2 else if k = 1 then 0 else 1 / 2
def contactRow (j : Bool) : ℝ := if j then -3 else 2
def contactError (j : Bool) : ℝ := if j then 1 / 4 else 1 / 8

theorem complete_native_contacts (k : Fin 3) (hk : k ≠ 0) :
    nativeScores 0 - nativeScores k = rivalMargin k base +
      ∑ j ∈ univ, contactRow j * contactError j := by
  fin_cases k <;> norm_num [nativeScores, rivalMargin, contactRow, contactError, bit, base] at *

theorem signed_support_has_width :
    boxSupport univ contactRow (fun _ => 0) (fun _ => 1 / 4) = -(3 / 4 : ℝ) ∧
    (∑ j ∈ univ, contactRow j * contactError j) = -(1 / 2 : ℝ) := by
  norm_num [boxSupport, contactRow, contactError]

theorem all_native_rivals_from_coupling :
    ∀ k : Fin 3, k ≠ 0 → nativeScores k < nativeScores 0 := by
  apply native_coupling_all_rivals rivalMargin observed base first univ 0
    nativeScores (fun _ => 1) (fun _ => contactRow) contactError
    (fun _ => 0) (fun _ => 1 / 4) complete_native_contacts
  · intro _ _ j _ hj; cases j <;> norm_num [contactRow, contactError] at *
  · intro _ _ j _ hj; cases j <;> norm_num [contactRow, contactError] at *
  · intro k hk
    fin_cases k <;> norm_num [contextModulation, sourceDrop, localDrop, rivalMargin, bit,
      first, observed, base, hybrid] at *
  · intro k hk
    fin_cases k <;> norm_num [anchoredAssembly, assembleSlices, rivalMargin, bit, first,
      observed, base, hybrid, boxSupport, contactRow] at *

def balancedParts (j : Bool) (x : Bool → Bool) : ℝ := oppositeParts j x + 1 / 2
def oppositeRows (j : Bool) (_ : Unit) : ℝ := if j then -1 else 1

/-- The complete signed fields and the actual error rows cancel before support,
for every original assignment and any shared error. -/
theorem joint_native_contract (b : Bool → Bool) (e : Unit → ℝ) :
    (∑ k, anchoredAssembly (balancedParts k) observed first b) -
      groupingBudget (fun _ : Bool => ())
        (fun k => contextModulation (balancedParts k) observed first) observed +
      boxSupport univ (fun j => ∑ k, oppositeRows k j) (fun _ => -1) (fun _ => 1) ≤ (1 : ℝ) :=
  native_grouped_lower (fun _ : Bool => ()) balancedParts observed b first
    univ oppositeRows e (fun _ => -1) (fun _ => 1) 1
    (by simp [balancedParts, oppositeParts, oppositeRows]; ring)
    (fun _ _ hj => by norm_num [oppositeRows] at hj)
    (fun _ _ hj => by norm_num [oppositeRows] at hj)

theorem joint_native_bound_is_one (b : Bool → Bool) :
    (∑ k, anchoredAssembly (balancedParts k) observed first b) -
      groupingBudget (fun _ : Bool => ())
        (fun k => contextModulation (balancedParts k) observed first) observed +
      boxSupport univ (fun j => ∑ k, oppositeRows k j) (fun _ => -1) (fun _ => 1) = (1 : ℝ) := by
  have hz : (fun x => ∑ k, contextModulation (balancedParts k) observed first x) = (fun _ => (0 : ℝ)) :=
    funext fun _ => by simp [balancedParts, oppositeParts, contextModulation, sourceDrop, localDrop]
  rw [groupingBudget_one, hz, finiteMaximum_const]
  simp [anchoredAssembly, assembleSlices, balancedParts, oppositeParts, oppositeRows, boxSupport]; ring

theorem native_width_cannot_be_omitted :
    (0 : ℝ) < 1 / 4 ∧
    (-1 / 4 : ℝ) = 1 / 4 + ∑ _j ∈ ({()} : Finset Unit), (1 : ℝ) * (-1 / 2) ∧
    (1 / 4 : ℝ) + boxSupport ({()} : Finset Unit) (fun _ => (1 : ℝ))
      (fun _ => -1 / 2) (fun _ => 0) = -1 / 4 ∧ ¬(0 : ℝ) < -1 / 4 := by
  norm_num [boxSupport]

/-- The lower bridge admits equality; the strict-winner bridge deliberately does not. -/
theorem tie_is_not_a_strict_decision :
    anchoredAssembly (fun _ : Bool → Bool => (0 : ℝ)) observed first base -
      (0 : ℝ) + boxSupport (∅ : Finset Unit) (fun _ => 0) (fun _ => 0) (fun _ => 0) ≤ 0 ∧
      ¬(0 : ℝ) < 0 :=
  ⟨native_coupling_bounded_lower (fun _ : Bool → Bool => (0 : ℝ)) observed base first
    ∅ (fun _ : Unit => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0
    (by simp) (by simp) (by simp) (by simp [contextModulation, sourceDrop, localDrop]),
   by norm_num⟩

end
end VerificationKernel.Mechanics.Calibration.CouplingNativeControls

end

section

/-! Exact mathematical controls, not new learned-source or native-runtime evidence. -/
namespace VerificationKernel.Mechanics.Calibration.CertifiedContinuationControls
open VerificationKernel.Mechanics.Recovered
open NativeSelection CertifiedContinuation DecisionPullback
open SelectedTopologyControls (countdownSource countdownProgram countdownPolicy zeroStates)

def actualChoose (s : ℕ × ℕ) : Bool := countdownPolicy s.1
def actualScore (s : ℕ × ℕ) (e : Bool) : ℝ :=
  if e = actualChoose s then (s.2 : ℝ) + 2 else (s.2 : ℝ)
def functionalScore (n : ℕ) (e : Bool) : ℝ := if e = countdownPolicy n then 1 else 0

/-- Unselected event behavior genuinely differs from the paid countdown. -/
def selectiveSource : Transducer (ℕ × ℕ) Bool ℕ ℕ where
  step s e := if e = actualChoose s then countdownSource.step s e else (s.1 + s.2 + 1, s.2 + 1)
  out s e := if e = actualChoose s then countdownSource.out s e else s.2
  obs s := s.1

theorem native_maximal (s : ℕ × ℕ) (e : Bool) : actualScore s e ≤ actualScore s (actualChoose s) := by
  by_cases h : e = actualChoose s <;> simp [actualScore, h]

theorem native_certificate (s : ℕ × ℕ) (e : Bool) (he : e ≠ countdownPolicy s.1) :
    actualScore s e < actualScore s (countdownPolicy s.1) := by
  simp [actualScore, actualChoose, he]

theorem native_choice (s : ℕ × ℕ) : actualChoose s = countdownPolicy s.1 :=
  all_rivals_choice_eq (actualScore s) (actualChoose s) (countdownPolicy s.1)
    (native_maximal s) (native_certificate s)

theorem selected_contact (s : ℕ × ℕ) :
    (selectiveSource.step s (actualChoose s)).1 = countdownProgram.step s.1 (actualChoose s) := by
  simp [selectiveSource, countdownSource, countdownProgram]

theorem selected_output_contact (s : ℕ × ℕ) :
    selectiveSource.out s (actualChoose s) = countdownProgram.out s.1 (actualChoose s) := by
  simp [selectiveSource, countdownSource, countdownProgram]

theorem native_complete_trace (s : ℕ × ℕ) (w : List Unit) :
    (selectState selectiveSource actualChoose).fullTrace s w =
      (selectState countdownProgram countdownPolicy).fullTrace s.1 w :=
  native_fullTrace selectiveSource countdownProgram Set.univ Prod.fst actualChoose countdownPolicy
    actualScore (fun x _ => native_maximal x) (fun x _ => native_certificate x)
    (fun _ _ => Set.mem_univ _) (fun x _ => selected_contact x)
    (fun x _ => selected_output_contact x) (fun _ _ => rfl) s (Set.mem_univ _) w

theorem unequal_scores_same_selected_procedure :
    actualScore (1, 7) true = 9 ∧ functionalScore 1 true = 1 := by
  norm_num [actualScore, functionalScore, actualChoose, countdownPolicy]

theorem scores_do_not_factor_through_retained_state :
    ¬∃ g : ℕ → Bool → ℝ, ∀ s : ℕ × ℕ, actualScore s = g s.1 :=
  no_factor_of_witness Prod.fst actualScore (s := (1, 7)) (t := (1, 9)) rfl fun h => by
    have he := congrFun h true; norm_num [actualScore, actualChoose, countdownPolicy] at he

theorem counterfactual_step_refused :
    ¬∀ (s : ℕ × ℕ) (e : Bool), (selectiveSource.step s e).1 = countdownProgram.step s.1 e := fun h => by
  have he := h (1, 7) false
  norm_num [selectiveSource, actualChoose, countdownPolicy, countdownProgram] at he

theorem counterfactual_output_refused :
    ¬∀ (s : ℕ × ℕ) (e : Bool), selectiveSource.out s e = countdownProgram.out s.1 e := fun h => by
  have he := h (1, 7) false
  norm_num [selectiveSource, actualChoose, countdownPolicy, countdownProgram] at he

theorem complete_selected_events :
    (selectState selectiveSource actualChoose).fullTrace (3, 7) (List.replicate 4 ()) =
      (3, [((true, 3), 2), ((true, 2), 1), ((true, 1), 0), ((false, 0), 0)]) := by
  rw [native_complete_trace]; rfl

theorem counter_is_invisible_to_declared_future (n k l : ℕ) (w : List Unit) :
    (selectState selectiveSource actualChoose).fullTrace (n, k) w =
      (selectState selectiveSource actualChoose).fullTrace (n, l) w :=
  (native_complete_trace (n, k) w).trans (native_complete_trace (n, l) w).symm

def actualStep (s : ℕ × ℕ) : ℕ × ℕ := selectiveSource.step s (actualChoose s)
def functionalStep (n : ℕ) : ℕ := countdownProgram.step n (countdownPolicy n)
def admitted : Set (ℕ × ℕ) := {s | 7 ≤ s.2}
def sourceHalt : Set (ℕ × ℕ) := {s | s.1 = 0 ∧ 7 ≤ s.2}

theorem actual_step_image (s : ℕ × ℕ) : (actualStep s).1 = functionalStep s.1 :=
  CertifiedContinuation.selected_step selectiveSource countdownProgram Set.univ Prod.fst
    actualChoose countdownPolicy (fun x _ => native_choice x) (fun x _ => selected_contact x)
    s (Set.mem_univ _)

theorem admitted_closed (s : ℕ × ℕ) (hs : s ∈ admitted) : actualStep s ∈ admitted := by
  change 7 ≤ s.2 at hs
  simpa [admitted, actualStep, selectiveSource, countdownSource] using hs.trans (Nat.le_succ s.2)

theorem halt_binding (s : ℕ × ℕ) (hs : s ∈ admitted) : s ∈ sourceHalt ↔ s.1 ∈ zeroStates :=
  ⟨And.left, fun h => ⟨h, hs⟩⟩

theorem halt_binding_is_not_global : (0, 0) ∉ sourceHalt ∧ (0 : ℕ) ∈ zeroStates := by
  norm_num [sourceHalt, zeroStates]

theorem first_hit_corresponds (s : ℕ × ℕ) (hs : s ∈ admitted) (n : ℕ) :
    FirstHit actualStep sourceHalt s n ↔ FirstHit functionalStep zeroStates s.1 n :=
  guarded_firstHit_iff actualStep functionalStep admitted Prod.fst admitted_closed
    (fun x _ => actual_step_image x) sourceHalt zeroStates halt_binding s hs n

theorem conditional_rank_termination (s : ℕ × ℕ) (hs : s ∈ admitted) :
    ∃ n, n ≤ s.1 ∧ FirstHit actualStep sourceHalt s n := by
  apply guarded_rank_firstHit actualStep functionalStep admitted Prod.fst admitted_closed
    (fun x _ => actual_step_image x) sourceHalt zeroStates halt_binding id _ s hs
  intro x _ hn
  have hp : 0 < x.1 := by change x.1 ≠ 0 at hn; omega
  simp [functionalStep, countdownProgram, countdownPolicy, hp]

/-- Current choice factors everywhere, yet its successor cannot be computed
from that same current description. The omitted coordinate is needed next. -/
theorem current_choice_without_successor :
    (∀ s : Bool × Bool, s.1 = id s.1) ∧
    ¬∃ U : Bool → Bool, ∀ s : Bool × Bool, (s.2, s.2).1 = U s.1 :=
  ⟨fun _ => rfl,
   no_factor_of_witness Prod.fst (fun s : Bool × Bool => (s.2, s.2).1)
     (s := (false, false)) (t := (false, true)) rfl (by decide)⟩

theorem additional_counter_observation_refused :
    ¬∃ readout : ℕ → ℕ, ∀ s : ℕ × ℕ, s.2 = readout s.1 :=
  no_factor_of_witness Prod.fst Prod.snd (s := (1, 7)) (t := (1, 9)) rfl (by decide)

theorem rank_cannot_be_omitted : ¬∃ n, FirstHit (id : Bool → Bool) ∅ false n :=
  fun ⟨_, hn⟩ => Set.notMem_empty _ hn.1

theorem ineligible_larger_score_not_selected :
    firstMax (fun e : Bool => if e then (10 : ℝ) else 0) {false} = some false :=
  firstMax_singleton _ _

end VerificationKernel.Mechanics.Calibration.CertifiedContinuationControls

end

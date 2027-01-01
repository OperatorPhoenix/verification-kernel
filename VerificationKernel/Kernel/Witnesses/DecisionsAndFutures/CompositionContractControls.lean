import VerificationKernel.Kernel.Witnesses.DecisionsAndFutures.BoundaryAndTopologyControls

/-!
# Decisions And Futures — CompositionContractControls

Exact controls for scalar composition gaps, signed-field cancellation,
and two-grain selected trace/path/rank/safety composition.
-/

section

/-! Exact mathematical controls. No model/source acquisition is involved. -/
namespace VerificationKernel.Mechanics.Calibration.CompositionContractControls
open Finset VerificationKernel.Mechanics.Recovered VerificationKernel.Mechanics.Recovered.Deciding
open VerificationKernel.Mechanics.Recovered.DecidingComposition SourceCeiling
open RecoveryHierarchy SelectedContinuation DecisionPullback
open DecidingControls (observed base first)

noncomputable section Scalar

def bit (b : Bool) : ℝ := if b then 1 else 0
def firstPart (x : Bool → Bool) : ℝ := -bit (x true)
def secondPart (x : Bool → Bool) : ℝ := bit (x true) * (1 - bit (x false))
def total (x : Bool → Bool) : ℝ := firstPart x + secondPart x

theorem total_function (x : Bool → Bool) : total x = -bit (x false) * bit (x true) := by
  unfold total firstPart secondPart; ring

theorem first_values :
    completionMinimum firstPart observed first = -1 ∧ omittedDrop firstPart observed first = 1 ∧
      uniformCut firstPart observed first = -1 ∧ certificateGap firstPart observed first = 0 := by
  have hc : (univ : Finset Bool) \ first = {true} := by decide
  have hm : completionMinimum firstPart observed first = -1 :=
    le_antisymm
      ((finiteMinimum_le observed (fun b => firstPart (hybrid first observed b)) base).trans_eq
        (by norm_num [firstPart, bit, hybrid, first, observed, base]))
      ((le_finiteMinimum_iff observed _ (-1)).mpr fun b => by
        cases h : b true <;> norm_num [firstPart, bit, hybrid, first, observed, h])
  have hd : omittedDrop firstPart observed first = 1 :=
    le_antisymm
      ((finiteMaximum_le_iff observed _ 1).mpr fun b => by
        change firstPart (hybrid (univ \ first) observed b) - firstPart b ≤ 1
        rw [hc]; cases h : b true <;> norm_num [firstPart, bit, hybrid, observed, h])
      (by have h := le_finiteMaximum observed (sourceDrop firstPart observed first) base
          rwa [show sourceDrop firstPart observed first base = 1 by
            unfold sourceDrop; rw [hc]; norm_num [firstPart, bit, hybrid, observed, base]] at h)
  exact ⟨hm, hd, by rw [uniformCut_sharp, hd]; norm_num [firstPart, bit, observed],
    by rw [certificateGap_eq, hm, hd]; norm_num [firstPart, bit, observed]⟩

theorem second_values :
    completionMinimum secondPart observed first = 0 ∧ omittedDrop secondPart observed first = 0 ∧
      uniformCut secondPart observed first = 0 ∧ certificateGap secondPart observed first = 0 := by
  have hc : (univ : Finset Bool) \ first = {true} := by decide
  have hm : completionMinimum secondPart observed first = 0 :=
    le_antisymm
      ((finiteMinimum_le observed (fun b => secondPart (hybrid first observed b)) observed).trans_eq
        (by norm_num [secondPart, bit, hybrid, first, observed]))
      ((le_finiteMinimum_iff observed _ 0).mpr fun b => by
        cases h : b true <;> norm_num [secondPart, bit, hybrid, first, observed, h])
  have hd : omittedDrop secondPart observed first = 0 :=
    le_antisymm
      ((finiteMaximum_le_iff observed _ 0).mpr fun b => by
        change secondPart (hybrid (univ \ first) observed b) - secondPart b ≤ 0
        rw [hc]; cases h0 : b false <;> cases h1 : b true <;>
          norm_num [secondPart, bit, hybrid, observed, h0, h1])
      (omittedDrop_nonneg secondPart observed first)
  exact ⟨hm, hd, by rw [uniformCut_sharp, hd]; norm_num [secondPart, bit, observed],
    by rw [certificateGap_eq, hm, hd]; norm_num [secondPart, bit, observed]⟩

theorem total_values :
    completionMinimum total observed first = 0 ∧ omittedDrop total observed first = 1 ∧
      uniformCut total observed first = -1 ∧ certificateGap total observed first = 1 := by
  have hc : (univ : Finset Bool) \ first = {true} := by decide
  have hm : completionMinimum total observed first = 0 :=
    le_antisymm
      ((finiteMinimum_le observed (fun b => total (hybrid first observed b)) observed).trans_eq
        (by norm_num [total, firstPart, secondPart, bit, hybrid, first, observed]))
      ((le_finiteMinimum_iff observed _ 0).mpr fun b => by
        cases h : b true <;> norm_num [total, firstPart, secondPart, bit, hybrid, first, observed, h])
  have hd : omittedDrop total observed first = 1 :=
    le_antisymm
      ((finiteMaximum_le_iff observed _ 1).mpr fun b => by
        change total (hybrid (univ \ first) observed b) - total b ≤ 1
        rw [hc]; cases h0 : b false <;> cases h1 : b true <;>
          norm_num [total, firstPart, secondPart, bit, hybrid, observed, h0, h1])
      (by have h := le_finiteMaximum observed (sourceDrop total observed first) base
          rwa [show sourceDrop total observed first base = 1 by
            unfold sourceDrop; rw [hc]; norm_num [total, firstPart, secondPart, bit, hybrid, observed, base]] at h)
  exact ⟨hm, hd, by rw [uniformCut_sharp, hd]; norm_num [total, firstPart, secondPart, bit, observed],
    by rw [certificateGap_eq, hm, hd]; norm_num [total, firstPart, secondPart, bit, observed]⟩

theorem zero_gap_does_not_compose :
    certificateGap firstPart observed first = 0 ∧ certificateGap secondPart observed first = 0 ∧
      certificateGap (fun x => firstPart x + secondPart x) observed first = 1 :=
  ⟨first_values.2.2.2, second_values.2.2.2, total_values.2.2.2⟩

theorem witness_modulation_and_headroom :
    contextModulation secondPart observed first base = 1 ∧
      completionHeadroom secondPart observed first base = 1 ∧
      contextModulation total observed first base = 1 ∧
      completionHeadroom total observed first base = 0 := by
  have hc : (univ : Finset Bool) \ first = {true} := by decide
  simp only [completionHeadroom, second_values.1, total_values.1, contextModulation, sourceDrop, localDrop, hc]
  norm_num [total, firstPart, secondPart, bit, hybrid, first, observed, base]

theorem zero_gap_need_not_reconstruct_rectangularly :
    certificateGap secondPart observed first = 0 ∧
      ¬∀ b, contextModulation secondPart observed first b = 0 :=
  ⟨second_values.2.2.2, fun h => by
    have hb := h base; rw [witness_modulation_and_headroom.1] at hb; norm_num at hb⟩

theorem gap_witness_is_attained :
    ∃ b, certificateGap total observed first =
        contextModulation total observed first b - completionHeadroom total observed first b ∧
      completionHeadroom total observed first b < contextModulation total observed first b ∧
      0 < contextModulation total observed first b :=
  positive_gap_has_rectangle _ _ _ (by rw [total_values.2.2.2]; norm_num)

theorem reserve_clears_all_references :
    ∀ μ : Reference (Bool → Bool), (-3 : ℝ) < cutBound (owned μ DecidingControls.margin observed) first :=
  all_reference_of_margin_reserve DecidingControls.margin observed first (-3) 3
    (fun b => by have h := SelectedTopologyControls.paid_modulation_bound b; unfold contextModulation; linarith)
    (by rw [BoundaryClosureControls.paid_completion_minimum]; norm_num)

/-- The rectangular reconstruction theorem needs no finite value domain. -/
def realSource (x : Bool → ℝ) : ℝ := (x false)^2 + (x true)^3
def realAnchor : Bool → ℝ := fun _ => 2

theorem real_nonlinear_reconstruction :
    realSource = assembleSlices (fun b => realSource (hybrid (univ \ first) realAnchor b))
      (fun b => realSource (hybrid first realAnchor b)) (realSource realAnchor) :=
  (zero_modulation_iff_assembly realSource realAnchor first).mp fun _ => by
    simp [contextModulation, sourceDrop, localDrop, realSource, hybrid, first]

theorem signed_field_cancellation :
    finiteMaximum observed (fun b => contextModulation secondPart observed first b +
      contextModulation (fun x => -secondPart x) observed first b) = 0 ∧
    finiteMaximum observed (contextModulation secondPart observed first) +
      finiteMaximum observed (contextModulation (fun x => -secondPart x) observed first) = 1 := by
  have hc : (univ : Finset Bool) \ first = {true} := by decide
  have hp : finiteMaximum observed (contextModulation secondPart observed first) = 1 :=
    le_antisymm
      ((finiteMaximum_le_iff observed _ 1).mpr fun b => by
        cases h0 : b false <;> cases h1 : b true <;>
          norm_num [contextModulation, sourceDrop, localDrop, hc, secondPart, bit, hybrid, first, observed, h0, h1])
      (by have h := le_finiteMaximum observed (contextModulation secondPart observed first) base
          rwa [witness_modulation_and_headroom.1] at h)
  have hn : finiteMaximum observed (contextModulation (fun x => -secondPart x) observed first) = 0 :=
    le_antisymm
      ((finiteMaximum_le_iff observed _ 0).mpr fun b => by
        cases h0 : b false <;> cases h1 : b true <;>
          norm_num [contextModulation, sourceDrop, localDrop, hc, secondPart, bit, hybrid, first, observed, h0, h1])
      (by have h := le_finiteMaximum observed (contextModulation (fun x => -secondPart x) observed first) observed
          rwa [modulation_at_original] at h)
  exact ⟨by rw [show (fun b => contextModulation secondPart observed first b +
      contextModulation (fun x => -secondPart x) observed first b) = (fun _ => (0 : ℝ)) from
      funext fun _ => by unfold contextModulation sourceDrop localDrop; ring, finiteMaximum_const],
    by rw [hp, hn]; norm_num⟩

def oppositeParts (j : Bool) (x : Bool → Bool) : ℝ := if j then -secondPart x else secondPart x

theorem joint_contract_keeps_signed_cancellation :
    certificateGap (fun x => ∑ j ∈ (univ : Finset Bool), oppositeParts j x) observed first = 0 :=
  le_antisymm (gap_sum_le_collective_bound _ _ _ _ 0 fun _ => by
    simp [oppositeParts, contextModulation, sourceDrop, localDrop]) (certificateGap_nonneg _ observed first)

end Scalar

open SelectedTopologyControls (countdownSource countdownProgram countdownPolicy zeroStates)

def middleProgram : Transducer (ℕ × ℕ) Bool ℕ ℕ where
  step z e := ((if e then z.1 - 1 else z.1), (if e then z.2 - 1 else z.2))
  out z _ := z.1
  obs z := z.1

def duplicateCount (s : ℕ × ℕ) : ℕ × ℕ := (s.1, s.1)
def diagonal : Set (ℕ × ℕ) := {z | z.1 = z.2}

theorem two_grain_selected_trace (s : ℕ × ℕ) (w : List Unit) :
    (closeLoop countdownSource countdownPolicy).fullTrace s w =
      (closeLoop countdownProgram countdownPolicy).fullTrace s.1 w :=
  composed_selected_fullTrace countdownSource middleProgram countdownProgram Set.univ diagonal
    duplicateCount Prod.fst countdownPolicy (fun _ _ _ => Set.mem_univ _) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) s w (Set.mem_univ _)

theorem two_grain_paths (A : ℕ → Set ℕ) (n : ℕ) :
    Set.univ ∩ pathRegion (selectedUpdate countdownSource countdownPolicy)
      (fun t => (Prod.fst ∘ duplicateCount) ⁻¹' A t) n =
    Set.univ ∩ (Prod.fst ∘ duplicateCount) ⁻¹'
      pathRegion (selectedUpdate countdownProgram countdownPolicy) A n :=
  composed_path_pullback (selectedUpdate countdownSource countdownPolicy)
    (selectedUpdate middleProgram countdownPolicy) (selectedUpdate countdownProgram countdownPolicy)
    Set.univ diagonal duplicateCount Prod.fst (fun _ _ => Set.mem_univ _) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) A n

theorem two_grain_first_hit (s : ℕ × ℕ) (n : ℕ) :
    FirstHit (selectedUpdate countdownSource countdownPolicy)
      ((Prod.fst ∘ duplicateCount) ⁻¹' zeroStates) s n ↔
    FirstHit (selectedUpdate countdownProgram countdownPolicy) zeroStates s.1 n :=
  composed_firstHit_iff (selectedUpdate countdownSource countdownPolicy)
    (selectedUpdate middleProgram countdownPolicy) (selectedUpdate countdownProgram countdownPolicy)
    Set.univ diagonal duplicateCount Prod.fst (fun _ _ => Set.mem_univ _) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) zeroStates s (Set.mem_univ _) n

theorem two_grain_rank_bound (s : ℕ × ℕ) :
    ∃ n, n ≤ s.1 ∧ FirstHit (selectedUpdate countdownSource countdownPolicy)
      ((Prod.fst ∘ duplicateCount) ⁻¹' zeroStates) s n := by
  apply composed_rank_firstHit (selectedUpdate countdownSource countdownPolicy)
    (selectedUpdate middleProgram countdownPolicy) (selectedUpdate countdownProgram countdownPolicy)
    Set.univ diagonal duplicateCount Prod.fst (fun _ _ => Set.mem_univ _) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) zeroStates id _ s (Set.mem_univ _)
  intro y _ hn
  have hp : 0 < y.1 := by change y.1 ≠ 0 at hn; omega
  simp [duplicateCount, selectedUpdate, closeLoop, countdownProgram, countdownPolicy, hp]

theorem two_grain_safety (s : ℕ × ℕ) (n : ℕ) :
    ((selectedUpdate countdownSource countdownPolicy)^[n] s).1 ≤ s.1 := by
  apply composed_safety_all_times (selectedUpdate countdownSource countdownPolicy)
    (selectedUpdate middleProgram countdownPolicy) (selectedUpdate countdownProgram countdownPolicy)
    Set.univ diagonal duplicateCount Prod.fst (fun _ _ => Set.mem_univ _) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) {z | z ≤ s.1} _ s (Set.mem_univ _)
    (by change s.1 ≤ s.1; exact le_rfl) n
  intro z _ hz
  by_cases hp : 0 < z
  · simpa [selectedUpdate, closeLoop, countdownProgram, countdownPolicy, hp] using (Nat.sub_le z 1).trans hz
  · simpa [selectedUpdate, closeLoop, countdownProgram, countdownPolicy, hp] using hz

/-- Without intermediate admission the second law can be vacuous. -/
theorem missing_intermediate_admission_refused :
    (∀ b : Bool, id (!b) = !(id b)) ∧
      (∀ b ∈ (∅ : Set Bool), id (!b) = id (id b)) ∧
      ¬(∀ b : Bool, (id ∘ id) (!b) = id ((id ∘ id) b)) :=
  ⟨fun _ => rfl, fun _ hb => False.elim hb, fun h => by cases h false⟩

end VerificationKernel.Mechanics.Calibration.CompositionContractControls

end

import VerificationKernel.Kernel.Witnesses.DecisionsAndFutures.DecidingAndCeilingControls
import VerificationKernel.Kernel.Composition.SelectedTransition

/-!
# Decisions And Futures — BoundaryAndTopologyControls

Exact controls for boundary closure, joint state realization, certificate gaps,
selected continuation traces, and path-region pullbacks.
-/

section

/-! Exact mathematical controls. No model/checkpoint execution or empirical scope. -/

namespace VerificationKernel.Mechanics.Calibration.BoundaryClosureControls
open Finset VerificationKernel.Mechanics.Recovered VerificationKernel.Mechanics.Recovered.Deciding
open VerificationKernel.Mechanics.Recovered.DecidingComposition
open SourceCeiling JointClosure
open DecidingControls (margin observed base first)

noncomputable section SourceControls

theorem first_minimal : MinimalSufficient margin observed first 0 :=
  (minimal_iff_witnesses margin observed first 0).mpr ⟨DecidingControls.first_sufficient, fun i hi => by
    have he : i = false := by simpa [first] using hi
    subst i; exact ⟨base, by simp [Agrees, first], by simp [base, observed], by norm_num [margin, base]⟩⟩

theorem paid_restored_edge :
    OneFactorBoundary margin false 0 (hybrid first observed base) base :=
  boundary_of_restored_witness margin observed base first false 0
    (by simp [first]) (by simp [Agrees, first]) (by simp [base, observed])
    (by rw [DecidingControls.first_owned]; norm_num) (by norm_num [margin, base])

theorem paid_edge_exact_margins :
    margin (hybrid first observed base) = 1 ∧ margin base = -5 :=
  ⟨DecidingControls.first_owned, DecidingControls.margin_values.2.2.2⟩

theorem paid_edge_exact_difference :
    differenceSet (hybrid first observed base) base = {false} :=
  boundary_differenceSet margin false 0 _ _ paid_restored_edge

/-- No violating one-coordinate neighbor of c exists in this example.
The boundary must be re-anchored, as the theorem does. -/
theorem original_has_no_one_factor_violation (y : Bool → Bool) (i : Bool)
    (h : ∀ j, j ≠ i → observed j = y j) : 0 < margin y := by
  cases i
  · have hy : y true = false := (h true (by decide)).symm
    cases h0 : y false <;> norm_num [margin, hy, h0]
  · have hy : y false = false := (h false (by decide)).symm
    cases h1 : y true <;> norm_num [margin, hy, h1]

/-- Even admitted c and y do not imply that the restored hybrid is admitted. -/
theorem diagonal_restoration_not_admitted :
    observed false = observed true ∧ base false = base true ∧
      ¬(hybrid first observed base false = hybrid first observed base true) := by
  simp [hybrid, first, observed, base]

theorem paid_completion_minimum : completionMinimum margin observed first = 1 :=
  le_antisymm ((finiteMinimum_le observed _ base).trans_eq DecidingControls.first_owned)
    ((le_finiteMinimum_iff observed _ 1).mpr fun b => by
      cases h : b true <;> norm_num [margin, hybrid, first, observed, h])

theorem paid_omitted_drop : omittedDrop margin observed first = 6 := by
  have hc : (univ : Finset Bool) \ first = {true} := by decide
  refine le_antisymm ((finiteMaximum_le_iff observed _ 6).mpr fun b => by
      rw [hc]; cases h0 : b false <;> cases h1 : b true <;> norm_num [margin, hybrid, observed, h0, h1]) ?_
  have h := le_finiteMaximum observed (fun b => margin (hybrid (univ \ first) observed b) - margin b) base
  rwa [show margin (hybrid (univ \ first) observed base) - margin base = 6 by
    rw [hc]; norm_num [margin, hybrid, observed, base]] at h

theorem paid_uniform_ceiling : uniformCut margin observed first = -2 := by
  rw [uniformCut_eq, paid_completion_minimum, paid_omitted_drop]; norm_num [margin, observed]

theorem true_sufficiency_and_uniform_refusal :
    Sufficient margin observed first 0 ∧
      ¬∀ μ : Reference (Bool → Bool), 0 < cutBound (owned μ margin observed) first :=
  ⟨DecidingControls.first_sufficient, by
    rw [all_reference_ceiling_iff]
    rintro ⟨_, h⟩; rw [paid_omitted_drop] at h; norm_num [margin, observed] at h⟩

theorem empty_ceiling_is_global_minimum : uniformCut margin observed ∅ = -5 := by
  rw [uniformCut_empty]
  exact le_antisymm (by simpa [margin, base] using finiteMinimum_le observed margin base)
    ((le_finiteMinimum_iff observed margin (-5)).mpr fun b => by
      cases h0 : b false <;> cases h1 : b true <;> norm_num [margin, h0, h1])

theorem complete_input_has_no_omitted_drop :
    omittedDrop margin observed univ = 0 ∧ uniformCut margin observed univ = 4 :=
  ⟨omittedDrop_univ margin observed, by rw [uniformCut_univ]; norm_num [margin, observed]⟩

theorem zero_factor_ceiling :
    uniformCut (fun _ : Fin 0 → Bool => (7 : ℝ)) (fun i => Fin.elim0 i) ∅ = 7 := by
  rw [show (∅ : Finset (Fin 0)) = univ by decide]
  exact uniformCut_univ (fun _ : Fin 0 → Bool => (7 : ℝ)) (fun i => Fin.elim0 i)

end SourceControls

/-- Two coupled bits and an unobserved changing counter. -/
def swapSource : Transducer ((Bool × Bool) × ℕ) Unit Bool Bool where
  step s _ := ((s.1.2, s.1.1), s.2 + 1)
  out s _ := s.1.1
  obs s := s.1.1

def swapQ (i : Bool) (s : (Bool × Bool) × ℕ) : Bool := if i then s.1.2 else s.1.1
def swapU (i : Bool) (z : Bool → Bool) (_ : Unit) : Bool := z (!i)
def swapOut (z : Bool → Bool) (_ : Unit) : Bool := z false
def swapObs (z : Bool → Bool) : Bool := z false

theorem swap_component_laws (s : (Bool × Bool) × ℕ) (e : Unit) (i : Bool) :
    swapQ i (swapSource.step s e) = swapU i (joint swapQ s) e := by cases i <;> rfl

theorem swap_joint_complete_future (s : (Bool × Bool) × ℕ) (w : List Unit) :
    swapSource.fullTrace s w = (program swapU swapOut swapObs).fullTrace (joint swapQ s) w :=
  joint_fullTrace swapSource (fun _ => True) swapQ swapU swapOut swapObs
    (fun _ _ _ => True.intro) (fun s e _ i => swap_component_laws s e i)
    (fun _ _ _ => rfl) (fun _ _ => rfl) s w True.intro

theorem swap_joint_complete_state (s : (Bool × Bool) × ℕ) (w : List Unit) :
    joint swapQ (swapSource.run s w) =
      (program swapU swapOut swapObs).run (joint swapQ s) w :=
  joint_run swapSource (fun _ => True) swapQ swapU swapOut swapObs
    (fun _ _ _ => True.intro) (fun s e _ i => swap_component_laws s e i) s w True.intro

theorem counter_is_future_irrelevant (a b : Bool) (n m : ℕ) (w : List Unit) :
    swapSource.fullTrace ((a, b), n) w = swapSource.fullTrace ((a, b), m) w :=
  joint_fiber_future swapSource (fun _ => True) swapQ swapU swapOut swapObs
    (fun _ _ _ => True.intro) (fun s e _ i => swap_component_laws s e i)
    (fun _ _ _ => rfl) (fun _ _ => rfl) ((a, b), n) ((a, b), m) True.intro True.intro rfl w

theorem first_component_not_autonomous :
    ¬∃ u : Bool → Unit → Bool, ∀ s e, swapQ false (swapSource.step s e) = u (swapQ false s) e := by
  rintro ⟨u, h⟩
  have h0 : false = u false () := h ((false, false), 0) ()
  have h1 : true = u false () := h ((false, true), 0) ()
  cases h0.trans h1.symm

theorem second_component_not_autonomous :
    ¬∃ u : Bool → Unit → Bool, ∀ s e, swapQ true (swapSource.step s e) = u (swapQ true s) e := by
  rintro ⟨u, h⟩
  have h0 : false = u false () := h ((false, false), 0) ()
  have h1 : true = u false () := h ((true, false), 0) ()
  cases h0.trans h1.symm

def diagonalSource : Transducer Bool Unit Bool Bool where
  step b _ := !b
  out b _ := b
  obs b := b

def diagonalQ (_ : Bool) (b : Bool) : Bool := b
def diagonalU (i : Bool) (z : Bool → Bool) (_ : Unit) : Bool := !(z i)

theorem diagonal_component_laws (b : Bool) (e : Unit) (i : Bool) :
    diagonalQ i (diagonalSource.step b e) = diagonalU i (joint diagonalQ b) e := rfl

theorem diagonal_realized_iff (z : Bool → Bool) :
    Realized (fun _ => True) diagonalQ z ↔ z false = z true :=
  ⟨fun ⟨_, _, hb⟩ => (congrFun hb false).symm.trans (congrFun hb true),
   fun hz => ⟨z false, True.intro, funext fun i => by cases i; rfl; exact hz⟩⟩

theorem impossible_cartesian_tuple_refused :
    ¬Realized (fun _ => True) diagonalQ (fun i => i) := by
  rw [diagonal_realized_iff]; decide

theorem diagonal_image_closed (z : Bool → Bool)
    (hz : Realized (fun _ => True) diagonalQ z) (e : Unit) :
    Realized (fun _ => True) diagonalQ (fun i => diagonalU i z e) :=
  realized_closed diagonalSource (fun _ => True) diagonalQ diagonalU
    (fun _ _ _ => True.intro) (fun b e _ i => diagonal_component_laws b e i) z hz e

def diagonalRecovered : Transducer (RealizedState (fun _ => True) diagonalQ) Unit Bool Bool :=
  realizedProgram diagonalSource (fun _ => True) diagonalQ diagonalU swapOut swapObs
    (fun _ _ _ => True.intro) (fun b e _ i => diagonal_component_laws b e i)

theorem diagonal_recovered_complete_future (b : Bool) (w : List Unit) :
    diagonalSource.fullTrace b w =
      diagonalRecovered.fullTrace (lift (fun _ => True) diagonalQ b True.intro) w :=
  realized_fullTrace diagonalSource (fun _ => True) diagonalQ diagonalU swapOut swapObs
    (fun _ _ _ => True.intro) (fun b e _ i => diagonal_component_laws b e i)
    (fun _ _ _ => rfl) (fun _ _ => rfl) b w True.intro

theorem empty_image_has_no_invented_state (z : Bool → Bool) :
    ¬Realized (fun _ : Bool => False) diagonalQ z := fun ⟨_, h, _⟩ => h

theorem admitted_now_does_not_imply_invariant :
    ¬∀ b e, b = false → diagonalSource.step b e = false := fun h => by cases h false () rfl

end VerificationKernel.Mechanics.Calibration.BoundaryClosureControls

end

section

/-! Kernel-checked mathematical controls, with no learned-source or runtime acquisition. -/
namespace VerificationKernel.Mechanics.Calibration.SelectedTopologyControls
open Finset VerificationKernel.Mechanics.Recovered VerificationKernel.Mechanics.Recovered.Deciding
open VerificationKernel.Mechanics.Recovered.DecidingComposition SourceCeiling
open SelectedContinuation DecisionPullback JointClosure
open DecidingControls (margin observed base first)

noncomputable section Gap

theorem paid_gap_exact : certificateGap margin observed first = 3 := by
  rw [certificateGap, BoundaryClosureControls.paid_completion_minimum,
    BoundaryClosureControls.paid_uniform_ceiling]; norm_num

theorem paid_modulation_bound (b : Bool → Bool) :
    sourceDrop margin observed first b ≤ localDrop margin observed first b + 3 := by
  unfold sourceDrop localDrop
  rw [show (univ : Finset Bool) \ first = {true} by decide]
  cases h0 : b false <;> cases h1 : b true <;> norm_num [margin, hybrid, first, observed, h0, h1]

theorem paid_gap_bound_via_modulation : certificateGap margin observed first ≤ 3 :=
  certificateGap_le_of_modulation margin observed first 3 paid_modulation_bound

theorem zero_modulation_refused :
    ¬∀ b, sourceDrop margin observed first b ≤ localDrop margin observed first b := fun h => by
  have hb := h base
  unfold sourceDrop localDrop at hb
  rw [show (univ : Finset Bool) \ first = {true} by decide] at hb
  norm_num [margin, hybrid, first, observed, base] at hb

def separableMargin (x : Bool → Fin 3) : ℝ := (x false : ℝ)^2 + (x true : ℝ)^3
def separableObserved : Bool → Fin 3 := fun _ => 1

theorem nonlinear_rectangular (b : Bool → Fin 3) :
    separableMargin separableObserved + separableMargin b =
      separableMargin (hybrid first separableObserved b) +
        separableMargin (hybrid (univ \ first) separableObserved b) := by
  simp [separableMargin, hybrid, first]; ring

theorem nonlinear_gap_zero : certificateGap separableMargin separableObserved first = 0 :=
  certificateGap_zero_of_rectangular separableMargin separableObserved first nonlinear_rectangular

theorem nonlinear_ceiling_exact :
    uniformCut separableMargin separableObserved first =
      completionMinimum separableMargin separableObserved first :=
  ceiling_exact_of_rectangular separableMargin separableObserved first nonlinear_rectangular

end Gap

def countdownSource : Transducer (ℕ × ℕ) Bool ℕ ℕ where
  step s e := ((if e then s.1 - 1 else s.1), s.2 + 1)
  out s _ := s.1
  obs s := s.1

def countdownProgram : Transducer ℕ Bool ℕ ℕ where
  step n e := if e then n - 1 else n
  out n _ := n
  obs n := n

def countdownPolicy (n : ℕ) : Bool := decide (0 < n)

theorem selected_countdown_complete_trace (s : ℕ × ℕ) (w : List Unit) :
    (closeLoop countdownSource countdownPolicy).fullTrace s w =
      (closeLoop countdownProgram countdownPolicy).fullTrace s.1 w :=
  selected_fullTrace countdownSource countdownProgram (fun _ => True) Prod.fst countdownPolicy
    (fun _ _ _ => True.intro) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    s w True.intro

theorem exact_selected_events :
    (closeLoop countdownSource countdownPolicy).fullTrace (3, 7) (List.replicate 4 ()) =
      (3, [((true, 3), 2), ((true, 2), 1), ((true, 1), 0), ((false, 0), 0)]) := rfl

theorem counter_selected_irrelevant (n k l : ℕ) (w : List Unit) :
    (closeLoop countdownSource countdownPolicy).fullTrace (n, k) w =
      (closeLoop countdownSource countdownPolicy).fullTrace (n, l) w :=
  (selected_countdown_complete_trace (n, k) w).trans
    (selected_countdown_complete_trace (n, l) w).symm

def countdownQ (_ : Bool) (s : ℕ × ℕ) : ℕ := s.1
def countdownU (i : Bool) (z : Bool → ℕ) (e : Bool) : ℕ := if e then z i - 1 else z i
def countdownOut (z : Bool → ℕ) (_ : Bool) : ℕ := z false
def countdownObs (z : Bool → ℕ) : ℕ := z false

def jointCountdown : Transducer (RealizedState (fun _ => True) countdownQ) Bool ℕ ℕ :=
  realizedProgram countdownSource (fun _ => True) countdownQ countdownU countdownOut countdownObs
    (fun _ _ _ => True.intro) (fun _ _ _ _ => rfl)

theorem realized_joint_selected_trace (s : ℕ × ℕ) (w : List Unit) :
    (closeLoop countdownSource countdownPolicy).fullTrace s w =
      (closeLoop jointCountdown countdownPolicy).fullTrace
        (lift (fun _ => True) countdownQ s True.intro) w :=
  realized_selected_fullTrace countdownSource (fun _ => True) countdownQ countdownU
    countdownOut countdownObs countdownPolicy (fun _ _ _ => True.intro)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) s w True.intro

def hiddenPolicy (s : ℕ × ℕ) : Bool := decide (0 < s.2)

theorem omitted_selector_refused :
    ¬∃ p : ℕ → Bool, ∀ s : ℕ × ℕ, hiddenPolicy s = p s.1 :=
  no_factor_of_witness Prod.fst hiddenPolicy (s := (1, 0)) (t := (1, 1)) rfl (by decide)

def forkStep (i : Fin 4) : Fin 4 := if i = 0 then 1 else if i = 2 then 3 else i
def forkRegion (t : ℕ) : Set (Fin 4) :=
  if t = 0 then {0} else if t = 1 then {1, 2} else {3}

theorem first_edge_exists : ∃ x ∈ forkRegion 0, forkStep x ∈ forkRegion 1 :=
  ⟨0, rfl, Or.inl rfl⟩

theorem second_edge_exists : ∃ x ∈ forkRegion 1, forkStep x ∈ forkRegion 2 :=
  ⟨2, Or.inr rfl, rfl⟩

/-- The two edge witnesses cannot be joined into one source trajectory. -/
theorem pairwise_edges_do_not_make_path : ¬∃ x, x ∈ pathRegion forkStep forkRegion 2 := by
  rintro ⟨x, hx⟩
  have hx0 : x = 0 := by simpa [forkRegion] using hx 0 (by omega)
  subst x
  exact (by decide : (1 : Fin 4) ≠ 3) (hx 2 (by omega))

def zeroStates : Set ℕ := {n | n = 0}

theorem countdown_path_pullback (A : ℕ → Set ℕ) (n : ℕ) :
    Set.univ ∩ pathRegion (selectedUpdate countdownSource countdownPolicy)
      (fun t => Prod.fst ⁻¹' A t) n =
    Set.univ ∩ Prod.fst ⁻¹' pathRegion (selectedUpdate countdownProgram countdownPolicy) A n :=
  selected_path_pullback countdownSource countdownProgram Set.univ Prod.fst countdownPolicy
    (fun _ _ _ => Set.mem_univ _) (fun _ _ _ => rfl) (fun _ _ => rfl) A n

theorem countdown_coherent_path :
    (3, 7) ∈ pathRegion (selectedUpdate countdownSource countdownPolicy)
      (fun t => {s | s.1 = 3 - t}) 3 := fun t ht => by interval_cases t <;> rfl

theorem countdown_first_hit_agrees (s : ℕ × ℕ) (n : ℕ) :
    FirstHit (selectedUpdate countdownSource countdownPolicy) (Prod.fst ⁻¹' zeroStates) s n ↔
      FirstHit (selectedUpdate countdownProgram countdownPolicy) zeroStates s.1 n :=
  firstHit_iff _ _ Set.univ Prod.fst (fun _ _ => Set.mem_univ _)
    (fun _ _ => rfl) zeroStates s (Set.mem_univ _) n

theorem countdown_rank_bound (s : ℕ × ℕ) :
    ∃ n, n ≤ s.1 ∧
      FirstHit (selectedUpdate countdownSource countdownPolicy) (Prod.fst ⁻¹' zeroStates) s n := by
  apply source_rank_firstHit (selectedUpdate countdownSource countdownPolicy)
    (selectedUpdate countdownProgram countdownPolicy) Set.univ Prod.fst
    (fun _ _ => Set.mem_univ _) (fun _ _ => rfl) zeroStates id _ s (Set.mem_univ _)
  intro y _ hn
  have hp : 0 < y.1 := by change y.1 ≠ 0 at hn; omega
  simp [selectedUpdate, closeLoop, countdownProgram, countdownPolicy, hp]

end VerificationKernel.Mechanics.Calibration.SelectedTopologyControls

end

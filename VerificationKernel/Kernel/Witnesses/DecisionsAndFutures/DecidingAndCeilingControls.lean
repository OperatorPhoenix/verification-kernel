import VerificationKernel.Kernel.Algebra.Interaction
import VerificationKernel.Kernel.Decisions.Consistency
import VerificationKernel.Kernel.Decisions.Grain
import VerificationKernel.Kernel.Decisions.NativeMargins
import VerificationKernel.Kernel.Decisions.RequiredState

/-!
# Decisions And Futures — DecidingAndCeilingControls

Exact controls for finite deciding sets, reference/grain composition, and source ceilings.
-/

section

/-!
Exact controls for the finite deciding-set contract. These are mathematical
witnesses, not model observations. They distinguish a sufficient set from an
attribution-robust set and exercise the empty-factor boundary.
-/

namespace VerificationKernel.Mechanics.Calibration.DecidingControls

open Finset VerificationKernel.Mechanics.Recovered.Deciding

noncomputable section

def margin (x : Bool → Bool) : ℝ :=
  if x false then (if x true then -5 else 1) else (if x true then 1 else 4)

def observed : Bool → Bool := fun _ => false
def base : Bool → Bool := fun _ => true
def first : Finset Bool := {false}

theorem margin_values :
    margin observed = 4 ∧ margin (fun i => i) = 1 ∧
      margin (fun i => !i) = 1 ∧ margin base = -5 := by
  norm_num [margin, observed, base]

/-- Retaining the first observed bit guarantees a positive margin on every completion. -/
theorem first_sufficient : Sufficient margin observed first 0 := fun y hy => by
  have h0 : y false = false := by simpa [first, observed] using hy false (by simp [first])
  cases h1 : y true <;> norm_num [margin, h0, h1]

theorem mixed_first : mixed first = {({false, true} : Finset Bool)} := by decide

theorem first_owned : margin (hybrid first observed base) = 1 := by
  norm_num [hybrid, margin, observed, base, first]

theorem mixed_interaction :
    interaction (fun S => margin (hybrid S observed base)) {false, true} = -3 := by
  rw [interaction_pair _ (by decide : false ≠ true)]
  norm_num [hybrid, margin, observed, base]

/-- A negative mixed interaction defeats allocation robustness at a real point reference. -/
theorem first_lower : lower (fun S => margin (hybrid S observed base)) first = -2 := by
  rw [lower, mixed_first, sum_singleton, mixed_interaction, first_owned]; norm_num

/-- The tempting converse is false even on a complete two-factor Boolean product. -/
theorem sufficient_not_robust :
    Sufficient margin observed first 0 ∧ ¬Robust margin observed first 0 :=
  ⟨first_sufficient, fun h => by
    have hp := (robust_iff_point_references margin observed first 0).mp h base
    rw [first_lower] at hp; norm_num at hp⟩

/-- With no factors, the reference value alone reconstructs the constant margin. -/
theorem zero_factor_reconstruction :
    ∑ T ∈ (univ : Finset (Fin 0)).powerset, interaction (fun _ => (7 : ℝ)) T = 7 :=
  sum_interaction _ _

/-- An equality with the threshold does not satisfy a strict decision contract. -/
theorem threshold_equality_refused : ¬Sufficient margin observed univ 4 := fun h => by
  have hp := h observed (fun _ _ => rfl); norm_num [margin, observed] at hp

end

end VerificationKernel.Mechanics.Calibration.DecidingControls

end

section

/-! Exact mathematical witnesses; no model observations or new source/runtime premises. -/

namespace VerificationKernel.Mechanics.Calibration.DecidingCompositionControls

open Finset VerificationKernel.Mechanics.Recovered VerificationKernel.Mechanics.Recovered.Deciding
open VerificationKernel.Mechanics.Recovered.DecidingComposition
noncomputable section

def first : Finset Bool := {false}

theorem mixed_first : mixed first = {({false, true} : Finset Bool)} := by decide

def referenceGame (b : Bool) (S : Finset Bool) : ℝ :=
  (if false ∈ S then (if b then 3 else 1) else 0) +
  (if false ∈ S ∧ true ∈ S then (if b then -2 else 2) else 0)

def twoReferences : Reference Bool :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num [Fintype.sum_bool]⟩

theorem point_mixed (b : Bool) :
    interaction (referenceGame b) {false, true} = (if b then -2 else 2) := by
  rw [interaction_pair _ (by decide : false ≠ true)]
  cases b <;> norm_num [referenceGame]

theorem both_points_minimize (b : Bool) : lower (referenceGame b) first = 1 := by
  rw [lower, mixed_first, sum_singleton, point_mixed]
  cases b <;> norm_num [referenceGame, first]

/-- Support entirely on minimizing point references is insufficient without sign coherence. -/
theorem mixture_strictly_improves :
    lower (fun S => twoReferences.average (fun b => referenceGame b S)) first = 2 := by
  have hm : interaction (fun S => twoReferences.average (fun b => referenceGame b S)) {false, true} = 0 := by
    rw [interaction_pair _ (by decide : false ≠ true)]
    norm_num [Reference.average, twoReferences, Fintype.sum_bool, referenceGame]
  rw [lower, mixed_first, sum_singleton, hm]
  norm_num [Reference.average, twoReferences, Fintype.sum_bool, referenceGame, first]

theorem minimizing_support_not_enough :
    (∀ b, lower (referenceGame b) first = 1) ∧
      1 < lower (fun S => twoReferences.average (fun b => referenceGame b S)) first :=
  ⟨both_points_minimize, by rw [mixture_strictly_improves]; norm_num⟩

def fineGame (S : Finset (Fin 3)) : ℝ :=
  1 + (if 0 ∈ S ∧ 2 ∈ S then -2 else 0) + (if 1 ∈ S ∧ 2 ∈ S then 2 else 0)

def group (i : Fin 3) : Bool := if i = 2 then true else false

theorem fine_mixed : mixed ({0, 1} : Finset (Fin 3)) = {{0, 2}, {1, 2}, {0, 1, 2}} := by decide

theorem fine_pair_zero : interaction fineGame {0, 2} = -2 := by
  rw [interaction_pair _ (by decide : (0 : Fin 3) ≠ 2)]; norm_num [fineGame, Fin.ext_iff]

theorem fine_pair_one : interaction fineGame {1, 2} = 2 := by
  rw [interaction_pair _ (by decide : (1 : Fin 3) ≠ 2)]; norm_num [fineGame, Fin.ext_iff]

theorem fine_triple : interaction fineGame {0, 1, 2} = 0 := by
  rw [interaction_insert _ {1, 2} 0 (by decide)]
  simp only [interaction_pair _ (by decide : (1 : Fin 3) ≠ 2)]
  norm_num [fineGame, Fin.ext_iff]

theorem fine_lower : lower fineGame {0, 1} = -1 := by
  rw [lower, fine_mixed, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    fine_pair_zero, fine_pair_one, fine_triple]
  norm_num [fineGame, Fin.ext_iff]

theorem grouped_game_constant : coarse group fineGame = fun _ => 1 := by
  funext S
  simp only [coarse, fineGame, mem_blockPreimage]
  norm_num [group, Fin.ext_iff]
  split_ifs <;> norm_num

theorem group_preimage : blockPreimage group first = ({0, 1} : Finset (Fin 3)) := by decide

theorem grouped_lower : lower (coarse group fineGame) first = 1 := by
  rw [grouped_game_constant, lower, mixed_first, sum_singleton,
    interaction_pair _ (by decide : false ≠ true)]
  norm_num

/-- Two fine cross-boundary coefficients cancel in one whole-block coefficient. -/
theorem grain_improvement_two :
    lower (coarse group fineGame) first - lower fineGame (blockPreimage group first) = 2 := by
  rw [group_preimage, grouped_lower, fine_lower]; norm_num

def toggleSource : Transducer (Bool → Bool) Unit Bool Bool := {
  step := fun x _ i => if i = false then !(x false) else x i
  out := fun x _ => x false
  obs := fun x => x false }

def matchMargin (x y : Bool → Bool) : ℝ := if y false = x false then 1 else -1

theorem match_sufficient (x : Bool → Bool) : Sufficient (matchMargin x) x first 0 := fun y hy => by
  simp [matchMargin, hy false (by simp [first])]

/-- A complete deciding cover is actually passed into the quotient-program theorem. -/
theorem deciding_toggle_program :
    ∃ R : Transducer Bool Unit Bool Bool,
      ∀ x w, toggleSource.fullTrace x w = R.fullTrace (x false) w := by
  have hread : ∀ x y, (0 : ℝ) < matchMargin x y →
      (toggleSource.obs y, toggleSource.out y) = (toggleSource.obs x, toggleSource.out x) := fun x y hp => by
    by_cases h : y false = x false
    · exact Prod.ext h (funext fun _ => h)
    · norm_num [matchMargin, h] at hp
  have hkeep : ∀ x y : Bool → Bool, x false = y false → Agrees first x y := fun _ _ h i hi => by
    have hif : i = false := by simpa [first] using hi
    subst i; exact h.symm
  obtain ⟨R, _, _, _, ht⟩ := deciding_cover_program toggleSource (fun x => x false)
    (fun _ => first) matchMargin (fun _ => 0) match_sufficient hread hkeep
    (fun _ _ h _ => by simp [toggleSource, h])
  exact ⟨R, ht⟩

def revealsSecond : Transducer (Bool × Bool) Unit Bool Bool := {
  step := fun x _ => (x.2, x.2)
  out := fun x _ => x.1
  obs := fun x => x.1 }

theorem present_equal_future_different :
    revealsSecond.obs (false, false) = revealsSecond.obs (false, true) ∧
    revealsSecond.fullTrace (false, false) [()] ≠ revealsSecond.fullTrace (false, true) [()] := by
  decide

/-- A current-observation summary provably cannot represent this complete future. -/
theorem current_summary_cannot_predict_future :
    ¬∃ F : Bool → Bool × List (Bool × Bool),
      ∀ x, revealsSecond.fullTrace x [()] = F x.1 :=
  no_factor_of_witness (fun x : Bool × Bool => x.1) (fun x => revealsSecond.fullTrace x [()])
    (s := (false, false)) (t := (false, true)) rfl present_equal_future_different.2

/-- Independent supports pay twice for the same error; the contracted row cancels exactly. -/
theorem shared_error_cancellation :
    boxSupport ({()} : Finset Unit) (fun _ => (1 : ℝ)) (fun _ => -1) (fun _ => 1) +
      boxSupport {()} (fun _ => (-1 : ℝ)) (fun _ => -1) (fun _ => 1) = -2 ∧
    boxSupport ({()} : Finset Unit) (fun _ => (1 : ℝ) + -1) (fun _ => -1) (fun _ => 1) = 0 := by
  norm_num [boxSupport]

end
end VerificationKernel.Mechanics.Calibration.DecidingCompositionControls

end

section

/-! Mathematical controls, reusing the already accepted finite witnesses. -/

namespace VerificationKernel.Mechanics.Calibration.DecidingCeilingControls
open Finset VerificationKernel.Mechanics.Recovered VerificationKernel.Mechanics.Recovered.Deciding
open VerificationKernel.Mechanics.Recovered.DecidingComposition
open DecidingCompositionControls (fineGame group twoReferences)
noncomputable section

def sourceGame (b : Bool → Bool) (U : Finset Bool) : ℝ :=
  DecidingControls.margin (hybrid U DecidingControls.observed b)

theorem bad_cut_value : cutBound (sourceGame DecidingControls.base) DecidingControls.first = -2 := by
  rw [cutBound, show (univ : Finset Bool) \ DecidingControls.first = {true} by decide]
  norm_num [sourceGame, hybrid, DecidingControls.margin, DecidingControls.first,
    DecidingControls.observed, DecidingControls.base]

/-- The ceiling can fail although the declared original decision predicate is sufficient. -/
theorem sufficient_despite_ceiling :
    Sufficient DecidingControls.margin DecidingControls.observed DecidingControls.first 0 ∧
      cutBound (sourceGame DecidingControls.base) DecidingControls.first = -2 :=
  ⟨DecidingControls.first_sufficient, bad_cut_value⟩

theorem no_regrouping_repairs_bad_reference {κ : Type*} [DecidableEq κ] [Fintype κ]
    (π : Bool → κ) (R : Finset κ) (h : blockPreimage π R = DecidingControls.first) :
    ¬0 < lower (coarse π (sourceGame DecidingControls.base)) R :=
  ceiling_failure π _ R DecidingControls.first 0 h (by rw [bad_cut_value]; norm_num)

theorem no_regrouping_all_references {κ : Type*} [DecidableEq κ] [Fintype κ]
    (π : Bool → κ) (R : Finset κ) (h : blockPreimage π R = DecidingControls.first) :
    ¬∀ μ : Reference (Bool → Bool),
      0 < lower (coarse π (fun U => μ.average (fun b => sourceGame b U))) R :=
  point_ceiling_obstruction π sourceGame R DecidingControls.first 0 h
    ⟨DecidingControls.base, by rw [bad_cut_value]; norm_num⟩

theorem zero_factor_cut :
    lower (coarse (cutMap (∅ : Finset (Fin 0))) (fun _ => (7 : ℝ))) {true} = 7 := by
  rw [cut_lower_eq, cutBound_empty]

def pairedGame (b : Bool) (S : Finset (Fin 3)) : ℝ :=
  if b then 2 - fineGame S else fineGame S

theorem paired_pair_zero (b : Bool) :
    interaction (pairedGame b) {0, 2} = (if b then 2 else -2) := by
  rw [interaction_pair _ (by decide : (0 : Fin 3) ≠ 2)]
  cases b <;> norm_num [pairedGame, fineGame, Fin.ext_iff]

theorem paired_pair_one (b : Bool) :
    interaction (pairedGame b) {1, 2} = (if b then -2 else 2) := by
  rw [interaction_pair _ (by decide : (1 : Fin 3) ≠ 2)]
  cases b <;> norm_num [pairedGame, fineGame, Fin.ext_iff]

theorem paired_triple (b : Bool) : interaction (pairedGame b) {0, 1, 2} = 0 := by
  rw [interaction_insert _ {1, 2} 0 (by decide)]
  simp only [interaction_pair _ (by decide : (1 : Fin 3) ≠ 2)]
  cases b <;> norm_num [pairedGame, fineGame, Fin.ext_iff]

theorem paired_lower (b : Bool) : lower (pairedGame b) {0, 1} = -1 := by
  rw [lower, DecidingCompositionControls.fine_mixed,
    sum_insert (by decide), sum_insert (by decide), sum_singleton,
    paired_pair_zero, paired_pair_one, paired_triple]
  cases b <;> norm_num [pairedGame, fineGame, Fin.ext_iff]

theorem coarse_paired (b : Bool) : coarse group (pairedGame b) = fun _ => 1 := funext fun R => by
  have h : fineGame (blockPreimage group R) = 1 := congrFun DecidingCompositionControls.grouped_game_constant R
  cases b <;> norm_num [pairedGame, coarse, h]

theorem average_paired :
    (fun U => twoReferences.average (fun b => pairedGame b U)) = fun _ => 1 := funext fun _ => by
  simp [Reference.average, DecidingCompositionControls.twoReferences, pairedGame]; ring

theorem paired_point_grain (b : Bool) : grainGain group (pairedGame b) DecidingCompositionControls.first = 2 := by
  rw [grainGain, coarse_paired, DecidingCompositionControls.group_preimage, lower_constant, paired_lower]; norm_num

/-- Each route gains two: averaging first uses it all, grouping first uses it all. -/
theorem two_routes_same_gain :
    referenceGain twoReferences pairedGame {0, 1} = 2 ∧
    grainGain group (fun U => twoReferences.average (fun b => pairedGame b U))
      DecidingCompositionControls.first = 0 ∧
    twoReferences.average (fun b => grainGain group (pairedGame b) DecidingCompositionControls.first) = 2 ∧
    referenceGain twoReferences (fun b => coarse group (pairedGame b)) DecidingCompositionControls.first = 0 :=
  ⟨by rw [referenceGain, average_paired, lower_constant]; simp only [paired_lower, Reference.average_const]; norm_num,
   by rw [grainGain, average_paired]
      change lower (fun _ : Finset Bool => (1 : ℝ)) _ - lower (fun _ : Finset (Fin 3) => (1 : ℝ)) _ = 0
      rw [lower_constant, lower_constant]; norm_num,
   by simp only [paired_point_grain, Reference.average_const],
   by have hc : (fun R => twoReferences.average (fun b => coarse group (pairedGame b) R)) = fun _ => 1 :=
        funext fun _ => by simp only [coarse_paired, Reference.average_const]
      rw [referenceGain, hc, lower_constant]
      simp only [coarse_paired, lower_constant, Reference.average_const]; norm_num⟩

theorem actual_total_gain_two :
    lower (coarse group (fun U => twoReferences.average (fun b => pairedGame b U)))
      DecidingCompositionControls.first -
      twoReferences.average (fun b => lower (pairedGame b) {0, 1}) = 2 := by
  have h := total_reference_grain_gain group twoReferences pairedGame DecidingCompositionControls.first
  rw [DecidingCompositionControls.group_preimage, two_routes_same_gain.1, two_routes_same_gain.2.1] at h
  simpa using h

/-- Adding gains measured separately at the original account would incorrectly report four. -/
theorem naive_double_count_is_four :
    referenceGain twoReferences pairedGame {0, 1} +
      twoReferences.average (fun b => grainGain group (pairedGame b) DecidingCompositionControls.first) = 4 := by
  rw [two_routes_same_gain.1, two_routes_same_gain.2.2.1]; norm_num

def allTrue : Bool → Bool := fun _ => true
def bothMargin (x : Bool → Bool) : ℝ := if x false = true ∧ x true = true then 1 else -1
def bothObservation (x : Bool → Bool) : Bool := x false && x true

theorem both_minimal : MinimalSufficient bothMargin allTrue univ 0 :=
  (minimal_iff_witnesses bothMargin allTrue univ 0).mpr
    ⟨fun y hy => by simp [bothMargin, allTrue, hy false (mem_univ _), hy true (mem_univ _)],
     fun i _ => ⟨fun j => if j = i then false else true,
       fun j hj => by simp [allTrue, (mem_erase.mp hj).1], by simp [allTrue],
       by cases i <;> norm_num [bothMargin]⟩⟩

theorem empty_minimal_for_constant :
    MinimalSufficient (fun _ : Bool → Bool => (1 : ℝ)) allTrue ∅ 0 :=
  (minimal_iff_witnesses _ _ _ _).mpr ⟨fun _ _ => by norm_num, fun _ hi => by simp at hi⟩

theorem both_cannot_read_second_only :
    ¬∃ read : Bool → Bool, ∀ x, bothObservation x = read (x true) :=
  necessity_witness_no_summary bothMargin bothObservation (fun x => x true)
    allTrue univ 0 both_minimal false (mem_univ _)
    (fun y hy => by
      have h : y false = true ∧ y true = true := by simpa [bothObservation, allTrue] using hy
      simp [bothMargin, h])
    (fun _ hy => hy true (by decide))

theorem no_current_bit_program :
    ¬∃ R : Transducer Bool Unit Bool Bool, ∀ s u,
      DecidingCompositionControls.revealsSecond.fullTrace s u = R.fullTrace s.1 u :=
  future_witness_no_program DecidingCompositionControls.revealsSecond Prod.fst
    (x := (false, false)) (y := (false, true)) [()] rfl
    DecidingCompositionControls.present_equal_future_different.2

theorem no_constant_program :
    ¬∃ R : Transducer Unit Unit Bool Bool, ∀ s u,
      DecidingCompositionControls.revealsSecond.fullTrace s u = R.fullTrace () u :=
  future_witness_no_coarser_program DecidingCompositionControls.revealsSecond Prod.fst
    (fun _ => ()) (x := (false, false)) (y := (false, true)) [()] rfl
    DecidingCompositionControls.present_equal_future_different.2

end
end VerificationKernel.Mechanics.Calibration.DecidingCeilingControls

end

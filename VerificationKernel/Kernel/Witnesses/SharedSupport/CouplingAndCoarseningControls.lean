import VerificationKernel.Kernel.Witnesses.SharedSupport.GapAndSlackControls
import VerificationKernel.Kernel.Decisions.AffineProfiles
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Shared Support — CouplingAndCoarseningControls

Exact controls for affine coupling dimension bounds and conditioned coarsening slacks.
-/

section

/-! Exact mathematical controls. The three-field incompatibility is the OWNED
offDiagonal control, shifted by a constant. New checks supply its sharp shared
affine realization and reject a one-dimensional affine realization. -/
namespace VerificationKernel.Mechanics.Calibration.AffineCouplingControls
open Finset VerificationKernel.Mechanics.Recovered
open DecidingComposition.SourceCeiling CoarseningSlack AffineCoupling HierarchySlackControls
noncomputable section

def negative (i x : Fin 3) : ℝ := offDiagonal i x - 1

theorem negative_max (i : Fin 3) : finiteMaximum 0 (negative i) = 0 := by
  obtain ⟨x, hx⟩ := finiteMaximum_attained 0 (offDiagonal i)
  rw [offDiagonal_max] at hx
  exact maximum_from_witness 0 x _ 0
    (fun y => by have h := le_finiteMaximum 0 (offDiagonal i) y; rw [offDiagonal_max] at h; unfold negative; linarith)
    (by unfold negative; linarith)

theorem negative_total (x : Fin 3) : (∑ i, negative i x) = -1 := by
  simp only [negative, sum_sub_distrib, offDiagonal_total]; norm_num

theorem full_loss_one : blockSlack univ negative 0 = 1 := by
  rw [blockSlack_univ]
  unfold groupingSlack
  rw [show (fun x => ∑ i, negative i x) = (fun _ => (-1 : ℝ)) from funext negative_total]
  norm_num [negative_max]

theorem proper_loss_zero (s : Finset (Fin 3)) (hs : s ⊂ univ) : blockSlack s negative 0 = 0 := by
  obtain ⟨x, _, hxs⟩ := Finset.exists_of_ssubset hs
  refine (blockSlack_zero_iff s negative 0).mpr ⟨x, fun i hi => ?_⟩
  have hxi : x ≠ i := fun h => hxs (h.symm ▸ hi)
  rw [negative_max]; simp [negative, offDiagonal, hxi]

def vertex (x : Fin 3) (j : Fin 2) : ℝ :=
  if j = 0 then (if x = 0 then 1 else 0) else (if x = 1 then 1 else 0)

def coordinate (j : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j

def sharpRead (i : Fin 3) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  if i = 0 then -coordinate 0 else
  if i = 1 then -coordinate 1 else coordinate 0 + coordinate 1

def sharpOffset (i : Fin 3) : ℝ := if i = 2 then -1 else 0

theorem sharp_binding (i x : Fin 3) : negative i x = sharpRead i (vertex x) + sharpOffset i := by
  fin_cases i <;> fin_cases x <;>
    norm_num [negative, offDiagonal, vertex, sharpRead, sharpOffset, coordinate, LinearMap.proj_apply,
      Fin.ext_iff]

theorem shared_dimension_two : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp

/-- This consumes the public obstruction theorem, rather than enumerating a new roster. -/
theorem sharp_small_obstruction : ∃ t : Finset (Fin 3), t.card ≤ 3 ∧
    0 < blockSlack t negative 0 ∧ blockSlack t negative 0 ≤ 1 := by
  obtain ⟨t, _, hc, hp, hle⟩ := positive_small_obstruction negative 0 vertex sharpRead sharpOffset
    sharp_binding univ (by rw [full_loss_one]; norm_num)
  exact ⟨t, by simpa using hc, hp, by simpa only [full_loss_one] using hle⟩

/-- Minimal incompatible fields force a dimension lower bound for ALL such
affine realizations, not just the selected vertex coordinates. -/
theorem needs_two_affine_features {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (q : Fin 3 → V) (read : Fin 3 → V →ₗ[ℝ] ℝ)
    (offset : Fin 3 → ℝ) (binding : ∀ i x, negative i x = read i (q x) + offset i) :
    2 ≤ Module.finrank ℝ V := by
  have h := minimal_obstruction_card negative 0 q read offset binding univ
    (by rw [full_loss_one]; norm_num) proper_loss_zero
  rw [show (univ : Finset (Fin 3)).card = 3 by decide] at h; omega

def nonlinearRead (i : Fin 3) (z : ℝ) : ℝ := if z = (i.val : ℝ) then -1 else 0

theorem scalar_nonlinear_binding (i x : Fin 3) : negative i x = nonlinearRead i (x.val : ℝ) := by
  fin_cases i <;> fin_cases x <;> norm_num [negative, offDiagonal, nonlinearRead]

theorem no_scalar_affine_binding : ¬∃ (q : Fin 3 → ℝ) (read : Fin 3 → ℝ →ₗ[ℝ] ℝ)
    (offset : Fin 3 → ℝ), ∀ i x, negative i x = read i (q x) + offset i := by
  rintro ⟨q, read, offset, h⟩
  have hd := needs_two_affine_features q read offset h
  norm_num at hd

def bit (x : Bool) : ℝ := if x then 1 else 0

theorem convex_half_present : (1 / 2 : ℝ) ∈ convexHull ℝ (Set.range bit) := by
  have h := (convex_convexHull ℝ (Set.range bit))
    (subset_convexHull ℝ _ ⟨false, rfl⟩) (subset_convexHull ℝ _ ⟨true, rfl⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simpa [bit, smul_eq_mul] using h

theorem hull_threshold_feasible : ∃ z ∈ convexHull ℝ (Set.range bit),
    (1 / 3 : ℝ) ≤ z ∧ z ≤ 2 / 3 := ⟨1 / 2, convex_half_present, by norm_num, by norm_num⟩

theorem original_threshold_infeasible : ¬∃ x, (1 / 3 : ℝ) ≤ bit x ∧ bit x ≤ 2 / 3 := by
  rintro ⟨x, h⟩; cases x <;> norm_num [bit] at h

end
end VerificationKernel.Mechanics.Calibration.AffineCouplingControls

end

section

/-! Exact controls reuse the parent's paid mathematical witnesses.
No empirical source run or broader source admission is represented here. -/
namespace VerificationKernel.Mechanics.Calibration.ConditionedCoarseningControls
open Finset VerificationKernel.Mechanics.Recovered
open Deciding DecidingComposition DecidingComposition.SourceCeiling
open CouplingHierarchy CoarseningSlack ConditionedSupport ConditionedDecision
open HierarchySlackControls
noncomputable section

theorem every_pair_zero (g h : Fin 3) : blockSlack {g, h} offDiagonal 0 = 0 := by
  obtain ⟨x, hg, hh⟩ := pairwise_maximizers g h
  refine (blockSlack_zero_iff _ offDiagonal 0).mpr ⟨x, fun j hj => ?_⟩
  rcases mem_insert.mp hj with rfl | he
  · exact hg
  · exact mem_singleton.mp he ▸ hh

theorem triple_gain_one : blockSlack univ offDiagonal 0 = 1 := by
  rw [blockSlack_expansion]; exact pairwise_but_grouping_loss_one

def pairMap (g : Fin 3) : Bool := if g = 2 then true else false

theorem first_merge_zero :
    (∑ g, finiteMaximum 0 (offDiagonal g)) - groupingBudget pairMap offDiagonal 0 = 0 := by
  refine (merge_gain_zero_iff pairMap offDiagonal 0).mpr fun h => ?_
  cases h
  · exact ⟨2, fun g hg => by fin_cases g <;> norm_num [blockPreimage, pairMap, offDiagonal_max, offDiagonal, Fin.ext_iff] at *⟩
  · exact ⟨0, fun g hg => by fin_cases g <;> norm_num [blockPreimage, pairMap, offDiagonal_max, offDiagonal, Fin.ext_iff] at *⟩

theorem subsequent_merge_gains_one :
    groupingBudget pairMap offDiagonal 0 - groupingBudget (fun _ : Fin 3 => ()) offDiagonal 0 = 1 := by
  rw [groupingBudget_one]
  have h1 := first_merge_zero
  have h2 := pairwise_but_grouping_loss_one
  unfold groupingSlack at h2; linarith

def singletonRegions (x : Bool) : Set Bool := {x}
def singletonBase (x : Bool) : singletonRegions x := ⟨x, by simp [singletonRegions]⟩

theorem singleton_budget_two : conditionedBudget singletonRegions singletonBase antiFields false = 2 := by
  change conditionedBudget (fun x : Bool => ({x} : Set Bool)) (fun x => ⟨x, by simp⟩) antiFields false = 2
  rw [singleton_regions_exact, anti_total_max]

theorem retaining_region_saves_one :
    (∑ g, finiteMaximum false (antiFields g)) -
      conditionedBudget singletonRegions singletonBase antiFields false = 1 := by
  rw [singleton_budget_two]; norm_num [anti_max, Fintype.sum_bool]

def fullRegions (_ : Unit) : Set Bool := Set.univ
def fullBase (_ : Unit) : fullRegions () := ⟨false, Set.mem_univ _⟩

theorem univMaximum_control (f : Bool → ℝ) :
    regionMaximum Set.univ (⟨false, Set.mem_univ _⟩ : (Set.univ : Set Bool)) f =
      finiteMaximum false f :=
  le_antisymm (regionMaximum_le_global Set.univ _ false f)
    ((finiteMaximum_le_iff false f _).mpr fun x => le_regionMaximum Set.univ _ f x (Set.mem_univ x))

theorem full_region_budget_three : conditionedBudget fullRegions fullBase antiFields () = 3 := by
  simp only [conditionedBudget, regionProfile, fullRegions, fullBase, univMaximum_control, anti_max]
  norm_num [Fintype.sum_bool]

theorem common_region_but_within_loss :
    ((∑ g, finiteMaximum false (antiFields g)) -
      conditionedBudget fullRegions fullBase antiFields () = 0) ∧
      withinRegionSlack (fullRegions ()) (fullBase ()) antiFields = 1 :=
  ⟨by rw [full_region_budget_three]; norm_num [anti_max, Fintype.sum_bool],
   by rw [withinRegionSlack_expansion]
      simp only [fullRegions, fullBase, univMaximum_control, anti_max, anti_total_max]
      norm_num [Fintype.sum_bool]⟩

def missingRegion (_ : Unit) : Set Bool := {false}
def missingBase (_ : Unit) : missingRegion () := ⟨false, by simp [missingRegion]⟩

theorem incomplete_cover_changes_max :
    finiteMaximum false bit = 1 ∧
      finiteMaximum () (fun k => regionMaximum (missingRegion k) (missingBase k) bit) = 0 ∧
      ¬(∀ x : Bool, ∃ k, x ∈ missingRegion k) := by
  refine ⟨maximum_from_witness false true _ _ (fun x => by cases x <;> norm_num [bit]) (by norm_num [bit]),
    ?_, fun h => by obtain ⟨k, hk⟩ := h true; simp [missingRegion] at hk⟩
  have hr (k : Unit) : regionMaximum (missingRegion k) (missingBase k) bit = 0 := by
    simpa only [missingRegion, bit, Bool.false_eq_true, if_false] using
      regionMaximum_singleton false (missingBase k) bit
  simp only [hr, finiteMaximum_const]

def choiceRegion (k : Bool) : Set (Bool → Bool) := {b | b false = k}
def choiceScore (b : Bool → Bool) (r : Bool) : ℝ := if r = b false then 3 else 0
def choiceMargin (k r : Bool) (b : Bool → Bool) : ℝ := choiceScore b k - choiceScore b r

theorem choice_modulation (k r : Bool) (b : Bool → Bool) :
    contextModulation (choiceMargin k r) (fun _ => false) {false} b = 0 := by
  simp [contextModulation, sourceDrop, localDrop, choiceMargin, choiceScore, hybrid]

theorem choice_assembly (k r : Bool) (b : Bool → Bool) :
    anchoredAssembly (choiceMargin k r) (fun _ => false) {false} b = choiceMargin k r b := by
  simp [anchoredAssembly, assembleSlices, choiceMargin, choiceScore, hybrid]

theorem choice_group_zero (k r : Bool) (b : Bool → Bool) (g : Unit) :
    groupFields fullLeaf (choiceMargin k r) (fun _ => false) {false} (fun _ => ()) g b = 0 := by
  cases g
  simpa only [Fintype.sum_unique, choice_modulation] using
    groupFields_total fullLeaf (choiceMargin k r) (fun _ => false) b {false} (fun _ => ())

/-- The selected label changes with the original source coordinate. Complete
region certificates share that source and the actual zero arithmetic contact. -/
theorem guarded_complete_native (b : Bool → Bool) :
    ∃! w, ∀ r, r ≠ w → choiceScore b r < choiceScore b w := by
  apply covered_hierarchy_decision fullLeaf choiceRegion b ⟨b false, rfl⟩
    choiceMargin (fun _ _ => false) {false} (fun _ => ()) (fun _ _ _ => 0)
    (univ : Finset Unit) id (choiceScore b) (fun _ _ _ => 1)
    (fun _ => 0) (fun _ _ => -(1 / 4)) (fun _ _ => 1 / 4)
  · intro _ _ _ _; simp [choiceMargin]
  · intro _ _ _ _ _ _; rw [choice_group_zero]
  · intro _ _ _ _ _ _ _; norm_num
  · intro _ _ _ _ _ _ _; norm_num
  · intro k hk r hr
    change b false = k at hk
    rw [choice_assembly]; simp only [choiceMargin, choiceScore]
    cases k <;> cases r <;> solve | exact (hr rfl).elim | norm_num [hk, boxSupport]

theorem wrong_region_refused :
    (fun _ : Bool => false) ∉ choiceRegion true ∧
      ¬(∀ r, r ≠ true → choiceScore (fun _ => false) r < choiceScore (fun _ => false) true) :=
  ⟨by simp [choiceRegion], fun h => by have hf := h false (by decide); norm_num [choiceScore] at hf⟩

theorem tie_has_no_strict_winner : ¬∃ w : Bool, ∀ r, r ≠ w → (0 : ℝ) < 0 := by
  rintro ⟨w, hw⟩; cases w
  · exact lt_irrefl _ (hw true (by decide))
  · exact lt_irrefl _ (hw false (by decide))

end
end VerificationKernel.Mechanics.Calibration.ConditionedCoarseningControls

end

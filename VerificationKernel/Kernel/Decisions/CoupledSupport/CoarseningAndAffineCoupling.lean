import VerificationKernel.Kernel.Decisions.AffineProfiles
import VerificationKernel.Kernel.Decisions.Coupling
import VerificationKernel.Kernel.Source.CompleteRecords
import Mathlib.Data.Fintype.BigOperators

/-! Exact coarsening slack from merging contribution groups and affine coupling obstructions. -/

section

/-! Exact, source-shared gains from merging contribution groups. -/
namespace VerificationKernel.Mechanics.Recovered.CoarseningSlack
open Finset Deciding DecidingComposition DecidingComposition.SourceCeiling
noncomputable section
variable {G X : Type*} [Fintype X]

def blockSlack (s : Finset G) (fields : G → X → ℝ) (base : X) : ℝ :=
  groupingSlack (fun g : s => fields g) base

theorem blockSlack_expansion (s : Finset G) (fields : G → X → ℝ) (base : X) :
    blockSlack s fields base =
      (∑ g ∈ s, finiteMaximum base (fields g)) -
        finiteMaximum base (fun x => ∑ g ∈ s, fields g x) := by
  unfold blockSlack groupingSlack
  rw [show (fun x => ∑ g : s, fields g x) = (fun x => ∑ g ∈ s, fields g x) from
    funext fun x => sum_coe_sort s (fun g => fields g x)]
  exact congrArg (· - _) (sum_coe_sort s (fun g => finiteMaximum base (fields g)))

theorem blockSlack_nonneg (s : Finset G) (fields : G → X → ℝ) (base : X) :
    0 ≤ blockSlack s fields base :=
  groupingSlack_nonneg (fun g : s => fields g) base

theorem blockSlack_zero_iff (s : Finset G) (fields : G → X → ℝ) (base : X) :
    blockSlack s fields base = 0 ↔
      ∃ x, ∀ g ∈ s, fields g x = finiteMaximum base (fields g) := by
  rw [blockSlack, common_maximizer_iff]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, fun g hg => hx ⟨g, hg⟩⟩, fun ⟨x, hx⟩ => ⟨x, fun g => hx g g.property⟩⟩

@[simp] theorem blockSlack_empty (fields : G → X → ℝ) (base : X) :
    blockSlack ∅ fields base = 0 := by
  simp [blockSlack_expansion]

variable [Fintype G] {H : Type*} [DecidableEq H] [Fintype H]

theorem exact_merge_gain (ρ : G → H) (fields : G → X → ℝ) (base : X) :
    (∑ g, finiteMaximum base (fields g)) - groupingBudget ρ fields base =
      ∑ h, blockSlack (blockPreimage ρ {h}) fields base := by
  have ht : (∑ h, ∑ g ∈ blockPreimage ρ {h}, finiteMaximum base (fields g)) =
      ∑ g, finiteMaximum base (fields g) := by
    simpa only [groupedField] using
      groupedField_total ρ (fun g (_ : X) => finiteMaximum base (fields g)) base
  simp only [blockSlack_expansion, sum_sub_distrib, ht, groupingBudget]
  rfl

theorem merge_gain_nonneg (ρ : G → H) (fields : G → X → ℝ) (base : X) :
    0 ≤ (∑ g, finiteMaximum base (fields g)) - groupingBudget ρ fields base := by
  rw [exact_merge_gain]
  exact sum_nonneg (fun h _ => blockSlack_nonneg _ fields base)

/-- Each new block may have its own maximizer. A single maximizer across
different blocks is not required for this intermediate merge to be sharp. -/
theorem merge_gain_zero_iff (ρ : G → H) (fields : G → X → ℝ) (base : X) :
    (∑ g, finiteMaximum base (fields g)) - groupingBudget ρ fields base = 0 ↔
      ∀ h, ∃ x, ∀ g ∈ blockPreimage ρ {h}, fields g x = finiteMaximum base (fields g) := by
  rw [exact_merge_gain]
  rw [sum_eq_zero_iff_of_nonneg (fun h _ => blockSlack_nonneg (blockPreimage ρ {h}) fields base)]
  simp only [mem_univ, true_implies, blockSlack_zero_iff]

variable [DecidableEq G]

theorem groupingBudget_comp {K : Type*} [Fintype K] (π : K → G) (ρ : G → H)
    (fields : K → X → ℝ) (base : X) :
    groupingBudget (ρ ∘ π) fields base = groupingBudget ρ (groupedField π fields) base := by
  unfold groupingBudget
  apply sum_congr rfl
  intro h _
  congr 1
  funext x
  exact groupedField_comp π ρ fields h x

theorem exact_coarsening_gain {K : Type*} [Fintype K] (π : K → G) (ρ : G → H)
    (fields : K → X → ℝ) (base : X) :
    groupingBudget π fields base - groupingBudget (ρ ∘ π) fields base =
      ∑ h, blockSlack (blockPreimage ρ {h}) (groupedField π fields) base := by
  rw [groupingBudget_comp]
  exact exact_merge_gain ρ (groupedField π fields) base

theorem coarsening_gain_zero_iff {K : Type*} [Fintype K] (π : K → G) (ρ : G → H)
    (fields : K → X → ℝ) (base : X) :
    groupingBudget π fields base - groupingBudget (ρ ∘ π) fields base = 0 ↔
      ∀ h, ∃ x, ∀ g ∈ blockPreimage ρ {h},
        groupedField π fields g x = finiteMaximum base (groupedField π fields g) := by
  rw [groupingBudget_comp]
  exact merge_gain_zero_iff ρ (groupedField π fields) base

theorem two_step_exact_gain {K Q : Type*} [Fintype K] [DecidableEq Q] [Fintype Q]
    (π : K → G) (ρ : G → H) (σ : H → Q) (fields : K → X → ℝ) (base : X) :
    (∑ h, blockSlack (blockPreimage ρ {h}) (groupedField π fields) base) +
      (∑ q, blockSlack (blockPreimage σ {q}) (groupedField (ρ ∘ π) fields) base) =
      groupingBudget π fields base - groupingBudget (σ ∘ (ρ ∘ π)) fields base := by
  rw [← exact_coarsening_gain, ← exact_coarsening_gain]
  ring

end
end VerificationKernel.Mechanics.Recovered.CoarseningSlack

end

section

/-! The owned groupingSlack, restricted to a subfamily, inherits a small
original-source obstruction from a proved shared affine realization. -/
namespace VerificationKernel.Mechanics.Recovered.AffineCoupling
open Finset DecidingComposition.SourceCeiling CoarseningSlack
noncomputable section
variable {I X : Type*} [Fintype X]

theorem blockSlack_deficit (s : Finset I) (fields : I → X → ℝ) (base : X) :
    blockSlack s fields base =
      finiteMinimum base (fun x => ∑ i ∈ s, (finiteMaximum base (fields i) - fields i x)) := by
  rw [blockSlack, groupingSlack_eq_minimum_deficit]
  congr 1
  funext x
  exact sum_coe_sort s (fun i => finiteMaximum base (fields i) - fields i x)

theorem blockSlack_mono (fields : I → X → ℝ) (base : X) {s t : Finset I} (hst : s ⊆ t) :
    blockSlack s fields base ≤ blockSlack t fields base := by
  rw [blockSlack_deficit, blockSlack_deficit]
  obtain ⟨x, hx⟩ := finiteMinimum_attained base
    (fun x => ∑ i ∈ t, (finiteMaximum base (fields i) - fields i x))
  calc
    _ ≤ ∑ i ∈ s, (finiteMaximum base (fields i) - fields i x) := finiteMinimum_le base _ x
    _ ≤ ∑ i ∈ t, (finiteMaximum base (fields i) - fields i x) :=
      sum_le_sum_of_subset_of_nonneg hst (fun i _ _ => sub_nonneg.mpr (le_finiteMaximum base (fields i) x))
    _ = _ := hx.symm

theorem blockSlack_univ [Fintype I] (fields : I → X → ℝ) (base : X) :
    blockSlack univ fields base = groupingSlack fields base := by
  unfold blockSlack groupingSlack
  have hm : (∑ i : (univ : Finset I), finiteMaximum base (fields i.val)) =
      ∑ i, finiteMaximum base (fields i) := sum_coe_sort (univ : Finset I) (fun i => finiteMaximum base (fields i))
  have hs : (fun x => ∑ i : (univ : Finset I), fields i.val x) =
      (fun x => ∑ i, fields i x) := funext (fun x => sum_coe_sort (univ : Finset I) (fun i => fields i x))
  rw [hm, hs]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Constant offsets are retained; they cancel only in the maximizing equality. -/
theorem affine_common_iff (fields : I → X → ℝ) (base : X) (q : X → V)
    (read : I → V →ₗ[ℝ] ℝ) (offset : I → ℝ)
    (binding : ∀ i x, fields i x = read i (q x) + offset i) (s : Finset I) :
    SourceFaces.Common q read (fun i => finiteMaximum base (fields i) - offset i) s ↔
      ∃ x, ∀ i ∈ s, fields i x = finiteMaximum base (fields i) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun i hi => ?_⟩
    rw [binding, hx i hi]
    ring
  · rintro ⟨x, hx⟩
    refine ⟨x, fun i hi => ?_⟩
    have h := hx i hi
    rw [binding] at h
    linarith

variable [FiniteDimensional ℝ V]

/-- Applicable only with one shared, source-derived affine feature binding. -/
theorem loss_zero_iff_small (fields : I → X → ℝ) (base : X) (q : X → V)
    (read : I → V →ₗ[ℝ] ℝ) (offset : I → ℝ)
    (binding : ∀ i x, fields i x = read i (q x) + offset i) (s : Finset I) :
    blockSlack s fields base = 0 ↔
      ∀ t ⊆ s, t.card ≤ Module.finrank ℝ V + 1 → blockSlack t fields base = 0 := by
  have hbound : ∀ x i, i ∈ s → read i (q x) ≤ finiteMaximum base (fields i) - offset i := by
    intro x i _
    have h := le_finiteMaximum base (fields i) x
    rw [binding] at h
    linarith
  have h := SourceFaces.common_iff_small q read
    (fun i => finiteMaximum base (fields i) - offset i) s base hbound
  simpa only [affine_common_iff fields base q read offset binding, ← blockSlack_zero_iff] using h

theorem positive_small_obstruction (fields : I → X → ℝ) (base : X) (q : X → V)
    (read : I → V →ₗ[ℝ] ℝ) (offset : I → ℝ)
    (binding : ∀ i x, fields i x = read i (q x) + offset i) (s : Finset I)
    (positive : 0 < blockSlack s fields base) :
    ∃ t ⊆ s, t.card ≤ Module.finrank ℝ V + 1 ∧
      0 < blockSlack t fields base ∧ blockSlack t fields base ≤ blockSlack s fields base := by
  classical
  have hn : ¬(∀ t ⊆ s, t.card ≤ Module.finrank ℝ V + 1 → blockSlack t fields base = 0) := by
    intro h
    have hz := (loss_zero_iff_small fields base q read offset binding s).mpr h
    linarith
  push Not at hn
  obtain ⟨t, hts, hc, hnz⟩ := hn
  exact ⟨t, hts, hc, lt_of_le_of_ne (blockSlack_nonneg t fields base) (Ne.symm hnz),
    blockSlack_mono fields base hts⟩

/-- A lower bound on affine contribution realization, not behavioral memory. -/
theorem minimal_obstruction_card (fields : I → X → ℝ) (base : X) (q : X → V)
    (read : I → V →ₗ[ℝ] ℝ) (offset : I → ℝ)
    (binding : ∀ i x, fields i x = read i (q x) + offset i) (s : Finset I)
    (positive : 0 < blockSlack s fields base)
    (proper_zero : ∀ t ⊂ s, blockSlack t fields base = 0) :
    s.card ≤ Module.finrank ℝ V + 1 := by
  obtain ⟨t, hts, hc, hp, _⟩ := positive_small_obstruction fields base q read offset binding s positive
  by_cases h : t = s
  · simpa only [h] using hc
  · have hz := proper_zero t (Finset.ssubset_iff_subset_ne.mpr ⟨hts, h⟩)
    linarith

end
end VerificationKernel.Mechanics.Recovered.AffineCoupling

end

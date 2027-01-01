import VerificationKernel.Kernel.Decisions.Grain
import VerificationKernel.Kernel.Algebra.Extrema
import Mathlib.Data.Fintype.BigOperators

/-!
# Coupling

Reconstruct the joint field from anchored contributions and aggregate them on a hierarchy of partitions.
-/

section

/-! Pointwise common-source modulation, exact functional reconstruction and
composition before extrema. The scalar gap is not an additive contract. -/
namespace VerificationKernel.Mechanics.Recovered.DecidingComposition.SourceCeiling
open Finset Deciding
noncomputable section

theorem finiteMaximum_sub_const {B : Type*} [Fintype B] (b : B) (p : B → ℝ) (k : ℝ) :
    finiteMaximum b (fun y => p y - k) = finiteMaximum b p - k := by
  apply le_antisymm
  · apply (finiteMaximum_le_iff b _ _).mpr
    intro y
    exact sub_le_sub_right (le_finiteMaximum b p y) k
  · obtain ⟨y, hy⟩ := finiteMaximum_attained b p
    have h := le_finiteMaximum b (fun y => p y - k) y
    rwa [← hy] at h

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : ι → Type*}

def contextModulation (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι)
    (b : ∀ i, A i) : ℝ := sourceDrop f c S b - localDrop f c S b

theorem modulation_at_original (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    contextModulation f c S c = 0 := by
  simp [contextModulation, sourceDrop, localDrop]

/-- Executes the supplied slice functions and constant, without selecting a source witness. -/
def assembleSlices {B : Type*} (left right : B → ℝ) (anchor : ℝ) (b : B) : ℝ :=
  left b + right b - anchor

theorem rectangular_iff_zero_modulation (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    (∀ b, f c + f b = f (hybrid S c b) + f (hybrid (univ \ S) c b)) ↔
      ∀ b, contextModulation f c S b = 0 := by
  constructor
  · intro h b
    unfold contextModulation sourceDrop localDrop
    linarith [h b]
  · intro h b
    have hb := h b
    unfold contextModulation sourceDrop localDrop at hb
    linarith

theorem zero_modulation_iff_assembly (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    (∀ b, contextModulation f c S b = 0) ↔
      f = assembleSlices (fun b => f (hybrid (univ \ S) c b))
        (fun b => f (hybrid S c b)) (f c) := by
  constructor
  · intro h
    funext b
    have hb := h b
    unfold contextModulation sourceDrop localDrop at hb
    unfold assembleSlices
    linarith
  · intro h b
    have hb := congrFun h b
    change f b = f (hybrid (univ \ S) c b) + f (hybrid S c b) - f c at hb
    unfold contextModulation sourceDrop localDrop
    linarith

theorem left_slice_agrees (f : (∀ i, A i) → ℝ) (c b b' : ∀ i, A i) (S : Finset ι)
    (h : Agrees S b b') : f (hybrid (univ \ S) c b) = f (hybrid (univ \ S) c b') := by
  congr 1
  funext i
  by_cases hi : i ∈ S
  · simp [hybrid, hi, h i hi]
  · simp [hybrid, hi]

theorem right_slice_agrees (f : (∀ i, A i) → ℝ) (c b b' : ∀ i, A i) (S : Finset ι)
    (h : Agrees (univ \ S) b b') : f (hybrid S c b) = f (hybrid S c b') := by
  congr 1
  funext i
  by_cases hi : i ∈ S
  · simp [hybrid, hi]
  · have ht : i ∈ univ \ S := by simp [hi]
    simp [hybrid, hi, h i ht]

theorem modulation_sum {K : Type*} (t : Finset K) (fs : K → (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) :
    contextModulation (fun x => ∑ j ∈ t, fs j x) c S b =
      ∑ j ∈ t, contextModulation (fs j) c S b := by
  simp only [contextModulation, sourceDrop, localDrop, Finset.sum_sub_distrib]

theorem modulation_add (f g : (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι) :
    contextModulation (fun x => f x + g x) c S b =
      contextModulation f c S b + contextModulation g c S b := by
  unfold contextModulation sourceDrop localDrop
  ring

variable [∀ i, Fintype (A i)]

def completionHeadroom (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι)
    (b : ∀ i, A i) : ℝ := f (hybrid S c b) - completionMinimum f c S

theorem headroom_nonneg (f : (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι) :
    0 ≤ completionHeadroom f c S b :=
  sub_nonneg.mpr (finiteMinimum_le c (fun x => f (hybrid S c x)) b)

theorem modulation_sub_headroom (f : (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι) :
    contextModulation f c S b - completionHeadroom f c S b =
      sourceDrop f c S b - (f c - completionMinimum f c S) := by
  unfold contextModulation localDrop completionHeadroom
  ring

theorem gap_eq_max_modulation_excess (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    certificateGap f c S = finiteMaximum c
      (fun b => contextModulation f c S b - completionHeadroom f c S b) := by
  have hfun : (fun b => contextModulation f c S b - completionHeadroom f c S b) =
      (fun b => sourceDrop f c S b - (f c - completionMinimum f c S)) := by
    funext b
    exact modulation_sub_headroom f c b S
  rw [hfun, finiteMaximum_sub_const]
  exact certificateGap_eq f c S

theorem gap_zero_iff_modulation_le_headroom (f : (∀ i, A i) → ℝ)
    (c : ∀ i, A i) (S : Finset ι) :
    certificateGap f c S = 0 ↔
      ∀ b, contextModulation f c S b ≤ completionHeadroom f c S b := by
  constructor
  · intro h b
    have hb := le_finiteMaximum c
      (fun b => contextModulation f c S b - completionHeadroom f c S b) b
    rw [← gap_eq_max_modulation_excess, h] at hb
    linarith
  · intro h
    apply le_antisymm _ (certificateGap_nonneg f c S)
    rw [gap_eq_max_modulation_excess]
    exact (finiteMaximum_le_iff c _ 0).mpr (fun b => sub_nonpos.mpr (h b))

theorem positive_gap_has_rectangle (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι)
    (hg : 0 < certificateGap f c S) :
    ∃ b, certificateGap f c S = contextModulation f c S b - completionHeadroom f c S b ∧
      completionHeadroom f c S b < contextModulation f c S b ∧
      0 < contextModulation f c S b := by
  obtain ⟨b, hb⟩ := finiteMaximum_attained c
    (fun b => contextModulation f c S b - completionHeadroom f c S b)
  have he := (gap_eq_max_modulation_excess f c S).trans hb
  have hn := headroom_nonneg f c b S
  refine ⟨b, he, ?_, ?_⟩ <;> linarith

theorem gap_le_of_modulation_bound (f : (∀ i, A i) → ℝ)
    (c : ∀ i, A i) (S : Finset ι) (ε : ℝ)
    (h : ∀ b, contextModulation f c S b ≤ ε) : certificateGap f c S ≤ ε := by
  apply certificateGap_le_of_modulation f c S ε
  intro b
  have hb := h b
  unfold contextModulation at hb
  linarith

theorem all_reference_of_margin_reserve (f : (∀ i, A i) → ℝ)
    (c : ∀ i, A i) (S : Finset ι) (r ε : ℝ)
    (h : ∀ b, contextModulation f c S b ≤ ε) (hm : r + ε < completionMinimum f c S) :
    ∀ μ : Reference (∀ i, A i), r < cutBound (owned μ f c) S := by
  intro μ
  have hg := gap_le_of_modulation_bound f c S ε h
  have hc := uniformCut_le_reference f c S μ
  unfold certificateGap at hg
  linarith

/-- First retain every signed contribution at the same original assignment. -/
theorem gap_sum_le_joint_modulation {K : Type*} (t : Finset K)
    (fs : K → (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    certificateGap (fun x => ∑ j ∈ t, fs j x) c S ≤
      finiteMaximum c (fun b => ∑ j ∈ t, contextModulation (fs j) c S b) := by
  apply gap_le_of_modulation_bound
  intro b
  rw [modulation_sum]
  exact le_finiteMaximum c (fun b => ∑ j ∈ t, contextModulation (fs j) c S b) b

theorem gap_sum_le_collective_bound {K : Type*} (t : Finset K)
    (fs : K → (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) (E : ℝ)
    (h : ∀ b, (∑ j ∈ t, contextModulation (fs j) c S b) ≤ E) :
    certificateGap (fun x => ∑ j ∈ t, fs j x) c S ≤ E :=
  (gap_sum_le_joint_modulation t fs c S).trans ((finiteMaximum_le_iff c _ E).mpr h)

/-- Separate component extrema are an additional relaxation after the joint field. -/
theorem joint_modulation_le_separate {K : Type*} (t : Finset K)
    (fs : K → (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    finiteMaximum c (fun b => ∑ j ∈ t, contextModulation (fs j) c S b) ≤
      ∑ j ∈ t, finiteMaximum c (contextModulation (fs j) c S) := by
  apply (finiteMaximum_le_iff c _ _).mpr
  intro b
  exact Finset.sum_le_sum (fun j _ => le_finiteMaximum c _ b)

theorem gap_sum_le_component_budgets {K : Type*} (t : Finset K)
    (fs : K → (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) (ε : K → ℝ)
    (h : ∀ j ∈ t, ∀ b, contextModulation (fs j) c S b ≤ ε j) :
    certificateGap (fun x => ∑ j ∈ t, fs j x) c S ≤ ∑ j ∈ t, ε j := by
  apply gap_sum_le_collective_bound
  intro b
  exact Finset.sum_le_sum (fun j hj => h j hj b)

theorem gap_sum_zero_of_zero_modulation {K : Type*} (t : Finset K)
    (fs : K → (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι)
    (h : ∀ j ∈ t, ∀ b, contextModulation (fs j) c S b = 0) :
    certificateGap (fun x => ∑ j ∈ t, fs j x) c S = 0 := by
  apply le_antisymm _ (certificateGap_nonneg _ c S)
  apply gap_sum_le_collective_bound
  intro b
  have hz : (∑ j ∈ t, contextModulation (fs j) c S b) = 0 :=
    Finset.sum_eq_zero (fun j hj => h j hj b)
  exact hz.le

end
end VerificationKernel.Mechanics.Recovered.DecidingComposition.SourceCeiling

end

section

/-! Complete anchored coupling: exact reconstruction, uniqueness and expansion
into the owned coarse/fine interaction account. No finite value domain is required. -/
namespace VerificationKernel.Mechanics.Recovered.DecidingComposition.SourceCeiling
open Finset Deciding
noncomputable section
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : ι → Type*}

/-- Uses the owned slice assembler; coupling has not been omitted from the source law. -/
def anchoredAssembly (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι)
    (b : ∀ i, A i) : ℝ :=
  assembleSlices (fun x => f (hybrid (univ \ S) c x))
    (fun x => f (hybrid S c x)) (f c) b

theorem exact_coupling_decomposition (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) :
    f b = anchoredAssembly f c S b - contextModulation f c S b := by
  unfold anchoredAssembly assembleSlices contextModulation sourceDrop localDrop
  ring

theorem normalized_coupling_decomposition (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) :
    f b = f c + (f (hybrid (univ \ S) c b) - f c) +
      (f (hybrid S c b) - f c) + (-contextModulation f c S b) := by
  have h := exact_coupling_decomposition f c b S
  unfold anchoredAssembly assembleSlices at h
  linarith

theorem modulation_on_retained_slice (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) :
    contextModulation f c S (hybrid S c b) = 0 := by
  have hid := hybrid_eq_of_agrees S c (hybrid S c b) (hybrid_agrees S c b)
  simp only [contextModulation, sourceDrop, localDrop, restore_complement, hid]
  ring

theorem modulation_on_complement_slice (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) :
    contextModulation f c S (hybrid (univ \ S) c b) = 0 := by
  have hid := hybrid_eq_of_agrees (univ \ S) c (hybrid (univ \ S) c b)
    (hybrid_agrees (univ \ S) c b)
  have hc : hybrid S c (hybrid (univ \ S) c b) = c := by
    funext i
    by_cases hi : i ∈ S <;> simp [hybrid, hi]
  simp only [contextModulation, sourceDrop, localDrop, hid, hc]
  ring

/-- Uniqueness is relative to the fixed anchor and cut, with both side laws
and both zero-on-slice conditions explicit. -/
theorem normalized_decomposition_unique (f : (∀ i, A i) → ℝ)
    (c : ∀ i, A i) (S : Finset ι) (left right coupling : (∀ i, A i) → ℝ)
    (hleft : ∀ x y, Agrees S x y → left x = left y)
    (hright : ∀ x y, Agrees (univ \ S) x y → right x = right y)
    (hl0 : left c = 0) (hr0 : right c = 0)
    (hkS : ∀ b, coupling (hybrid S c b) = 0)
    (hkT : ∀ b, coupling (hybrid (univ \ S) c b) = 0)
    (hexpand : ∀ b, f b = f c + left b + right b + coupling b) :
    left = (fun b => f (hybrid (univ \ S) c b) - f c) ∧
    right = (fun b => f (hybrid S c b) - f c) ∧
    coupling = (fun b => -contextModulation f c S b) := by
  have hL : ∀ b, left b = f (hybrid (univ \ S) c b) - f c := by
    intro b
    have hb := hexpand (hybrid (univ \ S) c b)
    have hl := hleft b (hybrid (univ \ S) c b) (by
      intro i hi
      simp [hybrid, hi])
    have hr := hright c (hybrid (univ \ S) c b) (hybrid_agrees (univ \ S) c b)
    rw [hkT b] at hb
    linarith
  have hR : ∀ b, right b = f (hybrid S c b) - f c := by
    intro b
    have hb := hexpand (hybrid S c b)
    have hl := hleft c (hybrid S c b) (hybrid_agrees S c b)
    have hr := hright b (hybrid S c b) (by
      intro i hi
      have hn : i ∉ S := (mem_sdiff.mp hi).2
      simp [hybrid, hn])
    rw [hkS b] at hb
    linarith
  refine ⟨funext hL, funext hR, ?_⟩
  funext b
  have h := hexpand b
  rw [hL b, hR b] at h
  unfold contextModulation sourceDrop localDrop
  linarith

/-- The retained coupling is exactly the mixed coefficient of the existing cut account. -/
theorem coupling_eq_cut_interaction (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) :
    -contextModulation f c S b =
      interaction (coarse (cutMap S) (account f c b)) {true, false} := by
  rw [interaction_pair _ (by decide : true ≠ false)]
  simp only [coarse, cut_preimage_pair, cut_preimage_true, cut_preimage_false,
    blockPreimage_empty, account, hybrid_univ, hybrid_empty]
  unfold contextModulation sourceDrop localDrop
  ring

/-- The complete fine fiber remains expandable; no interacting constituent disappears. -/
theorem coupling_eq_fine_interactions (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) :
    -contextModulation f c S b =
      blockCoefficient (cutMap S) (interaction (account f c b)) {true, false} := by
  rw [coupling_eq_cut_interaction, coarse_interaction]

theorem anchoredAssembly_sum {K : Type*} (t : Finset K)
    (fs : K → (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι) :
    anchoredAssembly (fun x => ∑ j ∈ t, fs j x) c S b =
      ∑ j ∈ t, anchoredAssembly (fs j) c S b := by
  simp only [anchoredAssembly, assembleSlices, sum_sub_distrib, sum_add_distrib]

end
end VerificationKernel.Mechanics.Recovered.DecidingComposition.SourceCeiling

end

section

/-! Group signed fields on the same source before taking maxima.
Contribution grouping does not change the original-coordinate cut. -/
namespace VerificationKernel.Mechanics.Recovered.DecidingComposition.SourceCeiling
open Finset Deciding
noncomputable section

section Fields
variable {K G X : Type*} [Fintype K] [DecidableEq G]

/-- Reuses the owned block preimage. Each contribution is assigned once. -/
def groupedField (π : K → G) (fields : K → X → ℝ) (g : G) (x : X) : ℝ :=
  ∑ j ∈ blockPreimage π {g}, fields j x

theorem groupedField_total [Fintype G] (π : K → G) (fields : K → X → ℝ) (x : X) :
    ∑ g, groupedField π fields g x = ∑ j, fields j x := by
  simpa only [groupedField, blockPreimage, mem_singleton] using
    sum_fiberwise (univ : Finset K) π (fun j => fields j x)

theorem groupedField_comp [Fintype G] {H : Type*} [DecidableEq H]
    (π : K → G) (ρ : G → H) (fields : K → X → ℝ) (h : H) (x : X) :
    groupedField (ρ ∘ π) fields h x = groupedField ρ (groupedField π fields) h x := by
  simp only [groupedField, blockPreimage, mem_singleton]
  rw [sum_fiberwise_eq_sum_filter]
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]

variable [Fintype G] [Fintype X]

def groupingBudget (π : K → G) (fields : K → X → ℝ) (base : X) : ℝ :=
  ∑ g, finiteMaximum base (groupedField π fields g)

theorem joint_max_le_groupingBudget (π : K → G) (fields : K → X → ℝ) (base : X) :
    finiteMaximum base (fun x => ∑ j, fields j x) ≤ groupingBudget π fields base := by
  apply (finiteMaximum_le_iff base _ _).mpr
  intro x
  rw [← groupedField_total π fields x]
  exact GeneralLawExtrema.joint_bound _ _
    (fun g y => le_finiteMaximum base (groupedField π fields g) y) x

/-- A grouped budget is exact precisely when one original attains every group maximum.
The finite source and the supplied base guarantee attainment, even for empty groups. -/
theorem groupingBudget_exact_iff (π : K → G) (fields : K → X → ℝ) (base : X) :
    finiteMaximum base (fun x => ∑ j, fields j x) = groupingBudget π fields base ↔
      ∃ x, ∀ g, groupedField π fields g x =
        finiteMaximum base (groupedField π fields g) := by
  have total : (fun x => ∑ g, groupedField π fields g x) = (fun x => ∑ j, fields j x) :=
    funext (groupedField_total π fields)
  have attained : IsGreatest (Set.range (fun x => ∑ g, groupedField π fields g x))
      (finiteMaximum base (fun x => ∑ j, fields j x)) := by
    rw [total]
    obtain ⟨x, hx⟩ := finiteMaximum_attained base (fun x => ∑ j, fields j x)
    exact ⟨⟨x, hx.symm⟩, by
      rintro _ ⟨y, rfl⟩
      exact le_finiteMaximum base (fun x => ∑ j, fields j x) y⟩
  simpa only [groupingBudget, mem_univ, forall_const] using
    GeneralLawExtrema.attained_sum_eq_bound_iff univ (groupedField π fields)
      (fun g => finiteMaximum base (groupedField π fields g))
      (fun x g _ => le_finiteMaximum base _ x) attained

/-- A positive excess diagnoses incompatible group extrema on this common source. -/
theorem groupingBudget_strict_iff (π : K → G) (fields : K → X → ℝ) (base : X) :
    finiteMaximum base (fun x => ∑ j, fields j x) < groupingBudget π fields base ↔
      ¬ ∃ x, ∀ g, groupedField π fields g x =
        finiteMaximum base (groupedField π fields g) := by
  rw [lt_iff_le_and_ne, and_iff_right (joint_max_le_groupingBudget π fields base)]
  exact not_congr (groupingBudget_exact_iff π fields base)

/-- The entire budget excess is the sum of deficits at an attained joint maximizer. -/
theorem groupingBudget_deficit (π : K → G) (fields : K → X → ℝ) (base x : X)
    (maximizes : (∑ j, fields j x) = finiteMaximum base (fun y => ∑ j, fields j y)) :
    groupingBudget π fields base - finiteMaximum base (fun y => ∑ j, fields j y) =
      ∑ g, (finiteMaximum base (groupedField π fields g)-groupedField π fields g x) := by
  rw [← maximizes, ← groupedField_total π fields x]
  exact GeneralLawExtrema.deficit_identity _ _ x

/-- Coarsening is composition of the group maps, including non-surjective maps. -/
theorem groupingBudget_coarsening {H : Type*} [DecidableEq H] [Fintype H]
    (π : K → G) (ρ : G → H) (fields : K → X → ℝ) (base : X) :
    groupingBudget (ρ ∘ π) fields base ≤ groupingBudget π fields base := by
  unfold groupingBudget
  calc
    _ = ∑ h, finiteMaximum base
        (fun x => ∑ g ∈ blockPreimage ρ {h}, groupedField π fields g x) := by
      apply sum_congr rfl
      intro h _
      congr 1
      funext x
      exact groupedField_comp π ρ fields h x
    _ ≤ ∑ h, ∑ g ∈ blockPreimage ρ {h},
        finiteMaximum base (groupedField π fields g) := by
      apply sum_le_sum
      intro h _
      apply (finiteMaximum_le_iff base _ _).mpr
      intro x
      exact sum_le_sum (fun g _ => le_finiteMaximum base (groupedField π fields g) x)
    _ = _ := by
      simpa only [groupedField] using
        groupedField_total ρ
          (fun g (_ : X) => finiteMaximum base (groupedField π fields g)) base

end Fields

theorem groupingBudget_one {K X : Type*} [Fintype K] [Fintype X]
    (fields : K → X → ℝ) (base : X) :
    groupingBudget (fun _ : K => ()) fields base =
      finiteMaximum base (fun x => ∑ j, fields j x) := by
  simp only [groupingBudget, Fintype.sum_unique]
  congr 1
  funext x
  simp [groupedField, blockPreimage]

section Sources
variable {ι K G : Type*} [DecidableEq ι] [Fintype ι] {A : ι → Type*}
  [∀ i, Fintype (A i)] [Fintype K] [Fintype G] [DecidableEq G]

/-- This bounds modulation itself, not merely the smaller certificate gap.
It is the premise needed by a native decision replacement. -/
theorem modulation_sum_le_groupingBudget (π : K → G) (fs : K → (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) :
    contextModulation (fun x => ∑ j, fs j x) c S b ≤
      groupingBudget π (fun j => contextModulation (fs j) c S) c := by
  rw [modulation_sum]
  exact (le_finiteMaximum c (fun x => ∑ j, contextModulation (fs j) c S x) b).trans
    (joint_max_le_groupingBudget π (fun j => contextModulation (fs j) c S) c)

theorem gap_sum_le_groupingBudget (π : K → G) (fs : K → (∀ i, A i) → ℝ)
    (c : ∀ i, A i) (S : Finset ι) :
    certificateGap (fun x => ∑ j, fs j x) c S ≤
      groupingBudget π (fun j => contextModulation (fs j) c S) c :=
  (gap_sum_le_joint_modulation univ fs c S).trans
    (joint_max_le_groupingBudget π (fun j => contextModulation (fs j) c S) c)

end Sources
end
end VerificationKernel.Mechanics.Recovered.DecidingComposition.SourceCeiling

end

section

/-! A finite hierarchy of disjoint original-coordinate partitions.
The complete account is retained at every grain, including higher interactions. -/
namespace VerificationKernel.Mechanics.Recovered.CouplingHierarchy
open Finset Deciding DecidingComposition DecidingComposition.SourceCeiling
noncomputable section
variable {ι : Type*} [DecidableEq ι]

universe u
inductive Tree (ι : Type u) [DecidableEq ι] : Finset ι → Type u
  | leaf (S : Finset ι) : Tree ι S
  | join {L R : Finset ι} (disjoint : Disjoint L R)
      (left : Tree ι L) (right : Tree ι R) : Tree ι (L ∪ R)

@[reducible] def Component {S : Finset ι} : Tree ι S → Type
  | .leaf _ => Unit
  | .join _ left right => Component left ⊕ (Component right ⊕ Unit)

instance componentFintype {S : Finset ι} (t : Tree ι S) : Fintype (Component t) :=
  match t with
  | .leaf _ => inferInstance
  | .join _ left right => by
      change Fintype (Component left ⊕ (Component right ⊕ Unit))
      letI := componentFintype left
      letI := componentFintype right
      exact inferInstance

def value {S : Finset ι} (t : Tree ι S) (g : Finset ι → ℝ) : Component t → ℝ :=
  match t with
  | .leaf S => fun _ => g S - g ∅
  | @Tree.join _ _ L R _ left right =>
      Sum.elim (value left g) (Sum.elim (value right g)
        (fun _ => g (L ∪ R) - g L - g R + g ∅))

def crossing (L R : Finset ι) : Finset (Finset ι) :=
  (L ∪ R).powerset \ (L.powerset ∪ R.powerset)

theorem mem_crossing (L R U : Finset ι) :
    U ∈ crossing L R ↔ U ⊆ L ∪ R ∧ ¬U ⊆ L ∧ ¬U ⊆ R := by
  simp [crossing, not_or]

def ownedCoalitions {S : Finset ι} (t : Tree ι S) : Component t → Finset (Finset ι) :=
  match t with
  | .leaf S => fun _ => S.powerset.erase ∅
  | @Tree.join _ _ L R _ left right =>
      Sum.elim (ownedCoalitions left) (Sum.elim (ownedCoalitions right)
        (fun _ => crossing L R))

theorem leaf_expansion (g : Finset ι → ℝ) (S : Finset ι) :
    g S - g ∅ = ∑ U ∈ S.powerset.erase ∅, interaction g U := by
  have h := sum_erase_add S.powerset (interaction g) (a := ∅) (by simp)
  rw [sum_interaction] at h
  have hz : interaction g ∅ = g ∅ := by simp [interaction]
  rw [hz] at h
  linarith

theorem crossing_expansion (g : Finset ι → ℝ) (L R : Finset ι) (hd : Disjoint L R) :
    g (L ∪ R) - g L - g R + g ∅ = ∑ U ∈ crossing L R, interaction g U := by
  have hsub : L.powerset ∪ R.powerset ⊆ (L ∪ R).powerset := by
    intro U hU
    rcases mem_union.mp hU with hL | hR
    · exact mem_powerset.mpr ((mem_powerset.mp hL).trans subset_union_left)
    · exact mem_powerset.mpr ((mem_powerset.mp hR).trans subset_union_right)
  have hinter : L.powerset ∩ R.powerset = {∅} := by
    ext U
    simp only [mem_inter, mem_powerset, mem_singleton]
    constructor
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact disjoint_left.mp hd (h.1 hi) (h.2 hi)
    · rintro rfl
      exact ⟨empty_subset _, empty_subset _⟩
  have hz : interaction g ∅ = g ∅ := by simp [interaction]
  have hu := sum_union_inter (s₁ := L.powerset) (s₂ := R.powerset) (f := interaction g)
  rw [hinter, sum_singleton, hz, sum_interaction, sum_interaction] at hu
  have hs := sum_sdiff (f := interaction g) hsub
  rw [sum_interaction] at hs
  unfold crossing
  linarith

theorem component_expansion {S : Finset ι} (t : Tree ι S) (g : Finset ι → ℝ) :
    ∀ k, value t g k = ∑ U ∈ ownedCoalitions t k, interaction g U := by
  induction t with
  | leaf S =>
      intro k
      exact leaf_expansion g S
  | @join L R hd left right ihL ihR =>
      intro k
      cases k with
      | inl k => exact ihL k
      | inr k =>
          cases k with
          | inl k => exact ihR k
          | inr k => exact crossing_expansion g L R hd

theorem sum_components {S : Finset ι} (t : Tree ι S) (g : Finset ι → ℝ) :
    ∑ k, value t g k = g S - g ∅ := by
  induction t with
  | leaf S => simp [value, Component]
  | @join L R hd left right ihL ihR =>
      change (∑ k : Component left ⊕ (Component right ⊕ Unit),
        Sum.elim (value left g) (Sum.elim (value right g)
          (fun _ => g (L ∪ R) - g L - g R + g ∅)) k) = _
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Fintype.sum_unique]
      rw [ihL, ihR]
      ring

/-- Every nonempty fine interaction contained in the root occurs exactly once.
The empty coefficient belongs only to the separately retained anchor. -/
theorem ownership_count {S : Finset ι} (t : Tree ι S) (U : Finset ι) :
    (∑ k, if U ∈ ownedCoalitions t k then (1 : ℕ) else 0) =
      if U ≠ ∅ ∧ U ⊆ S then 1 else 0 := by
  induction t with
  | leaf S => simp [ownedCoalitions, Component]
  | @join L R hd left right ihL ihR =>
      change (∑ k : Component left ⊕ (Component right ⊕ Unit),
        if U ∈ Sum.elim (ownedCoalitions left)
          (Sum.elim (ownedCoalitions right) (fun _ => crossing L R)) k then (1 : ℕ) else 0) = _
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Fintype.sum_unique]
      erw [ihL, ihR]
      by_cases he : U = ∅
      · subst U
        simp [crossing]
      · by_cases hL : U ⊆ L
        · have hR : ¬U ⊆ R := by
            intro hr
            apply he
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro i hi
            exact disjoint_left.mp hd (hL hi) (hr hi)
          have hU : U ⊆ L ∪ R := hL.trans subset_union_left
          simp [he, hL, hR, hU, mem_crossing]
        · by_cases hR : U ⊆ R
          · have hU : U ⊆ L ∪ R := hR.trans subset_union_right
            simp [he, hL, hR, hU, mem_crossing]
          · simp [he, hL, hR, mem_crossing]

theorem nonempty_interaction_owned_once {S : Finset ι} (t : Tree ι S)
    (U : Finset ι) (hne : U ≠ ∅) (hU : U ⊆ S) :
    (∑ k, if U ∈ ownedCoalitions t k then (1 : ℕ) else 0) = 1 := by
  rw [ownership_count]
  simp [hne, hU]

theorem same_root_same_total {S : Finset ι} (t u : Tree ι S) (g : Finset ι → ℝ) :
    ∑ k, value t g k = ∑ k, value u g k := by
  rw [sum_components, sum_components]

section Sources
variable [Fintype ι] {A : ι → Type*}

/-- The same original assignment on V, and the same anchor everywhere else. -/
def faceValue (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (V : Finset ι)
    (b : ∀ i, A i) : ℝ := f (hybrid (univ \ V) c b)

@[simp] theorem faceValue_empty (f : (∀ i, A i) → ℝ) (c b : ∀ i, A i) :
    faceValue f c ∅ b = f c := by simp [faceValue]

@[simp] theorem faceValue_univ (f : (∀ i, A i) → ℝ) (c b : ∀ i, A i) :
    faceValue f c univ b = f b := by simp [faceValue]

@[simp] theorem faceValue_anchor (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (V : Finset ι) :
    faceValue f c V c = f c := by simp [faceValue]

theorem faceValue_retain (f : (∀ i, A i) → ℝ) (c b : ∀ i, A i) (V W : Finset ι) :
    faceValue f c V (hybrid (univ \ W) c b) = faceValue f c (V ∩ W) b := by
  unfold faceValue
  congr 1
  funext i
  by_cases hv : i ∈ V <;> by_cases hw : i ∈ W <;> simp [hybrid, hv, hw]

theorem faceValue_restore (f : (∀ i, A i) → ℝ) (c b : ∀ i, A i) (V W : Finset ι) :
    faceValue f c V (hybrid W c b) = faceValue f c (V \ W) b := by
  unfold faceValue
  congr 1
  funext i
  by_cases hv : i ∈ V <;> by_cases hw : i ∈ W <;> simp [hybrid, hv, hw]

theorem node_coupling_is_modulation (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (L R : Finset ι) (hd : Disjoint L R) :
    faceValue f c (L ∪ R) b - faceValue f c L b - faceValue f c R b + f c =
      -contextModulation (faceValue f c (L ∪ R)) c L b := by
  have hl : (L ∪ R) ∩ L = L := by ext i; simp
  have hr : (L ∪ R) \ L = R := by
    ext i
    by_cases hi : i ∈ L
    · have hn : i ∉ R := fun h => disjoint_left.mp hd hi h
      simp [hi, hn]
    · simp [hi]
  unfold contextModulation sourceDrop localDrop
  rw [faceValue_retain, faceValue_restore, faceValue_anchor, hl, hr]
  ring

def componentField {S : Finset ι} (t : Tree ι S) (f : (∀ i, A i) → ℝ)
    (c : ∀ i, A i) (k : Component t) (b : ∀ i, A i) : ℝ :=
  value t (fun V => faceValue f c V b) k

theorem source_component_total {S : Finset ι} (t : Tree ι S) (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) :
    ∑ k, componentField t f c k b = faceValue f c S b - f c := by
  simpa only [componentField, faceValue_empty] using
    sum_components t (fun V => faceValue f c V b)

theorem complete_source_expansion (t : Tree ι univ) (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) :
    f b = f c + ∑ k, componentField t f c k b := by
  have h := source_component_total t f c b
  rw [faceValue_univ] at h
  linarith

/-- The hierarchy enters the already owned modulation API with the same source. -/
theorem complete_source_modulation (t : Tree ι univ) (f : (∀ i, A i) → ℝ)
    (c b : ∀ i, A i) (S : Finset ι) :
    contextModulation f c S b = ∑ k, contextModulation (componentField t f c k) c S b := by
  rw [← modulation_sum]
  have hf : (fun x => ∑ k, componentField t f c k x) = (fun x => f x - f c) := by
    funext x
    simpa only [faceValue_univ] using source_component_total t f c x
  rw [hf]
  unfold contextModulation sourceDrop localDrop
  ring

end Sources
end
end VerificationKernel.Mechanics.Recovered.CouplingHierarchy

end

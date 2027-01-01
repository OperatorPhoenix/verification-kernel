import VerificationKernel.Kernel.Algebra.Interaction
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Grain

Group original factors, retain the shared reference and account for cancellation, the attained ceiling and its gap.
-/

section

/-! Exact cancellation and tightness for a common finite reference. -/

namespace VerificationKernel.Mechanics.Recovered.DecidingComposition

open Finset Deciding
noncomputable section

theorem sum_divide {B : Type*} (s : Finset B) (a : B → ℝ) (r : ℝ) :
    ∑ b ∈ s, a b / r = (∑ b ∈ s, a b) / r := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem min_zero_half (x : ℝ) : min 0 x = (x - |x|) / 2 := by
  by_cases h : 0 ≤ x
  · rw [min_eq_left h, abs_of_nonneg h]; ring
  · have hn := (lt_of_not_ge h).le
    rw [min_eq_right hn, abs_of_nonpos hn]; ring

theorem min_add_gap (x y : ℝ) :
    min 0 (x + y) - (min 0 x + min 0 y) = (|x| + |y| - |x + y|) / 2 := by
  simp only [min_zero_half]
  ring

theorem sum_min_le_min_sum {B : Type*} (s : Finset B) (a : B → ℝ) :
    ∑ b ∈ s, min 0 (a b) ≤ min 0 (∑ b ∈ s, a b) := by
  apply le_min
  · exact sum_nonpos fun b _ => min_le_left _ _
  · exact sum_le_sum fun b _ => min_le_right _ _

theorem sum_min_gap {B : Type*} (s : Finset B) (a : B → ℝ) :
    min 0 (∑ b ∈ s, a b) - ∑ b ∈ s, min 0 (a b) =
      ((∑ b ∈ s, |a b|) - |∑ b ∈ s, a b|) / 2 := by
  simp only [min_zero_half, sum_divide, sum_sub_distrib]
  ring

section Reference
variable {B : Type*} [Fintype B]

theorem average_sub (μ : Reference B) (a b : B → ℝ) :
    μ.average (fun i => a i - b i) = μ.average a - μ.average b := by
  simp [Reference.average, mul_sub, sum_sub_distrib]

theorem average_neg (μ : Reference B) (a : B → ℝ) :
    μ.average (fun i => -a i) = -μ.average a := by
  simp [Reference.average]

theorem average_div (μ : Reference B) (a : B → ℝ) (r : ℝ) :
    μ.average (fun i => a i / r) = μ.average a / r := by
  simp only [Reference.average, div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]

theorem average_eq_on_support (μ : Reference B) {a b : B → ℝ}
    (h : ∀ i, 0 < μ.weight i → a i = b i) : μ.average a = μ.average b := by
  apply sum_congr rfl
  intro i hi
  by_cases hw : 0 < μ.weight i
  · rw [h i hw]
  · have hz : μ.weight i = 0 := le_antisymm (le_of_not_gt hw) (μ.nonneg i)
    simp [hz]

theorem average_zero_iff (μ : Reference B) (a : B → ℝ) (ha : ∀ b, 0 ≤ a b) :
    μ.average a = 0 ↔ ∀ b, 0 < μ.weight b → a b = 0 := by
  constructor
  · intro h b hb
    have hp : ∀ b, μ.weight b * a b = 0 := by
      simpa only [mem_univ, forall_const] using
        (sum_eq_zero_iff_of_nonneg (fun b _ => mul_nonneg (μ.nonneg b) (ha b))).mp h
    exact (mul_eq_zero.mp (hp b)).resolve_left (ne_of_gt hb)
  · intro h
    simpa using average_eq_on_support μ h

theorem average_eq_lower_iff (μ : Reference B) (a : B → ℝ) (m : ℝ)
    (hm : ∀ b, m ≤ a b) :
    μ.average a = m ↔ ∀ b, 0 < μ.weight b → a b = m := by
  have h := average_zero_iff μ (fun b => a b - m) (fun b => sub_nonneg.mpr (hm b))
  simpa only [average_sub, Reference.average_const, sub_eq_zero] using h

def SignCoherent (μ : Reference B) (a : B → ℝ) : Prop :=
  (∀ b, 0 < μ.weight b → 0 ≤ a b) ∨ (∀ b, 0 < μ.weight b → a b ≤ 0)

def referenceGap (μ : Reference B) (a : B → ℝ) : ℝ :=
  min 0 (μ.average a) - μ.average (fun b => min 0 (a b))

theorem referenceGap_nonneg (μ : Reference B) (a : B → ℝ) :
    0 ≤ referenceGap μ a := sub_nonneg.mpr (μ.average_min_le a)

theorem referenceGap_exact (μ : Reference B) (a : B → ℝ) :
    referenceGap μ a = (μ.average (fun b => |a b|) - |μ.average a|) / 2 := by
  unfold referenceGap
  simp_rw [min_zero_half]
  rw [average_div, average_sub]
  ring

/-- Zero cancellation precisely means a common weak sign on positive-weight references. -/
theorem referenceGap_zero_iff (μ : Reference B) (a : B → ℝ) :
    referenceGap μ a = 0 ↔ SignCoherent μ a := by
  constructor
  · intro h
    by_cases hm : 0 ≤ μ.average a
    · have hz : μ.average (fun b => min 0 (a b)) = 0 := by
        simpa [referenceGap, min_eq_left hm] using h
      have hn : μ.average (fun b => -min 0 (a b)) = 0 := by rw [average_neg, hz]; simp
      have hs := (average_zero_iff μ (fun b => -min 0 (a b))
        (fun b => neg_nonneg.mpr (min_le_left _ _))).mp hn
      left
      intro b hb
      have he := hs b hb
      have hl := min_le_right (0 : ℝ) (a b)
      linarith
    · have hm' : μ.average a ≤ 0 := (lt_of_not_ge hm).le
      have hz : μ.average (fun b => a b - min 0 (a b)) = 0 := by
        rw [average_sub]
        simpa [referenceGap, min_eq_right hm'] using h
      have hs := (average_zero_iff μ (fun b => a b - min 0 (a b))
        (fun b => sub_nonneg.mpr (min_le_right _ _))).mp hz
      right
      intro b hb
      have he := hs b hb
      have hl := min_le_left (0 : ℝ) (a b)
      linarith
  · rintro (hp | hn)
    · have hz : μ.average (fun b => min 0 (a b)) = 0 := by
        simpa using average_eq_on_support μ (fun b hb => min_eq_left (hp b hb))
      have hle := μ.average_min_le a
      rw [hz] at hle
      have hm : 0 ≤ μ.average a := hle.trans (min_le_right _ _)
      simp [referenceGap, min_eq_left hm, hz]
    · have he : μ.average (fun b => min 0 (a b)) = μ.average a :=
        average_eq_on_support μ (fun b hb => min_eq_right (hn b hb))
      have hle : μ.average a ≤ 0 := by
        rw [← he]
        simpa using μ.average_mono (fun b => min_le_left (0 : ℝ) (a b))
      simp [referenceGap, min_eq_right hle, he]

end Reference

section Accounts
variable {ι B : Type*} [DecidableEq ι] [Fintype ι] [Fintype B]

theorem lower_reference_gap (μ : Reference B) (g : B → Finset ι → ℝ) (S : Finset ι) :
    lower (fun U => μ.average (fun b => g b U)) S - μ.average (fun b => lower (g b) S) =
      ∑ T ∈ mixed S, referenceGap μ (fun b => interaction (g b) T) := by
  unfold lower
  rw [Reference.average_add, Reference.average_sum]
  simp_rw [interaction_average]
  simp only [referenceGap, sum_sub_distrib]
  ring

theorem lower_reference_gap_exact (μ : Reference B) (g : B → Finset ι → ℝ) (S : Finset ι) :
    lower (fun U => μ.average (fun b => g b U)) S - μ.average (fun b => lower (g b) S) =
      (∑ T ∈ mixed S,
        (μ.average (fun b => |interaction (g b) T|) - |μ.average (fun b => interaction (g b) T)|)) / 2 := by
  rw [lower_reference_gap]
  simp only [referenceGap_exact, sum_divide]

/-- All minimizers: only minimizing point references may carry mass, without sign cancellation. -/
theorem minimizing_reference_iff (μ : Reference B) (g : B → Finset ι → ℝ)
    (S : Finset ι) (m : ℝ) (hm : ∀ b, m ≤ lower (g b) S) :
    lower (fun U => μ.average (fun b => g b U)) S = m ↔
      (∀ b, 0 < μ.weight b → lower (g b) S = m) ∧
      ∀ T ∈ mixed S, SignCoherent μ (fun b => interaction (g b) T) := by
  have ha : m ≤ μ.average (fun b => lower (g b) S) := by
    simpa using μ.average_mono hm
  have hg := lower_reference_gap μ g S
  constructor
  · intro h
    have he : μ.average (fun b => lower (g b) S) = m :=
      le_antisymm ((lower_average μ g S).trans_eq h) ha
    refine ⟨(average_eq_lower_iff μ _ m hm).mp he, ?_⟩
    have hz : ∑ T ∈ mixed S, referenceGap μ (fun b => interaction (g b) T) = 0 := by
      rw [h, he, sub_self] at hg
      exact hg.symm
    have hs := (sum_eq_zero_iff_of_nonneg (fun T _ => referenceGap_nonneg μ (fun b => interaction (g b) T))).mp hz
    intro T hT
    exact (referenceGap_zero_iff μ _).mp (hs T hT)
  · rintro ⟨hp, hs⟩
    have he := (average_eq_lower_iff μ _ m hm).mpr hp
    have hz : ∑ T ∈ mixed S, referenceGap μ (fun b => interaction (g b) T) = 0 :=
      sum_eq_zero fun T hT => (referenceGap_zero_iff μ _).mpr (hs T hT)
    rw [he, hz] at hg
    exact sub_eq_zero.mp hg

end Accounts
end
end VerificationKernel.Mechanics.Recovered.DecidingComposition

end

section

/-! Exact aggregation of interaction accounts along finite factor-to-block maps. -/

namespace VerificationKernel.Mechanics.Recovered.DecidingComposition

open Finset Deciding
noncomputable section

variable {ι κ η : Type*} [DecidableEq ι] [Fintype ι]
  [DecidableEq κ] [Fintype κ] [DecidableEq η] [Fintype η]

omit [DecidableEq κ] [Fintype κ] [DecidableEq η] [Fintype η] in
theorem lower_add_gap (g h : Finset ι → ℝ) (S : Finset ι) :
    lower (fun U => g U + h U) S - (lower g S + lower h S) =
      (∑ T ∈ mixed S, (|interaction g T| + |interaction h T| - |interaction g T + interaction h T|)) / 2 := by
  calc
    _ = ∑ T ∈ mixed S, (min 0 (interaction g T + interaction h T) -
        (min 0 (interaction g T) + min 0 (interaction h T))) := by
      simp only [lower, interaction_add, sum_sub_distrib, sum_add_distrib]
      ring
    _ = _ := by simp only [min_add_gap, sum_divide]

omit [DecidableEq κ] [Fintype κ] [DecidableEq η] [Fintype η] in
theorem lower_superadditive (g h : Finset ι → ℝ) (S : Finset ι) :
    lower g S + lower h S ≤ lower (fun U => g U + h U) S := by
  have hn : 0 ≤ ∑ T ∈ mixed S,
      (|interaction g T| + |interaction h T| - |interaction g T + interaction h T|) :=
    sum_nonneg fun T _ => sub_nonneg.mpr (abs_add_le _ _)
  have he := lower_add_gap g h S
  linarith

omit [Fintype ι] [DecidableEq κ] [Fintype κ] [DecidableEq η] [Fintype η] in
/-- Finite zeta inversion is unique; used to identify the actual block coefficients. -/
theorem interaction_unique (a g : Finset ι → ℝ)
    (h : ∀ S, ∑ T ∈ S.powerset, a T = g S) (S : Finset ι) :
    a S = interaction g S := by
  refine Finset.strongInductionOn S ?_
  intro S ih
  have hr : ∑ T ∈ S.powerset.erase S, a T =
      ∑ T ∈ S.powerset.erase S, interaction g T := by
    apply sum_congr rfl
    intro T hT
    have ht := mem_erase.mp hT
    exact ih T (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht.2, ht.1⟩)
  have ha := sum_erase_add S.powerset a (mem_powerset.mpr (Subset.rfl))
  have hb := sum_erase_add S.powerset (interaction g) (mem_powerset.mpr (Subset.rfl))
  rw [h S] at ha
  rw [sum_interaction] at hb
  linarith

def blockPreimage (π : ι → κ) (S : Finset κ) : Finset ι := univ.filter fun i => π i ∈ S

omit [DecidableEq ι] [Fintype κ] in
@[simp] theorem mem_blockPreimage (π : ι → κ) (S : Finset κ) (i : ι) :
    i ∈ blockPreimage π S ↔ π i ∈ S := by simp [blockPreimage]

omit [DecidableEq ι] [Fintype κ] in
theorem image_subset_blocks (π : ι → κ) (T : Finset ι) (S : Finset κ) :
    T.image π ⊆ S ↔ T ⊆ blockPreimage π S := by
  constructor
  · intro h i hi
    exact (mem_blockPreimage π S i).mpr (h (mem_image_of_mem π hi))
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    exact (mem_blockPreimage π S i).mp (h hi)

omit [DecidableEq ι] [Fintype κ] in
theorem image_disjoint_blocks (π : ι → κ) (T : Finset ι) (S : Finset κ) :
    Disjoint (T.image π) S ↔ Disjoint T (blockPreimage π S) := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h i hi hS
    exact h (mem_image_of_mem π hi) ((mem_blockPreimage π S i).mp hS)
  · intro h b hb hS
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    exact h hi ((mem_blockPreimage π S i).mpr hS)

theorem image_mixed_blocks (π : ι → κ) (T : Finset ι) (S : Finset κ) :
    T.image π ∈ mixed S ↔ T ∈ mixed (blockPreimage π S) := by
  simp only [mixed, mem_filter, mem_powerset, subset_univ, true_and,
    image_subset_blocks, image_disjoint_blocks]

def blockFiber (π : ι → κ) (R : Finset κ) : Finset (Finset ι) :=
  univ.powerset.filter fun T => T.image π = R

def blockCoefficient (π : ι → κ) (a : Finset ι → ℝ) (R : Finset κ) : ℝ :=
  ∑ T ∈ blockFiber π R, a T

omit [DecidableEq ι] [Fintype κ] in
/-- Regrouping a complete coefficient account preserves the same fine coalitions. -/
theorem sum_blockCoefficient (π : ι → κ) (a : Finset ι → ℝ) (Rs : Finset (Finset κ)) :
    ∑ R ∈ Rs, blockCoefficient π a R =
      ∑ T ∈ univ.powerset.filter (fun T : Finset ι => T.image π ∈ Rs), a T := by
  simp only [blockCoefficient, blockFiber, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  simp

omit [Fintype κ] in
theorem sum_blocks_owned (π : ι → κ) (a : Finset ι → ℝ) (S : Finset κ) :
    ∑ R ∈ S.powerset, blockCoefficient π a R =
      ∑ T ∈ (blockPreimage π S).powerset, a T := by
  rw [sum_blockCoefficient]
  congr 1
  ext T
  simp [image_subset_blocks]

theorem sum_blocks_mixed (π : ι → κ) (a : Finset ι → ℝ) (S : Finset κ) :
    ∑ R ∈ mixed S, blockCoefficient π a R =
      ∑ T ∈ mixed (blockPreimage π S), a T := by
  rw [sum_blockCoefficient]
  congr 1
  ext T
  simp only [mem_filter, mem_powerset, subset_univ, true_and, image_mixed_blocks]

def coarse (π : ι → κ) (g : Finset ι → ℝ) (S : Finset κ) : ℝ := g (blockPreimage π S)

omit [Fintype κ] in
/-- Each interaction of the block account is exactly the sum of its fine constituents. -/
theorem coarse_interaction (π : ι → κ) (g : Finset ι → ℝ) (R : Finset κ) :
    interaction (coarse π g) R = blockCoefficient π (interaction g) R := by
  symm
  apply interaction_unique
  intro S
  rw [sum_blocks_owned, sum_interaction]
  rfl

omit [DecidableEq ι] [Fintype κ] in
theorem coarse_owned (π : ι → κ) (g : Finset ι → ℝ) (S : Finset κ) :
    ∑ R ∈ S.powerset, interaction (coarse π g) R = g (blockPreimage π S) :=
  sum_interaction _ _

theorem lower_coarse_gap (π : ι → κ) (g : Finset ι → ℝ) (S : Finset κ) :
    lower (coarse π g) S - lower g (blockPreimage π S) =
      (∑ R ∈ mixed S, (blockCoefficient π (fun T => |interaction g T|) R -
        |blockCoefficient π (interaction g) R|)) / 2 := by
  have hp := sum_blocks_mixed π (fun T => min 0 (interaction g T)) S
  calc
    _ = ∑ R ∈ mixed S, (min 0 (blockCoefficient π (interaction g) R) -
        blockCoefficient π (fun T => min 0 (interaction g T)) R) := by
      simp only [lower, coarse, coarse_interaction, sum_sub_distrib]
      rw [hp]
      ring
    _ = _ := by
      simp only [blockCoefficient, sum_min_gap, sum_divide]

/-- A whole-block selection has at least the fine account's allocation lower bound. -/
theorem lower_coarse_ge (π : ι → κ) (g : Finset ι → ℝ) (S : Finset κ) :
    lower g (blockPreimage π S) ≤ lower (coarse π g) S := by
  have hp := sum_blocks_mixed π (fun T => min 0 (interaction g T)) S
  have hi : ∑ R ∈ mixed S, blockCoefficient π (fun T => min 0 (interaction g T)) R ≤
      ∑ R ∈ mixed S, min 0 (blockCoefficient π (interaction g) R) :=
    sum_le_sum fun R _ => sum_min_le_min_sum (blockFiber π R) (interaction g)
  rw [hp] at hi
  simpa only [lower, coarse, coarse_interaction] using add_le_add (le_refl (g (blockPreimage π S))) hi

omit [DecidableEq ι] [Fintype η] in
theorem blockPreimage_comp (π : ι → κ) (ρ : κ → η) (S : Finset η) :
    blockPreimage π (blockPreimage ρ S) = blockPreimage (ρ ∘ π) S := by
  ext i
  simp

omit [DecidableEq ι] [Fintype η] in
theorem coarse_comp (π : ι → κ) (ρ : κ → η) (g : Finset ι → ℝ) :
    coarse ρ (coarse π g) = coarse (ρ ∘ π) g := by
  funext S
  simp only [coarse, blockPreimage_comp]

def BlockAgrees {A : ι → Type*} (π : ι → κ) (S : Finset κ) (x y : ∀ i, A i) : Prop :=
  ∀ b ∈ S, ∀ i, π i = b → y i = x i

omit [DecidableEq ι] [Fintype κ] in
theorem blockAgrees_iff {A : ι → Type*} (π : ι → κ) (S : Finset κ) (x y : ∀ i, A i) :
    BlockAgrees π S x y ↔ Agrees (blockPreimage π S) x y := by
  constructor
  · intro h i hi
    exact h (π i) ((mem_blockPreimage π S i).mp hi) i rfl
  · intro h b hb i hi
    exact h i ((mem_blockPreimage π S i).mpr (hi ▸ hb))

omit [DecidableEq ι] [Fintype κ] in
theorem block_sufficient_iff {A : ι → Type*} (π : ι → κ) (S : Finset κ)
    (f : (∀ i, A i) → ℝ) (x : ∀ i, A i) (r : ℝ) :
    (∀ y, BlockAgrees π S x y → r < f y) ↔ Sufficient f x (blockPreimage π S) r := by
  simp only [Sufficient, blockAgrees_iff]

end
end VerificationKernel.Mechanics.Recovered.DecidingComposition

end

section

/-! The attained ceiling of all groupings preserving a fixed retained fine set. -/

namespace VerificationKernel.Mechanics.Recovered.DecidingComposition
open Finset Deciding
noncomputable section

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]

def cutMap (S : Finset ι) (i : ι) : Bool := decide (i ∈ S)

omit [DecidableEq κ] [Fintype κ] in
@[simp] theorem cut_preimage_true (S : Finset ι) : blockPreimage (cutMap S) {true} = S := by
  ext i
  simp [cutMap]

omit [DecidableEq κ] [Fintype κ] in
@[simp] theorem cut_preimage_false (S : Finset ι) :
    blockPreimage (cutMap S) {false} = univ \ S := by
  ext i
  simp [cutMap]

omit [DecidableEq ι] [Fintype κ] in
@[simp] theorem blockPreimage_empty (π : ι → κ) : blockPreimage π ∅ = ∅ := by
  ext i
  simp

omit [DecidableEq ι] in
@[simp] theorem blockPreimage_univ (π : ι → κ) : blockPreimage π univ = univ := by
  ext i
  simp

omit [DecidableEq κ] [Fintype κ] in
@[simp] theorem cut_preimage_pair (S : Finset ι) :
    blockPreimage (cutMap S) {true, false} = univ := by
  rw [show ({true, false} : Finset Bool) = univ by decide]
  exact blockPreimage_univ _

def cutBound (g : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  min (g S) (g univ - g (univ \ S) + g ∅)

omit [DecidableEq κ] [Fintype κ] in
/-- Four account values suffice, even if one side of the cut is empty. -/
theorem cut_lower_eq (g : Finset ι → ℝ) (S : Finset ι) :
    lower (coarse (cutMap S) g) {true} = cutBound g S := by
  have hm : mixed ({true} : Finset Bool) = {{true, false}} := by decide
  rw [lower, hm, sum_singleton]
  rw [interaction_pair _ (by decide : true ≠ false)]
  simp only [coarse, cut_preimage_true, cut_preimage_false, cut_preimage_pair, blockPreimage_empty]
  rw [add_min, add_zero]
  unfold cutBound
  congr 1
  ring

omit [Fintype κ] in
/-- Every block partition respecting the retained fine set factors through the same cut. -/
theorem cut_comp (π : ι → κ) (B : Finset κ) :
    cutMap B ∘ π = cutMap (blockPreimage π B) := by
  funext i
  simp [cutMap]

theorem grain_ceiling (π : ι → κ) (g : Finset ι → ℝ) (B : Finset κ) :
    lower (coarse π g) B ≤ cutBound g (blockPreimage π B) := by
  have h := lower_coarse_ge (cutMap B) (coarse π g) {true}
  rw [cut_preimage_true, coarse_comp, cut_comp, cut_lower_eq] at h
  exact h

theorem grain_ceiling_fixed (π : ι → κ) (g : Finset ι → ℝ) (B : Finset κ)
    (S : Finset ι) (hS : blockPreimage π B = S) : lower (coarse π g) B ≤ cutBound g S := by
  simpa only [hS] using grain_ceiling π g B

omit [DecidableEq κ] [Fintype κ] in
theorem cut_ceiling_attained (g : Finset ι → ℝ) (S : Finset ι) :
    ∃ π : ι → Bool, ∃ B : Finset Bool,
      blockPreimage π B = S ∧ lower (coarse π g) B = cutBound g S :=
  ⟨cutMap S, {true}, cut_preimage_true S, cut_lower_eq g S⟩

theorem ceiling_failure (π : ι → κ) (g : Finset ι → ℝ) (B : Finset κ)
    (S : Finset ι) (r : ℝ) (hS : blockPreimage π B = S) (hr : cutBound g S ≤ r) :
    ¬r < lower (coarse π g) B :=
  not_lt_of_ge ((grain_ceiling_fixed π g B S hS).trans hr)

omit [DecidableEq κ] [Fintype κ] in
@[simp] theorem cutBound_empty (g : Finset ι → ℝ) : cutBound g ∅ = g ∅ := by
  simp [cutBound]

omit [DecidableEq κ] [Fintype κ] in
@[simp] theorem cutBound_univ (g : Finset ι → ℝ) : cutBound g univ = g univ := by
  simp [cutBound]

section References
variable {B : Type*} [Fintype B]

omit [DecidableEq κ] [Fintype κ] in
/-- The attained ceiling has the same finite point-reference reduction as the owned lower bound. -/
theorem cut_all_references_iff (g : B → Finset ι → ℝ) (S : Finset ι) (r : ℝ) :
    (∀ μ : Reference B, r < cutBound (fun U => μ.average (fun b => g b U)) S) ↔
      ∀ b, r < cutBound (g b) S := by
  simp_rw [← cut_lower_eq]
  exact lower_all_references_iff (fun b => coarse (cutMap S) (g b)) {true} r

/-- One bad point ceiling rules out an all-reference certificate at every compatible grain. -/
theorem point_ceiling_obstruction (π : ι → κ) (g : B → Finset ι → ℝ)
    (R : Finset κ) (S : Finset ι) (r : ℝ) (hS : blockPreimage π R = S)
    (hbad : ∃ b, cutBound (g b) S ≤ r) :
    ¬∀ μ : Reference B, r < lower (coarse π (fun U => μ.average (fun b => g b U))) R := by
  obtain ⟨b, hb⟩ := hbad
  intro h
  have hp : r < lower (coarse π (g b)) R := by simpa using h (Reference.point b)
  exact ceiling_failure π (g b) R S r hS hb hp

end References
end
end VerificationKernel.Mechanics.Recovered.DecidingComposition

end

section

/-! Exact source meaning of the attained all-reference regrouping ceiling.
Extrema retain common assignments; the declared carrier is a complete finite product. -/

namespace VerificationKernel.Mechanics.Recovered.DecidingComposition.SourceCeiling
open Finset Deciding
noncomputable section

section FiniteExtrema
variable {B : Type*} [Fintype B]

/-- The explicit witness makes the finite domain nonempty, without a default element. -/
def finiteMinimum (b : B) (p : B → ℝ) : ℝ := univ.inf' ⟨b, mem_univ b⟩ p
def finiteMaximum (b : B) (p : B → ℝ) : ℝ := univ.sup' ⟨b, mem_univ b⟩ p

theorem finiteMinimum_le (b : B) (p : B → ℝ) (y : B) : finiteMinimum b p ≤ p y :=
  inf'_le p (mem_univ y)

theorem le_finiteMaximum (b : B) (p : B → ℝ) (y : B) : p y ≤ finiteMaximum b p :=
  le_sup' p (mem_univ y)

theorem le_finiteMinimum_iff (b : B) (p : B → ℝ) (r : ℝ) :
    r ≤ finiteMinimum b p ↔ ∀ y, r ≤ p y := by
  simp [finiteMinimum, le_inf'_iff]

theorem finiteMaximum_le_iff (b : B) (p : B → ℝ) (r : ℝ) :
    finiteMaximum b p ≤ r ↔ ∀ y, p y ≤ r := by
  simp [finiteMaximum, sup'_le_iff]

theorem lt_finiteMinimum_iff (b : B) (p : B → ℝ) (r : ℝ) :
    r < finiteMinimum b p ↔ ∀ y, r < p y := by
  simp [finiteMinimum, lt_inf'_iff]

theorem finiteMinimum_attained (b : B) (p : B → ℝ) :
    ∃ y, finiteMinimum b p = p y := by
  obtain ⟨y, _, hy⟩ := exists_mem_eq_inf' (s := (univ : Finset B)) ⟨b, mem_univ b⟩ p
  exact ⟨y, hy⟩

theorem finiteMaximum_attained (b : B) (p : B → ℝ) :
    ∃ y, finiteMaximum b p = p y := by
  obtain ⟨y, _, hy⟩ := exists_mem_eq_sup' (s := (univ : Finset B)) ⟨b, mem_univ b⟩ p
  exact ⟨y, hy⟩

@[simp] theorem finiteMinimum_const (b : B) (k : ℝ) : finiteMinimum b (fun _ => k) = k :=
  inf'_const _ _

@[simp] theorem finiteMaximum_const (b : B) (k : ℝ) : finiteMaximum b (fun _ => k) = k :=
  sup'_const _ _

theorem finiteMinimum_min (b : B) (p q : B → ℝ) :
    finiteMinimum b (fun y => min (p y) (q y)) =
      min (finiteMinimum b p) (finiteMinimum b q) := by
  apply le_antisymm
  · apply le_min
    · apply (le_finiteMinimum_iff b p _).mpr
      intro y
      exact (finiteMinimum_le b _ y).trans (min_le_left _ _)
    · apply (le_finiteMinimum_iff b q _).mpr
      intro y
      exact (finiteMinimum_le b _ y).trans (min_le_right _ _)
  · apply (le_finiteMinimum_iff b _ _).mpr
    intro y
    exact le_min ((min_le_left _ _).trans (finiteMinimum_le b p y))
      ((min_le_right _ _).trans (finiteMinimum_le b q y))

theorem finiteMinimum_sub_maximum (b : B) (p : B → ℝ) (k : ℝ) :
    finiteMinimum b (fun y => k - p y) = k - finiteMaximum b p := by
  apply le_antisymm
  · obtain ⟨y, hy⟩ := finiteMaximum_attained b p
    rw [hy]
    exact finiteMinimum_le b _ y
  · apply (le_finiteMinimum_iff b _ _).mpr
    intro y
    exact sub_le_sub_left (le_finiteMaximum b p y) k

end FiniteExtrema

section Sources
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : ι → Type*}

omit [Fintype ι] in
@[simp] theorem hybrid_empty (c b : ∀ i, A i) : hybrid ∅ c b = b := by
  funext i
  simp [hybrid]

omit [Fintype ι] in
@[simp] theorem hybrid_self (S : Finset ι) (c : ∀ i, A i) : hybrid S c c = c := by
  funext i
  simp [hybrid]

def account (f : (∀ i, A i) → ℝ) (c b : ∀ i, A i) (U : Finset ι) : ℝ :=
  f (hybrid U c b)

/-- The omitted-factor drop uses one shared b in both terms. -/
theorem account_cut (f : (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι) :
    cutBound (account f c b) S = min (f (hybrid S c b))
      (f c - (f (hybrid (univ \ S) c b) - f b)) := by
  simp only [cutBound, account, hybrid_univ, hybrid_empty]
  congr 1
  ring

variable [∀ i, Fintype (A i)]

def completionMinimum (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) : ℝ :=
  finiteMinimum c (fun b => f (hybrid S c b))

def omittedDrop (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) : ℝ :=
  finiteMaximum c (fun b => f (hybrid (univ \ S) c b) - f b)

def uniformCut (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) : ℝ :=
  finiteMinimum c (fun b => cutBound (account f c b) S)

theorem uniformCut_eq (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    uniformCut f c S = min (completionMinimum f c S) (f c - omittedDrop f c S) := by
  unfold uniformCut
  simp_rw [account_cut]
  rw [finiteMinimum_min, finiteMinimum_sub_maximum]
  rfl

theorem completionMinimum_iff (f : (∀ i, A i) → ℝ) (c : ∀ i, A i)
    (S : Finset ι) (r : ℝ) : r < completionMinimum f c S ↔ Sufficient f c S r := by
  rw [completionMinimum, lt_finiteMinimum_iff]
  constructor
  · intro h y hy
    simpa only [hybrid_eq_of_agrees S c y hy] using h y
  · intro h b
    exact h _ (hybrid_agrees S c b)

theorem completionMinimum_attained (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    ∃ y, Agrees S c y ∧ f y = completionMinimum f c S := by
  obtain ⟨b, hb⟩ := finiteMinimum_attained c (fun b => f (hybrid S c b))
  exact ⟨hybrid S c b, hybrid_agrees S c b, hb.symm⟩

theorem omittedDrop_nonneg (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    0 ≤ omittedDrop f c S := by
  simpa [omittedDrop] using
    le_finiteMaximum c (fun b => f (hybrid (univ \ S) c b) - f b) c

theorem uniformCut_iff (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) (r : ℝ) :
    r < uniformCut f c S ↔
      Sufficient f c S r ∧ omittedDrop f c S < f c - r := by
  rw [uniformCut_eq, lt_min_iff, completionMinimum_iff]
  constructor <;> rintro ⟨hs, hd⟩ <;> exact ⟨hs, by linarith⟩

theorem all_reference_ceiling_iff (f : (∀ i, A i) → ℝ) (c : ∀ i, A i)
    (S : Finset ι) (r : ℝ) :
    (∀ μ : Reference (∀ i, A i), r < cutBound (owned μ f c) S) ↔
      Sufficient f c S r ∧ omittedDrop f c S < f c - r := by
  change (∀ μ : Reference (∀ i, A i),
    r < cutBound (fun U => μ.average (fun b => account f c b U)) S) ↔ _
  rw [cut_all_references_iff, ← lt_finiteMinimum_iff c]
  exact uniformCut_iff f c S r

/-- The same value bounds every distribution, not just the point references. -/
theorem uniformCut_le_reference (f : (∀ i, A i) → ℝ) (c : ∀ i, A i)
    (S : Finset ι) (μ : Reference (∀ i, A i)) :
    uniformCut f c S ≤ cutBound (owned μ f c) S := by
  calc
    uniformCut f c S ≤ μ.average (fun b => lower (coarse (cutMap S) (account f c b)) {true}) := by
      simp only [cut_lower_eq]
      have h := μ.average_mono (fun b => finiteMinimum_le c (fun b => cutBound (account f c b) S) b)
      simpa [uniformCut] using h
    _ ≤ lower (fun R => μ.average (fun b => coarse (cutMap S) (account f c b) R)) {true} :=
      lower_average μ (fun b => coarse (cutMap S) (account f c b)) {true}
    _ = cutBound (owned μ f c) S := cut_lower_eq (owned μ f c) S

theorem uniformCut_attained (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    ∃ b, cutBound (owned (Reference.point b) f c) S = uniformCut f c S := by
  obtain ⟨b, hb⟩ := finiteMinimum_attained c (fun b => cutBound (account f c b) S)
  have hp : owned (Reference.point b) f c = account f c b := by
    funext U
    simp [owned, account]
  exact ⟨b, by rw [hp]; exact hb.symm⟩

/-- The fixed cut works for all references iff BOTH source conditions hold. -/
theorem cut_certificate_iff (f : (∀ i, A i) → ℝ) (c : ∀ i, A i)
    (S : Finset ι) (r : ℝ) :
    (∀ μ : Reference (∀ i, A i), r < lower (coarse (cutMap S) (owned μ f c)) {true}) ↔
      Sufficient f c S r ∧ omittedDrop f c S < f c - r := by
  simp_rw [cut_lower_eq]
  exact all_reference_ceiling_iff f c S r

theorem compatible_grain_requires {κ : Type*} [DecidableEq κ] [Fintype κ]
    (π : ι → κ) (R : Finset κ) (f : (∀ i, A i) → ℝ) (c : ∀ i, A i)
    (S : Finset ι) (r : ℝ) (hS : blockPreimage π R = S)
    (h : ∀ μ : Reference (∀ i, A i), r < lower (coarse π (owned μ f c)) R) :
    Sufficient f c S r ∧ omittedDrop f c S < f c - r := by
  apply (all_reference_ceiling_iff f c S r).mp
  intro μ
  exact (h μ).trans_le (grain_ceiling_fixed π (owned μ f c) R S hS)

theorem compatible_grain_refusal {κ : Type*} [DecidableEq κ] [Fintype κ]
    (π : ι → κ) (R : Finset κ) (f : (∀ i, A i) → ℝ) (c : ∀ i, A i)
    (S : Finset ι) (r : ℝ) (hS : blockPreimage π R = S) (hb : uniformCut f c S ≤ r) :
    ¬∀ μ : Reference (∀ i, A i), r < lower (coarse π (owned μ f c)) R := by
  intro h
  exact (not_lt_of_ge hb) ((uniformCut_iff f c S r).mpr
    (compatible_grain_requires π R f c S r hS h))

theorem exists_compatible_certificate_iff (f : (∀ i, A i) → ℝ) (c : ∀ i, A i)
    (S : Finset ι) (r : ℝ) :
    (∃ π : ι → Bool, ∃ R : Finset Bool, blockPreimage π R = S ∧
      ∀ μ : Reference (∀ i, A i), r < lower (coarse π (owned μ f c)) R) ↔
      Sufficient f c S r ∧ omittedDrop f c S < f c - r := by
  constructor
  · rintro ⟨π, R, hS, h⟩
    exact compatible_grain_requires π R f c S r hS h
  · intro h
    exact ⟨cutMap S, {true}, cut_preimage_true S, (cut_certificate_iff f c S r).mpr h⟩

@[simp] theorem uniformCut_empty (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) :
    uniformCut f c ∅ = finiteMinimum c f := by
  simp [uniformCut, account]

@[simp] theorem completionMinimum_univ (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) :
    completionMinimum f c univ = f c := by
  simp [completionMinimum]

@[simp] theorem omittedDrop_univ (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) :
    omittedDrop f c univ = 0 := by
  simp [omittedDrop]

@[simp] theorem uniformCut_univ (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) :
    uniformCut f c univ = f c := by
  simp [uniformCut, account]

end Sources
end
end VerificationKernel.Mechanics.Recovered.DecidingComposition.SourceCeiling

end

section

/-! Shared-source identities sharpen the all-reference ceiling and identify its exact gap. -/

namespace VerificationKernel.Mechanics.Recovered.DecidingComposition.SourceCeiling
open Finset Deciding
noncomputable section
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : ι → Type*}

theorem restore_complement (S : Finset ι) (c b : ∀ i, A i) :
    hybrid (univ \ S) c (hybrid S c b) = c := by
  funext i
  by_cases hi : i ∈ S <;> simp [hybrid, hi]

def sourceDrop (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) (b : ∀ i, A i) : ℝ :=
  f (hybrid (univ \ S) c b) - f b

def localDrop (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) (b : ∀ i, A i) : ℝ :=
  f c - f (hybrid S c b)

theorem sourceDrop_restored (f : (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι) :
    sourceDrop f c S (hybrid S c b) = localDrop f c S b := by
  simp only [sourceDrop, localDrop, restore_complement]

variable [∀ i, Fintype (A i)]

theorem omittedDrop_ge_local (f : (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι) :
    localDrop f c S b ≤ omittedDrop f c S := by
  have h := le_finiteMaximum c (sourceDrop f c S) (hybrid S c b)
  rw [sourceDrop_restored] at h
  exact h

theorem localDrop_le_completion_loss (f : (∀ i, A i) → ℝ) (c b : ∀ i, A i) (S : Finset ι) :
    localDrop f c S b ≤ f c - completionMinimum f c S :=
  sub_le_sub_left (finiteMinimum_le c (fun b => f (hybrid S c b)) b) (f c)

theorem localDrop_maximum (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    finiteMaximum c (localDrop f c S) = f c - completionMinimum f c S := by
  apply le_antisymm
  · exact (finiteMaximum_le_iff c _ _).mpr (fun b => localDrop_le_completion_loss f c b S)
  · obtain ⟨b, hb⟩ := finiteMinimum_attained c (fun b => f (hybrid S c b))
    have h := le_finiteMaximum c (localDrop f c S) b
    change f c - f (hybrid S c b) ≤ _ at h
    rw [← hb] at h
    exact h

theorem omittedDrop_ge_completion_loss (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    f c - completionMinimum f c S ≤ omittedDrop f c S := by
  rw [← localDrop_maximum]
  exact (finiteMaximum_le_iff c _ _).mpr (fun b => omittedDrop_ge_local f c b S)

/-- The original source relation orders the two arms of the already proved minimum. -/
theorem uniformCut_sharp (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    uniformCut f c S = f c - omittedDrop f c S := by
  rw [uniformCut_eq]
  apply min_eq_right
  have h := omittedDrop_ge_completion_loss f c S
  linarith

theorem sharp_drop_implies_sufficient (f : (∀ i, A i) → ℝ) (c : ∀ i, A i)
    (S : Finset ι) (r : ℝ) (h : omittedDrop f c S < f c - r) : Sufficient f c S r := by
  apply (completionMinimum_iff f c S r).mp
  have hd := omittedDrop_ge_completion_loss f c S
  linarith

theorem all_reference_iff_drop (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) (r : ℝ) :
    (∀ μ : Reference (∀ i, A i), r < cutBound (owned μ f c) S) ↔
      omittedDrop f c S < f c - r := by
  rw [all_reference_ceiling_iff]
  exact ⟨And.right, fun h => ⟨sharp_drop_implies_sufficient f c S r h, h⟩⟩

theorem exists_compatible_certificate_iff_drop (f : (∀ i, A i) → ℝ)
    (c : ∀ i, A i) (S : Finset ι) (r : ℝ) :
    (∃ π : ι → Bool, ∃ R : Finset Bool, blockPreimage π R = S ∧
      ∀ μ : Reference (∀ i, A i), r < lower (coarse π (owned μ f c)) R) ↔
      omittedDrop f c S < f c - r := by
  rw [exists_compatible_certificate_iff]
  exact ⟨And.right, fun h => ⟨sharp_drop_implies_sufficient f c S r h, h⟩⟩

def certificateGap (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) : ℝ :=
  completionMinimum f c S - uniformCut f c S

theorem certificateGap_eq (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    certificateGap f c S = omittedDrop f c S - (f c - completionMinimum f c S) := by
  rw [certificateGap, uniformCut_sharp]
  ring

theorem certificateGap_nonneg (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    0 ≤ certificateGap f c S := by
  rw [certificateGap_eq]
  exact sub_nonneg.mpr (omittedDrop_ge_completion_loss f c S)

theorem certificateGap_zero_iff (f : (∀ i, A i) → ℝ) (c : ∀ i, A i) (S : Finset ι) :
    certificateGap f c S = 0 ↔ omittedDrop f c S = f c - completionMinimum f c S := by
  rw [certificateGap_eq, sub_eq_zero]

/-- A uniform common-source modulation law bounds the entire certificate gap. -/
theorem certificateGap_le_of_modulation (f : (∀ i, A i) → ℝ)
    (c : ∀ i, A i) (S : Finset ι) (ε : ℝ)
    (hmod : ∀ b, sourceDrop f c S b ≤ localDrop f c S b + ε) :
    certificateGap f c S ≤ ε := by
  have hD : omittedDrop f c S ≤ f c - completionMinimum f c S + ε := by
    apply (finiteMaximum_le_iff c (sourceDrop f c S) _).mpr
    intro b
    have hl := localDrop_le_completion_loss f c b S
    linarith [hmod b]
  rw [certificateGap_eq]
  linarith

/-- Rectangular additivity is sufficient, not asserted necessary, for zero gap. -/
theorem certificateGap_zero_of_rectangular (f : (∀ i, A i) → ℝ)
    (c : ∀ i, A i) (S : Finset ι)
    (hrect : ∀ b, f c + f b = f (hybrid S c b) + f (hybrid (univ \ S) c b)) :
    certificateGap f c S = 0 := by
  apply le_antisymm _ (certificateGap_nonneg f c S)
  apply certificateGap_le_of_modulation f c S 0
  intro b
  unfold sourceDrop localDrop
  linarith [hrect b]

theorem ceiling_exact_of_rectangular (f : (∀ i, A i) → ℝ)
    (c : ∀ i, A i) (S : Finset ι)
    (hrect : ∀ b, f c + f b = f (hybrid S c b) + f (hybrid (univ \ S) c b)) :
    uniformCut f c S = completionMinimum f c S := by
  have h := certificateGap_zero_of_rectangular f c S hrect
  exact (sub_eq_zero.mp h).symm

end
end VerificationKernel.Mechanics.Recovered.DecidingComposition.SourceCeiling

end

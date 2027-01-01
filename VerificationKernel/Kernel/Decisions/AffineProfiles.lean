import VerificationKernel.Kernel.Numerics.ConvexEnclosures
import VerificationKernel.Kernel.Source.CompleteRecords
import Mathlib.Analysis.Convex.Radon
import Mathlib.Data.Real.Basic

/-!
# Affine Profiles

Transport attained affine response profiles and bilateral support through a source relation.
-/

section

/-! Simultaneous affine upper-bound attainment reflects to an original source.
Helly then bounds a joint incompatibility by the shared feature dimension.
Neither arbitrary threshold feasibility nor a new Helly theorem is claimed. -/
namespace VerificationKernel.Mechanics.Recovered.SourceFaces
open Finset Set
variable {I X V : Type*} [AddCommGroup V] [Module ℝ V]

def Common (q : X → V) (read : I → V →ₗ[ℝ] ℝ) (bound : I → ℝ) (s : Finset I) : Prop :=
  ∃ x, ∀ i ∈ s, read i (q x) = bound i

/-- No convexity of the realized original image is required. -/
theorem hull_attainment_iff (q : X → V) (read : I → V →ₗ[ℝ] ℝ)
    (bound : I → ℝ) (s : Finset I)
    (hbound : ∀ x i, i ∈ s → read i (q x) ≤ bound i) :
    (∃ z ∈ convexHull ℝ (Set.range q), ∀ i ∈ s, read i z = bound i) ↔ Common q read bound s := by
  classical
  constructor
  · rintro ⟨z, hz, he⟩
    by_contra hn
    simp only [Common, not_exists, not_forall] at hn
    let L : V →ₗ[ℝ] ℝ := ∑ i ∈ s, read i
    have hstrict (x : X) : L (q x) < ∑ i ∈ s, bound i := by
      obtain ⟨i, himem, hine⟩ := hn x
      change (∑ i ∈ s, read i) (q x) < _
      simp only [LinearMap.sum_apply]
      exact sum_lt_sum (fun j hj => hbound x j hj)
        ⟨i, himem, lt_of_le_of_ne (hbound x i himem) hine⟩
    have hC : convexHull ℝ (Set.range q) ⊆ L ⁻¹' Set.Iio (∑ i ∈ s, bound i) :=
      convexHull_min (by rintro _ ⟨x, rfl⟩; exact hstrict x)
        ((convex_Iio (∑ i ∈ s, bound i)).linear_preimage L)
    have hl : L z < ∑ i ∈ s, bound i := hC hz
    have hzsum : L z = ∑ i ∈ s, bound i := by
      simp only [L, LinearMap.sum_apply]
      exact sum_congr rfl (fun i hi => he i hi)
    exact (ne_of_lt hl) hzsum
  · rintro ⟨x, hx⟩
    exact ⟨q x, subset_convexHull ℝ (Set.range q) ⟨x, rfl⟩, hx⟩

section FiniteDimension
variable [FiniteDimensional ℝ V]

/-- The small-family witnesses are original sources; a convex-hull point alone
does not supply the conclusion until hull_attainment_iff reflects it. -/
theorem common_iff_small (q : X → V) (read : I → V →ₗ[ℝ] ℝ)
    (bound : I → ℝ) (s : Finset I) (base : X)
    (hbound : ∀ x i, i ∈ s → read i (q x) ≤ bound i) :
    Common q read bound s ↔
      ∀ t ⊆ s, t.card ≤ Module.finrank ℝ V + 1 → Common q read bound t := by
  classical
  constructor
  · rintro ⟨x, hx⟩ t hts _
    exact ⟨x, fun i hi => hx i (hts hi)⟩
  · intro hsmall
    by_cases hs : s.Nonempty
    · let face (i : I) : Set V := convexHull ℝ (Set.range q) ∩ read i ⁻¹' {bound i}
      have hconvex (i : I) (_hi : i ∈ s) : Convex ℝ (face i) :=
        (convex_convexHull ℝ (Set.range q)).inter ((convex_singleton (bound i)).linear_preimage (read i))
      have hinter (t : Finset I) (hts : t ⊆ s) (hc : t.card ≤ Module.finrank ℝ V + 1) :
          (⋂ i ∈ t, face i).Nonempty := by
        obtain ⟨x, hx⟩ := hsmall t hts hc
        refine ⟨q x, ?_⟩
        simp only [Set.mem_iInter]
        intro i hi
        exact ⟨subset_convexHull ℝ (Set.range q) ⟨x, rfl⟩, hx i hi⟩
      obtain ⟨z, hz⟩ := Convex.helly_theorem' hconvex hinter
      have hfaces : ∀ i ∈ s, z ∈ face i := by simpa only [Set.mem_iInter] using hz
      obtain ⟨i, hi⟩ := hs
      apply (hull_attainment_iff q read bound s hbound).mp
      exact ⟨z, (hfaces i hi).1, fun j hj => (hfaces j hj).2⟩
    · refine ⟨base, fun i hi => ?_⟩
      exact (hs ⟨i, hi⟩).elim

theorem no_common_iff_small_obstruction (q : X → V) (read : I → V →ₗ[ℝ] ℝ)
    (bound : I → ℝ) (s : Finset I) (base : X)
    (hbound : ∀ x i, i ∈ s → read i (q x) ≤ bound i) :
    ¬Common q read bound s ↔
      ∃ t ⊆ s, t.card ≤ Module.finrank ℝ V + 1 ∧ ¬Common q read bound t := by
  rw [common_iff_small q read bound s base hbound]
  push Not
  rfl

end FiniteDimension
end VerificationKernel.Mechanics.Recovered.SourceFaces

end

section

/-! A source-derived least one-sided separator for universal local support
composition. This profile is not a complete behavioral or future state. -/
namespace VerificationKernel.Mechanics.Recovered.SourceProfile
open SourceJoin ConditionedSupport
noncomputable section
variable {X L R C : Type*}

def row (D : Set X) (left : X → L) (right : X → R) (a : L) : Set R :=
  {b | ∃ x ∈ D, left x = a ∧ right x = b}

def Separates (D : Set X) (left : X → L) (right : X → R) (label : L → C) : Prop :=
  ∀ c, Recombinable {x | x ∈ D ∧ label (left x) = c} left right

/-- Only realized left views are constrained. Empty cells remain admissible. -/
theorem separates_iff_rows (D : Set X) (left : X → L) (right : X → R) (label : L → C) :
    Separates D left right label ↔
      ∀ x ∈ D, ∀ y ∈ D, label (left x) = label (left y) →
        row D left right (left x) = row D left right (left y) := by
  constructor
  · intro sep
    have transfer : ∀ x ∈ D, ∀ y ∈ D, label (left x) = label (left y) →
        row D left right (left x) ⊆ row D left right (left y) := by
      intro x hx y hy hlabel b hb
      obtain ⟨z, hz, hzl, hzr⟩ := hb
      have hzlabel : label (left z) = label (left y) := by rw [hzl, hlabel]
      obtain ⟨w, hw, hwl, hwr⟩ := sep (label (left y)) y ⟨hy, rfl⟩ z ⟨hz, hzlabel⟩
      exact ⟨w, hw.1, hwl, hwr.trans hzr⟩
    intro x hx y hy he
    exact Set.Subset.antisymm (transfer x hx y hy he) (transfer y hy x hx he.symm)
  · intro hrows c x hx y hy
    have he := hrows x hx.1 y hy.1 (hx.2.trans hy.2.symm)
    have hb : right y ∈ row D left right (left y) := ⟨y, hy.1, rfl, rfl⟩
    rw [← he] at hb
    obtain ⟨z, hz, hzl, hzr⟩ := hb
    exact ⟨z, ⟨hz, by rw [hzl]; exact hx.2⟩, hzl, hzr⟩

theorem canonical_separates (D : Set X) (left : X → L) (right : X → R) :
    Separates D left right (row D left right) :=
  (separates_iff_rows D left right _).mpr (fun _ _ _ _ he => he)

/-- A bound on the declared separator class, not on minimal program state. -/
theorem label_card_lower_bound {I : Type*} [Fintype I] [Fintype C]
    (D : Set X) (left : X → L) (right : X → R) (label : L → C)
    (sep : Separates D left right label) (witness : I → X)
    (admitted : ∀ i, witness i ∈ D)
    (different : Function.Injective (fun i => row D left right (left (witness i)))) :
    Fintype.card I ≤ Fintype.card C := by
  apply Fintype.card_le_of_injective (fun i => label (left (witness i)))
  intro i j he
  apply different
  exact (separates_iff_rows D left right label).mp sep
    (witness i) (admitted i) (witness j) (admitted j) he

theorem profile_maximum [Fintype X] (D : Set X) (left : X → L) (right : X → R)
    (x : X) (hx : x ∈ D) (F : L → ℝ) (G : R → ℝ) :
    let cell := {z | z ∈ D ∧ row D left right (left z) = row D left right (left x)}
    let base : cell := ⟨x, hx, rfl⟩
    regionMaximum cell base (fun z => F (left z) + G (right z)) =
      regionMaximum cell base (fun z => F (left z)) +
      regionMaximum cell base (fun z => G (right z)) := by
  exact maximum_add
    {z | z ∈ D ∧ row D left right (left z) = row D left right (left x)}
    ⟨x, hx, rfl⟩ left right
    (canonical_separates D left right (row D left right (left x))) F G

end
end VerificationKernel.Mechanics.Recovered.SourceProfile

end

section

/-! Consumer-specific geometry of realized conditional source features.
Convex hulls preserve these linear supports, not arbitrary nonlinear readers
or feasibility of their interior points. Maxima still have original witnesses. -/
namespace VerificationKernel.Mechanics.Recovered.AffineProfile
open SourceProfile ConditionedSupport
noncomputable section
variable {X L V : Type*} [AddCommGroup V] [Module ℝ V]

def profile (D : Set X) (left : X → L) (phi : X → V) (a : L) : Set V :=
  convexHull ℝ (row D left phi a)

variable [Fintype X]

def support (D : Set X) (left : X → L) (phi : X → V)
    (x : X) (hx : x ∈ D) (read : V →ₗ[ℝ] ℝ) : ℝ :=
  regionMaximum {z | z ∈ D ∧ left z = left x} ⟨x, hx, rfl⟩ (fun z => read (phi z))

theorem read_le_support (D : Set X) (left : X → L) (phi : X → V)
    (x : X) (hx : x ∈ D) (read : V →ₗ[ℝ] ℝ)
    (v : V) (hv : v ∈ profile D left phi (left x)) :
    read v ≤ support D left phi x hx read := by
  have hC : profile D left phi (left x) ⊆
      read ⁻¹' Set.Iic (support D left phi x hx read) := by
    apply convexHull_min
    · rintro u ⟨z, hz, hl, rfl⟩
      exact le_regionMaximum {z | z ∈ D ∧ left z = left x}
        ⟨x, hx, rfl⟩ (fun z => read (phi z)) z ⟨hz, hl⟩
    · exact (convex_Iic _).linear_preimage read
  exact hC hv

theorem support_attained (D : Set X) (left : X → L) (phi : X → V)
    (x : X) (hx : x ∈ D) (read : V →ₗ[ℝ] ℝ) :
    ∃ z ∈ D, left z = left x ∧ read (phi z) = support D left phi x hx read := by
  obtain ⟨z, ⟨hz, hl⟩, he⟩ := regionMaximum_attained
    {z | z ∈ D ∧ left z = left x} ⟨x, hx, rfl⟩ (fun z => read (phi z))
  exact ⟨z, hz, hl, he.symm⟩

theorem support_eq_of_profile_eq (D : Set X) (left : X → L) (phi : X → V)
    (x y : X) (hx : x ∈ D) (hy : y ∈ D)
    (same : profile D left phi (left x) = profile D left phi (left y))
    (read : V →ₗ[ℝ] ℝ) :
    support D left phi x hx read = support D left phi y hy read := by
  have bound (a b : X) (ha : a ∈ D) (hb : b ∈ D)
      (he : profile D left phi (left a) = profile D left phi (left b)) :
      support D left phi a ha read ≤ support D left phi b hb read := by
    obtain ⟨z, hz, hl, hr⟩ := support_attained D left phi a ha read
    rw [← hr]
    apply read_le_support D left phi b hb read
    rw [← he]
    exact subset_convexHull ℝ _ ⟨z, hz, hl, rfl⟩
  exact le_antisymm (bound x y hx hy same) (bound y x hy hx same.symm)

end
end VerificationKernel.Mechanics.Recovered.AffineProfile

end

section

/-! Exact source-incidence evolution: condition the common source, then retain
all old profiles that the actual left update identifies. -/
namespace VerificationKernel.Mechanics.Recovered.ProfileTransport
open SourceProfile
variable {X Y L R L' R' : Type*}

theorem guarded_row (D : Set X) (left : X → L) (right : X → R)
    (guard : L → R → Prop) (a : L) :
    row {x | x ∈ D ∧ guard (left x) (right x)} left right a =
      {b | b ∈ row D left right a ∧ guard a b} := by
  ext b
  constructor
  · rintro ⟨x, ⟨hx, hg⟩, hl, hr⟩
    exact ⟨⟨x, hx, hl, hr⟩, by rwa [hl, hr] at hg⟩
  · rintro ⟨⟨x, hx, hl, hr⟩, hg⟩
    exact ⟨x, ⟨hx, by rwa [hl, hr]⟩, hl, hr⟩

theorem image_row (D : Set X) (left : X → L) (right : X → R)
    (step : X → Y) (nextLeft : Y → L') (nextRight : Y → R')
    (f : L → L') (g : R → R')
    (hl : ∀ x ∈ D, nextLeft (step x) = f (left x))
    (hr : ∀ x ∈ D, nextRight (step x) = g (right x)) (a' : L') :
    row (step '' D) nextLeft nextRight a' =
      {b' | ∃ a, f a = a' ∧ b' ∈ g '' row D left right a} := by
  ext b'
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, hyl, hyr⟩
    exact ⟨left x, (hl x hx).symm.trans hyl,
      right x, ⟨x, hx, rfl, rfl⟩, (hr x hx).symm.trans hyr⟩
  · rintro ⟨a, ha, b, ⟨x, hx, hxl, hxr⟩, hb⟩
    refine ⟨step x, ⟨x, hx, rfl⟩, ?_, ?_⟩
    · rw [hl x hx, hxl, ha]
    · rw [hr x hx, hxr, hb]

/-- This exact condition is weaker than an injective left update. -/
theorem image_rows_descend_iff (D : Set X) (left : X → L) (right : X → R)
    (step : X → Y) (nextLeft : Y → L') (nextRight : Y → R')
    (f : L → L') (g : R → R')
    (hl : ∀ x ∈ D, nextLeft (step x) = f (left x))
    (hr : ∀ x ∈ D, nextRight (step x) = g (right x)) :
    (∀ x ∈ D, row (step '' D) nextLeft nextRight (f (left x)) =
      g '' row D left right (left x)) ↔
    (∀ x ∈ D, ∀ y ∈ D, f (left x) = f (left y) →
      g '' row D left right (left x) = g '' row D left right (left y)) := by
  constructor
  · intro exactRows x hx y hy he
    rw [← exactRows x hx, ← exactRows y hy, he]
  · intro compatible x hx
    rw [image_row D left right step nextLeft nextRight f g hl hr]
    ext b'
    constructor
    · rintro ⟨a, ha, b, ⟨z, hz, hzl, hzr⟩, hb⟩
      have he : f (left z) = f (left x) := by rw [hzl, ha]
      have member : b' ∈ g '' row D left right (left z) :=
        ⟨b, ⟨z, hz, rfl, hzr⟩, hb⟩
      rwa [compatible z hz x hx he] at member
    · intro hb
      exact ⟨left x, rfl, hb⟩

/-- Equality of current profiles is successor-stable under the exact alias
condition. This alone supplies neither outputs nor all future step contracts. -/
theorem profile_equality_preserved (D : Set X) (left : X → L) (right : X → R)
    (step : X → Y) (nextLeft : Y → L') (nextRight : Y → R')
    (f : L → L') (g : R → R')
    (hl : ∀ x ∈ D, nextLeft (step x) = f (left x))
    (hr : ∀ x ∈ D, nextRight (step x) = g (right x))
    (compatible : ∀ x ∈ D, ∀ y ∈ D, f (left x) = f (left y) →
      g '' row D left right (left x) = g '' row D left right (left y))
    (x y : X) (hx : x ∈ D) (hy : y ∈ D)
    (same : row D left right (left x) = row D left right (left y)) :
    row (step '' D) nextLeft nextRight (nextLeft (step x)) =
      row (step '' D) nextLeft nextRight (nextLeft (step y)) := by
  have he := (image_rows_descend_iff D left right step nextLeft nextRight f g hl hr).mpr compatible
  rw [hl x hx, hl y hy, he x hx, he y hy, same]

end VerificationKernel.Mechanics.Recovered.ProfileTransport

end

section

/-! Exact conditional elimination evaluates the CURRENT source coefficient
against a reusable profile. The message is an upper support, not a point score. -/
namespace VerificationKernel.Mechanics.Recovered.BilateralSupport
open AffineProfile ConditionedSupport
noncomputable section
variable {X L V C : Type*} [Fintype X] [AddCommGroup V] [Module ℝ V]

def message (D : Set X) (left : X → L) (phi : X → V)
    (label : L → C) (template : C → D) (B : L → ℝ) (w : L → V →ₗ[ℝ] ℝ) (x : X) : ℝ :=
  B (left x) + support D left phi (template (label (left x)))
    (template (label (left x))).property (w (left x))

theorem field_le_message (D : Set X) (left : X → L) (phi : X → V)
    (label : L → C) (template : C → D) (B : L → ℝ) (w : L → V →ₗ[ℝ] ℝ)
    (x : X) (hx : x ∈ D)
    (same : profile D left phi (left x) =
      profile D left phi (left (template (label (left x))))) :
    B (left x) + w (left x) (phi x) ≤ message D left phi label template B w x := by
  unfold message
  apply add_le_add le_rfl
  rw [← support_eq_of_profile_eq D left phi x _ hx
    (template (label (left x))).property same (w (left x))]
  exact read_le_support D left phi x hx (w (left x)) (phi x)
    (subset_convexHull ℝ _ ⟨x, hx, rfl, rfl⟩)

theorem message_attained_at_left (D : Set X) (left : X → L) (phi : X → V)
    (label : L → C) (template : C → D) (B : L → ℝ) (w : L → V →ₗ[ℝ] ℝ)
    (x : X) (hx : x ∈ D)
    (same : profile D left phi (left x) =
      profile D left phi (left (template (label (left x))))) :
    ∃ z ∈ D, left z = left x ∧
      B (left z) + w (left z) (phi z) = message D left phi label template B w x := by
  obtain ⟨z, hz, hl, hr⟩ := support_attained D left phi x hx (w (left x))
  refine ⟨z, hz, hl, ?_⟩
  unfold message
  rw [hl, hr, support_eq_of_profile_eq D left phi x _ hx
    (template (label (left x))).property same (w (left x))]

theorem maximum_eq (D : Set X) (base : D) (left : X → L) (phi : X → V)
    (label : L → C) (template : C → D) (B : L → ℝ) (w : L → V →ₗ[ℝ] ℝ)
    (same : ∀ x ∈ D, profile D left phi (left x) =
      profile D left phi (left (template (label (left x))))) :
    regionMaximum D base (fun x => B (left x) + w (left x) (phi x)) =
      regionMaximum D base (message D left phi label template B w) := by
  apply le_antisymm
  · apply (regionMaximum_le_iff D base _ _).mpr
    intro x hx
    exact (field_le_message D left phi label template B w x hx (same x hx)).trans
      (le_regionMaximum D base (message D left phi label template B w) x hx)
  · apply (regionMaximum_le_iff D base _ _).mpr
    intro x hx
    obtain ⟨z, hz, _, he⟩ := message_attained_at_left D left phi label template B w x hx (same x hx)
    rw [← he]
    exact le_regionMaximum D base (fun x => B (left x) + w (left x) (phi x)) z hz

end
end VerificationKernel.Mechanics.Recovered.BilateralSupport

end

section

/-! An exact update condition for the declared affine-reader class.
The actual source image is retained; hull mixtures are never source witnesses. -/
namespace VerificationKernel.Mechanics.Recovered.AffineProfileTransport
open SourceProfile AffineProfile
variable {X Y L L' V W : Type*}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem image_profiles_descend_iff (D : Set X) (left : X → L) (phi : X → V)
    (step : X → Y) (nextLeft : Y → L') (nextPhi : Y → W)
    (f : L → L') (A : V →ᵃ[ℝ] W)
    (hl : ∀ x ∈ D, nextLeft (step x) = f (left x))
    (hp : ∀ x ∈ D, nextPhi (step x) = A (phi x)) :
    (∀ x ∈ D, profile (step '' D) nextLeft nextPhi (f (left x)) =
      A '' profile D left phi (left x)) ↔
    (∀ x ∈ D, ∀ y ∈ D, f (left x) = f (left y) →
      A '' profile D left phi (left x) = A '' profile D left phi (left y)) := by
  constructor
  · intro exactProfiles x hx y hy he
    rw [← exactProfiles x hx, ← exactProfiles y hy, he]
  · intro compatible x hx
    apply Set.Subset.antisymm
    · apply convexHull_min
      · intro u hu
        rw [ProfileTransport.image_row D left phi step nextLeft nextPhi f A hl hp] at hu
        obtain ⟨a, ha, v, ⟨z, hz, hzl, hzp⟩, rfl⟩ := hu
        have he : f (left z) = f (left x) := by rw [hzl, ha]
        have member : A v ∈ A '' profile D left phi (left z) :=
          ⟨v, subset_convexHull ℝ _ ⟨z, hz, rfl, hzp⟩, rfl⟩
        rwa [compatible z hz x hx he] at member
      · exact (convex_convexHull ℝ _).affine_image A
    · change A '' convexHull ℝ (row D left phi (left x)) ⊆
        convexHull ℝ (row (step '' D) nextLeft nextPhi (f (left x)))
      rw [A.image_convexHull]
      apply convexHull_mono
      intro u hu
      rw [ProfileTransport.image_row D left phi step nextLeft nextPhi f A hl hp]
      exact ⟨left x, rfl, hu⟩

theorem profile_equality_preserved (D : Set X) (left : X → L) (phi : X → V)
    (step : X → Y) (nextLeft : Y → L') (nextPhi : Y → W)
    (f : L → L') (A : V →ᵃ[ℝ] W)
    (hl : ∀ x ∈ D, nextLeft (step x) = f (left x))
    (hp : ∀ x ∈ D, nextPhi (step x) = A (phi x))
    (compatible : ∀ x ∈ D, ∀ y ∈ D, f (left x) = f (left y) →
      A '' profile D left phi (left x) = A '' profile D left phi (left y))
    (x y : X) (hx : x ∈ D) (hy : y ∈ D)
    (same : profile D left phi (left x) = profile D left phi (left y)) :
    profile (step '' D) nextLeft nextPhi (nextLeft (step x)) =
      profile (step '' D) nextLeft nextPhi (nextLeft (step y)) := by
  have he := (image_profiles_descend_iff D left phi step nextLeft nextPhi f A hl hp).mpr compatible
  rw [hl x hx, hl y hy, he x hx, he y hy, same]

end VerificationKernel.Mechanics.Recovered.AffineProfileTransport

end

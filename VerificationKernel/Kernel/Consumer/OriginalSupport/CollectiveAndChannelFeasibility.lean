import VerificationKernel.Kernel.Consumer.OriginalSupport.ResponseAndQuadraticPullback
import VerificationKernel.Kernel.Consumer.MomentRevision
import VerificationKernel.Kernel.Consumer.QuadraticDemand

/-! Collective radial support, source enclosure floors, and shared-channel gain/offset feasibility. -/

section

/-! Recover the scale slack of the complete signed quadratic consumer.
The remaining angular/native slacks and source applicability stay explicit. -/
namespace VerificationKernel.Mechanics.Recovered.CollectiveRadialSupport
open Finset
noncomputable section

def radial (B E C : ℝ) : ℝ := B-2*Real.sqrt (E*C)

theorem energy_nonneg {I : Type*} (s : Finset I) (k a : I → ℝ)
    (hk : ∀ i ∈ s, 0≤k i) : 0≤∑ i ∈ s, k i*(a i)^2 :=
  CompleteQuadraticCondition.factor_nonnegative s k a hk

theorem absolute_read_nonneg {I : Type*} (s : Finset I) (k r a : I → ℝ)
    (hk : ∀ i ∈ s, 0≤k i) (hr : ∀ i ∈ s, 0≤r i) :
    0≤∑ i ∈ s, k i*r i*|a i| :=
  sum_nonneg (fun i hi => mul_nonneg (mul_nonneg (hk i hi) (hr i hi)) (abs_nonneg _))

theorem weighted_absolute_square {I : Type*} (s : Finset I) (k r a : I → ℝ)
    (hk : ∀ i ∈ s, 0≤k i) :
    (∑ i ∈ s, k i*r i*|a i|)^2 ≤
      (∑ i ∈ s, k i*(a i)^2)*(∑ i ∈ s, k i*(r i)^2) := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi => mul_nonneg (hk i hi) (sq_nonneg (a i)))
    (fun i hi => mul_nonneg (hk i hi) (sq_nonneg (r i)))
  intro i _
  simp only [mul_pow, sq_abs]
  ring_nf
  rfl

theorem absolute_le_radical (E C H : ℝ) (hE : 0≤E) (hC : 0≤C)
    (square : H^2≤E*C) : H≤Real.sqrt (E*C) := by
  have hroot := Real.sqrt_nonneg (E*C)
  have hsquare := Real.sq_sqrt (mul_nonneg hE hC)
  nlinarith

theorem negative_response_account (k r a : ℝ) :
    (-4*k*r)*max a 0 = -2*k*r*a-2*k*r*|a| := by
  by_cases h : 0≤a
  · rw [max_eq_left h, abs_of_nonneg h]; ring
  · rw [max_eq_right (le_of_not_ge h), abs_of_nonpos (le_of_not_ge h)]; ring

/-- The positive tangents and complete native allowance are already in S. -/
theorem complete_lower (actual B E C H S : ℝ)
    (head : actual=B-2*H+S) (hE : 0≤E) (hC : 0≤C)
    (hS : 0≤S) (square : H^2≤E*C) : radial B E C≤actual := by
  have h := absolute_le_radical E C H hE hC square
  rw [radial, head]
  linarith

theorem scale_refund (B E C : ℝ) (hE : 0≤E) (hC : 0≤C) :
    radial B E C-(B-E-C)=(Real.sqrt E-Real.sqrt C)^2 := by
  rw [radial, Real.sqrt_mul hE, sub_sq, Real.sq_sqrt hE, Real.sq_sqrt hC]
  ring

theorem dominates_quadratic (B E C : ℝ) (hE : 0≤E) (hC : 0≤C) :
    B-E-C≤radial B E C := by
  have h := scale_refund B E C hE hC
  nlinarith [sq_nonneg (Real.sqrt E-Real.sqrt C)]

theorem complete_slack (actual B E C H S : ℝ)
    (head : actual=B-2*H+S) :
    actual-radial B E C=S+2*(Real.sqrt (E*C)-H) := by
  rw [head,radial]
  ring

/-- Squaring preserves the condition only with its original orientation. -/
theorem weak_condition (B E C target : ℝ) (hE : 0≤E) (hC : 0≤C) :
    target≤radial B E C ↔ 0≤B-target ∧ 4*C*E≤(B-target)^2 := by
  have hn := Real.sqrt_nonneg (E*C)
  have hs := Real.sq_sqrt (mul_nonneg hE hC)
  rw [radial]
  constructor
  · intro h
    constructor
    · linarith
    · nlinarith [sq_nonneg (B-target-2*Real.sqrt (E*C))]
  · rintro ⟨ho,hq⟩
    nlinarith

theorem strict_condition (B E C target : ℝ) (hE : 0≤E) (hC : 0≤C) :
    target<radial B E C ↔ 0<B-target ∧ 4*C*E<(B-target)^2 := by
  have hn := Real.sqrt_nonneg (E*C)
  have hs := Real.sq_sqrt (mul_nonneg hE hC)
  rw [radial]
  constructor
  · intro h
    have hp : 0<B-target-2*Real.sqrt (E*C) := by linarith
    have hm : 0<(B-target-2*Real.sqrt (E*C))*(B-target+2*Real.sqrt (E*C)) :=
      mul_pos hp (by linarith)
    constructor <;> nlinarith
  · rintro ⟨ho,hq⟩
    nlinarith

theorem scaled_magnitude_energy {I : Type*} (s : Finset I) (k r a : I → ℝ)
    (scale : ℝ) (ha : ∀ i ∈ s, |a i|=scale*r i) :
    (∑ i ∈ s, k i*(a i)^2)=scale^2*(∑ i ∈ s, k i*(r i)^2) ∧
    (∑ i ∈ s, k i*r i*|a i|)=scale*(∑ i ∈ s, k i*(r i)^2) := by
  constructor
  · rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have h := congrArg (fun x : ℝ => x^2) (ha i hi)
    rw [sq_abs] at h
    rw [h]
    ring
  · rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [ha i hi]
    ring

theorem radial_ray_contact (B C scale : ℝ) (hC : 0≤C) (hs : 0≤scale) :
    radial B (scale^2*C) C=B-2*(scale*C) := by
  have h : (scale^2*C)*C=(scale*C)^2 := by ring
  rw [radial,h,Real.sqrt_sq (mul_nonneg hs hC)]

theorem zero_bank (B E : ℝ) : radial B E 0=B := by simp [radial]

/-- Complete source rows, including contacts, supply BOTH sides of the test. -/
theorem joined_record_condition {V I : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset I) (k : I → ℝ) (rows : I → V →ₗ[ℝ] ℝ)
    (linear : V →ₗ[ℝ] ℝ) (x : V) (c C target actual : ℝ)
    (hk : ∀ i ∈ s, 0≤k i) (hC : 0≤C)
    (head : radial (c+linear x) (DirectedQuadraticRead.records s k rows x x) C≤actual)
    (orientation : 0≤c+linear x-target)
    (quadratic : 4*C*(DirectedQuadraticRead.records s k rows x x)≤(c+linear x-target)^2) :
    target≤actual := by
  have he := DirectedQuadraticRead.records_nonneg s k rows hk x
  exact ((weak_condition (c+linear x) _ C target he hC).mpr ⟨orientation,quadratic⟩).trans head

theorem strict_improvement_control :
    (10 : ℝ)+(-4/2)*(12/5)-(12/5)^2-1 = -39/25 ∧
    radial (10+(-4/2)*(12/5)) ((12/5)^2) 1 = 2/5 := by
  constructor
  · norm_num
  · rw [radial, mul_one, Real.sqrt_sq (by norm_num : (0 : ℝ)≤12/5)]
    norm_num

end
end VerificationKernel.Mechanics.Recovered.CollectiveRadialSupport

end

section

/-! A floor of a fixed enclosure method is not a source counterexample.
The caller must establish isotony of its complete traversal; changing the
joint carrier or its primitive proof rules changes the method. -/
namespace VerificationKernel.Mechanics.Recovered.SourceEnclosureFloor

theorem refinement_obstruction {X : Type*} (lower : Set X → ℝ)
    (isotoneSupport : Antitone lower) (x : X) (D : Set X) (target : ℝ)
    (inside : x∈D) (point : lower {x}<target) : lower D<target := by
  have hs : ({x} : Set X)⊆D := Set.singleton_subset_iff.mpr inside
  exact lt_of_le_of_lt (isotoneSupport hs) point

theorem no_complete_certified_cover {X I : Type*} (lower : Set X → ℝ)
    (isotoneSupport : Antitone lower) (regions : I → Set X) (x : X) (target : ℝ)
    (covered : ∃ i, x∈regions i) (point : lower {x}<target) :
    ¬(∀ i, target≤lower (regions i)) := by
  intro all
  obtain ⟨i,hi⟩ := covered
  have h := refinement_obstruction lower isotoneSupport x (regions i) target hi point
  exact (not_lt_of_ge (all i)) h

/-- The independent box's carried spread, own native allowance and proof-grid
increments are explicit. No one of these is an observed native discrepancy. -/
theorem width_account (center spread contact lowerGrid upperGrid : ℝ) :
    (center+spread+contact+upperGrid)-(center-spread-contact-lowerGrid)=
      2*spread+2*contact+lowerGrid+upperGrid := by ring

/-- An inadequate lower certificate is compatible with a positive source. -/
theorem lower_failure_not_source_failure :
    ∃ (actual lower : ℝ → ℝ), (∀ x, lower x≤actual x) ∧
      (∀ x, lower x<0) ∧ (∀ x, 0<actual x) := by
  refine ⟨fun _ => 1,fun _ => -1,?_,?_,?_⟩ <;> intro x <;> norm_num

end VerificationKernel.Mechanics.Recovered.SourceEnclosureFloor

end

section

/-! One shared gain/offset constrains all positions. Exact elimination below
is for the declared interval carrier, not for the original source image. -/
namespace VerificationKernel.Mechanics.Recovered.SharedChannelFeasibility
open DecidingComposition.SourceCeiling

theorem ordered_update (x p g b ep es er : ℝ) :
    x + ((g*p+ep)+b+es)+er = x+g*p+b+(ep+es+er) := by ring

theorem sum_contact_bound (ep es er Ep Es Er : ℝ)
    (hp : |ep|≤Ep) (hs : |es|≤Es) (hr : |er|≤Er) :
    |ep+es+er|≤Ep+Es+Er := by
  have h1 := abs_add_le ep es
  have h2 := abs_add_le (ep+es) er
  linarith

theorem common_offset_nonexpansive (u v b : ℝ) :
    |max (u+b) 0-max (v+b) 0|≤|u-v| := by
  simpa only [add_sub_add_right_eq_sub] using abs_max_sub_max_le_abs (u+b) (v+b) (0:ℝ)

theorem positive_response_lower (x p g b e y uX uP E : ℝ)
    (hg : 0≤g) (hx : x≤uX) (hp : p≤uP) (he : e≤E)
    (hy : y=max (x+g*p+b+e) 0) (hpos : 0<y) :
    y-uX-E-g*uP≤b := by
  have hz : 0≤x+g*p+b+e := by
    by_contra h
    have hneg := le_of_lt (lt_of_not_ge h)
    rw [max_eq_right hneg] at hy
    linarith
  rw [max_eq_left hz] at hy
  have hgp := mul_le_mul_of_nonneg_left hp hg
  linarith

theorem response_upper (x p g b e y lX lP E : ℝ)
    (hg : 0≤g) (hx : lX≤x) (hp : lP≤p) (he : -E≤e)
    (hy : y=max (x+g*p+b+e) 0) :
    b≤y-lX+E-g*lP := by
  have hz : x+g*p+b+e≤y := by rw [hy]; exact le_max_left _ _
  have hgp := mul_le_mul_of_nonneg_left hp hg
  linarith

/-- The zero output has an upper offset condition but no positive lower one. -/
theorem interval_response_iff (lo hi b y : ℝ) (horder : lo≤hi) :
    (∃ v, lo≤v ∧ v≤hi ∧ y=max (v+b) 0) ↔
      0≤y ∧ b≤y-lo ∧ (0<y → y-hi≤b) := by
  constructor
  · rintro ⟨v, hl, hh, rfl⟩
    refine ⟨le_max_right _ _, by linarith [le_max_left (v+b) 0], fun hpos => ?_⟩
    have hvn : 0 ≤ v + b := by
      by_contra h; rw [max_eq_right (le_of_lt (lt_of_not_ge h))] at hpos; exact lt_irrefl _ hpos
    rw [max_eq_left hvn]; linarith
  · rintro ⟨hyn, hb, hpos⟩
    by_cases hy : 0 < y
    · exact ⟨y-b, by linarith, by linarith [hpos hy], by rw [sub_add_cancel, max_eq_left hyn]⟩
    · exact ⟨lo, le_rfl, horder, by rw [show y = 0 by linarith, max_eq_right (by linarith : lo+b≤0)]⟩

theorem projected_pair (yi yj uXi lXj Ei Ej uPi lPj g b : ℝ)
    (hl : yi-uXi-Ei-g*uPi≤b) (hu : b≤yj-lXj+Ej-g*lPj) :
    yi-yj-uXi+lXj-Ei-Ej≤g*(uPi-lPj) := by nlinarith

theorem exists_common_offset_iff {I J : Type*} [Fintype I]
    (i0 : I) (L : I → ℝ) (U : J → ℝ) :
    (∃ b, (∀ i, L i≤b) ∧ (∀ j, b≤U j)) ↔ ∀ i j, L i≤U j := by
  constructor
  · rintro ⟨b,hl,hu⟩ i j
    exact le_trans (hl i) (hu j)
  · intro h
    refine ⟨finiteMaximum i0 L,le_finiteMaximum i0 L,?_⟩
    intro j
    exact (finiteMaximum_le_iff i0 L (U j)).mpr (fun i => h i j)

theorem shared_gain_elimination {I J : Type*} [Fintype I] (i0 : I)
    (lm lc : I → ℝ) (um uc : J → ℝ) (gL gU : ℝ) :
    (∃ g b, gL≤g ∧ g≤gU ∧ (∀ i, lm i*g+lc i≤b) ∧
      (∀ j, b≤um j*g+uc j)) ↔
    ∃ g, gL≤g ∧ g≤gU ∧ ∀ i j, (lm i-um j)*g≤uc j-lc i := by
  constructor
  · rintro ⟨g,b,hgl,hgu,hl,hu⟩
    refine ⟨g,hgl,hgu,?_⟩
    intro i j
    nlinarith [hl i,hu j]
  · rintro ⟨g,hgl,hgu,h⟩
    have hp : ∀ i j, lm i*g+lc i≤um j*g+uc j := by
      intro i j
      nlinarith [h i j]
    obtain ⟨b,hl,hu⟩ := (exists_common_offset_iff i0
      (fun i => lm i*g+lc i) (fun j => um j*g+uc j)).mpr hp
    exact ⟨g,b,hgl,hgu,hl,hu⟩

theorem positive_coefficient (a c g : ℝ) (ha : 0<a) :
    a*g≤c ↔ g≤c/a := by rw [le_div_iff₀ ha]; rw [mul_comm]

theorem negative_coefficient (a c g : ℝ) (ha : a<0) :
    a*g≤c ↔ c/a≤g := by rw [div_le_iff_of_neg ha]; rw [mul_comm]

theorem empty_gain_interval (g low high : ℝ)
    (hl : low≤g) (hu : g≤high) (hempty : high<low) : False := by linarith

theorem impossible_constant (g c : ℝ) (h : (0:ℝ)*g≤c) (hc : c<0) : False := by
  simp only [zero_mul] at h
  linarith

/-- A false complete comparison in the carrier excludes every sound uniform support. -/
theorem carrier_obstruction {X : Type*} (K : Set X) (F : X → ℝ)
    (x : X) (lower upper : ℝ) (hx : x∈K)
    (sound : ∀ y∈K, lower≤F y) (contact : F x≤upper) (negative : upper<0) :
    lower<0 := lt_of_le_of_lt (le_trans (sound x hx) contact) negative

set_option linter.unusedVariables false in
theorem carrier_sign_not_constant {X : Type*} (K : Set X) (F : X → ℝ)
    (a b : X) (ha : a∈K) (hb : b∈K) (hn : F a<0) (hp : 0<F b) :
    ¬(∀ x∈K, (0≤F x ↔ 0≤F a)) := by
  intro h
  exact (not_lt_of_ge ((h b hb).mp (le_of_lt hp))) hn

theorem zero_output_has_no_lower_offset :
    (0:ℝ)=max (0+0*0+(-1)+0) 0 ∧ ¬((0:ℝ)-0-0-0*0≤-1) := by norm_num

theorem common_offset_still_changes_state :
    max ((0:ℝ)+1) 0 ≠ max (0+(-1)) 0 := by norm_num

end VerificationKernel.Mechanics.Recovered.SharedChannelFeasibility

end

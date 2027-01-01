import VerificationKernel.Kernel.Laws
import Mathlib.Tactic.NormNum

/-!
# Rounding Image And Terminal Controls

Source-bound public controls for ordered rounding images (including the 79-wire unit-cube chain),
shared channel feasibility, shared moments, source constraints and enclosure floors,
source operation reads, terminal defects, terminal head covers, and three-score fibers.
-/

section

namespace VerificationKernel.Mechanics.Calibration.OrderedRoundingImagePublic
open Recovered.OrderedRoundingImage

theorem public_store_image (R : ℝ → ℝ) (order : Monotone R)
    {l x h : ℝ} (lo : l ≤ x) (hi : x ≤ h) :
    R l ≤ R x ∧ R x ≤ R h := image_interval R order lo hi

theorem public_prefix_cell (R : ℝ → ℝ) (order : Monotone R)
    {l x h y : ℝ} (lo : l ≤ x) (hi : x ≤ h)
    (left : R l = y) (right : R h = y) : R x = y :=
  one_cell_collapse R order lo hi left right


/-- The unit cube as a start: every element of the original `s0019` in `[0, 1]`; every other wire, and every element
past the original's 7,168, zero. -/
def cubeLo : WireBank := fun _ _ => 0
/-- The cube's upper start. -/
noncomputable def cubeHi : WireBank := fun r e => if r = 19 ∧ e < 7168 then 1 else 0

end VerificationKernel.Mechanics.Calibration.OrderedRoundingImagePublic

end

section

namespace VerificationKernel.Mechanics.Calibration.SharedChannelFeasibilityPublic
open Recovered.SharedChannelFeasibility

theorem public_offset_elimination {I J : Type*} [Fintype I] (i0 : I)
    (L : I → ℝ) (U : J → ℝ) :
    (∃ b, (∀ i,L i≤b) ∧ (∀ j,b≤U j)) ↔ ∀ i j,L i≤U j :=
  exists_common_offset_iff i0 L U

theorem public_source_pair (yi yj uXi lXj Ei Ej uPi lPj g b : ℝ)
    (hl : yi-uXi-Ei-g*uPi≤b) (hu : b≤yj-lXj+Ej-g*lPj) :
    yi-yj-uXi+lXj-Ei-Ej≤g*(uPi-lPj) :=
  projected_pair yi yj uXi lXj Ei Ej uPi lPj g b hl hu

theorem public_carrier_obstruction {X : Type*} (K : Set X) (F : X → ℝ)
    (x : X) (lower upper : ℝ) (hx : x∈K)
    (sound : ∀ y∈K,lower≤F y) (contact : F x≤upper) (negative : upper<0) :
    lower<0 := carrier_obstruction K F x lower upper hx sound contact negative

end VerificationKernel.Mechanics.Calibration.SharedChannelFeasibilityPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.SharedMomentPublic
open VerificationKernel.Mechanics.Recovered

/-- The SAME native supplier cancels; independent absolute prices would pay4. -/
theorem shared_price_cancellation :
    |(2:ℝ)+(-2)| = 0 ∧ |(2:ℝ)|+|(-2:ℝ)| = 4 := by norm_num

/-- A concave native-price term cannot use its midpoint as a lower endpoint. -/
theorem absolute_penalty_endpoints :
    min (-(|(-1:ℝ)|)) (-(|(1:ℝ)|)) = -1 ∧ -(|(0:ℝ)|) = 0 := by norm_num

/-- Complete preparation, including both native contacts, uses the public law. -/
theorem whole_preparation
    (testRead meanRead bias testContact idealMeanRead meanContact
      responseRead gainRead referenceGainRead : ℝ)
    (test : testRead=meanRead+bias+testContact)
    (mean : meanRead=idealMeanRead+meanContact) :
    (-testRead-referenceGainRead+responseRead+gainRead)+testContact+meanContact =
      -bias-idealMeanRead-referenceGainRead+responseRead+gainRead :=
  SharedMomentSupport.preparation_cancellation testRead meanRead bias testContact
    idealMeanRead meanContact responseRead gainRead referenceGainRead test mean

end VerificationKernel.Mechanics.Calibration.SharedMomentPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.SourceConstraintPublic
noncomputable section

/-- The epigraph alone is not the positive-response graph. -/
theorem missing_complementarity :
    (0:ℝ) ≤ 1 ∧ (-1:ℝ) ≤ 1 ∧ (1:ℝ) ≠ max (-1:ℝ) 0 := by norm_num

def jump (x : ℝ) : ℝ := if x < (1/2:ℝ) then 1 else -1

/-- No zeros plus a connected input interval is insufficient without continuity. -/
theorem discontinuous_sign_control :
    (∀ x : ℝ, jump x ≠ 0) ∧ jump 0=1 ∧ jump 1=-1 := by
  constructor
  · intro x
    unfold jump
    split <;> norm_num
  · norm_num [jump]

/-- The stored centered intercept is used once, with translated piece residuals. -/
theorem centered_frame_control :
    ((6:ℝ)-1*3-2=1) ∧ ((6:ℝ)-1*3-(2+4)=-3) ∧
      ((6:ℝ)-1*3-((2+4)+4) ≠ -3) := by norm_num

end
end VerificationKernel.Mechanics.Calibration.SourceConstraintPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.SourceEnclosureFloorPublic
open Recovered.SourceEnclosureFloor

theorem public_region_refusal {X : Type*} (lower : Set X → ℝ)
    (nested : Antitone lower) (x : X) (D : Set X) (target : ℝ)
    (inside : x∈D) (point : lower {x}<target) : lower D<target :=
  refinement_obstruction lower nested x D target inside point

theorem public_cover_refusal {X I : Type*} (lower : Set X → ℝ)
    (nested : Antitone lower) (regions : I → Set X) (x : X) (target : ℝ)
    (covered : ∃ i, x∈regions i) (point : lower {x}<target) :
    ¬(∀ i, target≤lower (regions i)) :=
  no_complete_certified_cover lower nested regions x target covered point

end VerificationKernel.Mechanics.Calibration.SourceEnclosureFloorPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.SourceOperationReadPublic
open VerificationKernel.Mechanics.Recovered.SourceOperationRead

/-- Same-record cancellation is exact, without a bound on the record value. -/
example (a d : ℝ) : a*d+(-a)*d=0 := by ring

/-- This implication needs equality of the records, not merely equal ranges. -/
example (a d e : ℝ) (same : d=e) : a*d+(-a)*e=0 := by rw [same]; ring

theorem complete_native_reuse {X Y : Type*} (x : X) (y : Y)
    (region : X → Prop) (source : X → Y → Prop) (bound : Y → Prop)
    (hx : region x) (hy : source x y)
    (owned : ∀ a,region a → ∀ b,source a b → bound b) : bound y :=
  source_local_admission x y region source bound hx hy owned

/-- A caller supplies one controller state to every gain/offset output row. -/
theorem complete_joint_regime {I O : Type*} [Fintype I] [DecidableEq I]
    (active : Finset I) (lower actual upper : I → ℝ) (weight : O → I → ℝ)
    (bias contact output : O → ℝ)
    (lo : ∀ i,lower i≤actual i) (hi : ∀ i,actual i≤upper i)
    (on : ∀ i,i∈active → 0<lower i)
    (off : ∀ i,i∉active → upper i<0)
    (source : ∀ o,output o=bias o+contact o+∑ i,weight o i*max (actual i) 0) :
    ∀ o,output o=bias o+contact o+∑ i∈active,weight o i*actual i := by
  intro o
  exact projection_in_regime active lower actual upper (weight o)
    (bias o) (contact o) (output o) lo hi on off (source o)

example (x : ℝ) (lo : 1≤x) (hi : x≤2) : 0<x ∧ max x 0=x := by
  have h := interval_selector 1 x 2 True lo hi (by norm_num) (by simp)
  simpa using h

example (x : ℝ) (lo : -2≤x) (hi : x≤-1) : ¬0<x ∧ max x 0=0 := by
  have h := interval_selector (-2) x (-1) False lo hi (by simp) (by norm_num)
  simpa using h

end VerificationKernel.Mechanics.Calibration.SourceOperationReadPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.TerminalSourceDefectPublic
open VerificationKernel.Mechanics.Recovered

/-- Equal nominal arguments do not cancel a changed native radius. -/
theorem radius_change_remains :
    TerminalSourceDefect.loss 0 1 0 1 0 1 = (3:ℝ) := by
  norm_num [TerminalSourceDefect.loss]

theorem complete_transfer_public {I : Type*} [Fintype I]
    (l k b A E d eta : I → ℝ) (c margin target actual : ℝ)
    (baseline : target+margin≤c+∑ i, QuadraticNativePullback.lower (l i) (k i) (b i) (A i) (E i))
    (source : (∑ i, TerminalSourceDefect.loss (l i) (k i) (A i) (E i) (d i) (eta i))≤margin)
    (nativeHead : (c+∑ i, QuadraticNativePullback.lower (l i) (k i) (b i) (A i+d i) (E i+eta i))≤actual) :
    target≤actual :=
  TerminalSourceDefect.source_transfer l k b A E d eta c margin target actual baseline source nativeHead

end VerificationKernel.Mechanics.Calibration.TerminalSourceDefectPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.TerminalHeadCoverPublic
open VerificationKernel.Mechanics.Recovered

/-- The incoming error may be the whole cause of the next native allowance. -/
theorem missing_normalization_production :
    |(1:ℝ)|≤1 ∧ |(1:ℝ)|≤1*|0+1-0|+0 ∧
    ¬ |(0:ℝ)*1+1|≤(|(0:ℝ)|)*1+1*|0-0|+0 := by norm_num

/-- The projected input error also increases the next reduction's price. -/
theorem missing_test_production :
    |(1:ℝ)-0|≤1 ∧ |(1:ℝ)|≤1*1 ∧
    ¬ |(1:ℝ)*(1-0)+1|≤1*0+1*1 := by norm_num

/-- A common feature-pair segment need not be the image of a state segment. -/
theorem independent_feature_segment :
    ((1:ℝ)/2)*max (-1:ℝ) 0+((1:ℝ)/2)*max (1:ℝ) 0≠
      max (((1:ℝ)/2)*(-1)+((1:ℝ)/2)*1) 0 := by norm_num

/-- Domain endpoints alone miss an interior source-derived knot. -/
theorem missing_source_knot :
    |(2:ℝ)*0-1|=1 ∧ |(2:ℝ)*1-1|=1 ∧
    ¬ (1:ℝ)≤|2*((1:ℝ)/2)-1| := by norm_num

theorem normalization_public (xi U mu eC eN E alpha beta : ℝ)
    (hC : |eC|≤E) (ha : 0≤alpha)
    (hN : |eN|≤alpha*|U+eC-mu|+beta) :
    |xi*eC+eN|≤(|xi|+alpha)*E+alpha*|U-mu|+beta :=
  TerminalHeadCover.normalization_contact xi U mu eC eN E alpha beta hC ha hN

theorem projection_public {I : Type*} [Fintype I]
    (w y yn R : I → ℝ) (e gamma c : ℝ)
    (hg : 0≤gamma) (hR : ∀ i, |yn i-y i|≤R i)
    (he : |e|≤gamma*(∑ i, |w i| * yn i)+c) :
    |(∑ i, w i*(yn i-y i))+e| ≤
      c+gamma*(∑ i, |w i| * y i)+(1+gamma)*(∑ i, |w i| * R i) :=
  TerminalHeadCover.projected_contacts w y yn R e gamma c hg hR he

theorem cover_public (T : Finset ℝ) (f : ℝ → ℝ) (lo hi target : ℝ)
    (cells : ∀ p q, lo≤p → p≤q → q≤hi →
      (∀ t ∈ T, ¬(p<t ∧ t<q)) →
      ∀ x, p≤x → x≤q → min (f p) (f q)≤f x)
    (ends : ∀ r ∈ knotCandidates T lo hi, target≤f r)
    (x : ℝ) (hx0 : lo≤x) (hx1 : x≤hi) : target≤f x :=
  TerminalHeadCover.source_knot_cover T f lo hi target cells ends x hx0 hx1

end VerificationKernel.Mechanics.Calibration.TerminalHeadCoverPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.ThreeScoreFiberPublic
open VerificationKernel.Mechanics.Recovered.ThreeScoreFiber

/-- Supply the complete score differences for this original. The two extreme
points witness sharpness only in the declared relaxation. -/
theorem complete_probability (b : Bands) {temp x y : ℝ} (ht : 0 < temp)
    (h : Admits b x y) :
    Admits b (lowX b) (lowY b) ∧ Admits b (highX b) (highY b) ∧
    probability temp (lowX b) (lowY b) ≤ probability temp x y ∧
    probability temp x y ≤ probability temp (highX b) (highY b) :=
  ⟨(extreme_points h).1, (extreme_points h).2,
   monotone_envelope (probability temp) (fun _ _ _ _ => probability_mono ht) h⟩

/-- A loser gap excludes the corner admitted by independent winner margins. -/
example : ¬ Admits ⟨0,3,0,3,1,2⟩ 0 0 := by norm_num [Admits]
example : lowY ⟨0,3,0,3,1,2⟩ = 1 ∧ highX ⟨0,3,0,3,1,2⟩ = 2 := by
  norm_num [lowY, highX]

/-- Equal winner does not determine the arguments supplied to the probability writer. -/
example : pick 0 (-1) (-1) = pick 0 (-2) (-2) ∧ (-1:ℝ) ≠ -2 := by norm_num [pick]

end VerificationKernel.Mechanics.Calibration.ThreeScoreFiberPublic

end

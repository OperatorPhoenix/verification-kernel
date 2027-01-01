import VerificationKernel.Kernel.Laws
import Mathlib.Tactic.NormNum

/-!
# Joined Readout And Contact Controls

Source-bound public controls for joined readouts, revisions, sectors, factor slack,
local secant and moment prices, native contact certificates, and ordered prefix contacts.
-/

section

/-! Public use of the joined native readout laws. These controls concern the
proof programs; finite source arithmetic and uniform source signs are separate. -/
namespace VerificationKernel.Mechanics.Calibration.JoinedReadoutPublic
open VerificationKernel.Mechanics.Recovered

/-- Shared feature dependence is retained even with two nonzero native prices. -/
theorem shared_feature_pair (x left right : ℝ)
    (leftContact : |left-(1+3*x)| ≤ 1/10+x/100)
    (rightContact : |right-(2+x)| ≤ 1/5+x/50) :
    -13/10+(197/100)*x ≤ left-right := by
  have h := JoinedNativeReadout.policy_pair ({()} : Finset Unit)
    (fun _ : Unit => 3) (fun _ : Unit => 1)
    (fun _ : Unit => 1/100) (fun _ : Unit => 1/50) (fun _ : Unit => x)
    left right 1 2 (1/10) (1/5)
    (by simpa [div_eq_mul_inv, mul_comm] using leftContact)
    (by simpa [div_eq_mul_inv, mul_comm] using rightContact)
  norm_num at h ⊢; nlinarith [h]

/-- A negative value read uses the response's upper side for a lower value. -/
theorem negative_read_needs_upper :
    JoinedControllerConsumer.boxLower (1:ℝ) 4 (-2) = -8 := by
  norm_num [JoinedControllerConsumer.boxLower]

/-- Repeated observations of a single native supplier cancel its contact too. -/
theorem supplier_alias_cancels (ideal contact : ℝ) :
    (ideal+contact)-(ideal+contact) = 0 := by ring

end VerificationKernel.Mechanics.Calibration.JoinedReadoutPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.JoinedRevisionPublic
open Recovered.CompleteNativeRevision Recovered.JoinedNativeRevisions

/-- Splitting one shared contact doubles its uniform cost in this control. -/
theorem joined_price_is_smaller :
    max |(-1:ℝ)| |(-1:ℝ)+1|=1 ∧ |(-1:ℝ)|+|(1:ℝ)|=2 := by norm_num

/-- Under the explicit active-side guard the actual shared change cancels. -/
theorem active_shared_contact_cancels (y d : ℝ) (hy : 0 ≤ y) (hyd : 0 ≤ y+d) :
    -(y+d)+max (y+d) 0-(-y+max y 0)=0 := by
  rw [max_eq_left hy, max_eq_left hyd]; ring

/-- Later error production is not invariant under an incoming state change. -/
theorem later_error_production_required :
    updateAllowance 0 0 1 (1/4:ℝ) 0-
      updateAllowance 0 0 0 (1/4:ℝ) 0=1/4 := by
  norm_num [updateAllowance]

end VerificationKernel.Mechanics.Calibration.JoinedRevisionPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.JoinedSourceSectorPublic
open Recovered.JoinedSourceSector

/-- A rectangle may lose determinism; its nonzero width is not native error. -/
theorem rectangle_zero_gap (E : ℝ)
    (outer : (1:ℝ)/10 ≤ (1:ℝ)/4*(0-0)+E) : (1:ℝ)/10 ≤ E := by linarith

/-- A finite sector with allowance admits a small downward native jump. -/
theorem downward_allowed :
    ∃ k r : ℝ, 0 ≤ k ∧ k ≤ (1:ℝ)/4 ∧ |r| ≤ (1:ℝ)/1000000 ∧
      -(1:ℝ)/1000000=k*((1:ℝ)/10000)+r :=
  ⟨0, -(1:ℝ)/1000000, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The same controller can cancel between gain/content and offset writes. -/
theorem shared_path_cancels (p p0 g g0 h h0 : ℝ)
    (gain : g-g0=(1:ℝ)/4*(h-h0)) :
    g*p-g0*p0-p0*((1:ℝ)/4)*(h-h0)=g*(p-p0) := by
  have hp := congrArg (fun v : ℝ => p0 * v) gain; nlinarith

end VerificationKernel.Mechanics.Calibration.JoinedSourceSectorPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.JointFactorSlackPublic
open VerificationKernel.Mechanics.Recovered.JointFactorSlack

theorem positive_source_negative_certificate :
    (0:ℝ)≤1 ∧ (1:ℝ)-4^2/(4*1)<0 := by norm_num

theorem upper_on_lower_is_not_upper_on_output :
    ((-3:ℝ)≤ -2) ∧ ¬((1:ℝ)≤ -2) := by norm_num

theorem public_complete_nominee_refusal {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : LinearMap.BilinForm ℝ E) (p z : E) (g P0 target : ℝ)
    (normal : M p z+M z p=g) (positive : 0<M z z)
    (nonnegative : ∀ x : E, 0≤M x x)
    (witness : 4*M z z*(P0-target)-g^2<0) :
    P0-M p p<target :=
  complete_nominee_refusal M p z g P0 target normal positive nonnegative witness

theorem public_scoped_failure (actual P0 lower target : ℝ)
    (source : P0≤actual) (paid : target≤P0) (failure : lower<target) :
    target≤actual ∧ lower<target :=
  certificate_failure_preserves_source actual P0 lower target source paid failure

end VerificationKernel.Mechanics.Calibration.JointFactorSlackPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.LocalSecantPricePublic
open VerificationKernel.Mechanics.Recovered

/-- The comparison may change with the region. Both warranties refer to the
same real value of the original stored source observation. -/
theorem refined_observation (oldL oldH newL newH actual target : ℝ)
    (old : oldL≤actual ∧ actual≤oldH) (new : newL≤actual ∧ actual≤newH)
    (condition : target≤max oldL newL) : target≤actual :=
  condition.trans (LocalSecantPrice.same_source_bounds actual oldL oldH newL newH old new).1

end VerificationKernel.Mechanics.Calibration.LocalSecantPricePublic

end

section

/-! Exact constructed controls for the public moment-price interface.
The 1/10 allowance is a control, not an IEEE or learned-source admission. -/
namespace VerificationKernel.Mechanics.Calibration.MomentPricePublic
open Finset Recovered.NativeMomentPrice

def weights (i : Fin 2) : ℝ := if i=0 then 1 else 3
noncomputable def witness (i : Fin 2) : ℝ := if i=0 then 10/11 else 0

noncomputable def bound (k : ℝ) : ℝ := priceBound (univ : Finset (Fin 2)) weights
  (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1) 0 1 (1/10) 0 k

/-- One endpoint-mixture certificate bounds every real price. -/
theorem complete_price_upper (k : ℝ) : bound k ≤ 10/11 := by
  have h := price_upper (univ : Finset (Fin 2)) weights
    (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1) witness
    0 1 (1/10) 0 (-1) k
    (fun i _ => by fin_cases i <;> norm_num [witness])
    (fun i _ => by fin_cases i <;> norm_num [witness])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [mix, witness, Fin.sum_univ_two])
  simpa [bound, mix, weights, witness, Fin.sum_univ_two] using h

theorem attained_price : bound (-10/11)=10/11 := by
  norm_num [bound, priceBound, endpoint, weights, Fin.sum_univ_two]

theorem price_is_optimal (k : ℝ) : bound k ≤ bound (-10/11) := by
  rw [attained_price]; exact complete_price_upper k

/-- The chosen price improves the zero price without claiming source equality. -/
theorem optimization_and_remaining_width :
    bound 0=0 ∧ bound 0 < bound (-10/11) ∧ bound (-10/11) < 1 := by
  rw [attained_price]; norm_num [bound, priceBound, endpoint, weights, Fin.sum_univ_two]

end VerificationKernel.Mechanics.Calibration.MomentPricePublic

end

section

namespace VerificationKernel.Mechanics.Calibration.NativeContactCertificatePublic
open VerificationKernel.Mechanics.Recovered

theorem a_contact_cross_term_needs_a_square :
    ¬ (∀ e y : ℝ, 0 ≤ y^2-e*y) := fun h => by
  have counterexample := h 2 1; norm_num at counterexample

theorem inherited_contact_guards_supply_the_square (e : ℝ)
    (lower : -1≤e) (upper : e≤1) : 0≤1-e^2 := by
  simpa using NativeContactCertificate.contact_bound_product e 1 lower upper

theorem signed_response_ceiling_has_real_slack (m b : ℝ)
    (valid : ∀ z : ℝ, -1≤z → z≤1 → m*z+b≤-max z 0) :
    b≤-(1/2 : ℝ) := by
  have h := IndependentResponseCeiling.negative_relu_ceiling m b (-1) (-1) 1 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun z hl hu => by simpa using valid z hl hu)
  norm_num at h; exact h

theorem exact_argument_does_not_remove_chord_slack :
    IndependentResponseCeiling.ceiling (-1) (-1) 1 0 = -(1/2 : ℝ) ∧
    -(max (0 : ℝ) 0)=0 := by
  norm_num [IndependentResponseCeiling.ceiling]

theorem dropping_native_argument_contact_changes_a_decision_read :
    -(max ((0 : ℝ)+1) 0)<0 ∧ -(max (0 : ℝ) 0)=0 := by norm_num

theorem public_complete_signed_class {I : Type*} [Fintype I]
    (m b q l u a : I → ℝ) (constant : ℝ)
    (hl : ∀ i, l i<0) (hu : ∀ i, 0<u i)
    (la : ∀ i, l i≤a i) (au : ∀ i, a i≤u i)
    (valid : ∀ i z, l i≤z → z≤u i → m i*z+b i≤q i*max z 0) :
    constant + Finset.univ.sum (fun i : I => m i*a i+b i) ≤
      constant + Finset.univ.sum (fun i : I =>
        IndependentResponseCeiling.ceiling (q i) (l i) (u i) (a i)) :=
  IndependentResponseCeiling.complete_class_ceiling m b q l u a constant hl hu la au valid

end VerificationKernel.Mechanics.Calibration.NativeContactCertificatePublic

end

section

namespace VerificationKernel.Mechanics.Calibration.NativeSecantFieldPublic
open Recovered.NativeSecantField

theorem rational_pair_control :
    (1:ℝ)/2-0/1=(1-0)*(1/(2*1)) :=
  rational_pair_identity 1 0 2 1 1 0 1 (by norm_num) (by norm_num) (by norm_num)

/-- Removing a nonzero chart seam changes the actual difference. -/
theorem seam_cannot_be_dropped :
    (0:ℝ) ≠ (1:ℝ)/100 ∧ (0:ℝ)+0=(1:ℝ)/100+(-(1:ℝ)/100) := by
  constructor <;> norm_num

/-- Internal comparison breakpoints do not create new native contacts. -/
theorem only_endpoint_contacts (r0 r1 r2 e0 e1 e2 : ℝ) :
    ((r2+e2)-(r1+e1))+((r1+e1)-(r0+e0))=
      (r2-r0)+(e2-e0) := by ring

end VerificationKernel.Mechanics.Calibration.NativeSecantFieldPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.OrderedPrefixContactPublic
open VerificationKernel.Mechanics.Recovered
open Finset

/-- Both bounds read the same actual native contact at one original.
No independent attaining states are asserted or needed for this implication. -/
theorem complete_nonlinear_correction {X ι : Type*} [Fintype ι]
    (domain : X → Prop) (output known nonlinear flo fhi klo khi : X → ℝ)
    (row contact old fresh : X → ι → ℝ)
    (source : ∀ x,domain x → output x=known x+(∑ i,row x i*contact x i)+nonlinear x)
    (hf : ∀ x,domain x → flo x≤output x ∧ output x≤fhi x)
    (hk : ∀ x,domain x → klo x≤known x ∧ known x≤khi x)
    (ho : ∀ x,domain x → ∀ i,|contact x i|≤old x i)
    (hn : ∀ x,domain x → ∀ i,|contact x i|≤fresh x i) :
    ∀ x,domain x →
      flo x-khi x-(∑ i,|row x i| * min (old x i) (fresh x i))≤nonlinear x ∧
      nonlinear x≤fhi x-klo x+(∑ i,|row x i| * min (old x i) (fresh x i)) := fun x hx =>
  have h := OrderedPrefixContact.complete_read (row x) (contact x)
    (fun i => min (old x i) (fresh x i))
    (fun i => OrderedPrefixContact.minimum_contact _ _ _ (ho x hx i) (hn x hx i))
  (PreparedSourceCorrection.necessary_correction_interval _ _ _ _ _ _ _ _ _
    (source x hx) (hf x hx) (hk x hx) (abs_le.mp h)).2.2

theorem positive_correction (nonlinear lower : ℝ) (bound : lower≤nonlinear)
    (gap : 0<lower) : 0<nonlinear := lt_of_lt_of_le gap bound

/-- Cancellation in the final total does not erase the intermediate prefix. -/
example : |(1:ℝ)|+|1-1|=1 ∧ (1:ℝ)-1=0 := by norm_num

/-- Four nonzero terms can have only two units of prefix magnitude. -/
example : |(1:ℝ)|+|1-1|+|1-1+1|+|1-1+1-1|=2 ∧
    |(1:ℝ)|+|-1|+|1|+|-1|=4 := by norm_num

/-- Even a perfect product/prefix cancellation leaves an admitted bias
rounding budget. No bias-exactness shortcut is assumed by the component. -/
example (u eta : ℝ) (hu : 0<u) (he : 0≤eta) : 0<u*|(1:ℝ)|+eta := by
  simp only [abs_one, mul_one]; linarith

end VerificationKernel.Mechanics.Calibration.OrderedPrefixContactPublic

end

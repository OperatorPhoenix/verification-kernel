import VerificationKernel.Kernel.Laws
import Mathlib.Tactic.NormNum

/-!
# Coherent And Joined Field Controls

Source-bound public controls for causal secant covers, coherent first updates, source tubes,
common original fields, complete updates, and joined producer fields.
-/

section

namespace VerificationKernel.Mechanics.Calibration.CausalSecantCoverPublic
open VerificationKernel.Mechanics.Recovered

/-- All requested signed observations use the chart admitted by this original. -/
theorem joint_observations {X I R : Type*} (domain : Set X) (cells : I → Set X)
    (value : X → R → ℝ) (target : R → ℝ) (theta : I → X → ℝ)
    (a b radius : I → R → ℝ) (err : I → X → R → ℝ)
    (cover : ∀ x∈domain, ∃ i, x∈cells i)
    (parameter : ∀ i x, x∈cells i → 0≤theta i x ∧ theta i x≤1)
    (source : ∀ i x, x∈cells i → ∀ r, value x r =
      JointChordSource.chord (theta i x) (a i r) (b i r)+err i x r)
    (budget : ∀ i x, x∈cells i → ∀ r, -(radius i r)≤err i x r)
    (endpoint : ∀ i r, target r≤a i r-radius i r ∧ target r≤b i r-radius i r) :
    ∀ x∈domain, ∀ r, target r≤value x r :=
  SourceConstraintTransport.source_cover domain id cells
    (fun x => ∀ r, target r ≤ value x r) cover fun i x hx r => by
      rw [source i x hx r]
      exact CausalSecantCover.complete_cell _ _ _ _ _ _ (parameter i x hx).1
        (parameter i x hx).2 (budget i x hx r) (endpoint i r).1 (endpoint i r).2

/-- Separated certified original intervals yield an actual configuration
distinction even when the native source is discontinuous. -/
theorem separated_response {X : Type*} (test : X → ℝ) (a b : X)
    (positive : 0<test a) (zero : test b≤0) :
    max (test a) 0 ≠ max (test b) 0 := by
  rw [max_eq_left (le_of_lt positive), max_eq_right zero]; exact ne_of_gt positive

end VerificationKernel.Mechanics.Calibration.CausalSecantCoverPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.CoherentFirstNativePublic
open VerificationKernel.Mechanics.Recovered
open Finset

/-- Numerical source guards imply an actual zero response over the same domain. -/
theorem zero_on_source_domain {T : Type*} (domain : T → Prop)
    (actual reference : T → ℝ) (radius : ℝ)
    (source : ∀ t,domain t → |actual t-reference t|≤radius)
    (guard : ∀ t,domain t → reference t+radius≤0) :
    ∀ t,domain t → max (actual t) 0=0 := fun t ht =>
  CoherentFirstNative.source_zero_response _ _ _ (source t ht) (guard t ht)

/-- Both complete cut reads share one state-error certificate. The suffix's
own nonlinear/native terms are still required for final observations. -/
theorem two_cut_consumers {I : Type*} [Fintype I]
    (policy value error radius : I → ℝ) (source : ∀ i,|error i|≤radius i) :
    |∑ i,policy i*error i|≤∑ i,|policy i| * radius i ∧
    |∑ i,value i*error i|≤∑ i,|value i| * radius i :=
  ⟨OrderedPrefixContact.complete_read policy error radius source,
   OrderedPrefixContact.complete_read value error radius source⟩

example (h : ℝ) : ((-2:ℝ)+2*1*1)*h=0 := by ring
example : ((1:ℝ)+1)*((1:ℝ)+1)-1*1-(1*1+1*1)=1 := by norm_num
example : |(-1:ℝ)-1|≤2 ∧ ¬(0:ℝ)< -1 := by norm_num

end VerificationKernel.Mechanics.Calibration.CoherentFirstNativePublic

end

section

namespace VerificationKernel.Mechanics.Calibration.CoherentFirstUpdatePublic
open VerificationKernel.Mechanics.Recovered
open Finset

/-- Each channel retains one denominator and every signed spatial term. -/
theorem complete_signed_read {C I : Type*} (channels : Finset C) (positions : Finset I)
    (row c p : C → I → ℝ) (D N e : C → ℝ)
    (positive : ∀ ch∈channels, 0<D ch) :
    (∑ ch∈channels, ∑ j∈positions, row ch j*max (c ch j+p ch j*(N ch/D ch+e ch)) 0)=
      ∑ ch∈channels, (∑ j∈positions, row ch j*max (D ch*c ch j+p ch j*(N ch+D ch*e ch)) 0)/D ch :=
  Finset.sum_congr rfl fun ch hch =>
    CoherentFirstUpdate.signed_channel_read positions (row ch) (c ch) (p ch)
      (D ch) (N ch) (e ch) (positive ch hch)

/-- Two consumers use the same source fields, with no independent selection
of a gain, offset, proposal or residual for either observation. -/
theorem policy_value_same_update {C I : Type*} (channels : Finset C) (positions : Finset I)
    (policy value c p : C → I → ℝ) (D N e : C → ℝ)
    (positive : ∀ ch∈channels, 0<D ch) :
    ((∑ ch∈channels, ∑ j∈positions, policy ch j*max (c ch j+p ch j*(N ch/D ch+e ch)) 0),
     (∑ ch∈channels, ∑ j∈positions, value ch j*max (c ch j+p ch j*(N ch/D ch+e ch)) 0))=
    ((∑ ch∈channels, (∑ j∈positions, policy ch j*max (D ch*c ch j+p ch j*(N ch+D ch*e ch)) 0)/D ch),
     (∑ ch∈channels, (∑ j∈positions, value ch j*max (D ch*c ch j+p ch j*(N ch+D ch*e ch)) 0)/D ch)) := by
  rw [complete_signed_read channels positions policy c p D N e positive,
      complete_signed_read channels positions value c p D N e positive]

/-- Reference numerator margin must dominate a SAME-SOURCE error bound. -/
theorem actual_guard_on_domain {T : Type*} (admitted : T → Prop)
    (D numerator reference actual error : T → ℝ)
    (positive : ∀ t, admitted t → 0<D t)
    (source : ∀ t, admitted t → D t*reference t=numerator t)
    (bound : ∀ t, admitted t → |actual t-reference t|≤error t)
    (margin : ∀ t, admitted t → D t*error t<numerator t) :
    ∀ t, admitted t → 0<actual t := fun t ht =>
  CoherentFirstUpdate.actual_positive_guard _ _ _ _ _ (positive t ht)
    (source t ht) (by linarith [(abs_le.mp (bound t ht)).1]) (margin t ht)

/-- Shared controller effects can cancel; independent choices destroy it. -/
example (x h : ℝ) : x+2*h+(-2*h)=x := by ring

/-- A positive comparison does not certify an actual positive response. -/
example : (0:ℝ)<1/1000 ∧ ¬(0:ℝ)< -1/1000 := by norm_num

/-- Denominator positivity is essential for the response identity. -/
example : max ((1:ℝ)/(-1)) 0 ≠ max (1:ℝ) 0/(-1) := by norm_num

end VerificationKernel.Mechanics.Calibration.CoherentFirstUpdatePublic

end

section

namespace VerificationKernel.Mechanics.Calibration.CoherentSourceTubePublic
open Set Recovered.CoherentSourceTube

/-- Public composition: one proved complete state budget supports separate complete reads. -/
theorem complete_consumer {R : Type*} (q : ℝ → ℝ) (A B C : ℝ)
    (base actual allowance : R → ℝ)
    (cont : ContinuousOn q (Icc 0 1)) (initial : q 0<1)
    (budget : ∀ a∈Icc (0:ℝ) 1, q a≤1 → q a≤A+B*q a+C*(q a)^2)
    (strict : A+B+C<1)
    (read : ∀ r, q 1<1 → base r-allowance r≤actual r)
    (margin : ∀ r, 0<base r-allowance r) : ∀ r, 0<actual r :=
  have tube := quadratic_tube q A B C cont initial budget strict
  fun r => lt_of_lt_of_le (margin r) (endpoint_read q (base r) (actual r) (allowance r) tube (read r))

/-- With both fixed-input endpoint laws supplied, the auxiliary path reaches the actual state. -/
theorem native_endpoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → E → E) (base contact actual : ℕ → E)
    (law : ∀ n, actual (n+1)=F n (actual n)+contact n) (n : ℕ) :
    path F base (fun n => contact n-base n) (actual 0) n 1=actual n :=
  path_actual F base contact actual law n

end VerificationKernel.Mechanics.Calibration.CoherentSourceTubePublic

end

section

namespace VerificationKernel.Mechanics.Calibration.CommonOriginalFieldPublic
open VerificationKernel.Mechanics.Recovered.CommonOriginalField

/-- No finite-source or continuity hypothesis is used in the whole-domain
consumer implication. The source must supply every missing remainder bound. -/
theorem original_family_positive {X : Type*} (domain : X → Prop)
    (output known remainder lower budget : X → ℝ)
    (source : ∀ x,domain x → output x=known x+remainder x)
    (hk : ∀ x,domain x → lower x≤known x)
    (hr : ∀ x,domain x → -budget x≤remainder x)
    (slack : ∀ x,domain x → budget x<lower x) :
    ∀ x,domain x → 0<output x := fun x hx =>
  complete_source_positive _ _ _ _ _ (source x hx) (hk x hx) (hr x hx) (slack x hx)

/-- Positive known forcing can coexist with an adverse complete source read. -/
example : (0:ℝ)<1 ∧ 1+(-2)<0 := by norm_num

example (x : ℝ) (hx0 : 0≤x) (hx1 : x≤1) : 0≤x*(1-x) :=
  mul_nonneg hx0 (by linarith)

end VerificationKernel.Mechanics.Calibration.CommonOriginalFieldPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.CompleteUpdatePublic
open Finset Recovered.CompleteNativeRevision

/-- Following the product by its actual response can require the interior hinge. -/
theorem interior_hinge_required :
    let f := fun p : ℝ => max (p-1/2) 0-p/2
    f 0=0 ∧ f 1=0 ∧ f (1/2)= -1/4 ∧ f (1/2)<min (f 0) (f 1) := by norm_num

/-- The zero-gain branch is covered without division or a positive-gain assumption. -/
theorem zero_gain_branch {I : Type*} (s : Finset I) (cost slope offset : I → ℝ)
    (weight shift a b l x u : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ cost i) (hl : l ≤ x) (hu : x ≤ u) :
    min (clippedRead s cost slope offset weight 0 shift a b l)
      (clippedRead s cost slope offset weight 0 shift a b u) ≤
        clippedRead s cost slope offset weight 0 shift a b x := by
  by_cases hs : shift ≤ 0
  · exact below_hinge s cost slope offset weight 0 shift a b l x u hc le_rfl hl hu (by simpa)
  · exact above_hinge s cost slope offset weight 0 shift a b l x u hc le_rfl hl hu
      (by simpa using le_of_not_ge hs)

/-- Omitting the original residual compensation changes the complete identity. -/
theorem residual_compensation_required :
    (5-2-3-7-11 : ℝ)= -18 ∧ (5-3-7-11 : ℝ)≠ -18 := by norm_num

end VerificationKernel.Mechanics.Calibration.CompleteUpdatePublic

end

section

/-! Public-root uses and counterexamples. These are mathematical controls,
not new native executions or learned-source admissions. -/
namespace VerificationKernel.Mechanics.Calibration.JoinedFieldPublic
open VerificationKernel.Mechanics.Recovered

/-- The complete read cancels the SAME contact exactly. -/
theorem shared_contact_cancels (anchor j e r delta : ℝ)
    (source : r = anchor+j+e) :
    (r+delta)-(e+delta)-j = anchor :=
  JoinedNativeField.native_anchor anchor j e r delta source

theorem independent_contacts_do_not_cancel :
    ((1:ℝ)+1)-((0:ℝ)+(-1))-0 ≠ 1 := by norm_num

/-- Free equality pricing can use a root outside [0,1]. -/
theorem price_two (h : ℝ) :
    (2:ℝ) > 1 ∧ 3+2*h = (3+2*((3+h)-3))+(2+2*(-1))*h :=
  ⟨by norm_num, by ring⟩

/-- Omitting the actual correction reverses this complete sign. -/
theorem correction_is_required : (0:ℝ) < 1 ∧ (1:ℝ)+(-2) < 0 := by norm_num

/-- All four refinements retain their own source changes in the composed read. -/
theorem four_step_expansion (state bias defect : ℕ → ℝ)
    (source : ∀ i < 4, state (i+1) = state i+bias i+defect i) :
    state 4 = state 0 + (∑ i ∈ Finset.range 4, bias i) +
      ∑ i ∈ Finset.range 4, defect i := by
  simpa using JoinedFixedRead.complete_expansion 4 state bias defect
    (fun _ => LinearMap.id) (fun _ => LinearMap.id)
    (by simpa using source) (fun _ _ => by ext; rfl)

/-- Two complete pivot conditions certify opposite signed reads of ONE value. -/
theorem paired_complete_pivots
    (value lower upper Dl Nl dl hl ul Du Nu du hu uu : ℝ)
    (pl : 0 < Dl) (pu : 0 < Du)
    (hl0 : 0 ≤ hl) (hl1 : hl ≤ ul) (hu0 : 0 ≤ hu) (hu1 : hu ≤ uu)
    (il : Dl*(value-lower) = Nl+dl*hl)
    (iu : Du*(upper-value) = Nu+du*hu)
    (cl0 : 0 ≤ Nl) (cl1 : 0 ≤ Nl+dl*ul)
    (cu0 : 0 ≤ Nu) (cu1 : 0 ≤ Nu+du*uu) : lower ≤ value ∧ value ≤ upper :=
  JoinedControllerConsumer.paired_value
    (JoinedEqualityPrice.pivot_weak pl hl0 hl1 il (by simpa using cl0) (by simpa using cl1))
    (JoinedEqualityPrice.pivot_weak pu hu0 hu1 iu (by simpa using cu0) (by simpa using cu1))
    le_rfl le_rfl

/-- The roster is indexed by its actual order: later rivals may tie. -/
theorem complete_ordered_policy {R : Type*} [LinearOrder R]
    (score : R → ℝ) (roster : Finset R) (winner : R)
    (member : winner ∈ roster)
    (earlier : ∀ r ∈ roster, r < winner → 0 < score winner-score r)
    (later : ∀ r ∈ roster, winner < r → 0 ≤ score winner-score r) :
    firstMax score roster = some winner :=
  JoinedControllerPullback.ordered_rival_condition score roster winner member
    (fun r hr hb => by linarith [earlier r hr hb])
    (fun r hr ha => by linarith [later r hr ha])

end VerificationKernel.Mechanics.Calibration.JoinedFieldPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.JoinedProducerTubePublic
open VerificationKernel.Mechanics.Recovered.JoinedProducerTube

/-- A crossing remains in the account, including a reference on the boundary. -/
example (d r : ℝ) (h : |d|≤r) :
    0≤max 0 d ∧ max 0 d≤max 0 r := by
  simpa using response_radius 0 d r h

/-- Complete heads consume one justified image, not independently invented states. -/
theorem policy_value {X : Type*} (x : X) (image : X → Prop)
    (p q value : X → ℝ) (lp hp lq hq lv hv : ℝ)
    (source : image x)
    (P : ∀ y, image y → lp≤p y ∧ p y≤hp)
    (Q : ∀ y, image y → lq≤q y ∧ q y≤hq)
    (V : ∀ y, image y → lv≤value y ∧ value y≤hv) :
    (lp≤p x ∧ p x≤hp) ∧ (lq≤q x ∧ q x≤hq) ∧ (lv≤value x ∧ value x≤hv) :=
  ⟨consumer_on_image x image p lp hp source P,
   consumer_on_image x image q lq hq source Q,
   consumer_on_image x image value lv hv source V⟩

/-- Intersecting two valid bounds on the SAME contact does not assert attainability. -/
example (e e₀ E lo hi : ℝ) (hE : |e|≤E) (h : lo≤e-e₀ ∧ e-e₀≤hi) :
    max (-E-e₀) lo≤e-e₀ ∧ e-e₀≤min (E-e₀) hi :=
  have he := contact_difference e e₀ E hE
  ⟨max_le he.1 h.1, le_min he.2 h.2⟩

/-- A reused quadratic account keeps the carried/fresh cross terms. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : LinearMap.BilinForm ℝ E) (y carried fresh : E) (source : y=carried+fresh) :
    C y y=C carried carried+C carried fresh+C fresh carried+C fresh fresh :=
  source_return_quadratic C y carried fresh source

end VerificationKernel.Mechanics.Calibration.JoinedProducerTubePublic

end

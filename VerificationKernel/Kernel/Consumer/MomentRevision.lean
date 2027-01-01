import VerificationKernel.Kernel.Consumer.SharedField
import Mathlib.Algebra.Order.Group.MinMax

/-!
# Moment Revision

Price the native moment field, propagate successive revisions through one shared middle state and retain the slack.
-/

section

/-! The complete native-aware moment price, its exact slack and a checked
optimality certificate. Certificate attainment is not source attainment. -/
namespace VerificationKernel.Mechanics.Recovered.NativeMomentPrice
open Finset

def endpoint (a b v alpha y k : ℝ) : ℝ :=
  (a+k*v)*y-(b+|k| *alpha)*|y|

def priceBound {I : Type*} (s : Finset I) (a b v lower upper : I → ℝ)
    (base mean alpha beta k : ℝ) : ℝ :=
  base-k*mean-|k| *beta+
    ∑ i ∈ s, min (endpoint (a i) (b i) (v i) alpha (lower i) k)
      (endpoint (a i) (b i) (v i) alpha (upper i) k)

def mix (lower upper theta : ℝ) : ℝ := (1-theta)*lower+theta*upper

theorem endpoint_mixture (l u theta : ℝ) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) :
    min l u ≤ mix l u theta := by
  have hl := mul_le_mul_of_nonneg_left (min_le_left l u) (sub_nonneg.mpr ht1)
  have hu := mul_le_mul_of_nonneg_left (min_le_right l u) ht0
  dsimp [mix]
  nlinarith

theorem slope_abs (k tau : ℝ) (ht0 : -1 ≤ tau) (ht1 : tau ≤ 1) :
    k*tau ≤ |k| := by
  by_cases hk : 0 ≤ k
  · rw [abs_of_nonneg hk]
    nlinarith
  · rw [abs_of_nonpos (le_of_not_ge hk)]
    nlinarith

theorem mixed_endpoint (a b v alpha l u theta k : ℝ) :
    mix (endpoint a b v alpha l k) (endpoint a b v alpha u k) theta =
      a*mix l u theta-b*mix |l| |u| theta+
      k*v*mix l u theta-|k| *alpha*mix |l| |u| theta := by
  dsimp [mix,endpoint]
  ring

/-- The one shared mean balance cancels every signed price in the mixture. -/
theorem mixture_identity {I : Type*} (s : Finset I)
    (a b v lower upper theta : I → ℝ) (base mean alpha beta tau k : ℝ)
    (balance : mean=(∑ i ∈ s, v i*mix (lower i) (upper i) (theta i))-
      tau*(alpha*(∑ i ∈ s, mix |lower i| |upper i| (theta i))+beta)) :
    base-k*mean-|k| *beta+
      (∑ i ∈ s, mix (endpoint (a i) (b i) (v i) alpha (lower i) k)
        (endpoint (a i) (b i) (v i) alpha (upper i) k) (theta i)) =
    base+(∑ i ∈ s, (a i*mix (lower i) (upper i) (theta i)-
      b i*mix |lower i| |upper i| (theta i)))+
      (k*tau-|k|)*(alpha*(∑ i ∈ s, mix |lower i| |upper i| (theta i))+beta) := by
  simp_rw [mixed_endpoint]
  rw [balance]
  simp only [sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum]
  ring

/-- A bounded endpoint mixture gives an upper certificate for ALL prices. -/
theorem price_upper {I : Type*} (s : Finset I)
    (a b v lower upper theta : I → ℝ) (base mean alpha beta tau k : ℝ)
    (ht0 : ∀ i ∈ s, 0 ≤ theta i) (ht1 : ∀ i ∈ s, theta i ≤ 1)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (htau0 : -1 ≤ tau) (htau1 : tau ≤ 1)
    (balance : mean=(∑ i ∈ s, v i*mix (lower i) (upper i) (theta i))-
      tau*(alpha*(∑ i ∈ s, mix |lower i| |upper i| (theta i))+beta)) :
    priceBound s a b v lower upper base mean alpha beta k ≤
      base+∑ i ∈ s, (a i*mix (lower i) (upper i) (theta i)-
        b i*mix |lower i| |upper i| (theta i)) := by
  have hsum := sum_le_sum fun i hi => endpoint_mixture
    (endpoint (a i) (b i) (v i) alpha (lower i) k)
    (endpoint (a i) (b i) (v i) alpha (upper i) k) (theta i) (ht0 i hi) (ht1 i hi)
  have mass : 0 ≤ alpha*(∑ i ∈ s, mix |lower i| |upper i| (theta i))+beta := by
    apply add_nonneg _ hb
    apply mul_nonneg ha
    apply sum_nonneg
    intro i hi
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (ht1 i hi)) (abs_nonneg _))
      (mul_nonneg (ht0 i hi) (abs_nonneg _))
  have penalty := mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (slope_abs k tau htau0 htau1)) mass
  have identity := mixture_identity s a b v lower upper theta base mean alpha beta tau k balance
  dsimp [priceBound]
  linarith

/-- Active endpoints and the absolute-price contact attain the upper certificate. -/
theorem price_at_certificate {I : Type*} (s : Finset I)
    (a b v lower upper theta : I → ℝ) (base mean alpha beta tau k : ℝ)
    (balance : mean=(∑ i ∈ s, v i*mix (lower i) (upper i) (theta i))-
      tau*(alpha*(∑ i ∈ s, mix |lower i| |upper i| (theta i))+beta))
    (active : ∀ i ∈ s,
      min (endpoint (a i) (b i) (v i) alpha (lower i) k)
          (endpoint (a i) (b i) (v i) alpha (upper i) k) =
        mix (endpoint (a i) (b i) (v i) alpha (lower i) k)
          (endpoint (a i) (b i) (v i) alpha (upper i) k) (theta i))
    (contact : k*tau=|k|) :
    priceBound s a b v lower upper base mean alpha beta k =
      base+∑ i ∈ s, (a i*mix (lower i) (upper i) (theta i)-
        b i*mix |lower i| |upper i| (theta i)) := by
  unfold priceBound
  rw [sum_congr rfl active]
  rw [mixture_identity s a b v lower upper theta base mean alpha beta tau k balance]
  rw [contact,sub_self,zero_mul,add_zero]

/-- The declared scalar price is globally optimal; no original-source
attainment follows from the endpoint-mixture certificate. -/
theorem optimal_price {I : Type*} (s : Finset I)
    (a b v lower upper theta : I → ℝ) (base mean alpha beta tau chosen : ℝ)
    (ht0 : ∀ i ∈ s, 0 ≤ theta i) (ht1 : ∀ i ∈ s, theta i ≤ 1)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (htau0 : -1 ≤ tau) (htau1 : tau ≤ 1)
    (balance : mean=(∑ i ∈ s, v i*mix (lower i) (upper i) (theta i))-
      tau*(alpha*(∑ i ∈ s, mix |lower i| |upper i| (theta i))+beta))
    (active : ∀ i ∈ s,
      min (endpoint (a i) (b i) (v i) alpha (lower i) chosen)
          (endpoint (a i) (b i) (v i) alpha (upper i) chosen) =
        mix (endpoint (a i) (b i) (v i) alpha (lower i) chosen)
          (endpoint (a i) (b i) (v i) alpha (upper i) chosen) (theta i))
    (contact : chosen*tau=|chosen|) :
    ∀ k, priceBound s a b v lower upper base mean alpha beta k ≤
      priceBound s a b v lower upper base mean alpha beta chosen := by
  intro k
  rw [price_at_certificate s a b v lower upper theta base mean alpha beta tau chosen balance active contact]
  exact price_upper s a b v lower upper theta base mean alpha beta tau k
    ht0 ht1 ha hb htau0 htau1 balance

/-- The existing MS weak bound applies after exact preparation cancellation. -/
theorem admitted_lower {I : Type*} (s : Finset I)
    (a b v p lower upper : I → ℝ) (actual base mean error alpha beta c productError k : ℝ)
    (source : mean=(∑ i ∈ s, v i*p i)+error)
    (whole : actual=base+(∑ i ∈ s, a i*p i)+productError)
    (hmean : |error| ≤ alpha*(∑ i ∈ s, |p i|)+beta)
    (hproduct : -((∑ i ∈ s, b i*|p i|)+c) ≤ productError)
    (ha : 0 ≤ alpha) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hl : ∀ i ∈ s, lower i ≤ p i) (hu : ∀ i ∈ s, p i ≤ upper i) :
    priceBound s a b v lower upper (base-c) mean alpha beta k ≤ actual := by
  have hwhole : actual=base+(∑ i ∈ s, a i*p i)+0*error+productError := by simpa using whole
  have h := SharedMomentSupport.shared_mean_lower s a v p lower upper b
    actual base mean error 0 k alpha beta c productError source hwhole hmean hproduct ha hb hl hu
  simp only [zero_add] at h
  dsimp [priceBound,endpoint]
  convert h using 1 <;> ring

/-- A price optimum can retain product, mean and source-box slack. -/
theorem exact_slack {I : Type*} (s : Finset I)
    (a b v p lower upper : I → ℝ) (actual base mean error alpha beta c productError k : ℝ)
    (source : mean=(∑ i ∈ s, v i*p i)+error)
    (whole : actual=base+(∑ i ∈ s, a i*p i)+productError) :
    actual-priceBound s a b v lower upper (base-c) mean alpha beta k =
      (productError+(∑ i ∈ s, b i*|p i|)+c)+
      (k*error+|k| *(alpha*(∑ i ∈ s, |p i|)+beta))+
      ∑ i ∈ s, (endpoint (a i) (b i) (v i) alpha (p i) k-
        min (endpoint (a i) (b i) (v i) alpha (lower i) k)
          (endpoint (a i) (b i) (v i) alpha (upper i) k)) := by
  rw [source,whole]
  dsimp [priceBound,endpoint]
  simp only [add_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum]
  ring

/-- The admitted sequential-f32 mean has a strictly increasing transformed
coordinate on both price half-lines (n=64, u=2^-24). -/
theorem native_mean_small :
    let u : ℝ := 1/16777216
    let alpha := ((1+u)*(64*u/(1-64*u))+u)/64
    0 < alpha ∧ alpha < 1/64 := by
  norm_num

end VerificationKernel.Mechanics.Recovered.NativeMomentPrice

end

section

/-! Complete native revision: source-order contact, full compensation and
one-hinge support. Native source applicability is a separate binding. -/
namespace VerificationKernel.Mechanics.Recovered.CompleteNativeRevision
open Finset

def updateAllowance (q offset previous unit tiny : ℝ) : ℝ :=
  unit*(1+unit)^2*|q|+unit*(1+unit)*|q+offset|+
    unit*|previous+q+offset|+tiny*((1+unit)^2+(1+unit)+1)

/-- The three contacts retain their original ordered operands. -/
theorem ordered_contacts (q offset previous e1 e2 e3 unit tiny : ℝ)
    (hu : 0 ≤ unit)
    (h1 : |e1| ≤ unit*|q|+tiny)
    (h2 : |e2| ≤ unit*|q+offset+e1|+tiny)
    (h3 : |e3| ≤ unit*|previous+q+offset+e1+e2|+tiny) :
    |e1+e2+e3| ≤ updateAllowance q offset previous unit tiny := by
  have h2' : |e2| ≤ unit*|q+offset|+unit*(unit*|q|+tiny)+tiny := by
    have h := mul_le_mul_of_nonneg_left (abs_add_le (q+offset) e1) hu
    have j := mul_le_mul_of_nonneg_left h1 hu
    linarith
  have h3' : |e3| ≤ unit*(|previous+q+offset|+|e1|+|e2|)+tiny := by
    have h := abs_add_le (previous+q+offset+e1) e2
    have j := abs_add_le (previous+q+offset) e1
    have hj : |previous+q+offset+e1+e2| ≤ |previous+q+offset|+|e1|+|e2| := by linarith
    have huj := mul_le_mul_of_nonneg_left hj hu
    linarith
  have factor : 0 ≤ 1+unit := by linarith
  have p1 := mul_le_mul_of_nonneg_left h1 factor
  have p2 := mul_le_mul_of_nonneg_left h2' factor
  have total : |e1+e2+e3| ≤ |e1|+|e2|+|e3| := by
    have h := abs_add_le (e1+e2) e3
    have j := abs_add_le e1 e2
    linarith
  dsimp [updateAllowance]
  nlinarith

/-- Reuse the lattice's positive-response Lipschitz law for a signed read. -/
theorem signed_response_lower (weight ideal contact allowance : ℝ)
    (native : |contact| ≤ allowance) :
    weight*max ideal 0-|weight| *allowance ≤ weight*max (ideal+contact) 0 := by
  have response : |max (ideal+contact) 0-max ideal 0| ≤ allowance := by
    have h := abs_max_sub_max_le_abs (ideal+contact) ideal (0:ℝ)
    simp only [add_sub_cancel_left] at h
    exact h.trans native
  have h := mul_le_mul_of_nonneg_left response (abs_nonneg weight)
  rw [← abs_mul] at h
  have lower := (abs_le.mp h).1
  nlinarith

/-- The residual reference compensation survives whole-revision cancellation. -/
theorem complete_compensation
    (component actualRead referenceTest previousRead gainRead proposalRead
      responseRead testBias offsetBias productContact offsetContact
      shiftContact residualContact defect : ℝ)
    (prepared : component=responseRead-testBias+gainRead-proposalRead+productContact)
    (joined : referenceTest=previousRead+gainRead+responseRead+offsetBias+
      offsetContact+productContact+shiftContact+residualContact)
    (response : defect=actualRead-referenceTest) :
    component+defect+offsetContact+shiftContact+residualContact =
      actualRead-previousRead-proposalRead-testBias-offsetBias := by
  rw [prepared,response,joined]
  ring

def penaltyRead {I : Type*} (s : Finset I) (cost slope offset : I → ℝ)
    (a b x : ℝ) : ℝ := a*x+b-∑ i ∈ s, cost i*|slope i*x+offset i|

/-- Absolute affine functions obey the owned triangle/positive scaling laws. -/
theorem absolute_affine_mixture (a b l u theta : ℝ)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) :
    |a*((1-theta)*l+theta*u)+b| ≤
      (1-theta)*|a*l+b|+theta*|a*u+b| := by
  calc
    _ = |(1-theta)*(a*l+b)+theta*(a*u+b)| := by congr 1; ring
    _ ≤ |(1-theta)*(a*l+b)|+|theta*(a*u+b)| := abs_add_le _ _
    _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht1),abs_of_nonneg ht0]

/-- A complete affine read minus native absolute penalties is concave. -/
theorem penalty_mixture_lower {I : Type*} (s : Finset I)
    (cost slope offset : I → ℝ) (a b l u theta : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ cost i) (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) :
    min (penaltyRead s cost slope offset a b l) (penaltyRead s cost slope offset a b u) ≤
      penaltyRead s cost slope offset a b ((1-theta)*l+theta*u) := by
  have penalty := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (absolute_affine_mixture (slope i) (offset i) l u theta ht0 ht1) (hc i hi)
  have expansion : (∑ i ∈ s, cost i*((1-theta)*|slope i*l+offset i|+
      theta*|slope i*u+offset i|)) =
      (1-theta)*(∑ i ∈ s, cost i*|slope i*l+offset i|)+
      theta*(∑ i ∈ s, cost i*|slope i*u+offset i|) := by
    simp only [mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro i hi <;> ring
  rw [expansion] at penalty
  have endpoint := NativeMomentPrice.endpoint_mixture
    (penaltyRead s cost slope offset a b l) (penaltyRead s cost slope offset a b u)
    theta ht0 ht1
  dsimp [penaltyRead,NativeMomentPrice.mix] at endpoint ⊢
  nlinarith

theorem penalty_interval_lower {I : Type*} (s : Finset I)
    (cost slope offset : I → ℝ) (a b l x u : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ cost i) (hl : l ≤ x) (hu : x ≤ u) :
    min (penaltyRead s cost slope offset a b l) (penaltyRead s cost slope offset a b u) ≤
      penaltyRead s cost slope offset a b x := by
  rcases lt_or_eq_of_le (hl.trans hu) with hlt | heq
  · have width : 0 < u-l := sub_pos.mpr hlt
    let theta := (x-l)/(u-l)
    have ht0 : 0 ≤ theta := div_nonneg (sub_nonneg.mpr hl) width.le
    have ht1 : theta ≤ 1 := (div_le_one width).mpr (by linarith)
    have identity : (1-theta)*l+theta*u=x := by
      dsimp [theta]
      field_simp
      <;> ring
    have h := penalty_mixture_lower s cost slope offset a b l u theta hc ht0 ht1
    rwa [identity] at h
  · have hx : x=l := by linarith
    rw [hx,heq,min_self]

def clippedRead {I : Type*} (s : Finset I) (cost slope offset : I → ℝ)
    (weight gain shift a b x : ℝ) : ℝ :=
  weight*max (shift+gain*x) 0+penaltyRead s cost slope offset a b x

/-- Below the sole response hinge the complete signed field is concave. -/
theorem below_hinge {I : Type*} (s : Finset I) (cost slope offset : I → ℝ)
    (weight gain shift a b l x u : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ cost i) (hg : 0 ≤ gain)
    (hl : l ≤ x) (hu : x ≤ u) (side : shift+gain*u ≤ 0) :
    min (clippedRead s cost slope offset weight gain shift a b l)
      (clippedRead s cost slope offset weight gain shift a b u) ≤
        clippedRead s cost slope offset weight gain shift a b x := by
  have sx : shift+gain*x ≤ 0 := by nlinarith
  have sl : shift+gain*l ≤ 0 := by nlinarith
  simp only [clippedRead,max_eq_right side,max_eq_right sx,max_eq_right sl,mul_zero,zero_add]
  exact penalty_interval_lower s cost slope offset a b l x u hc hl hu

/-- Above the sole response hinge the complete signed field is concave. -/
theorem above_hinge {I : Type*} (s : Finset I) (cost slope offset : I → ℝ)
    (weight gain shift a b l x u : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ cost i) (hg : 0 ≤ gain)
    (hl : l ≤ x) (hu : x ≤ u) (side : 0 ≤ shift+gain*l) :
    min (clippedRead s cost slope offset weight gain shift a b l)
      (clippedRead s cost slope offset weight gain shift a b u) ≤
        clippedRead s cost slope offset weight gain shift a b x := by
  have sx : 0 ≤ shift+gain*x := by nlinarith
  have su : 0 ≤ shift+gain*u := by nlinarith
  have change (y : ℝ) (hy : 0 ≤ shift+gain*y) :
      clippedRead s cost slope offset weight gain shift a b y =
        penaltyRead s cost slope offset (weight*gain+a) (weight*shift+b) y := by
    dsimp [clippedRead,penaltyRead]
    rw [max_eq_left hy]
    ring
  rw [change l side,change x sx,change u su]
  exact penalty_interval_lower s cost slope offset (weight*gain+a) (weight*shift+b) l x u hc hl hu

/-- Both closed subintervals, including the actual hinge, are covered. -/
theorem one_hinge_lower {I : Type*} (s : Finset I) (cost slope offset : I → ℝ)
    (weight gain shift a b l x u root : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ cost i) (hg : 0 ≤ gain)
    (hl : l ≤ x) (hu : x ≤ u) (hrl : l ≤ root) (hru : root ≤ u)
    (zero : shift+gain*root=0) :
    min (clippedRead s cost slope offset weight gain shift a b l)
      (min (clippedRead s cost slope offset weight gain shift a b root)
        (clippedRead s cost slope offset weight gain shift a b u)) ≤
          clippedRead s cost slope offset weight gain shift a b x := by
  by_cases hx : x ≤ root
  · have h := below_hinge s cost slope offset weight gain shift a b l x root hc hg hl hx zero.le
    apply le_trans _ h
    exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  · have h := above_hinge s cost slope offset weight gain shift a b root x u hc hg
      (le_of_not_ge hx) hu zero.ge
    exact (min_le_right _ _).trans h

end VerificationKernel.Mechanics.Recovered.CompleteNativeRevision

end

section

/-! Two native updates share their middle state. Their complete signed read
prices the same first contact through the next response and its error production. -/
namespace VerificationKernel.Mechanics.Recovered.JoinedNativeRevisions
open CompleteNativeRevision

/-- Formal use of the owned finite positive-response gain, including zero. -/
theorem rectifier_gain (x d : ℝ) :
    ∃ theta : ℝ, 0 ≤ theta ∧ theta ≤ 1 ∧
      max (x+d) 0=max x 0+theta*d := by
  by_cases hz : d=0
  · subst d
    exact ⟨0,by norm_num,by norm_num,by simp⟩
  have distance : |max (x+d) 0-max x 0| ≤ |d| := by
    simpa only [add_sub_cancel_left] using abs_max_sub_max_le_abs (x+d) x (0:ℝ)
  refine ⟨(max (x+d) 0-max x 0)/d, ?_, ?_, ?_⟩
  · by_cases hd : 0 ≤ d
    · apply div_nonneg _ hd
      exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
    · apply div_nonneg_of_nonpos _ (le_of_not_ge hd)
      exact sub_nonpos.mpr (max_le_max (by linarith) le_rfl)
  · by_cases hd : 0 < d
    · apply (div_le_one hd).mpr
      rw [abs_of_pos hd] at distance
      exact (abs_le.mp distance).2
    · have hn : d < 0 := lt_of_le_of_ne (le_of_not_gt hd) hz
      apply (div_le_one_of_neg hn).mpr
      rw [abs_of_neg hn] at distance
      have h := (abs_le.mp distance).1
      linarith
  · rw [div_mul_cancel₀ _ hz]
    ring

/-- The consumer of the shared middle state has two possible endpoint slopes. -/
theorem joined_coefficient_abs (a b theta : ℝ)
    (ht0 : 0 ≤ theta) (ht1 : theta ≤ 1) :
    |a+b*theta| ≤ max |a| |a+b| := by
  have convex := absolute_affine_mixture b a 0 1 theta ht0 ht1
  simp only [mul_zero,zero_add,mul_one,add_zero] at convex
  have left := mul_le_mul_of_nonneg_left (le_max_left |a| |a+b|)
    (sub_nonneg.mpr ht1)
  have right := mul_le_mul_of_nonneg_left (le_max_right |a| |a+b|) ht0
  rw [add_comm b a] at convex
  rw [add_comm a (b*theta)]
  nlinarith

theorem joined_response_contact (a b x y c : ℝ) :
    |a*(x-y)+b*(max (x+c) 0-max (y+c) 0)| ≤
      max |a| |a+b| *|x-y| := by
  obtain ⟨theta,ht0,ht1,h⟩ := rectifier_gain (y+c) (x-y)
  have argument : y+c+(x-y)=x+c := by ring
  rw [argument] at h
  have coeff := joined_coefficient_abs a b theta ht0 ht1
  have bound := mul_le_mul_of_nonneg_right coeff (abs_nonneg (x-y))
  rw [← abs_mul] at bound
  have identity : a*(x-y)+b*(max (x+c) 0-max (y+c) 0)=(a+b*theta)*(x-y) := by
    rw [h]
    ring
  rwa [identity]

/-- The second update's residual-add allowance changes with its actual input. -/
theorem allowance_shift (q offset actual ideal unit tiny : ℝ) (hu : 0 ≤ unit) :
    updateAllowance q offset actual unit tiny ≤
      updateAllowance q offset ideal unit tiny+unit*|actual-ideal| := by
  have identity : actual+q+offset=(ideal+q+offset)+(actual-ideal) := by ring
  have h := abs_add_le (ideal+q+offset) (actual-ideal)
  rw [← identity] at h
  have bound := mul_le_mul_of_nonneg_left h hu
  dsimp [updateAllowance]
  linarith

/-- Join the shared contact before pricing it; the second contact remains. -/
theorem joined_signed_lower (a b actual ideal c f first second : ℝ)
    (hfirst : |actual-ideal| ≤ first) (hsecond : |f| ≤ second) :
    a*ideal+b*max (ideal+c) 0-max |a| |a+b| *first-|b| *second ≤
      a*actual+b*max (actual+c+f) 0 := by
  have h := joined_response_contact a b actual ideal (c+f)
  have nonneg : 0 ≤ max |a| |a+b| := (abs_nonneg a).trans (le_max_left _ _)
  have p := mul_le_mul_of_nonneg_left hfirst nonneg
  have joint := (abs_le.mp (h.trans p)).1
  have native := signed_response_lower b (ideal+c) f second hsecond
  have r1 : actual+(c+f)=actual+c+f := by ring
  have r2 : ideal+(c+f)=ideal+c+f := by ring
  rw [r1,r2] at joint
  linarith

/-- Complete two-update price, including later production of error from the
same perturbed middle state. All quantities are conditioned on one source. -/
theorem two_revision_lower (a b x q offset e f unit tiny first : ℝ)
    (hu : 0 ≤ unit) (he : |e| ≤ first)
    (hf : |f| ≤ updateAllowance q offset (max (x+e) 0) unit tiny) :
    a*max x 0+b*max (max x 0+q+offset) 0-
      (max |a| |a+b|+unit*|b|)*first-
      |b| *updateAllowance q offset (max x 0) unit tiny ≤
        a*max (x+e) 0+b*max (max (x+e) 0+q+offset+f) 0 := by
  have delta : |max (x+e) 0-max x 0| ≤ first := by
    have h := abs_max_sub_max_le_abs (x+e) x (0:ℝ)
    simp only [add_sub_cancel_left] at h
    exact h.trans he
  have change := allowance_shift q offset (max (x+e) 0) (max x 0) unit tiny hu
  have bound := mul_le_mul_of_nonneg_left delta hu
  have fbound : |f| ≤ updateAllowance q offset (max x 0) unit tiny+unit*first := by
    linarith
  have joined := joined_signed_lower a b (max (x+e) 0) (max x 0) (q+offset) f
    first (updateAllowance q offset (max x 0) unit tiny+unit*first) delta fbound
  convert joined using 1 <;> ring

/-- No reference row is rebased when the source intermediate is identified. -/
theorem middle_alias (w3 w04 w4 y3 x4 y4 rest : ℝ) (shared : x4=y3) :
    w3*y3-w04*x4+w4*y4+rest=(w3-w04)*y3+w4*y4+rest := by
  rw [shared]
  ring

/-- A complete joined support replaces both components at once. -/
theorem full_correction_lower (remaining h3 h4 lowerRemaining lowerJoined : ℝ)
    (hr : lowerRemaining ≤ remaining) (hj : lowerJoined ≤ h3+h4) :
    lowerRemaining+lowerJoined ≤ remaining+h3+h4 := by linarith

end VerificationKernel.Mechanics.Recovered.JoinedNativeRevisions

end

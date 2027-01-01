import VerificationKernel.Kernel.Algebra.Extrema
import VerificationKernel.Kernel.Consumer.SignedRead
import VerificationKernel.Kernel.Numerics.ConvexEnclosures
import VerificationKernel.Kernel.Numerics.NativeAlgebra
import Mathlib.Tactic

/-!
# Shared Field

Relate the normalized source field, later consumer defects and jointly prepared moments.
-/

section

/-!
## One normalized native field (JH)

The basis, denominator, source argument and native discrepancy are shared.
These conditional laws do not assert that arbitrary control-point mixtures
are source-realizable, or that a native gain is monotone between arbitrary
arguments. The retained source certificates establish the chart premises.
-/

namespace VerificationKernel.Mechanics.Recovered.JoinedNativeField

noncomputable section

open Finset Polynomial

variable {I : Type*}

def mass (s : Finset I) (B d : I → ℝ) : ℝ := ∑ i ∈ s, d i * B i

def weight (s : Finset I) (B d : I → ℝ) (i : I) : ℝ :=
  d i * B i / mass s B d

theorem denominator_positive (s : Finset I) (B d : I → ℝ) (minimum : ℝ)
    (positive : 0 < minimum) (basis : ∀ i ∈ s, 0 ≤ B i)
    (partition : ∑ i ∈ s, B i = 1) (coefficients : ∀ i ∈ s, minimum ≤ d i) :
    0 < mass s B d := by
  have lower : minimum ≤ mass s B d := by
    calc
      minimum = ∑ i ∈ s, minimum * B i := by rw [← mul_sum, partition, mul_one]
      _ ≤ mass s B d := sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (coefficients i hi) (basis i hi)
  exact positive.trans_le lower

/-- The owned Bernstein partition supplies an actual nonnegative basis. -/
theorem bernstein_denominator_positive (n : ℕ) (d : ℕ → ℝ) (minimum : ℝ)
    (positive : 0 < minimum) (coefficients : ∀ i ∈ range (n+1), minimum ≤ d i)
    {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 < mass (range (n+1)) (fun i => (bernsteinPolynomial ℝ n i).eval x) d := by
  exact denominator_positive _ _ _ minimum positive
    (fun i _ => bernstein_eval_nonneg n i h0 h1)
    (bernstein_eval_sum n x) coefficients

theorem weight_nonneg (s : Finset I) (B d : I → ℝ)
    (positive : 0 < mass s B d) (basis : ∀ i ∈ s, 0 ≤ B i)
    (coefficients : ∀ i ∈ s, 0 ≤ d i) :
    ∀ i ∈ s, 0 ≤ weight s B d i := by
  intro i hi
  exact div_nonneg (mul_nonneg (coefficients i hi) (basis i hi)) positive.le

theorem weights_sum (s : Finset I) (B d : I → ℝ)
    (positive : 0 < mass s B d) : ∑ i ∈ s, weight s B d i = 1 := by
  simp only [weight, ← sum_div]
  exact div_self (ne_of_gt positive)

/-- All numerator fields use these very same weights. -/
theorem common_field (s : Finset I) (B d n : I → ℝ)
    (positive : 0 < mass s B d) (coefficients : ∀ i ∈ s, d i ≠ 0) :
    (∑ i ∈ s, n i * B i) / mass s B d =
      ∑ i ∈ s, weight s B d i * (n i / d i) := by
  rw [sum_div]
  apply sum_congr rfl
  intro i hi
  dsimp [weight]
  field_simp [coefficients i hi, ne_of_gt positive]

/-- A control-point affine identity survives the joint outer hull. -/
theorem common_anchor (s : Finset I) (w j e r : I → ℝ) (anchor : ℝ)
    (partition : ∑ i ∈ s, w i = 1)
    (identity : ∀ i ∈ s, r i = anchor + j i + e i) :
    (∑ i ∈ s, w i * r i) =
      anchor + (∑ i ∈ s, w i * j i) + ∑ i ∈ s, w i * e i := by
  calc
    (∑ i ∈ s, w i * r i) =
        ∑ i ∈ s, (w i * anchor + w i * j i + w i * e i) := by
      apply sum_congr rfl
      intro i hi
      rw [identity i hi]
      ring
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← sum_mul, partition, one_mul]

/-- One shared native contact has one complete coefficient. -/
theorem merged_native_identity (a b c d k j e r delta : ℝ) :
    a*k+b*j+c*(e+delta)+d*(r+delta) =
      a*k+b*j+c*e+d*r+(c+d)*delta := by ring

theorem merged_native_bound (a b c d k j e r delta allowance : ℝ)
    (native : |delta| ≤ allowance) :
    |(a*k+b*j+c*(e+delta)+d*(r+delta)) - (a*k+b*j+c*e+d*r)| ≤
      |c+d| * allowance := by
  have identity : (a*k+b*j+c*(e+delta)+d*(r+delta)) -
      (a*k+b*j+c*e+d*r) = (c+d)*delta := by ring
  rw [identity, abs_mul]
  exact mul_le_mul_of_nonneg_left native (abs_nonneg _)

theorem native_anchor (anchor j e r delta : ℝ) (identity : r = anchor+j+e) :
    (r+delta)-(e+delta)-j = anchor := by linarith

/-- Re-normalize the SAME basis by the positive slope numerator, then use
the owned rational-support law. The denominator coefficients remain shared. -/
theorem ratio_corridor (s : Finset I) (B e d k : I → ℝ)
    (delta allowance lower upper : ℝ)
    (basis : ∀ i ∈ s, 0 ≤ B i) (dnonneg : ∀ i ∈ s, 0 ≤ d i)
    (kpositive : ∀ i ∈ s, 0 < k i) (masspositive : 0 < mass s B k)
    (native : -allowance ≤ delta ∧ delta ≤ allowance)
    (lo : ∀ i ∈ s, lower ≤ (e i-allowance*d i)/k i)
    (hi : ∀ i ∈ s, (e i+allowance*d i)/k i ≤ upper) :
    lower ≤ (∑ i ∈ s, (e i+d i*delta)*B i) / mass s B k ∧
      (∑ i ∈ s, (e i+d i*delta)*B i) / mass s B k ≤ upper := by
  constructor
  · apply ratio_lower_bound s (fun i => e i+d i*delta) k B lower
      kpositive basis ?_ masspositive
    intro i hi'
    apply (le_div_iff₀ (kpositive i hi')).2
    have h := (le_div_iff₀ (kpositive i hi')).1 (lo i hi')
    have contact := mul_le_mul_of_nonneg_left native.1 (dnonneg i hi')
    nlinarith
  · apply ratio_upper_bound s (fun i => e i+d i*delta) k B upper
      kpositive basis ?_ masspositive
    intro i hi'
    apply (div_le_iff₀ (kpositive i hi')).2
    have h := (div_le_iff₀ (kpositive i hi')).1 (hi i hi')
    have contact := mul_le_mul_of_nonneg_left native.2 (dnonneg i hi')
    nlinarith

/-- The common denominator is cancelled before any independent interval read. -/
theorem shared_denominator_ratio (E D K delta : ℝ) (hd : D ≠ 0) (hk : K ≠ 0) :
    (E/D+delta)/(K/D) = (E+D*delta)/K := by
  field_simp

/-- Connect the corridor directly to the original slope/bridge field. -/
theorem common_native_corridor (s : Finset I) (B e d k : I → ℝ)
    (delta allowance lower upper : ℝ)
    (basis : ∀ i ∈ s, 0 ≤ B i) (dnonneg : ∀ i ∈ s, 0 ≤ d i)
    (kpositive : ∀ i ∈ s, 0 < k i)
    (dpositive : 0 < mass s B d) (kpositiveMass : 0 < mass s B k)
    (native : -allowance ≤ delta ∧ delta ≤ allowance)
    (lo : ∀ i ∈ s, lower ≤ (e i-allowance*d i)/k i)
    (hi : ∀ i ∈ s, (e i+allowance*d i)/k i ≤ upper) :
    0 < mass s B k / mass s B d ∧
      lower ≤ (mass s B e / mass s B d+delta)/(mass s B k / mass s B d) ∧
      (mass s B e / mass s B d+delta)/(mass s B k / mass s B d) ≤ upper := by
  refine ⟨div_pos kpositiveMass dpositive, ?_⟩
  rw [shared_denominator_ratio _ _ _ _ (ne_of_gt dpositive) (ne_of_gt kpositiveMass)]
  have numerator : (∑ i ∈ s, (e i+d i*delta)*B i) =
      mass s B e+mass s B d*delta := by
    simp only [mass, add_mul, sum_add_distrib, sum_mul]
    congr 1
    apply sum_congr rfl
    intro i hi'
    ring
  rw [← numerator]
  exact ratio_corridor s B e d k delta allowance lower upper
    basis dnonneg kpositive kpositiveMass native lo hi

theorem anchored_above {gain anchor k change eta lower : ℝ}
    (positive : 0 < k) (identity : gain-anchor = k*change+eta)
    (corridor : lower ≤ eta/k) (direction : -lower < change) : anchor < gain := by
  have h := (le_div_iff₀ positive).1 corridor
  have hpos := mul_pos positive (show 0 < change+lower by linarith)
  nlinarith

theorem anchored_below {gain anchor k change eta upper : ℝ}
    (positive : 0 < k) (identity : gain-anchor = k*change+eta)
    (corridor : eta/k ≤ upper) (direction : change < -upper) : gain < anchor := by
  have h := (div_le_iff₀ positive).1 corridor
  have hneg := mul_neg_of_pos_of_neg positive (show change+upper < 0 by linarith)
  nlinarith

theorem anchor_equality_corridor {gain anchor k change eta lower upper : ℝ}
    (positive : 0 < k) (identity : gain-anchor = k*change+eta)
    (lo : lower ≤ eta/k) (hi : eta/k ≤ upper) (same : gain = anchor) :
    -upper ≤ change ∧ change ≤ -lower := by
  have h := (le_div_iff₀ positive).1 lo
  have h' := (div_le_iff₀ positive).1 hi
  constructor <;> nlinarith

end
end VerificationKernel.Mechanics.Recovered.JoinedNativeField

end

section

/-!
## Complete source conditions with a common denominator and full correction

This connects JH's common field to JU's pivot and FS's complete correction.
P is the positive common denominator, Q the gain-feedback numerators and Z
their shared response contraction. No free source assignment is introduced.
The complete predicates remain functions of the same original. Their uniform
source signs, native observation contracts and future closure are separate.
-/

namespace VerificationKernel.Mechanics.Recovered.JoinedCompleteField

/-- Clear the entire original read before support. This identity does not divide
by Q, and the full correction retains coefficient one after undoing the scale. -/
theorem homogeneous_identity
    (F P B correction Z qi qj Qi Qj hi hj s : ℝ)
    (source : P*F = B+P*correction+P*(qi*hi+qj*hj))
    (shared : Z = Qi*hi+Qj*hj) :
    (s*Qi*P)*F = s*(Qi*B+qi*Z*P) + (s*Qi*P)*correction +
      (s*(qj*Qi-qi*Qj)*P)*hj := by
  calc
    (s*Qi*P)*F = (s*Qi)*(P*F) := by ring
    _ = (s*Qi)*(B+P*correction+P*(qi*hi+qj*hj)) := by rw [source]
    _ = _ := by rw [shared]; ring

/-- A source contact in the common numerator is neither duplicated nor amplified
after undoing the positive scale. This also applies to the full suffix defect. -/
theorem common_contact_identity (B P Z qi Qi s contact correction : ℝ) :
    s*(Qi*(B+P*contact)+qi*Z*P)+(s*Qi*P)*correction =
      s*(Qi*B+qi*Z*P)+(s*Qi*P)*(contact+correction) := by ring

theorem complete_weak
    (F P B correction Z qi qj Qi Qj hi hj s upper target : ℝ)
    (denominator : 0 < P) (pivot : 0 < s*Qi)
    (source : P*F = B+P*correction+P*(qi*hi+qj*hj))
    (shared : Z = Qi*hi+Qj*hj) (lo : 0 ≤ hj) (hu : hj ≤ upper)
    (corner0 : target*(s*Qi*P) ≤ s*(Qi*B+qi*Z*P)+(s*Qi*P)*correction)
    (corner1 : target*(s*Qi*P) ≤ s*(Qi*B+qi*Z*P)+(s*Qi*P)*correction +
      (s*(qj*Qi-qi*Qj)*P)*upper) : target ≤ F := by
  exact JoinedEqualityPrice.pivot_weak (mul_pos pivot denominator) lo hu
    (homogeneous_identity F P B correction Z qi qj Qi Qj hi hj s source shared)
    corner0 corner1

theorem complete_strict
    (F P B correction Z qi qj Qi Qj hi hj s upper target : ℝ)
    (denominator : 0 < P) (pivot : 0 < s*Qi)
    (source : P*F = B+P*correction+P*(qi*hi+qj*hj))
    (shared : Z = Qi*hi+Qj*hj) (lo : 0 ≤ hj) (hu : hj ≤ upper)
    (corner0 : target*(s*Qi*P) < s*(Qi*B+qi*Z*P)+(s*Qi*P)*correction)
    (corner1 : target*(s*Qi*P) < s*(Qi*B+qi*Z*P)+(s*Qi*P)*correction +
      (s*(qj*Qi-qi*Qj)*P)*upper) : target < F := by
  exact JoinedEqualityPrice.pivot_strict (mul_pos pivot denominator) lo hu
    (homogeneous_identity F P B correction Z qi qj Qi Qj hi hj s source shared)
    corner0 corner1

/-- A separately proved correction support is sufficient, with its named slack.
The previous theorem can retain stronger original-source joint cancellation. -/
theorem complete_with_supported_correction
    (F P B correction Z qi qj Qi Qj hi hj s upper target lower : ℝ)
    (denominator : 0 < P) (pivot : 0 < s*Qi)
    (source : P*F = B+P*correction+P*(qi*hi+qj*hj))
    (shared : Z = Qi*hi+Qj*hj) (lo : 0 ≤ hj) (hu : hj ≤ upper)
    (support : lower ≤ correction)
    (corner0 : target*(s*Qi*P) ≤ s*(Qi*B+qi*Z*P)+(s*Qi*P)*lower)
    (corner1 : target*(s*Qi*P) ≤ s*(Qi*B+qi*Z*P)+(s*Qi*P)*lower +
      (s*(qj*Qi-qi*Qj)*P)*upper) : target ≤ F := by
  exact JoinedEqualityPrice.pivot_with_complete_correction (mul_pos pivot denominator) lo hu
    (homogeneous_identity F P B correction Z qi qj Qi Qj hi hj s source shared)
    support corner0 corner1

/-- Two separately valid source margins can be combined only at the SAME source.
This is the bridge to ordered policy and the paired raw-value contract. -/
theorem complete_observations {R : Type*} [LinearOrder R]
    (score : R → ℝ) (roster : Finset R) (winner : R)
    (value lower upper : ℝ) (policyCertificate : R → ℝ)
    (lowCertificate highCertificate : ℝ) (member : winner ∈ roster)
    (policySupport : ∀ r ∈ roster, policyCertificate r ≤ score winner-score r)
    (before : ∀ r ∈ roster, r < winner → 0 < policyCertificate r)
    (after : ∀ r ∈ roster, winner < r → 0 ≤ policyCertificate r)
    (lowSupport : lowCertificate ≤ value-lower)
    (highSupport : highCertificate ≤ upper-value)
    (lowPositive : 0 ≤ lowCertificate) (highPositive : 0 ≤ highCertificate) :
    firstMax score roster = some winner ∧ lower ≤ value ∧ value ≤ upper := by
  constructor
  · apply JoinedControllerPullback.ordered_rival_condition score roster winner member
    · intro r hr hbefore
      have h := policySupport r hr
      have positive := before r hr hbefore
      linarith
    · intro r hr hafter
      have h := policySupport r hr
      have positive := after r hr hafter
      linarith
  · exact JoinedControllerConsumer.paired_value lowSupport highSupport lowPositive highPositive

end VerificationKernel.Mechanics.Recovered.JoinedCompleteField

end

section

/-! Exact regrouping of FS's later controller and gain/proposal defects.
The source bindings and native gain chart applicability are separate premises.
The compensation keeps the previously fixed complete consumer unchanged. -/
namespace VerificationKernel.Mechanics.Recovered.JoinedLaterController

open Finset

theorem grouped_correction {I C : Type*} (responses : Finset I) (channels : Finset C)
    (q h referenceTest : I → ℝ) (moment gain referenceGain : C → ℝ) :
    (∑ i ∈ responses, q i*(h i-referenceTest i)) +
        (∑ c ∈ channels, moment c*(gain c-referenceGain c)) =
      (-(∑ i ∈ responses, q i*referenceTest i)-
        (∑ c ∈ channels, moment c*referenceGain c)) +
      (∑ i ∈ responses, q i*h i) + ∑ c ∈ channels, moment c*gain c := by
  simp only [mul_sub, sum_sub_distrib]
  ring

/-- The existing free-price law applies to the WHOLE compensated group. -/
theorem compensated_group_lower {I : Type*} (s : Finset I)
    (q feedback h upper : I → ℝ) (group b0 b1 price : ℝ)
    (source : group=b0+∑ i ∈ s, q i*h i)
    (shared : b1-b0 = -(∑ i ∈ s, feedback i*h i))
    (lo : ∀ i ∈ s, 0 ≤ h i) (hi : ∀ i ∈ s, h i ≤ upper i) :
    (b0+price*(b1-b0)) +
      (∑ i ∈ s, JoinedControllerConsumer.boxLower 0 (upper i)
        (q i+price*feedback i)) ≤ group := by
  rw [source]
  exact JoinedEqualityPrice.free_price_lower s q feedback h upper b0 b1 price shared lo hi

/-- New grouping changes no source term or complete homogeneous comparison. -/
theorem complete_group_identity (D F N d h correction rest group3 group4 : ℝ)
    (whole : D*F=N+D*correction+d*h)
    (partition : correction=rest+group3+group4) :
    D*F=N+D*(rest+group3+group4)+d*h := by
  simpa only [partition] using whole

end VerificationKernel.Mechanics.Recovered.JoinedLaterController

end

section

/-! Shared proposal moments and complete native mean/product prices.
The same source coordinate occurs in every read; finite native premises and
source applicability are supplied separately. These are weak support laws. -/
namespace VerificationKernel.Mechanics.Recovered.SharedMomentSupport
open Finset

/-- The owned complete signed read, specialized to the native product price. -/
theorem product_price {I : Type*} (s : Finset I) (w p error : I → ℝ)
    (gain unit tiny : ℝ)
    (native : ∀ i ∈ s, |error i| ≤ unit*|gain*p i|+tiny) :
    |∑ i ∈ s, w i*error i| ≤
      unit*|gain| *(∑ i ∈ s, |w i| *|p i|)+tiny*(∑ i ∈ s, |w i|) := by
  calc
    _ ≤ ∑ i ∈ s, |w i| *|error i| := joint_le_separate s w error
    _ ≤ ∑ i ∈ s, |w i| *(unit*|gain*p i|+tiny) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (native i hi) (abs_nonneg _)
    _ = _ := by
      simp only [abs_mul, mul_add, sum_add_distrib]
      rw [mul_sum, mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro i hi <;> ring

/-- A mean equality price merges with the already present native coefficient. -/
theorem mean_price_identity {I : Type*} (s : Finset I) (a v p : I → ℝ)
    (mean error inherited price : ℝ)
    (source : mean=(∑ i ∈ s, v i*p i)+error) :
    (∑ i ∈ s, a i*p i)+inherited*error =
      -price*mean+(∑ i ∈ s, (a i+price*v i)*p i)+(inherited+price)*error := by
  rw [source]
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  ring

/-- An affine function minus a nonnegative absolute penalty takes its minimum
on a scalar interval at an endpoint. This is not a joint-attainment claim. -/
theorem absolute_penalty_lower (a penalty lower x upper : ℝ)
    (hp : 0 ≤ penalty) (hl : lower ≤ x) (hu : x ≤ upper) :
    min (a*lower-penalty*|lower|) (a*upper-penalty*|upper|) ≤ a*x-penalty*|x| := by
  have linear (c : ℝ) : min (c*lower) (c*upper) ≤ c*x := by
    by_cases hc : 0 ≤ c
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl hc)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu (le_of_not_ge hc))
  have side (y : ℝ) : a*y-penalty*|y| ≤ (a-penalty)*y ∧
      a*y-penalty*|y| ≤ (a+penalty)*y := by
    have p := mul_le_mul_of_nonneg_left (le_abs_self y) hp
    have n := mul_le_mul_of_nonneg_left (neg_le_abs y) hp
    constructor <;> nlinarith
  have low := min_le_min (side lower).1 (side upper).1
  have high := min_le_min (side lower).2 (side upper).2
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    have h := low.trans (linear (a-penalty))
    nlinarith
  · rw [abs_of_nonpos (le_of_not_ge hx)]
    have h := high.trans (linear (a+penalty))
    nlinarith

/-- Complete source support: existing mean contact and the free price are
combined BEFORE the same proposal's absolute moments are bounded. -/
theorem shared_mean_lower {I : Type*} (s : Finset I)
    (a v p lower upper productPrice : I → ℝ)
    (actual base mean error inherited price alpha beta productConstant productError : ℝ)
    (source : mean=(∑ i ∈ s, v i*p i)+error)
    (whole : actual=base+(∑ i ∈ s, a i*p i)+inherited*error+productError)
    (hmean : |error| ≤ alpha*(∑ i ∈ s, |p i|)+beta)
    (hproduct : -((∑ i ∈ s, productPrice i*|p i|)+productConstant) ≤ productError)
    (ha : 0 ≤ alpha) (hb : ∀ i ∈ s, 0 ≤ productPrice i)
    (hl : ∀ i ∈ s, lower i ≤ p i) (hu : ∀ i ∈ s, p i ≤ upper i) :
    base-price*mean-|inherited+price| *beta-productConstant +
      (∑ i ∈ s, min
        ((a i+price*v i)*lower i-(productPrice i+|inherited+price| *alpha)*|lower i|)
        ((a i+price*v i)*upper i-(productPrice i+|inherited+price| *alpha)*|upper i|))
      ≤ actual := by
  have merged : -(|inherited+price| *(alpha*(∑ i ∈ s, |p i|)+beta)) ≤
      (inherited+price)*error := by
    have h : |(inherited+price)*error| ≤
        |inherited+price| *(alpha*(∑ i ∈ s, |p i|)+beta) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hmean (abs_nonneg _)
    exact (abs_le.mp h).1
  have endpoint := sum_le_sum fun i hi =>
    absolute_penalty_lower (a i+price*v i) (productPrice i+|inherited+price| *alpha)
      (lower i) (p i) (upper i)
      (add_nonneg (hb i hi) (mul_nonneg (abs_nonneg _) ha)) (hl i hi) (hu i hi)
  have priced := mean_price_identity s a v p mean error inherited price source
  have expansion : (∑ i ∈ s, ((a i+price*v i)*p i-
      (productPrice i+|inherited+price| *alpha)*|p i|)) =
      (∑ i ∈ s, (a i+price*v i)*p i)-
      (∑ i ∈ s, productPrice i*|p i|)-
      |inherited+price| *alpha*(∑ i ∈ s, |p i|) := by
    simp only [add_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    ring
  rw [expansion] at endpoint
  nlinarith [whole]

/-- Recovering the whole controller cancels the reference preparation terms.
Actual responses still depend on the actual native test/mean operations. -/
theorem preparation_cancellation
    (testRead meanRead bias testContact idealMeanRead meanContact
      responseRead gainRead referenceGainRead : ℝ)
    (test : testRead=meanRead+bias+testContact)
    (mean : meanRead=idealMeanRead+meanContact) :
    (-testRead-referenceGainRead+responseRead+gainRead)+testContact+meanContact =
      -bias-idealMeanRead-referenceGainRead+responseRead+gainRead := by
  rw [test,mean]
  ring

end VerificationKernel.Mechanics.Recovered.SharedMomentSupport

end

import VerificationKernel.Kernel.Consumer.QuadraticResponse
import VerificationKernel.Kernel.Consumer.SharedField
import VerificationKernel.Kernel.Consumer.SignedRead
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Controller Response

Join controller evidence and complete native responses on one admitted source.
-/

section

/-! The two-product entrywise contact used by the frozen Gram computation.
The support reduction is algebraic; the original arithmetic contact premises
and full reduction extent are retained. -/
namespace VerificationKernel.Mechanics.Recovered.SupportedProductContact
open Finset
variable {T : Type*}

theorem two_products (I : Finset T) (a value error budget : T → ℝ)
    (g1 g2 lastError : ℝ) (hg2 : 0 ≤ g2)
    (hv : ∀ i ∈ I, |value i| ≤ budget i)
    (he : ∀ i ∈ I, |error i| ≤ g1 * budget i)
    (hlast : |lastError| ≤ g2 * ∑ i ∈ I, |a i| * |value i + error i|) :
    |(∑ i ∈ I, a i * error i) + lastError| ≤
      (g1 + g2 + g1*g2) * ∑ i ∈ I, |a i| * budget i := by
  have hfirst : |∑ i ∈ I, a i * error i| ≤ g1 * ∑ i ∈ I, |a i| * budget i := by
    calc
      |∑ i ∈ I, a i * error i| ≤ ∑ i ∈ I, |a i * error i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ I, |a i| * |error i| := by simp only [abs_mul]
      _ ≤ ∑ i ∈ I, |a i| * (g1 * budget i) :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (he i hi) (abs_nonneg _))
      _ = g1 * ∑ i ∈ I, |a i| * budget i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hy : ∀ i ∈ I, |value i + error i| ≤ (1+g1) * budget i := by
    intro i hi
    calc |value i + error i| ≤ |value i| + |error i| := abs_add_le _ _
      _ ≤ budget i + g1 * budget i := add_le_add (hv i hi) (he i hi)
      _ = (1+g1) * budget i := by ring
  have hsum : (∑ i ∈ I, |a i| * |value i + error i|) ≤
      (1+g1) * ∑ i ∈ I, |a i| * budget i := by
    calc _ ≤ ∑ i ∈ I, |a i| * ((1+g1) * budget i) :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hy i hi) (abs_nonneg _))
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  calc
    _ ≤ |∑ i ∈ I, a i * error i| + |lastError| := abs_add_le _ _
    _ ≤ (g1 * ∑ i ∈ I, |a i| * budget i) +
        g2 * ((1+g1) * ∑ i ∈ I, |a i| * budget i) :=
      add_le_add hfirst (hlast.trans (mul_le_mul_of_nonneg_left hsum hg2))
    _ = _ := by ring

end VerificationKernel.Mechanics.Recovered.SupportedProductContact

end

section

namespace VerificationKernel.Mechanics.Recovered.JoinedControllerResponse
noncomputable section
variable {E C : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup C] [Module ℝ C]

/-- All upstream response dependence is collected before a support is taken. -/
theorem shared_response_identity
    (B Z : E →ₗ[ℝ] C) (t d : C →ₗ[ℝ] ℝ)
    (h : E) (b z b0 z0 eb ez : C)
    (offset : b = B h + b0 + eb) (argument : z = Z h + z0 + ez) :
    t b - d z = (t.comp B - d.comp Z) h +
      t b0 - d z0 + t eb - d ez := by
  rw [offset, argument]
  simp only [map_add, LinearMap.sub_apply, LinearMap.comp_apply]
  ring

/-- When the whole response read cancels, its upstream contacts cancel too;
the actual two projection contacts remain. -/
theorem response_cancellation
    (B Z : E →ₗ[ℝ] C) (t d : C →ₗ[ℝ] ℝ)
    (h : E) (b z b0 z0 eb ez : C)
    (offset : b = B h + b0 + eb) (argument : z = Z h + z0 + ez)
    (joined : t.comp B = d.comp Z) :
    t b - d z = t b0 - d z0 + t eb - d ez := by
  rw [shared_response_identity B Z t d h b z b0 z0 eb ez offset argument, joined]
  simp

theorem response_lower
    (B Z : E →ₗ[ℝ] C) (t d : C →ₗ[ℝ] ℝ)
    (h : E) (b z b0 z0 eb ez : C)
    (offset : b = B h + b0 + eb) (argument : z = Z h + z0 + ez)
    (positive : 0 ≤ (t.comp B - d.comp Z) h) :
    t b0 - d z0 + t eb - d ez ≤ t b - d z := by
  rw [shared_response_identity B Z t d h b z b0 z0 eb ez offset argument]
  linarith

variable {I : Type*} [Fintype I]

theorem nonnegative_response_read {coefficient response : I → ℝ}
    (hc : ∀ i, 0 ≤ coefficient i) (hr : ∀ i, 0 ≤ response i) :
    0 ≤ JoinedControllerPullback.row coefficient response := by
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hc i) (hr i))

/-- Exact separating reads exclude a whole nonnegative-combination class. -/
theorem cone_separator {coefficient projection : I → ℝ} {target : ℝ}
    (hc : ∀ i, 0 ≤ coefficient i) (hp : ∀ i, 0 ≤ projection i)
    (negative : target < 0) :
    target ≠ ∑ i, coefficient i * projection i := by
  intro equality
  have h : 0 ≤ ∑ i, coefficient i * projection i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hc i) (hp i))
  linarith

/-- A strict native half-gap, not just a weak sign, admits the multiplier. -/
theorem multiplier_from_positive_gap {amount gap : ℝ}
    (ha : 0 ≤ amount) (hg : 0 < gap) :
    0 ≤ amount/gap ∧ (amount/gap)*gap=amount := by
  exact ⟨div_nonneg ha (le_of_lt hg), div_mul_cancel₀ amount (ne_of_gt hg)⟩

end
end VerificationKernel.Mechanics.Recovered.JoinedControllerResponse

end

section

/-!
## Source-dependent native readout conditions

The native operation contract supplies the complete operand-dependent price.
These laws join it before support. They do not prove a floating-point runtime
contract, replace actual features by ideal features, or assert zero width.
-/
namespace VerificationKernel.Mechanics.Recovered.JoinedNativeReadout

open Finset JoinedControllerConsumer

/-- NRD-A: retain actual operands in the native allowance. Nonnegative operands
and the precise operation extent are premises of the source price provider. -/
theorem directed_affine {I : Type*} (s : Finset I) (w price x : I → ℝ)
    (actual bias constant : ℝ)
    (contact : |actual-(bias+∑ i ∈ s, w i*x i)| ≤ constant+∑ i ∈ s, price i*x i) :
    bias-constant+(∑ i ∈ s, (w i-price i)*x i) ≤ actual ∧
      actual ≤ bias+constant+∑ i ∈ s, (w i+price i)*x i := by
  have bounds := abs_le.mp contact
  have lower : bias-constant+(∑ i ∈ s, (w i-price i)*x i) =
      (bias+∑ i ∈ s, w i*x i)-(constant+∑ i ∈ s, price i*x i) := by
    simp only [sub_mul, sum_sub_distrib]
    ring
  have upper : bias+constant+(∑ i ∈ s, (w i+price i)*x i) =
      (bias+∑ i ∈ s, w i*x i)+(constant+∑ i ∈ s, price i*x i) := by
    simp only [add_mul, sum_add_distrib]
    ring
  rw [lower, upper]
  constructor <;> linarith

/-- NRD-B: a complete rival read retains the SAME feature assignment. -/
theorem policy_pair {I : Type*} (s : Finset I) (a b alpha beta x : I → ℝ)
    (left right bl br cl cr : ℝ)
    (leftContact : |left-(bl+∑ i ∈ s, a i*x i)| ≤ cl+∑ i ∈ s, alpha i*x i)
    (rightContact : |right-(br+∑ i ∈ s, b i*x i)| ≤ cr+∑ i ∈ s, beta i*x i) :
    bl-br-cl-cr+(∑ i ∈ s, (a i-b i-alpha i-beta i)*x i) ≤ left-right := by
  have hl := (directed_affine s a alpha x left bl cl leftContact).1
  have hr := (directed_affine s b beta x right br cr rightContact).2
  have identity : bl-br-cl-cr+(∑ i ∈ s, (a i-b i-alpha i-beta i)*x i) =
      (bl-cl+(∑ i ∈ s, (a i-alpha i)*x i))-
      (br+cr+(∑ i ∈ s, (b i+beta i)*x i)) := by
    simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
    ring
  rw [identity]
  linarith

/-- Apply the owned response-range law to every actual native affine test. -/
theorem rectified_band {actual lower upper : ℝ}
    (lo : lower ≤ actual) (hi : actual ≤ upper) :
    max lower 0 ≤ max actual 0 ∧ max actual 0 ≤ max upper 0 := by
  simpa only [JoinedFixedRead.response_defect_false] using
    (JoinedFixedRead.response_defect_false_range lo hi)

/-- A uniform source band discharges known response branches; an unresolved
test remains the actual response. The native implementation must separately
retain canonical zero, source order and all upstream arithmetic contacts. -/
noncomputable def regionalResponse (lower upper actual : ℝ) : ℝ :=
  if upper ≤ 0 then 0 else if 0 < lower then actual else max actual 0

theorem regional_response_eq {actual lower upper : ℝ}
    (lo : lower ≤ actual) (hi : actual ≤ upper) :
    regionalResponse lower upper actual = max actual 0 := by
  unfold regionalResponse
  split_ifs with inactive active
  · exact (max_eq_right (hi.trans inactive)).symm
  · exact (max_eq_left (le_of_lt (active.trans_le lo))).symm
  · rfl

/-- NRD-C: both signed complete value reads consume one actual response bank.
The box terms are piecewise affine: choose the lower/upper test by row sign. -/
theorem complete_value {I : Type*} (s : Finset I)
    (h lower upper qlow qup : I → ℝ) (actual bl bu : ℝ)
    (lo : ∀ i ∈ s, lower i ≤ h i) (hi : ∀ i ∈ s, h i ≤ upper i)
    (nativeLow : bl+(∑ i ∈ s, h i*qlow i) ≤ actual)
    (nativeHigh : actual ≤ bu+∑ i ∈ s, h i*qup i) :
    bl+(∑ i ∈ s, boxLower (lower i) (upper i) (qlow i)) ≤ actual ∧
      actual ≤ bu-(∑ i ∈ s, boxLower (lower i) (upper i) (-qup i)) := by
  have low := JoinedFixedRead.bank_lower s h lower upper qlow lo hi
  have high := JoinedFixedRead.bank_lower s h lower upper (fun i => -qup i) lo hi
  simp only [mul_neg, sum_neg_distrib] at high
  constructor <;> linarith

end VerificationKernel.Mechanics.Recovered.JoinedNativeReadout

end

section

/-! A coherent algebraic reference can anchor an auxiliary continuous path.
No intermediate path state is claimed native. Numerical boundary and source
contact premises remain explicit; this does not provide their missing witness. -/
namespace VerificationKernel.Mechanics.Recovered.CoherentSourceTube
open Finset Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def path (F : ℕ → E → E) (base delta : ℕ → E) (initial : E) : ℕ → ℝ → E
  | 0, _ => initial
  | n+1, a => F n (path F base delta initial n a)+base n+a • delta n

theorem path_continuous (F : ℕ → E → E) (base delta : ℕ → E) (initial : E)
    (continuous : ∀ n, Continuous (F n)) (n : ℕ) :
    Continuous (path F base delta initial n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      exact ((continuous n |>.comp ih).add continuous_const).add
        (continuous_id.smul continuous_const)

theorem path_reference (F : ℕ → E → E) (base delta reference : ℕ → E)
    (law : ∀ n, reference (n+1)=F n (reference n)+base n) (n : ℕ) :
    path F base delta (reference 0) n 0=reference n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [path,ih,zero_smul,add_zero,law]

/-- Actual contacts need not be continuous functions of native arguments. -/
theorem path_actual (F : ℕ → E → E) (base contact actual : ℕ → E)
    (law : ∀ n, actual (n+1)=F n (actual n)+contact n) (n : ℕ) :
    path F base (fun n => contact n-base n) (actual 0) n 1=actual n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [path,ih,one_smul,law]
      abel

/-- These are endpoint caps, not an assertion about native errors along a path. -/
theorem contact_segment (e0 e1 l u a : ℝ) (ha0 : 0≤a) (ha1 : a≤1)
    (h0 : l≤e0 ∧ e0≤u) (h1 : l≤e1 ∧ e1≤u) :
    l≤e0+a*(e1-e0) ∧ e0+a*(e1-e0)≤u := by
  constructor
  · have p := mul_nonneg (by linarith : 0≤1-a) (sub_nonneg.mpr h0.1)
    have q := mul_nonneg ha0 (sub_nonneg.mpr h1.1)
    nlinarith
  · have p := mul_nonneg (by linarith : 0≤1-a) (sub_nonneg.mpr h0.2)
    have q := mul_nonneg ha0 (sub_nonneg.mpr h1.2)
    nlinarith

/-- Both fixed linear routes and the exact shared quadratic interaction remain. -/
theorem product_increment (p p0 g g0 m m0 e e0 : ℝ)
    (source : m=g*p+e) (reference : m0=g0*p0+e0) :
    m-m0=g0*(p-p0)+p0*(g-g0)+(g-g0)*(p-p0)+(e-e0) := by
  have h := CompleteQuadraticCondition.product_difference p p0 g g0 m m0 e e0 source reference
  nlinarith

/-- No independent coordinate gains are introduced in the complete read. -/
theorem shared_product_read {I : Type*} (s : Finset I) (w dp : I → ℝ) (dg : ℝ) :
    (∑ i∈s, w i*(dg*dp i))=dg*(∑ i∈s, w i*dp i) := by
  simp only [mul_sum]
  apply sum_congr rfl
  intro i hi
  ring

/-- The no-escape argument uses a continuous auxiliary gauge, not native continuity. -/
theorem strict_tube (q : ℝ → ℝ) (hq : ContinuousOn q (Icc 0 1))
    (initial : q 0<1) (boundary : ∀ a∈Icc (0:ℝ) 1, q a≠1) :
    ∀ a∈Icc (0:ℝ) 1, q a<1 := by
  intro a ha
  by_contra hn
  have hqa : 1≤q a := le_of_not_gt hn
  have hc : ContinuousOn q (Icc 0 a) := hq.mono (by
    intro x hx
    exact ⟨hx.1,le_trans hx.2 ha.2⟩)
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc ha.1 hc ⟨initial.le,hqa⟩
  exact boundary b ⟨hb.1,le_trans hb.2 ha.2⟩ he

/-- A source-derived complete budget is a sufficient boundary witness. -/
theorem quadratic_tube (q : ℝ → ℝ) (A B C : ℝ)
    (hq : ContinuousOn q (Icc 0 1)) (initial : q 0<1)
    (budget : ∀ a∈Icc (0:ℝ) 1, q a≤1 → q a≤A+B*q a+C*(q a)^2)
    (strict : A+B+C<1) : ∀ a∈Icc (0:ℝ) 1, q a<1 := by
  apply strict_tube q hq initial
  intro a ha he
  have h := budget a ha (by rw [he])
  rw [he] at h
  norm_num at h
  linarith

/-- A complete read needs its OWN proved allowance on the same tube. -/
theorem endpoint_read (q : ℝ → ℝ) (reference actual loss : ℝ)
    (tube : ∀ a∈Icc (0:ℝ) 1, q a<1)
    (read : q 1<1 → reference-loss≤actual) : reference-loss≤actual :=
  read (tube 1 ⟨by norm_num,le_refl 1⟩)

end
end VerificationKernel.Mechanics.Recovered.CoherentSourceTube

end

/-! A complete rectified residual chain is a reflected accumulation of its
actual writes. Writes may depend on the entire preceding source state. The
identities below neither free those dependencies nor discard native contacts. -/
namespace VerificationKernel.Mechanics.Recovered.ReflectedSource
noncomputable section

def cumulative (initial : ℝ) (write : ℕ → ℝ) : ℕ → ℝ
  | 0 => initial
  | n+1 => cumulative initial write n + write n

def runningFloor (initial : ℝ) (write : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => min (runningFloor initial write n) (cumulative initial write (n+1))

/-- Three contacts use the same product, shifted value and ordered sum. -/
theorem native_write (x p g b product shifted joined : ℝ) :
    joined = x + (g*p+b + (product-g*p) +
      (shifted-(product+b)) + (joined-(x+shifted))) := by ring

theorem reflected_step (initial : ℝ) (write : ℕ → ℝ) (n : ℕ) :
    cumulative initial write (n+1) - runningFloor initial write (n+1) =
      max (cumulative initial write n - runningFloor initial write n + write n) 0 := by
  simp only [runningFloor, cumulative]
  by_cases h : runningFloor initial write n ≤ cumulative initial write n + write n
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right (le_of_not_ge h), max_eq_right (by linarith)]
    ring

/-- Finite source-prefix correspondence; there is no hypothesis after n. -/
theorem source_prefix (x write : ℕ → ℝ) (n : ℕ)
    (step : ∀ k, k<n → x (k+1)=max (x k+write k) 0) :
    x n = cumulative (x 0) write n - runningFloor (x 0) write n := by
  induction n with
  | zero => simp [cumulative, runningFloor]
  | succ n ih =>
      rw [step n (by omega), ih (fun k hk => step k (by omega))]
      exact (reflected_step (x 0) write n).symm

/-- The floor is bounded below precisely by a common bound on every prefix. -/
theorem floor_lower_iff (initial : ℝ) (write : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    a ≤ runningFloor initial write n ↔
      a ≤ 0 ∧ ∀ k, k<n → a ≤ cumulative initial write (k+1) := by
  induction n with
  | zero => simp [runningFloor]
  | succ n ih =>
      rw [runningFloor, le_min_iff, ih]
      constructor
      · rintro ⟨⟨ha,hp⟩,hl⟩
        refine ⟨ha, ?_⟩
        intro k hk
        by_cases h : k<n
        · exact hp k h
        · have : k=n := by omega
          simpa [this] using hl
      · rintro ⟨ha,hp⟩
        exact ⟨⟨ha,fun k hk => hp k (by omega)⟩,hp n (by omega)⟩

theorem floor_le_current (initial : ℝ) (write : ℕ → ℝ) (n : ℕ)
    (hi : 0 ≤ initial) : runningFloor initial write n ≤ cumulative initial write n := by
  cases n with
  | zero => simpa [runningFloor,cumulative] using hi
  | succ n => exact min_le_right _ _

/-- A reset is a new (possibly tied) nonpositive cumulative minimum. -/
theorem zero_iff (initial : ℝ) (write : ℕ → ℝ) (n : ℕ) (hi : 0 ≤ initial) :
    cumulative initial write n - runningFloor initial write n = 0 ↔
      cumulative initial write n ≤ 0 ∧
        ∀ k, k<n → cumulative initial write n ≤ cumulative initial write (k+1) := by
  rw [← floor_lower_iff]
  have h := floor_le_current initial write n hi
  constructor <;> intro hx <;> linarith

/-- Every realized prefix belongs to a minimum regime; this does not assert
that independently proposed regimes have any original-source witness. -/
theorem floor_attained (initial : ℝ) (write : ℕ → ℝ) (n : ℕ) :
    runningFloor initial write n = 0 ∨
      ∃ k, k<n ∧ runningFloor initial write n = cumulative initial write (k+1) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
      by_cases h : runningFloor initial write n ≤ cumulative initial write (n+1)
      · rw [runningFloor,min_eq_left h]
        rcases ih with hz | ⟨k,hk,he⟩
        · exact Or.inl hz
        · exact Or.inr ⟨k,by omega,he⟩
      · exact Or.inr ⟨n,by omega,min_eq_right (le_of_not_ge h)⟩

/-- The zero-floor regime holds exactly when all cumulative prefixes are nonnegative. -/
theorem floor_zero_iff (initial : ℝ) (write : ℕ → ℝ) (n : ℕ) :
    runningFloor initial write n = 0 ↔
      ∀ k, k<n → 0 ≤ cumulative initial write (k+1) := by
  have hb := (floor_lower_iff initial write n (runningFloor initial write n)).mp le_rfl
  constructor
  · intro h k hk
    simpa [h] using hb.2 k hk
  · intro h
    have hl := (floor_lower_iff initial write n 0).mpr ⟨le_rfl,h⟩
    exact le_antisymm hb.1 hl

/-- A prefix names exactly the regime where it is a common nonpositive minimum.
Tied guards may overlap; their returned value is identical. -/
theorem floor_prefix_iff (initial : ℝ) (write : ℕ → ℝ) (n k : ℕ) (hk : k<n) :
    runningFloor initial write n = cumulative initial write (k+1) ↔
      cumulative initial write (k+1) ≤ 0 ∧
        ∀ j, j<n → cumulative initial write (k+1) ≤ cumulative initial write (j+1) := by
  rw [← floor_lower_iff]
  have hb := ((floor_lower_iff initial write n (runningFloor initial write n)).mp le_rfl).2 k hk
  constructor
  · intro h
    exact le_of_eq h.symm
  · intro h
    exact le_antisymm hb h

/-- The selected minimum regime is an exact conditional returned-state law. -/
theorem source_chart (x write : ℕ → ℝ) (n : ℕ) (m : ℝ)
    (step : ∀ k, k<n → x (k+1)=max (x k+write k) 0)
    (regime : runningFloor (x 0) write n = m) :
    x n = cumulative (x 0) write n - m := by
  rw [source_prefix x write n step,regime]

/-- All signs of a complete consumer remain; no per-coordinate support is taken. -/
theorem complete_read {I : Type*} (s : Finset I) (q x z m : I → ℝ)
    (source : ∀ i∈s, x i=z i-m i) :
    (∑ i∈s, q i*x i) = (∑ i∈s, q i*z i) - ∑ i∈s, q i*m i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [source i hi]
  ring

end
end VerificationKernel.Mechanics.Recovered.ReflectedSource

namespace VerificationKernel.Mechanics.Recovered.SharedResetRegime
noncomputable section

/-- The product contact is absorbed into its actual store; both addition
contacts remain. This is the same source content, not a zero-error model. -/
theorem stored_content (prior product offset shifted joined : ℝ) :
    product + (shifted-(product+offset)) + (joined-(prior+shifted)) =
      joined-prior-offset := by ring

/-- The offset prefix is common to all sites; native contacts stay in content. -/
theorem prefix_split (initial : ℝ) (content offset : ℕ → ℝ) (n : ℕ) :
    ReflectedSource.cumulative initial (fun k => content k+offset k) n =
      ReflectedSource.cumulative initial content n + ReflectedSource.cumulative 0 offset n := by
  induction n with
  | zero => simp [ReflectedSource.cumulative]
  | succ n ih => simp only [ReflectedSource.cumulative,ih]; ring

/-- All minimum inequalities bind the SAME offset potential. -/
theorem minimum_iff {J : Type*} (a t : J → ℝ) (r : J) :
    (∀ j, a r+t r ≤ a j+t j) ↔ (∀ j, t r-t j ≤ a j-a r) := by
  constructor <;> intro h j <;> have := h j <;> linarith

/-- Potentials are defined up to one common shift, so the zero-floor node can
be anchored without changing any selected minimum. -/
theorem anchor_iff {J : Type*} (a t : J → ℝ) (r z : J) :
    (∀ j, a r+(t r-t z) ≤ a j+(t j-t z)) ↔ (∀ j, a r+t r ≤ a j+t j) := by
  constructor <;> intro h j <;> have := h j <;> linarith

/-- A balanced complete read cancels the shared potentials before any support.
An executable cycle supplies balance by identical source/destination counts. -/
theorem balanced_read {E J : Type*} (edges : Finset E) (src dst : E → J)
    (t : J → ℝ) (cost : E → ℝ)
    (admitted : ∀ e∈edges, t (dst e)-t (src e) ≤ cost e)
    (balance : (∑ e∈edges, t (dst e)) = ∑ e∈edges, t (src e)) :
    0 ≤ ∑ e∈edges, cost e := by
  have h := Finset.sum_le_sum admitted
  rw [Finset.sum_sub_distrib,balance,sub_self] at h
  exact h

/-- A source-uniform bound on the COMPLETE balanced cost excludes the requested
regimes. The bound can be conservative; a nonnegative result is unresolved. -/
theorem exclusion {E J : Type*} (edges : Finset E) (src dst : E → J)
    (t : J → ℝ) (cost : E → ℝ) (upper : ℝ)
    (admitted : ∀ e∈edges, t (dst e)-t (src e) ≤ cost e)
    (balance : (∑ e∈edges, t (dst e)) = ∑ e∈edges, t (src e))
    (bound : (∑ e∈edges, cost e) ≤ upper) (negative : upper < 0) : False := by
  have h := balanced_read edges src dst t cost admitted balance
  linarith

end
end VerificationKernel.Mechanics.Recovered.SharedResetRegime

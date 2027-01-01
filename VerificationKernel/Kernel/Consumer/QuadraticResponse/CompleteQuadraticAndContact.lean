import VerificationKernel.Kernel.Consumer.QuadraticResponse.NativeSecantField

/-! Complete quadratic source conditions, joined controller energy, native contact certificates, and joint response quadratics. -/

section

/-! A quadratic complete-source certificate using the admitted paired field.
This provides a certificate language, not its missing learned sign witness. -/
namespace VerificationKernel.Mechanics.Recovered.CompleteQuadraticCondition
open Finset

theorem sector_interval (w b : ℝ) :
    0 ≤ w*(b-w) ↔ min 0 b ≤ w ∧ w ≤ max 0 b := by
  constructor
  · intro h
    rcases mul_nonneg_iff.mp h with ⟨hw,hb⟩ | ⟨hw,hb⟩
    · exact ⟨le_trans (min_le_left _ _) hw,
        le_trans (sub_nonneg.mp hb) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (sub_nonpos.mp hb),
        le_trans hw (le_max_left _ _)⟩
  · rintro ⟨hl,hu⟩
    rcases le_total 0 b with hb | hb
    · rw [min_eq_left hb] at hl
      rw [max_eq_right hb] at hu
      exact mul_nonneg hl (sub_nonneg.mpr hu)
    · rw [min_eq_right hb] at hl
      rw [max_eq_left hb] at hu
      exact mul_nonneg_of_nonpos_of_nonpos hu (sub_nonpos.mpr hl)

/-- Eliminate the finite slope without discarding its joined relation. -/
theorem finite_sector_iff (d v r L : ℝ) (hL : 0 ≤ L) :
    (∃ k : ℝ, 0 ≤ k ∧ k ≤ L ∧ v=k*d+r) ↔
    0 ≤ (v-r)*(L*d-(v-r)) := by
  constructor
  · rintro ⟨k,hk,hkL,hv⟩
    have pos : 0 ≤ (k*(L-k))*d^2 :=
      mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hkL)) (sq_nonneg d)
    rw [hv]
    nlinarith
  · intro h
    obtain ⟨hl,hu⟩ := (sector_interval (v-r) (L*d)).mp h
    obtain ⟨k,e,hk,hkL,he,hi⟩ := JoinedSourceSector.finite_sector d (v-r) L 0
      hL (le_refl 0) (by simpa using hl) (by simpa using hu)
    have hz : e=0 := abs_eq_zero.mp (le_antisymm he (abs_nonneg e))
    refine ⟨k,hk,hkL,?_⟩
    rw [hz] at hi
    linarith

/-- This is a coefficient identity, with all shared endpoint cross terms. -/
theorem expanded_sector (d v r L : ℝ) :
    (v-r)*(L*d-(v-r))=L*d*v-v^2+2*v*r-L*d*r-r^2 := by ring

/-- The actual gain projection and its complete contact share one row. -/
theorem controller_substitution {I : Type*} [Fintype I]
    (weight h h0 : I → ℝ) (d contact v r L : ℝ)
    (source : d=(∑ i, weight i*(h i-h0 i))+contact)
    (field : ∃ k : ℝ, 0 ≤ k ∧ k ≤ L ∧ v=k*d+r) (hL : 0 ≤ L) :
    0 ≤ L*((∑ i, weight i*(h i-h0 i))+contact)*v-v^2+2*v*r-
      L*((∑ i, weight i*(h i-h0 i))+contact)*r-r^2 := by
  have q := (finite_sector_iff d v r L hL).mp field
  rw [expanded_sector,source] at q
  exact q

/-- The native product still uses the same gain and source proposal. -/
theorem product_difference (p p0 g g0 product product0 e e0 : ℝ)
    (source : product=g*p+e) (reference : product0=g0*p0+e0) :
    product-product0-g*(p-p0)-p0*(g-g0)-(e-e0)=0 := by
  rw [source,reference]
  ring

theorem factor_nonnegative {A : Type*} (s : Finset A) (d read : A → ℝ)
    (hd : ∀ a∈s, 0 ≤ d a) : 0 ≤ ∑ a∈s, d a*(read a)^2 := by
  exact sum_nonneg fun a ha => mul_nonneg (hd a ha) (sq_nonneg (read a))

/-- Reuse the existing complete signed-certificate theorem. All source
equalities have free prices; every inequality and square has a nonnegative one. -/
theorem complete_certificate {A I J : Type*}
    (sa : Finset A) (si : Finset I) (sj : Finset J)
    (d read : A → ℝ) (q lambda : I → ℝ) (e nu : J → ℝ) (target : ℝ)
    (identity : target=(∑ a∈sa, d a*(read a)^2)+
      (∑ i∈si, lambda i*q i)+(∑ j∈sj, nu j*e j))
    (hd : ∀ a∈sa, 0 ≤ d a) (hq : ∀ i∈si, 0 ≤ q i)
    (hl : ∀ i∈si, 0 ≤ lambda i) (he : ∀ j∈sj, e j=0) : 0 ≤ target := by
  exact SourceConstraintTransport.constraint_certificate si sj q lambda e nu target
    (∑ a∈sa, d a*(read a)^2) identity (factor_nonnegative sa d read hd) hq hl he

end VerificationKernel.Mechanics.Recovered.CompleteQuadraticCondition

end

section

namespace VerificationKernel.Mechanics.Recovered.JoinedControllerEnergy
open Finset

theorem square_account (w d L : ℝ) :
    (w-L*d/2)^2+w*(L*d-w)=(L^2/4)*d^2 := by ring

/-- One weighted collective relationship, preserving complete source rows. -/
theorem collective_energy {C : Type*} [Fintype C]
    (weight w d : C → ℝ) (L : ℝ)
    (positive : ∀ c, 0 ≤ weight c)
    (source : ∀ c, 0 ≤ w c*(L*d c-w c)) :
    (∑ c, weight c*(w c-L*d c/2)^2) ≤ (L^2/4)*(∑ c, weight c*(d c)^2) := by
  calc
    _ ≤ ∑ c, (L^2/4)*(weight c*(d c)^2) := by
      apply sum_le_sum
      intro c _
      have h := mul_nonneg (positive c) (source c)
      have e := square_account (w c) (d c) L
      have em := congrArg (fun x : ℝ => weight c*x) e
      nlinarith
    _ = _ := by rw [mul_sum]

/-- Projection contacts are part of the same quadratic source form. -/
theorem projection_contact_account {C : Type*} [Fintype C]
    (weight projection contact : C → ℝ) :
    (∑ c, weight c*(projection c+contact c)^2) =
      (∑ c, weight c*(projection c)^2) +
      2*(∑ c, weight c*projection c*contact c) +
      (∑ c, weight c*(contact c)^2) := by
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  ring

end VerificationKernel.Mechanics.Recovered.JoinedControllerEnergy

end

section

/-! An obstruction to a restricted complete certificate class, and admitted
response consequences that retain the native contact in a complete head. -/
namespace VerificationKernel.Mechanics.Recovered.NativeContactCertificate
open Finset

theorem free_linear_coefficient_zero (b c : ℝ)
    (nonnegative : ∀ e : ℝ, 0 ≤ c+b*e) : b=0 := by
  by_contra hb
  have h := nonnegative (-(c+1)/b)
  rw [show c+b*(-(c+1)/b)=(-1 : ℝ) by field_simp; ring] at h
  norm_num at h

/-- A globally nonnegative remainder cannot carry an e*y term without e^2. -/
theorem missing_contact_square (A : ℝ → ℝ) (b mu : ℝ)
    (nonnegative : ∀ e y : ℝ, 0 ≤ A y+e*(b+mu*y)) : b=0 ∧ mu=0 := by
  have h0 : b=0 := free_linear_coefficient_zero b (A 0) (by
    intro e
    simpa [mul_comm] using nonnegative e 0)
  have h1 : b+mu=0 := free_linear_coefficient_zero (b+mu) (A 1) (by
    intro e
    simpa [mul_comm] using nonnegative e 1)
  exact ⟨h0,by linarith⟩

/-- This product is already valid from the two inherited contact bounds. -/
theorem contact_bound_product (e radius : ℝ)
    (lower : -radius ≤ e) (upper : e ≤ radius) : 0 ≤ radius^2-e^2 := by
  have h := mul_nonneg (sub_nonneg.mpr upper) (by linarith : 0 ≤ radius+e)
  nlinarith

theorem contact_square_completion (e y mu weight : ℝ) (hw : weight≠0) :
    weight*e^2+mu*e*y+(mu^2/(4*weight))*y^2 =
      weight*(e+mu*y/(2*weight))^2 := by
  field_simp; ring

/-- A source-admitted response envelope, including its actual native argument. -/
theorem positive_chord (a lower upper : ℝ) (hl : lower<0) (hu : 0<upper)
    (sourceLower : lower ≤ a) (sourceUpper : a ≤ upper) :
    max a 0 ≤ upper*(a-lower)/(upper-lower) := by
  have hd : 0 < upper-lower := by linarith
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha]
    apply (le_div_iff₀ hd).mpr
    have h := mul_nonneg (by linarith : 0 ≤ -lower) (sub_nonneg.mpr sourceUpper)
    nlinarith
  · rw [max_eq_right (le_of_lt (lt_of_not_ge ha))]
    exact div_nonneg (mul_nonneg (le_of_lt hu) (sub_nonneg.mpr sourceLower)) (le_of_lt hd)

theorem positive_lower_selector (a selector : ℝ) (hs : 0 ≤ selector) (hu : selector ≤ 1) :
    selector*a ≤ max a 0 := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha]
    simpa using mul_le_mul_of_nonneg_right hu ha
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hs ha) (le_max_right _ _)

theorem signed_contact_lower (p e radius : ℝ) (bound : |e| ≤ radius) :
    -(|p| * radius) ≤ p*e := by
  have h : |p*e| ≤ |p| * radius := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left bound (abs_nonneg p)
  exact (abs_le.mp h).1

/-- All responses and native contacts enter one signed head before source support. -/
theorem complete_head_lower {I : Type*} [Fintype I]
    (q alpha beta argument contact radius response : I → ℝ) (actual constant : ℝ)
    (nativeHead : constant+(∑ i, q i*response i) ≤ actual)
    (responseSupport : ∀ i, q i*(alpha i*argument i+beta i) ≤ q i*response i)
    (nativeTest : ∀ i, |contact i| ≤ radius i) :
    constant+(∑ i, (q i*(alpha i*(argument i-contact i)+beta i)
       - |q i*alpha i| * radius i)) ≤ actual := by
  have each : ∀ i, q i*(alpha i*(argument i-contact i)+beta i)
      - |q i*alpha i| * radius i ≤ q i*response i := by
    intro i
    have hc := signed_contact_lower (q i*alpha i) (contact i) (radius i) (nativeTest i)
    have hr := responseSupport i
    have identity : q i*(alpha i*(argument i-contact i)+beta i) =
        q i*(alpha i*argument i+beta i)-(q i*alpha i)*contact i := by ring
    rw [identity]
    linarith
  have hsum := sum_le_sum (s := univ) fun i _ => each i
  linarith

/-- Join every signed response on its shared source coordinates before taking
support. A local envelope is already multiplied by its signed consumer; no
sign restriction on the source coefficients or contacts is introduced. -/
theorem joined_affine_minorant {I J : Type*} [Fintype I] [Fintype J]
    (weight : I → J → ℝ) (x : J → ℝ)
    (argument bias contact slope intercept read response : I → ℝ)
    (source : ∀ i, argument i=(∑ j, weight i j*x j)+bias i+contact i)
    (envelope : ∀ i, slope i*argument i+intercept i ≤ read i*response i) :
    (∑ i, (slope i*bias i+intercept i)) +
      (∑ j, (∑ i, slope i*weight i j)*x j) +
      (∑ i, slope i*contact i) ≤ ∑ i, read i*response i := by
  have h := sum_le_sum (s := univ) fun i _ => envelope i
  have identity : (∑ i, (slope i*argument i+intercept i)) =
      (∑ i, (slope i*bias i+intercept i)) +
        (∑ j, (∑ i, slope i*weight i j)*x j) +
        (∑ i, slope i*contact i) := by
    simp_rw [source, mul_add, mul_sum, sum_add_distrib, sum_mul]
    rw [sum_comm (f := fun i j => slope i*(weight i j*x j))]
    simp_rw [mul_assoc]
    ring
  rw [identity] at h
  exact h

end VerificationKernel.Mechanics.Recovered.NativeContactCertificate

end

section

/-! Complete signed response support with a retained common argument vector.
The square minorant is global; useful source-family signs remain a separate
obligation. This applies the owned sector/square and signed-consumer method. -/
namespace VerificationKernel.Mechanics.Recovered.JointResponseQuadratic
open Finset

noncomputable def quadratic (q k a : ℝ) : ℝ := q*a/2-k*a^2-q^2/(16*k)

theorem response_square_gap (q k a : ℝ) (hk : k≠0) :
    q*max a 0-quadratic q k a=(2*k*|a|+q/2)^2/(4*k) := by
  unfold quadratic
  by_cases ha : 0≤a
  · rw [max_eq_left ha, abs_of_nonneg ha]; field_simp; ring
  · have hn : a≤0 := le_of_lt (lt_of_not_ge ha)
    rw [max_eq_right hn, abs_of_nonpos hn]; field_simp; ring

theorem quadratic_minorant (q k a : ℝ) (hk : 0<k) :
    quadratic q k a≤q*max a 0 := by
  have identity := response_square_gap q k a (ne_of_gt hk)
  have nonnegative : 0≤(2*k*|a|+q/2)^2/(4*k) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

theorem reference_contact (q k r : ℝ) (hk : k≠0)
    (binding : q = -4*k*|r|) : quadratic q k r=q*max r 0 := by
  have identity := response_square_gap q k r hk
  have zero : 2*k*|r|+q/2=0 := by rw [binding]; ring
  rw [zero] at identity
  simp only [zero_pow (by decide : 2≠0),zero_div] at identity
  linarith

/-- Exact center/gradient/curvature account; no independent argument boxes. -/
theorem displacement_account (linear curvature constant a r : ℝ) :
    linear*a-curvature*a^2+constant =
      (linear*r-curvature*r^2+constant)+(linear-2*curvature*r)*(a-r)-
        curvature*(a-r)^2 := by ring

theorem complete_displacement {I : Type*} [Fintype I]
    (linear curvature offset a r : I → ℝ) (constant : ℝ) :
    constant + univ.sum (fun i => linear i*a i-curvature i*(a i)^2+offset i) =
      (constant + univ.sum (fun i => linear i*r i-curvature i*(r i)^2+offset i)) +
      univ.sum (fun i => (linear i-2*curvature i*r i)*(a i-r i)) -
      univ.sum (fun i => curvature i*(a i-r i)^2) := by
  have hs : univ.sum (fun i => linear i*a i-curvature i*(a i)^2+offset i) =
      univ.sum (fun i => (linear i*r i-curvature i*(r i)^2+offset i) +
        (linear i-2*curvature i*r i)*(a i-r i)-curvature i*(a i-r i)^2) := by
    exact sum_congr rfl fun i _ =>
      displacement_account (linear i) (curvature i) (offset i) (a i) (r i)
  simp only [sum_sub_distrib,sum_add_distrib] at hs ⊢
  linarith

/-- Contact the owned global square minorant at a nonzero reference.  The
actual argument can cross zero; no fixed response mask is assumed. -/
theorem centered_contact (q k r a : ℝ) (hk : k≠0)
    (binding : q = -4*k*|r|) :
    quadratic q k a = q*max r 0 + (q/2-2*k*r)*(a-r)-k*(a-r)^2 := by
  have contact := reference_contact q k r hk binding
  have change := displacement_account (q/2) k (-q^2/(16*k)) a r
  dsimp [quadratic] at contact ⊢
  nlinarith only [contact, change]

theorem centered_minorant (q k r a : ℝ) (hk : 0<k)
    (binding : q = -4*k*|r|) :
    q*max r 0 + (q/2-2*k*r)*(a-r)-k*(a-r)^2 ≤ q*max a 0 := by
  rw [← centered_contact q k r a (ne_of_gt hk) binding]
  exact quadratic_minorant q k a hk

/-- Actual native slack and every signed response gap are accounted once. -/
theorem complete_slack {I : Type*} [Fintype I]
    (q a polynomial gap : I → ℝ) (actual constant nativeSlack : ℝ)
    (head : actual=constant+(∑ i, q i*max (a i) 0)+nativeSlack)
    (responses : ∀ i, q i*max (a i) 0-polynomial i=gap i) :
    actual-(constant+∑ i, polynomial i)=nativeSlack+∑ i, gap i := by
  rw [head]
  have hs : (∑ i, q i*max (a i) 0)-(∑ i, polynomial i)=∑ i, gap i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => responses i
  linarith

theorem complete_lower {I : Type*} [Fintype I]
    (q a polynomial : I → ℝ) (actual constant : ℝ)
    (head : constant+(∑ i, q i*max (a i) 0)≤actual)
    (responses : ∀ i, polynomial i≤q i*max (a i) 0) :
    constant+(∑ i, polynomial i)≤actual := by
  have hsum := sum_le_sum (s := univ) fun i _ => responses i
  linarith

/-- The positive chord surplus and the signed off-chord source defect share
one argument. This is an identity, not a premise that the source is a chord. -/
theorem source_chord_account (linear curvature offset r u t defect : ℝ) :
    linear*((1-t)*r+t*u+defect)-curvature*((1-t)*r+t*u+defect)^2+offset =
      (1-t)*(linear*r-curvature*r^2+offset) +
      t*(linear*u-curvature*u^2+offset) +
      curvature*t*(1-t)*(u-r)^2 +
      (linear-2*curvature*((1-t)*r+t*u))*defect-curvature*defect^2 := by ring

/-- A whole-domain source condition. Endpoints alone do not supply `offChord`. -/
theorem source_chord_lower (actual p0 p1 t credit defect target : ℝ)
    (t0 : 0≤t) (t1 : t≤1)
    (identity : actual=(1-t)*p0+t*p1+credit-defect)
    (endpoint0 : target≤p0) (endpoint1 : target≤p1)
    (offChord : defect≤credit) : target≤actual := by
  have h0 := mul_le_mul_of_nonneg_left endpoint0 (by linarith : 0≤1-t)
  have h1 := mul_le_mul_of_nonneg_left endpoint1 t0
  have hsum := add_le_add h0 h1
  rw [identity]
  nlinarith

end VerificationKernel.Mechanics.Recovered.JointResponseQuadratic

end

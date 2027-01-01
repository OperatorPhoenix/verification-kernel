import VerificationKernel.Kernel.Consumer.DirectResidual
import VerificationKernel.Kernel.Consumer.FiniteTransport
import VerificationKernel.Kernel.Consumer.OriginalSupport
import VerificationKernel.Kernel.Consumer.QuadraticResponse
import VerificationKernel.Kernel.Numerics.PolynomialKnot
import VerificationKernel.Kernel.Decisions.NormalizedObservation
import VerificationKernel.Kernel.Algebra.FiniteChanges

/-! Prepared spatial defects, coherent first-update comparisons, native price support, and spatial guard mass. -/

section

/-! Source application: a known upstream response bend changes a later prepared response. -/
namespace VerificationKernel.Mechanics.Recovered.PreparedSpatialDefect
noncomputable section
open Finset

def defect (argument preparation selector : ℝ) : ℝ :=
  max (argument+preparation) 0-max argument 0-selector*preparation

theorem corrected_response (a p s : ℝ) :
    (max a 0+s*p)+defect a p s=max (a+p) 0 := by unfold defect; ring

theorem zero_preparation (a s : ℝ) : defect a 0 s=0 := by simp [defect]

theorem actual_response (a p s e : ℝ) :
    ∃ theta : ℝ,0≤theta ∧ theta≤1 ∧
      max (a+p+e) 0-(max a 0+s*p)=defect a p s+theta*e := by
  obtain ⟨theta,h0,h1,h⟩ := JoinedNativeRevisions.rectifier_gain (a+p) e
  refine ⟨theta,h0,h1,?_⟩
  rw [h]
  unfold defect
  ring

/-- The actual-source departure remains after consolidating the prepared law. -/
theorem actual_response_width (a p s e radius : ℝ) (bound : |e|≤radius) :
    |max (a+p+e) 0-(max a 0+s*p)-defect a p s|≤radius := by
  obtain ⟨theta,h0,h1,h⟩ := actual_response a p s e
  rw [h,add_sub_cancel_left,abs_mul,abs_of_nonneg h0]
  have hr : 0≤radius := (abs_nonneg e).trans bound
  nlinarith

/-- All signs and every shared-argument interaction remain in the sum. -/
theorem complete_field {I : Type*} (indices : Finset I)
    (row a b pa pb selector : I → ℝ) (t : ℝ) :
    (∑ i∈indices,row i*defect (a i+b i*t) (pa i+pb i*t) (selector i))=
      (∑ i∈indices,row i*max (a i+pa i+(b i+pb i)*t) 0)-
      (∑ i∈indices,row i*max (a i+b i*t) 0)-
      (∑ i∈indices,row i*selector i*pa i)-t*(∑ i∈indices,row i*selector i*pb i) := by
  simp only [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  unfold defect
  have he : a i+b i*t+(pa i+pb i*t)=a i+pa i+(b i+pb i)*t := by ring
  rw [he]
  ring

/-- Known preparation can move between accounts without changing the source. -/
theorem complete_promotion (actual known native nonlinear promoted : ℝ)
    (source : actual=known+native+nonlinear) :
    actual=(known+promoted)+native+(nonlinear-promoted) := by linarith

theorem remaining_interval (nonlinear promoted lo hi : ℝ)
    (bound : lo≤nonlinear ∧ nonlinear≤hi) :
    lo-promoted≤nonlinear-promoted ∧ nonlinear-promoted≤hi-promoted := by
  constructor <;> linarith [bound.1,bound.2]

/-- Moving an established component updates every descendant's defect. -/
theorem descendant_defect {E : Type*} [AddCommGroup E]
    (Phi : E → E) (prepared next shift nextShift base : E) :
    Phi (prepared+shift)+base-(next+nextShift)=
      (Phi prepared+base-next)+(Phi (prepared+shift)-Phi prepared)-nextShift := by
  abel

theorem affine_descendant {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Phi : E → E) (L : E →ₗ[ℝ] E) (prepared next shift base : E)
    (affine : Phi (prepared+shift)-Phi prepared=L shift) :
    Phi (prepared+shift)+base-(next+L shift)=Phi prepared+base-next := by
  rw [descendant_defect,affine]
  abel

/-- Only the selected prepared defect vanishes; actual-source error survives. -/
theorem promoted_defect_zero {E : Type*} [AddCommGroup E]
    (Phi : E → E) (prepared next base : E) :
    Phi prepared+base-(next+(Phi prepared+base-next))=0 := by abel

end
end VerificationKernel.Mechanics.Recovered.PreparedSpatialDefect

end

section

/-! One coherent proposal/controller/delivery comparison. -/
namespace VerificationKernel.Mechanics.Recovered.CoherentFirstUpdate
noncomputable section
open Finset

theorem delivered_numerator (D N e c p : ℝ) (hD : D≠0) :
    c+p*(N/D+e)=(D*c+p*(N+D*e))/D := by
  field_simp

theorem rectified_ratio (D z : ℝ) (hD : 0<D) :
    max (z/D) 0=max z 0/D := by
  by_cases hz : 0≤z
  · rw [max_eq_left (div_nonneg hz hD.le),max_eq_left hz]
  · have hz0 : z≤0 := le_of_not_ge hz
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hz0 hD.le),max_eq_right hz0,zero_div]

theorem complete_response (D N e c p : ℝ) (hD : 0<D) :
    max (c+p*(N/D+e)) 0=max (D*c+p*(N+D*e)) 0/D := by
  rw [delivered_numerator D N e c p (ne_of_gt hD)]
  exact rectified_ratio D _ hD

theorem weak_guard (D N e c p : ℝ) (hD : 0<D) :
    0≤c+p*(N/D+e) ↔ 0≤D*c+p*(N+D*e) := by
  rw [delivered_numerator D N e c p (ne_of_gt hD)]
  rw [le_div_iff₀ hD, zero_mul]

theorem strict_guard (D N e c p : ℝ) (hD : 0<D) :
    0<c+p*(N/D+e) ↔ 0<D*c+p*(N+D*e) := by
  rw [delivered_numerator D N e c p (ne_of_gt hD)]
  rw [lt_div_iff₀ hD, zero_mul]

theorem positive_gain_threshold (D N e c p : ℝ) (hD : 0<D) (hA : 0<N+D*e) :
    0≤c+p*(N/D+e) ↔ -(D*c)/(N+D*e)≤p := by
  rw [weak_guard D N e c p hD,div_le_iff₀ hA]
  constructor <;> intro h <;> linarith

/-- The denominator is shared by every signed spatial contribution. -/
theorem signed_channel_read {I : Type*} (indices : Finset I)
    (row c p : I → ℝ) (D N e : ℝ) (hD : 0<D) :
    (∑ i∈indices,row i*max (c i+p i*(N/D+e)) 0)=
      (∑ i∈indices,row i*max (D*c i+p i*(N+D*e)) 0)/D := by
  simp only [complete_response D N e _ _ hD,← mul_div_assoc, sum_div]

theorem coherent_source_error {E : Type*} [AddCommGroup E]
    (Phi : E → E) (actual next prepared preparedNext native reference : E)
    (source : next=Phi actual+native)
    (comparison : preparedNext=Phi prepared+reference) :
    next-preparedNext=Phi actual-Phi prepared+(native-reference) := by
  rw [source,comparison]
  abel

/-- The actual proposal, shared controller and native contacts stay joined. -/
theorem joined_source_error (ex gc ep pc k wg wb h na ng nb np ns nr : ℝ) :
    ex+gc*ep+(pc+ep)*(k*(wg*h+na)+ng)+wb*h+nb+np+ns+nr =
    ex+gc*ep+((pc+ep)*k*wg+wb)*h+(pc+ep)*(k*na+ng)+nb+np+ns+nr := by ring

/-- A reference sign alone supplies no actual gate; its source error must fit. -/
theorem actual_positive_guard (D numerator reference actual error : ℝ)
    (hD : 0<D) (identity : D*reference=numerator)
    (bound : reference-error≤actual) (margin : D*error<numerator) : 0<actual := by
  have h : 0<reference-error := by nlinarith
  linarith

end
end VerificationKernel.Mechanics.Recovered.CoherentFirstUpdate

end

section

/-! Source-bound error support at the coherent component grain. Native prices,
finite precursor admission and reference ranges remain explicit premises. -/
namespace VerificationKernel.Mechanics.Recovered.CoherentFirstNative
noncomputable section
open Finset

theorem abs_affine_interval (a b l h x : ℝ) (hl : l≤x) (hh : x≤h) :
    |a*x+b|≤max |a*l+b| |a*h+b| := by
  have lo := affine_endpoint_le (a:=a) (b:=b) hl hh
  have hi := affine_le_endpoint (a:=a) (b:=b) hl hh
  have al := abs_le.mp (le_max_left |a*l+b| |a*h+b|)
  have ah := abs_le.mp (le_max_right |a*l+b| |a*h+b|)
  exact abs_le.mpr ⟨(le_min al.1 ah.1).trans lo,hi.trans (max_le al.2 ah.2)⟩

/-- Both controller roles are joined BEFORE absolute support. -/
theorem controller_coefficient (wb wg p k l h L : ℝ)
    (hp : l≤p) (ph : p≤h) (hk : 0≤k) (kh : k≤L) :
    |wb+p*k*wg|≤max |wb| (max |wb+L*l*wg| |wb+L*h*wg|) := by
  have ha : |wb+p*k*wg|≤max |wb| |wb+L*p*wg| := by
    simpa [mul_assoc,mul_comm,mul_left_comm,add_comm] using
      abs_affine_interval (p*wg) wb 0 L k hk kh
  have hb : |wb+L*p*wg|≤max |wb+L*l*wg| |wb+L*h*wg| := by
    simpa [mul_assoc,mul_comm,mul_left_comm,add_comm] using
      abs_affine_interval (L*wg) wb l h p hp ph
  exact ha.trans (max_le_max (le_refl _) hb)

theorem controller_support {I : Type*} [Fintype I]
    (wb wg response radius : I → ℝ) (p k l h L : ℝ)
    (hp : l≤p) (ph : p≤h) (hk : 0≤k) (kh : k≤L)
    (bound : ∀ i,|response i|≤radius i) :
    |∑ i,(wb i+p*k*wg i)*response i|≤
      ∑ i,max |wb i| (max |wb i+L*l*wg i| |wb i+L*h*wg i|)*radius i := by
  have hs := OrderedPrefixContact.complete_read (fun i => wb i+p*k*wg i)
    response radius bound
  refine hs.trans (sum_le_sum ?_)
  intro i _
  exact mul_le_mul_of_nonneg_right (controller_coefficient _ _ p k l h L hp ph hk kh)
    ((abs_nonneg _).trans (bound i))

/-- The same original t supplies both store allowances, after aliases join. -/
theorem shared_input_support (vp vm dp dm t u eta : ℝ)
    (ht : 0≤t) (th : t≤1) (hu : 0≤u)
    (hp : |dp|≤u*t+eta) (hm : |dm|≤u*(1-t)+eta) :
    |vp*dp+vm*dm|≤u*max |vp| |vm|+eta*(|vp|+|vm|) := by
  have a := mul_le_mul_of_nonneg_left hp (abs_nonneg vp)
  have b := mul_le_mul_of_nonneg_left hm (abs_nonneg vm)
  have mix : |vp| * t + |vm| * (1-t)≤max |vp| |vm| := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left |vp| |vm|) ht
    have h2 := mul_le_mul_of_nonneg_right (le_max_right |vp| |vm|) (by linarith : 0≤1-t)
    nlinarith
  have scaled := mul_le_mul_of_nonneg_left mix hu
  have ab := abs_add_le (vp*dp) (vm*dm)
  rw [abs_mul,abs_mul] at ab
  nlinarith

theorem source_zero_response (actual reference radius : ℝ)
    (bound : |actual-reference|≤radius) (guard : reference+radius≤0) :
    max actual 0=0 := by
  have upper := (abs_le.mp bound).2
  exact max_eq_right (by linarith)

theorem response_error (actual reference radius : ℝ)
    (bound : |actual-reference|≤radius) :
    |max actual 0-max reference 0|≤radius :=
  (abs_max_sub_max_le_abs actual reference (0:ℝ)).trans bound

/-- Reuse the owned regional controller substitution at a one-response
interface. This needs actual source guards, not a reference pattern. -/
theorem one_hinge_projection {I : Type*} [Fintype I] [DecidableEq I]
    (positive : I → Prop) [DecidablePred positive] (remaining : I)
    (column argument : I → ℝ)
    (hp : ∀ i,positive i → 0≤argument i)
    (hz : ∀ i,¬positive i → i≠remaining → argument i≤0)
    (hr : ¬positive remaining) :
    (∑ i,column i*max (argument i) 0)=
      (∑ i,column i*(if positive i then argument i else 0))+
      column remaining*max (argument remaining) 0 := by
  have point : ∀ i,column i*max (argument i) 0=
      column i*(if positive i then argument i else 0)+
      (if i=remaining then column remaining*max (argument remaining) 0 else 0) := by
    intro i
    by_cases hi : i=remaining
    · subst i; simp [hr]
    · by_cases hpos : positive i
      · simp [hpos,hi,max_eq_left (hp i hpos)]
      · simp [hpos,hi,max_eq_right (hz i hpos hi)]
  calc
    _ = ∑ i,(column i*(if positive i then argument i else 0)+
        (if i=remaining then column remaining*max (argument remaining) 0 else 0)) :=
      Finset.sum_congr rfl (fun i _ => point i)
    _ = _ := by rw [sum_add_distrib]; simp

/-- The two branch fields differ by the one shared response write. -/
theorem branch_difference (base v test : ℝ) :
    (base+v*test)-base=v*test := by ring

/-- A factored branch change has image in the span of one output column. -/
theorem branch_image {I : Type*} [Fintype I] (v : ℝ) (q x : I → ℝ) :
    (∑ i,(v*q i)*x i)=v*(∑ i,q i*x i) := by
  simp only [mul_sum,mul_assoc]

end
end VerificationKernel.Mechanics.Recovered.CoherentFirstNative

end

section

/-! An ordered stored guard can retain its shared native discrepancy while
factoring the real spatial read through classes of equal signed coefficients. -/
namespace VerificationKernel.Mechanics.Recovered.SpatialGuardMass
open Finset

theorem class_read {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (site : I → K) (weight : K → ℝ) (response : I → ℝ) :
    ∑ i, weight (site i) * response i =
      ∑ k, weight k * ∑ i, if site i=k then response i else 0 := by
  simp_rw [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp

/-- The original normalization and ordered mean remain separate signed contacts. -/
theorem stored_mean_guard {I : Type*} [Fintype I]
    (q mu gain bias linear dc dn : I → ℝ) (b et : ℝ)
    (m em : I → ℝ)
    (source : ∀ i, m i = gain i*(linear i+dc i-mu i)+bias i+dn i+em i) :
    b+(∑ i, q i*m i)+et =
    (b+∑ i, q i*(bias i-gain i*mu i))+
      (∑ i, q i*gain i*linear i)+
      (∑ i, q i*(gain i*dc i+dn i+em i))+et := by
  have h : ∀ i, q i*m i = q i*(bias i-gain i*mu i)+q i*gain i*linear i+
      q i*(gain i*dc i+dn i+em i) := by
    intro i
    rw [source i]
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_add_distrib]
  ring

end VerificationKernel.Mechanics.Recovered.SpatialGuardMass

end

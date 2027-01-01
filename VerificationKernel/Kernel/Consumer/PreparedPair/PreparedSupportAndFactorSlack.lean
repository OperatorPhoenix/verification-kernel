import VerificationKernel.Kernel.Consumer.PreparedPair.CoerciveControllerAndCurvature

/-! Prepared controller supports, joint factor slack, and both-prepared source-field conditions. -/

section

/-! Apply paid source-preparation equalities before complete quadratic support.
Normal equations describe proof extrema, not realizable source states.
The learned source guards and exact contact bindings remain separate premises. -/
namespace VerificationKernel.Mechanics.Recovered.PreparedControllerSupport
open LinearMap (BilinForm)
noncomputable section
variable {E F G : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

theorem quadratic_translation (M : BilinForm ℝ E) (n : E →ₗ[ℝ] ℝ) (u c : E) :
    (M u u+n u)-(M c c+n c) =
      M (u-c) (u-c)+(M c (u-c)+M (u-c) c+n (u-c)) := by
  simp only [map_sub, LinearMap.sub_apply]
  ring

theorem same_slice (S : E →ₗ[ℝ] F) (u c : E) (source : S u=S c) :
    S (u-c)=0 := by rw [map_sub,source,sub_self]

theorem stationary_account (M : BilinForm ℝ E) (n : E →ₗ[ℝ] ℝ)
    (S : E →ₗ[ℝ] F) (u c : E) (source : S u=S c)
    (normal : ∀ z : E, S z=0 → M c z+M z c+n z=0) :
    (M u u+n u)-(M c c+n c)=M (u-c) (u-c) := by
  rw [quadratic_translation,normal (u-c) (same_slice S u c source),add_zero]

theorem complete_source_factor (M : BilinForm ℝ E) (n : E →ₗ[ℝ] ℝ)
    (S : E →ₗ[ℝ] F) (u c : E) (P gamma lam slack : ℝ)
    (body : P=gamma+M u u+n u+lam*slack) (source : S u=S c)
    (normal : ∀ z : E, S z=0 → M c z+M z c+n z=0) :
    P-(gamma+M c c+n c)=M (u-c) (u-c)+lam*slack := by
  have account := stationary_account M n S u c source normal
  rw [body]
  linarith

theorem complete_source_lower (M : BilinForm ℝ E) (n : E →ₗ[ℝ] ℝ)
    (S : E →ₗ[ℝ] F) (u c : E) (P actual gamma lam slack : ℝ)
    (body : P=gamma+M u u+n u+lam*slack) (source : S u=S c)
    (normal : ∀ z : E, S z=0 → M c z+M z c+n z=0)
    (nonnegative : 0≤M (u-c) (u-c)) (price : 0≤lam) (budget : 0≤slack)
    (consumer : P≤actual) : gamma+M c c+n c≤actual := by
  have factor := complete_source_factor M n S u c P gamma lam slack body source normal
  have rest := mul_nonneg price budget
  linarith

theorem old_support_refund (M : BilinForm ℝ E) (n : E →ₗ[ℝ] ℝ)
    (c p : E) (gamma : ℝ) (normal : M c p+M p c=n c) :
    (gamma+M c c+n c)-(gamma-M p p)=M (c+p) (c+p) := by
  simp only [map_add,LinearMap.add_apply]
  linarith

theorem dominates_old_support (M : BilinForm ℝ E) (n : E →ₗ[ℝ] ℝ)
    (c p : E) (gamma : ℝ) (normal : M c p+M p c=n c)
    (nonnegative : 0≤M (c+p) (c+p)) :
    gamma-M p p≤gamma+M c c+n c := by
  linarith [old_support_refund M n c p gamma normal]

theorem strict_refund (M : BilinForm ℝ E) (n : E →ₗ[ℝ] ℝ)
    (c p : E) (gamma : ℝ) (normal : M c p+M p c=n c)
    (positive : ∀ z : E, z≠0 → 0<M z z) (different : c+p≠0) :
    gamma-M p p<gamma+M c c+n c := by
  have pos := positive (c+p) different
  linarith [old_support_refund M n c p gamma normal]

theorem nested_refund (M : BilinForm ℝ E) (n : E →ₗ[ℝ] ℝ)
    (S : E →ₗ[ℝ] F) (coarse fine : E) (gamma : ℝ)
    (admitted : S fine=S coarse)
    (normal : ∀ z : E, S z=0 → M coarse z+M z coarse+n z=0) :
    (gamma+M fine fine+n fine)-(gamma+M coarse coarse+n coarse)=
      M (fine-coarse) (fine-coarse) := by
  have account := stationary_account M n S fine coarse admitted normal
  linarith

theorem principal_positive (M : BilinForm ℝ E) (N : G →ₗ[ℝ] E)
    (positive : ∀ z : E, z≠0 → 0<M z z) (injective : Function.Injective N) :
    ∀ v : G, v≠0 → 0<M (N v) (N v) := by
  intro v hv
  apply positive
  intro hz
  have : N v=N 0 := by simpa using hz
  exact hv (injective this)

theorem prepared_departure (h prepared t h0 h1 : ℝ) (guard : h=prepared) :
    h-((1-t)*h0+t*h1)=prepared-((1-t)*h0+t*h1) := by rw [guard]

theorem zero_departure (t : ℝ) : (0:ℝ)-((1-t)*0+t*0)=0 := by ring

end
end VerificationKernel.Mechanics.Recovered.PreparedControllerSupport

end

section

/-! Diagnose the slack of the nominated joint-controller-curvature support at a paid
source. These inequalities bound a lower certificate from above, never the output;
no tested direction is required to be a realizable source perturbation. -/
namespace VerificationKernel.Mechanics.Recovered.JointFactorSlack
open LinearMap (BilinForm)
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem shifted_square (M : BilinForm ℝ E) (p z : E) (c : ℝ) :
    M (p-c•z) (p-c•z) =
      M p p-c*(M p z+M z p)+c^2*M z z := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ring

theorem directional_gap (M : BilinForm ℝ E) (p z : E) (g : ℝ)
    (normal : M p z+M z p=g) (positive : 0<M z z)
    (nonnegative : ∀ x : E, 0≤M x x) :
    g^2/(4*M z z) ≤ M p p := by
  have hn := nonnegative (p-(g/(2*M z z))•z)
  have hm : M z z ≠ 0 := ne_of_gt positive
  have identity : (4*M z z)*M (p-(g/(2*M z z))•z) (p-(g/(2*M z z))•z) =
      4*M z z*M p p-g^2 := by
    rw [shifted_square, normal]; field_simp; ring
  have hp : 0<(4:ℝ)*M z z := mul_pos (by norm_num) positive
  have h := mul_nonneg (le_of_lt hp) hn
  rw [identity] at h
  apply (div_le_iff₀ hp).2
  nlinarith

theorem certificate_upper (M : BilinForm ℝ E) (p z : E) (g P0 : ℝ)
    (normal : M p z+M z p=g) (positive : 0<M z z)
    (nonnegative : ∀ x : E, 0≤M x x) :
    P0-M p p ≤ P0-g^2/(4*M z z) := by
  linarith [directional_gap M p z g normal positive nonnegative]

theorem complete_nominee_refusal (M : BilinForm ℝ E) (p z : E) (g P0 target : ℝ)
    (normal : M p z+M z p=g) (positive : 0<M z z)
    (nonnegative : ∀ x : E, 0≤M x x)
    (witness : 4*M z z*(P0-target)-g^2<0) :
    P0-M p p<target := by
  have hp : 0<(4:ℝ)*M z z := mul_pos (by norm_num) positive
  have gap : P0-target<g^2/(4*M z z) := by
    apply (lt_div_iff₀ hp).2
    nlinarith
  have bound := certificate_upper M p z g P0 normal positive nonnegative
  linarith

theorem certificate_failure_preserves_source (actual P0 lower target : ℝ)
    (source : P0≤actual) (paid : target≤P0) (failure : lower<target) :
    target≤actual ∧ lower<target := ⟨le_trans paid source,failure⟩

end
end VerificationKernel.Mechanics.Recovered.JointFactorSlack

end

section

/-! Both actual source preparations in a complete consumer condition.
The source-specific partitions, shared assignments and finite adjugate
identities are separately certified. This file reuses PCS completion;
it establishes neither the remaining source sign nor a reduced state. -/
namespace VerificationKernel.Mechanics.Recovered.BothPreparedCondition
open LinearMap (BilinForm)
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A zero actual response can retain a nonzero anchor departure. -/
theorem zero_response_chord (t h0 h1 : ℝ) :
    (0:ℝ)-((1-t)*h0+t*h1) = -h0+t*(h0-h1) := by ring

/-- Source preparation includes the actual native test contact. -/
theorem linear_response_chord (prepared contact t h0 h1 : ℝ) :
    prepared+contact-((1-t)*h0+t*h1)=
      prepared+contact-h0+t*(h0-h1) := by ring

/-- Apply the owned constrained factor with no further free-coordinate
constraint. No independent child-choice premise occurs. -/
theorem prepared_factor (B : BilinForm ℝ E) (ell : E →ₗ[ℝ] ℝ)
    (v q : E) (P c lam slack : ℝ)
    (body : P=c+B v v+ell v+lam*slack)
    (normal : ∀ z, B q z+B z q=ell z) :
    P-(c-B q q)=B (v+q) (v+q)+lam*slack := by
  have stationary : ∀ z : E, (0 : E →ₗ[ℝ] E) z=0 →
      B (-q) z+B z (-q)+ell z=0 := by
    intro z _
    simp only [map_neg, LinearMap.neg_apply]
    linarith [normal z]
  have factor := PreparedControllerSupport.complete_source_factor B ell
    (0 : E →ₗ[ℝ] E) v (-q) P c lam slack body (by simp) stationary
  simp only [map_neg, LinearMap.neg_apply, neg_neg, sub_neg_eq_add] at factor
  linarith [normal q]

/-- If r=adj(B)*ell and q=r/(2*det(B)), the exact inverse identity
supplies `normal`. This scalar consequence keeps denominator clearing exact. -/
theorem normal_energy (B : BilinForm ℝ E) (ell : E →ₗ[ℝ] ℝ)
    (r : E) (delta : ℝ) (hd : delta≠0)
    (normal : ∀ z, B ((1/(2*delta)) • r) z+
      B z ((1/(2*delta)) • r)=ell z) :
    4*delta*B ((1/(2*delta)) • r) ((1/(2*delta)) • r)=ell r := by
  have h := normal ((1/(2*delta)) • r)
  have he : ell ((1/(2*delta)) • r)=(1/(2*delta))*ell r := by
    simpa only [smul_eq_mul] using ell.map_smul (1/(2*delta)) r
  rw [he] at h
  have cancel : (2*delta)*(1/(2*delta))=1 := by field_simp
  calc
    4*delta*B ((1/(2*delta)) • r) ((1/(2*delta)) • r) =
      (2*delta)*(B ((1/(2*delta)) • r) ((1/(2*delta)) • r)+
        B ((1/(2*delta)) • r) ((1/(2*delta)) • r)) := by ring
    _ = (2*delta)*((1/(2*delta))*ell r) := by rw [h]
    _ = ell r := by rw [← mul_assoc,cancel,one_mul]

/-- Complete identity including all named nonnegative remainders. -/
theorem cleared_account (P actual c energy quad lam slack delta j target : ℝ)
    (factor : P-(c-energy)=quad+lam*slack)
    (energy_identity : 4*delta*energy=j) :
    4*delta*(actual-target)=
      (4*delta*(c-target)-j)+4*delta*(quad+lam*slack+(actual-P)) := by
  rw [← energy_identity]
  have h := congrArg (fun x : ℝ => 4*delta*x) factor
  nlinarith

/-- Native/JQ gaps and source-budget slack stay explicit. -/
theorem complete_condition (actual target delta xi remainder : ℝ)
    (hd : 0<delta)
    (account : 4*delta*(actual-target)=xi+4*delta*remainder)
    (condition : 0≤xi) (gap : 0≤remainder) : target≤actual := by
  apply SourceConstraintTransport.positive_scale_condition actual target
    (4*delta) (xi+4*delta*remainder) (by positivity) account.symm
  exact add_nonneg condition (mul_nonneg (by positivity) gap)

theorem strict_complete_condition (actual target delta xi remainder : ℝ)
    (hd : 0<delta)
    (account : 4*delta*(actual-target)=xi+4*delta*remainder)
    (condition : 0<xi) (gap : 0≤remainder) : target<actual := by
  have h : 0≤4*delta*remainder := mul_nonneg (by positivity) gap
  nlinarith

end
end VerificationKernel.Mechanics.Recovered.BothPreparedCondition

end

section

/-! The head and source-budget interfaces of one prepared response field.
Source realization, native contacts and actual continuations remain premises.
Full sums reuse JQ/SCG. No source response is independently nominated here. -/
namespace VerificationKernel.Mechanics.Recovered.BothPreparedSourceField
open Finset
open LinearMap (BilinForm)
noncomputable section

theorem prepared_pair {H E G : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G]
    (A : H →ₗ[ℝ] E) (W : H →ₗ[ℝ] G) (v f : H) (d : E) (e : G) :
    (A (v+f)+d,W (v+f)+e)=(A v+(d+A f),W v+(e+W f)) := by
  simp only [map_add]
  congr 1 <;> abel

/-- Complete head and sector rows are expanded before any support. -/
theorem complete_prepared_field {I C : Type*} [Fintype I] [Fintype C]
    (l k b z a : I → ℝ) (m r w g : C → ℝ) (L constant lam beta : ℝ) :
    (constant+∑ j : I, (l j*(z j+a j)-k j*(z j+a j)^2+b j))+
      lam*(SourceCoerciveController.form m L g r w-beta) =
    (constant+∑ j : I, (l j*z j-k j*(z j)^2+b j))+
      lam*(SourceCoerciveController.form m L (fun _ => 0) r w-beta)+
      (∑ j : I,(l j-2*k j*z j)*a j)+
      lam*(∑ c : C,(2*m c*L*r c-(m c+L)*w c)*g c)+
      (lam*(∑ c : C,m c*L*(g c)^2)-(∑ j : I,k j*(a j)^2)) := by
  have head := JointResponseQuadratic.complete_displacement l k b
    (fun j => z j+a j) z constant
  simp only [add_sub_cancel_left] at head
  have sector := SourceCoerciveController.complete_contact_account m g r w L
  have base := SourceCoerciveController.complete_contact_account m (fun _ => 0) r w L
  simp only [mul_zero,zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    sum_const_zero,zero_add,add_zero,sub_zero] at base
  have lin : (∑ c : C,(2*m c*L*r c-(m c+L)*w c)*g c)=
      2*(∑ c : C,m c*L*g c*r c)-(∑ c : C,(m c+L)*g c*w c) := by
    calc
      _ = ∑ c : C, (2*(m c*L*g c*r c)-(m c+L)*g c*w c) := by
        apply sum_congr rfl
        intro c _
        ring
      _ = _ := by rw [sum_sub_distrib,← mul_sum]
  rw [head,sector,base,lin]
  ring

/-- Exact change in one source-sector row, including the mixed term. -/
theorem sector_finite_change (d alpha r w dr dw : ℝ) :
    (d*(r+dr)^2-alpha*(r+dr)*(w+dw)+(w+dw)^2)-
      (d*r^2-alpha*r*w+w^2)=
    (2*d*r-alpha*w)*dr+(2*w-alpha*r)*dw+
      d*dr^2-alpha*dr*dw+dw^2 := by ring

/-- All source-sector rows retain their finite covariance. -/
theorem complete_sector_change {C : Type*} [Fintype C]
    (d alpha r w dr dw : C → ℝ) :
    (∑ c : C, (d c*(r c+dr c)^2-alpha c*(r c+dr c)*(w c+dw c)+(w c+dw c)^2))-
      (∑ c : C, (d c*(r c)^2-alpha c*r c*w c+(w c)^2))=
    ∑ c : C, ((2*d c*r c-alpha c*w c)*dr c+(2*w c-alpha c*r c)*dw c+
      d c*(dr c)^2-alpha c*dr c*dw c+(dw c)^2) := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun c _ => sector_finite_change (d c) (alpha c)
    (r c) (w c) (dr c) (dw c)

/-- Reuse PCS's quadratic translation for the complete cleared condition.
The two orientations remain until symmetry is separately supplied. -/
theorem cleared_finite_change {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J : BilinForm ℝ E) (ell dell : E) (delta c dc target : ℝ) :
    (4*delta*(c+dc-target)-J (ell+dell) (ell+dell))-
      (4*delta*(c-target)-J ell ell)=
    4*delta*dc-J ell dell-J dell ell-J dell dell := by
  have h := PreparedControllerSupport.quadratic_translation J
    (0 : E →ₗ[ℝ] ℝ) (ell+dell) ell
  simp only [LinearMap.zero_apply,add_zero,add_sub_cancel_left] at h
  nlinarith

end
end VerificationKernel.Mechanics.Recovered.BothPreparedSourceField

end

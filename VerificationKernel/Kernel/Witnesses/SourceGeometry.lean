import VerificationKernel.Kernel.Laws
import Mathlib.Tactic.NormNum

/-!
# Source Geometry

Source-bound examples and counterexamples for source geometry. Each statement retains its original premises.
-/

section

namespace VerificationKernel.Mechanics.Calibration.BothPreparedConditionPublic
open VerificationKernel.Mechanics.Recovered

/-- Every requested complete comparison has its own positive fixed scale.
All source-dependent quantities are evaluated at the same original t. -/
theorem complete_source_family {T I : Type*} (domain : T → Prop)
    (actual xi remainder : T → I → ℝ) (target delta : I → ℝ)
    (positive : ∀ i,0<delta i)
    (account : ∀ t,domain t → ∀ i,
      4*delta i*(actual t i-target i)=xi t i+4*delta i*remainder t i)
    (condition : ∀ t,domain t → ∀ i,0≤xi t i)
    (gap : ∀ t,domain t → ∀ i,0≤remainder t i) :
    ∀ t,domain t → ∀ i,target i≤actual t i := by
  intro t ht i
  exact BothPreparedCondition.complete_condition _ _ _ _ _ (positive i)
    (account t ht i) (condition t ht i) (gap t ht i)

/-- The factor, budget and complete numerical consumer gap are distinct. -/
theorem retained_remainder (quad lam slack actual P : ℝ)
    (hq : 0≤quad) (hl : 0≤lam) (hs : 0≤slack) (hc : P≤actual) :
    0≤quad+lam*slack+(actual-P) := by
  exact add_nonneg (add_nonneg hq (mul_nonneg hl hs)) (sub_nonneg.mpr hc)

example : (0:ℝ)-((1-3/4)*2+(3/4)*0)= -1/2 := by norm_num
example : (7:ℝ)-3*2-1=0 ∧ (8:ℝ)-3*2-1≠0 := by norm_num
example : (-16:ℝ)<0 ∧ (6:ℝ)>0 ∧ 8*6=(-16:ℝ)+8*(2*(1+1)^2) := by norm_num

end VerificationKernel.Mechanics.Calibration.BothPreparedConditionPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.BothPreparedSourceFieldPublic
open VerificationKernel.Mechanics.Recovered

/-- Both complete consumer interfaces use the SAME prepared source response
and source-gain map. This preserves neither hidden state nor future by itself. -/
theorem both_consumers {H P V G : Type*}
    [AddCommGroup H] [Module ℝ H] [AddCommGroup P] [Module ℝ P]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup G] [Module ℝ G]
    (Ap : H →ₗ[ℝ] P) (Av : H →ₗ[ℝ] V) (W : H →ₗ[ℝ] G)
    (u f : H) (dp : P) (dv : V) (e : G) :
    (Ap (u+f)+dp,W (u+f)+e)=(Ap u+(dp+Ap f),W u+(e+W f)) ∧
    (Av (u+f)+dv,W (u+f)+e)=(Av u+(dv+Av f),W u+(e+W f)) :=
  ⟨BothPreparedSourceField.prepared_pair Ap W u f dp e,
   BothPreparedSourceField.prepared_pair Av W u f dv e⟩

/-- A finite source change transfers the sufficient condition only with the
complete new-point remainder/source premises, not a copied old certificate. -/
theorem finite_condition_transport (actual target delta xi0 change remainder : ℝ)
    (scale : 0<delta)
    (account : 4*delta*(actual-target)=(xi0+change)+4*delta*remainder)
    (condition : 0≤xi0+change) (gap : 0≤remainder) : target≤actual :=
  BothPreparedCondition.complete_condition actual target delta (xi0+change)
    remainder scale account condition gap

example : (1:ℝ)^2-2*1*1+1^2=0 ∧ (1:ℝ)^2+1^2=2 := by norm_num
example : ((4:ℝ)*2-2^2)-(4*1-1^2)=1 ∧ (4-2*(1:ℝ))*1=2 := by norm_num
example : 2*(1:ℝ)^2+2*(-1)*1*1+2*1^2=2 ∧ 2*(1:ℝ)^2+2*1^2=4 := by norm_num

end VerificationKernel.Mechanics.Calibration.BothPreparedSourceFieldPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.ChordShiftedBudgetPublic
open Recovered.ChordShiftedBudget Recovered.JointChordSource

theorem public_source_sector (t z z0 z1 : ℝ) :
    0 ≤ (defect t (max z 0) (max z0 0) (max z1 0)+responseGap t z0 z1)*
      (defect t z z0 z1-
        (defect t (max z 0) (max z0 0) (max z1 0)+responseGap t z0 z1)) :=
  corrected_sector t z z0 z1

theorem public_shifted_ball {I : Type*} (s : Finset I) (r j z : I → ℝ)
    (sector : ∀ i∈s,0≤(r i+j i)*(z i-(r i+j i))) :
    (∑ i∈s,(r i+j i-z i/2)^2)≤(∑ i∈s,(z i)^2)/4 :=
  shifted_ball s r j z (full_field_budget s r j z sector)

theorem public_zero_radius (r j : ℝ) (h : 0≤(r+j)*(0-(r+j))) : r = -j :=
  zero_argument r j h

end VerificationKernel.Mechanics.Calibration.ChordShiftedBudgetPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.CollectiveRadialSupportPublic
open Recovered.CollectiveRadialSupport

theorem public_complete_improvement (B E C : ℝ) (hE : 0≤E) (hC : 0≤C) :
    B-E-C≤radial B E C := dominates_quadratic B E C hE hC

theorem public_ordered_condition (B E C target : ℝ) (hE : 0≤E) (hC : 0≤C) :
    target≤radial B E C ↔ 0≤B-target ∧ 4*C*E≤(B-target)^2 :=
  weak_condition B E C target hE hC

theorem public_ray_contact (B C scale : ℝ) (hC : 0≤C) (hs : 0≤scale) :
    radial B (scale^2*C) C=B-2*(scale*C) := radial_ray_contact B C scale hC hs

end VerificationKernel.Mechanics.Calibration.CollectiveRadialSupportPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.CompleteQuadraticConditionPublic
open VerificationKernel.Mechanics.Recovered.CompleteQuadraticCondition

theorem reversed_change :
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1/4 ∧ (-1/4 : ℝ)=k*(-2)+0 := by
  apply (finite_sector_iff (-2) (-1/4) 0 (1/4) (by norm_num)).mpr
  norm_num

theorem zero_change_forces_corrected_zero (v r L : ℝ)
    (h : 0 ≤ (v-r)*(L*0-(v-r))) : v=r := by
  have hsq := sq_nonneg (v-r)
  nlinarith

theorem endpoint_contact_cannot_be_dropped :
    (0 : ℝ) ≤ ((1/4)-(1/4))*(0-((1/4)-(1/4))) ∧
    ¬ (0 : ℝ) ≤ (1/4)*(0-1/4) := by norm_num

theorem controller_alias_matters :
    (∀ h : ℝ, h+(-h)=0) ∧ ((1 : ℝ)+(-0)≠0) := by
  constructor
  · intro h; ring
  · norm_num

theorem projection_cross_term_matters :
    ((1 : ℝ)+1)^2≠1^2+1^2 := by norm_num

theorem public_collective_use {C : Type*} [Fintype C]
    (weight w d : C → ℝ) (L : ℝ)
    (positive : ∀ c, 0 ≤ weight c)
    (source : ∀ c, 0 ≤ w c*(L*d c-w c)) :
    (∑ c, weight c*(w c-L*d c/2)^2) ≤ (L^2/4)*(∑ c, weight c*(d c)^2) :=
  VerificationKernel.Mechanics.Recovered.JoinedControllerEnergy.collective_energy weight w d L positive source

end VerificationKernel.Mechanics.Calibration.CompleteQuadraticConditionPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.ExclusiveControllerWritesPublic
open VerificationKernel.Mechanics.Recovered

/-- The two complete joint projections share the same signed conditional
coordinate while keeping distinct means, base fields, and native contacts. -/
theorem both_writes (p q wp wq x y : ℝ) (hx : 0≤x) (hy : 0≤y) (xy : x*y=0) :
    (p+wp*x,q+wq*y)=(p+wp*max (x-y) 0,q+wq*max (-(x-y)) 0) := by
  obtain ⟨h₁,h₂⟩ := ExclusiveControllerWrites.signed_parts x y hx hy xy
  rw [h₁,h₂]

/-- At the third controller only a quiet earlier pair can leave this
particular conditional column available. All other actual source fields
remain inputs of the enclosing procedure. -/
theorem third_conditional_write (base w a b c : ℝ) (ac : a*c=0) (bc : b*c=0)
    (active : 0<a ∨ 0<b) : base+w*c=base := by
  rw [ExclusiveControllerWrites.third_availability a b c ac bc active,mul_zero,add_zero]

end VerificationKernel.Mechanics.Calibration.ExclusiveControllerWritesPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.JointChordSourcePublic
open Recovered.JointChordSource

/-- A single anchor admits this value; the second paid anchor excludes it. -/
theorem single_anchor_is_insufficient :
    (0:ℝ)≤(1/2)*(1/2-1/2) ∧ ¬((0:ℝ)≤(1/2)*(-1/2-1/2)) := by
  norm_num

/-- No interpolation regularity assumption is required. -/
theorem saturated_anchors_force_zero (t w : ℝ) (ht0 : 0≤t) (ht1 : t≤1)
    (left : 0≤w*(t-w)) (right : 0≤w*(-(1-t)-w)) : w=0 := by
  have h := joined_sector_bound t 1 0 w 1 0 ht0 ht1
    (by simpa using left) (by simpa using right)
  simp only [mul_zero,zero_mul,sub_zero,add_zero] at h
  nlinarith [sq_nonneg w]

/-- Both endpoint gains/proposals can be affine; their product need not be. -/
theorem product_chord_is_not_a_chord :
    defect (1/2) ((1/2)*(1/2)) (0*0) (1*1)=(-1/4:ℝ) := by
  norm_num [defect,chord]

/-- Equal endpoint signs do not license fixing the actual intermediate gate. -/
theorem endpoint_signs_do_not_fix_response :
    responseGap (1/2) 1 1=0 ∧
      defect (1/2) (max (-1) 0) (max 1 0) (max 1 0)=(-1:ℝ) := by
  norm_num [responseGap,defect,chord]

theorem shared_residual_not_two_choices :
    ((0:ℝ)-1/10)-(0-(-1/10))=(-1/10)-1/10 := by
  exact native_residual_coherence 0 (1/10) (-1/10)

/-- Public use of the complete ordered update, retaining all native stores. -/
theorem update_public (t x x0 x1 g g0 g1 p p0 p1 b b0 b1 e e0 e1 : ℝ) :
    ∃ theta : ℝ, 0≤theta ∧ theta≤1 ∧
      defect t (max (x+g*p+b+e) 0)
        (max (x0+g0*p0+b0+e0) 0) (max (x1+g1*p1+b1+e1) 0) =
      theta*(defect t x x0 x1+g*defect t p p0 p1+
        chord t p0 p1*defect t g g0 g1+defect t b b0 b1+
        defect t e e0 e1-t*(1-t)*(g1-g0)*(p1-p0))-
      responseGap t (x0+g0*p0+b0+e0) (x1+g1*p1+b1+e1) := by
  exact complete_update_chord t x x0 x1 g g0 g1 p p0 p1 b b0 b1 e e0 e1

/-- A full source bound is still needed; endpoint margins alone are insufficient. -/
theorem consumer_public (actual p0 p1 t credit sourceDefect target : ℝ)
    (identity : actual=(1-t)*p0+t*p1+credit-sourceDefect)
    (wholeSource : sourceDefect≤(1-t)*(p0-target)+t*(p1-target)+credit) :
    target≤actual := by
  rw [identity]
  nlinarith

end VerificationKernel.Mechanics.Calibration.JointChordSourcePublic

end

section

namespace VerificationKernel.Mechanics.Calibration.JointControllerCurvaturePublic
open VerificationKernel.Mechanics.Recovered.JointControllerCurvature

theorem curvature_cannot_be_dropped :
    (1:ℝ) + 0*1 - 1^2 = 0 ∧ ¬((1:ℝ)≤0) := by norm_num

theorem cross_controller_terms_matter :
    ((1:ℝ)+1)^2=4 ∧ (1:ℝ)^2+1^2=2 ∧ (2:ℝ)<4 := by norm_num

theorem center_control :
    (2:ℝ)*(3+1)-(1/2:ℝ)*(3+1)^2+5 =
      (2*3-(1/2:ℝ)*3^2+5)+(2-2*(1/2:ℝ)*3)*1-(1/2:ℝ)*1^2 := by norm_num

theorem factor_control :
    ((5:ℝ)+2*1-1^2)-(5-2*1-1^2) =
      (1+1)^2+2*(1-1^2) := by norm_num

theorem public_joint_budget (h1 h2 B1 B2 : ℝ)
    (first : h1≤B1) (second : h2≤B2) : h1+h2≤B1+B2 :=
  joined_budget h1 h2 B1 B2 first second

theorem public_complete_support {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H K M : LinearMap.BilinForm ℝ E) (ell : E →ₗ[ℝ] ℝ)
    (v p : E) (actual C B lam : ℝ)
    (source : C+ell v-K v v≤actual) (budget : H v v≤B)
    (price : 0≤lam) (positive : 0≤M (v+p) (v+p))
    (shift : M v v=lam*H v v-K v v) (normal : M v p+M p v=ell v) :
    C-lam*B-M p p≤actual :=
  complete_source_lower H K M ell v p actual C B lam source budget price positive shift normal

theorem public_eliminated_support {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H K M : LinearMap.BilinForm ℝ E) (g b : E →ₗ[ℝ] ℝ)
    (u p : E) (actual P0 C beta lam : ℝ)
    (source : P0+g u-K u u≤actual) (budget : H u u-b u+C≤beta)
    (price : 0≤lam) (positive : 0≤M (u+p) (u+p))
    (shift : M u u=lam*H u u-K u u)
    (normal : M u p+M p u=g u-lam*b u) :
    P0+lam*C-lam*beta-M p p≤actual :=
  complete_eliminated_source_lower H K M g b u p actual P0 C beta lam
    source budget price positive shift normal

end VerificationKernel.Mechanics.Calibration.JointControllerCurvaturePublic

end

section

namespace VerificationKernel.Mechanics.Calibration.JointResponseQuadraticPublic
open VerificationKernel.Mechanics.Recovered.JointResponseQuadratic

theorem both_response_branches_can_touch_the_same_quadratic :
    quadratic (-1) (1/4) 1 = -(max (1 : ℝ) 0) ∧
    quadratic (-1) (1/4) (-1) = -(max (-1 : ℝ) 0) := by
  norm_num [quadratic]

theorem zero_reference_fallback_keeps_its_loss :
    -(max (0 : ℝ) 0)-quadratic (-1) (1/4) 0=(1/4 : ℝ) := by
  norm_num [quadratic]

theorem shared_projection_cannot_be_split_into_independent_energy :
    ((1 : ℝ)-1)^2=0 ∧ ((1 : ℝ)^2+(-1)^2)=2 := by norm_num

theorem good_endpoints_do_not_admit_an_off_chord_source :
    (0 : ℝ)<1-0^2 ∧ 1-((1-(1/2 : ℝ))*0+(1/2)*0+2)^2<0 := by norm_num

theorem complete_public_source_condition (actual p0 p1 t credit defect target : ℝ)
    (t0 : 0≤t) (t1 : t≤1)
    (account : actual=(1-t)*p0+t*p1+credit-defect)
    (end0 : target≤p0) (end1 : target≤p1) (source : defect≤credit) :
    target≤actual := source_chord_lower actual p0 p1 t credit defect target
      t0 t1 account end0 end1 source

end VerificationKernel.Mechanics.Calibration.JointResponseQuadraticPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.JointSourceHullPublic
open Recovered.JointSourceHullObstruction

theorem public_hull_refusal {X : Type*} (P : Set X) (f : X → ℝ)
    (x : X) (target : ℝ) (member : x∈P) (contrary : f x<target) :
    ¬ (∀ y∈P,target≤f y) := uniform_hull_test_refused P f x target member contrary

/-- Every coordinate uses the SAME source gain and mixture coefficient. -/
theorem public_shared_product_mixture {I : Type*} (p m : I → ℝ)
    (l g h : ℝ) (lg : l<g) (gh : g<h) :
    ∀ i, p i=(1-(g-l)/(h-l))*((h*p i-m i)/(h-g)) +
        ((g-l)/(h-l))*((m i-l*p i)/(g-l)) ∧
      m i=(1-(g-l)/(h-l))*l*((h*p i-m i)/(h-g)) +
        ((g-l)/(h-l))*h*((m i-l*p i)/(g-l)) :=
  fun i => product_endpoint_expansion (p i) (m i) l g h lg gh

end VerificationKernel.Mechanics.Calibration.JointSourceHullPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.JointSourceSupportPublic
open Recovered Recovered.JointSourceSupport Matrix

theorem public_finite_slope (v d k L r : ℝ) (hk : 0 ≤ k) (hkL : k ≤ L)
    (hd : |d| ≤ r) (hv : v=k*d) : |v-L*d/2| ≤ L*r/2 :=
  centered_strip v d k L r hk hkL hd hv

theorem public_complete_read {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (c l u x : J → ℝ) (lambda b : I → ℝ) (d : ℝ)
    (prices : ∀ i, 0 ≤ lambda i) (rows : ∀ i, (A *ᵥ x) i ≤ b i)
    (box : ∀ j, l j ≤ x j ∧ x j ≤ u j)
    (certificate : 0 ≤ d+pricedBound A c (fun i => -lambda i) (fun _ => 0) b l u) :
    0 ≤ d+c ⬝ᵥ x := complete_source_sign A c l u x lambda b d prices rows box certificate

end VerificationKernel.Mechanics.Calibration.JointSourceSupportPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.LaterControllerPublic
open VerificationKernel.Mechanics.Recovered

/-- A changed response needs the compensation even when gain variation is zero. -/
theorem compensation_is_required :
    ((0:ℝ)-1*(-1))+(3:ℝ)*((1/4)-(1/4)) = 1 ∧ (0:ℝ) ≠ 1 := by
  norm_num

/-- Both later groups stay in the complete homogeneous source equation. -/
theorem complete_pair (D F N d h R rest c3 c4 : ℝ)
    (whole : D*F=N+D*R+d*h) (partition : R=rest+c3+c4) :
    D*F=N+D*(rest+c3+c4)+d*h :=
  JoinedLaterController.complete_group_identity D F N d h R rest c3 c4 whole partition

end VerificationKernel.Mechanics.Calibration.LaterControllerPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.MeanContrastExchangePublic
open Recovered.MeanContrastExchange

theorem public_native_update_ports (d a x p cx cp g b em ec leakage : ℝ) :
    d*((x+cx)+g*(p+cp)+b+(em+ec))=
      (a*(x+g*p+b+em)+leakage)+
      (d*(cx+g*cp+ec)+(d-a)*(x+g*p+b+em)-leakage) :=
  full_update_split d a x p cx cp g b em ec leakage

theorem public_spatial_exchange {I : Type*} (s : Finset I) (d c : I → ℝ)
    (a : ℝ) (size : s.card=64) (binary : ∀ i ∈ s, d i*d i=d i)
    (mean : (∑ i ∈ s, d i)=64*a) (zeroMean : (∑ i ∈ s, c i)=0) :
    ((∑ i ∈ s, d i*c i)/64)^2 ≤ a*(1-a)/64*(∑ i ∈ s, c i^2) :=
  exchange_energy64 s d c a size binary mean zeroMean

theorem public_two_mode_update (d a m b r : ℝ) (binary : d*d=d) :
    d*(m+(d-a)*b+r)=
      (a*m+a*(1-a)*b)+(d-a)*(m+(1-a)*b)+d*r :=
  two_mode_action d a m b r binary

end VerificationKernel.Mechanics.Calibration.MeanContrastExchangePublic

end

section

namespace VerificationKernel.Mechanics.Calibration.PreparedControllerSupportPublic
open VerificationKernel.Mechanics.Recovered.PreparedControllerSupport

theorem complete_cross_term_refund :
    ((2:ℝ)*(-1/2)^2+2*(-1/2)*1+2*1^2)=3/2 ∧
      ((-1/2:ℝ)-(-2))=3/2 := by norm_num

theorem independent_prepared_value_changes_the_read :
    ((0:ℝ)+0)=0 ∧ ((0:ℝ)+1)=1 ∧ ¬((0:ℝ)=1) := by norm_num

theorem regional_linear_does_not_cancel_an_outside_anchor :
    ((2:ℝ)-((1-1/2)*0+(1/2)*1)) = 3/2 ∧
      ((2:ℝ)-((1-1/2)*(-1)+(1/2)*1))=2 := by norm_num

theorem public_complete_support {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (M : LinearMap.BilinForm ℝ E) (n : E →ₗ[ℝ] ℝ) (S : E →ₗ[ℝ] F)
    (u c : E) (P actual gamma lam slack : ℝ)
    (body : P=gamma+M u u+n u+lam*slack) (source : S u=S c)
    (normal : ∀ z : E, S z=0 → M c z+M z c+n z=0)
    (nonnegative : 0≤M (u-c) (u-c)) (price : 0≤lam) (budget : 0≤slack)
    (consumer : P≤actual) : gamma+M c c+n c≤actual :=
  complete_source_lower M n S u c P actual gamma lam slack body source normal
    nonnegative price budget consumer

theorem public_refund {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : LinearMap.BilinForm ℝ E) (n : E →ₗ[ℝ] ℝ)
    (c p : E) (gamma : ℝ) (normal : M c p+M p c=n c)
    (nonnegative : 0≤M (c+p) (c+p)) :
    gamma-M p p≤gamma+M c c+n c :=
  dominates_old_support M n c p gamma normal nonnegative

end VerificationKernel.Mechanics.Calibration.PreparedControllerSupportPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.PreparedNormalReadPublic
open VerificationKernel.Mechanics.Recovered
open LinearMap (BilinForm)
noncomputable section

/-- Both consumers pull from the same actual source assignment/map. -/
theorem both_complete_consumers {E F S : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup S] [Module ℝ S]
    (Qp Qv : BilinForm ℝ E) (Np Nv : E →ₗ[ℝ] F)
    (Jp Jv : BilinForm ℝ F) (dp dv : ℝ) (R : S →ₗ[ℝ] E) (s : S) :
    ((4*dp) • QuadraticReadDemand.read Qp R-
      QuadraticReadDemand.read Jp (Np.comp R)) s s =
      4*dp*Qp (R s) (R s)-Jp (Np (R s)) (Np (R s)) ∧
    ((4*dv) • QuadraticReadDemand.read Qv R-
      QuadraticReadDemand.read Jv (Nv.comp R)) s s =
      4*dv*Qv (R s) (R s)-Jv (Nv (R s)) (Nv (R s)) :=
  ⟨PreparedNormalRead.source_condition_value Qp Np Jp dp R s,
   PreparedNormalRead.source_condition_value Qv Nv Jv dv R s⟩

/-- A source-supported condition closes the comparison only with the complete
source/native slack account. PNR itself supplies no uniform source sign. -/
theorem supported_complete_comparison (actual target delta xi gap : ℝ)
    (scale : 0<delta)
    (account : 4*delta*(actual-target)=xi+4*delta*gap)
    (condition : 0≤xi) (remainder : 0≤gap) : target≤actual :=
  BothPreparedCondition.complete_condition actual target delta xi gap
    scale account condition remainder

-- Dropping the cross term changes the complete condition by40.
example : (4:ℝ)*(3+2*5+5^2)-(1+2*5)^2=31 ∧
    (4:ℝ)*(3+5^2)-(1+2*5)^2= -9 := by norm_num
-- The same normal field ell=2 does not determine the condition's sign.
example : (4:ℝ)*2-2^2>0 ∧ (4:ℝ)*0-2^2<0 := by norm_num

end
end VerificationKernel.Mechanics.Calibration.PreparedNormalReadPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.PreparedSourceCorrectionPublic
open VerificationKernel.Mechanics.Recovered.PreparedSourceCorrection

theorem necessary_original_correction {X : Type*} (domain : X → Prop)
    (output known native nonlinear flo fhi klo khi cap : X → ℝ)
    (source : ∀ x,domain x → output x=known x+native x+nonlinear x)
    (hf : ∀ x,domain x → flo x≤output x ∧ output x≤fhi x)
    (hk : ∀ x,domain x → klo x≤known x ∧ known x≤khi x)
    (hn : ∀ x,domain x → -cap x≤native x ∧ native x≤cap x) :
    ∀ x,domain x → flo x-khi x-cap x≤nonlinear x ∧ nonlinear x≤fhi x-klo x+cap x := by
  intro x hx
  exact (necessary_correction_interval _ _ _ _ _ _ _ _ _
    (source x hx) (hf x hx) (hk x hx) (hn x hx)).2.2

/-- Zero error from a prepared argument does not erase its known defect. -/
example : max ((-1:ℝ)+2+0) 0-max (-1:ℝ) 0-0*(2+0)=1 := by norm_num

/-- The omitted gain/content cross term is consequential even at unit values. -/
example : ((0:ℝ)+1)*((0:ℝ)+1)-0*0=1 := by norm_num

/-- The three-point affine error factor is sharp for these constraints. -/
example : |(1:ℝ)|≤1 ∧ |(1:ℝ)+0|≤1 ∧ |(2:ℝ)-(1+0/2)|≤1 ∧ (2:ℝ)/2=1 := by
  norm_num

end VerificationKernel.Mechanics.Calibration.PreparedSourceCorrectionPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.PreparedSpatialDefectPublic
open VerificationKernel.Mechanics.Recovered
open Finset

/-- Reuse the owned knot theorem on the complete signed source field. -/
theorem full_original_defect_bounds (knots : Finset ℝ) (D : ℝ → ℝ) (lo hi : ℝ)
    (pieces : AffineBetweenKnots knots 0 1 D)
    (checks : ∀ t∈knotCandidates knots 0 1,lo≤D t ∧ D t≤hi) :
    ∀ t,0≤t → t≤1 → lo≤D t ∧ D t≤hi := by
  intro t ht0 ht1
  obtain ⟨a,ha,hal⟩ := knot_min pieces ht0 ht1
  obtain ⟨b,hb,hbu⟩ := knot_max pieces ht0 ht1
  exact ⟨(checks a ha).1.trans hal,hbu.trans (checks b hb).2⟩

theorem original_remainder_rebound {X : Type*} (domain : X → Prop)
    (actual known native nonlinear D : X → ℝ)
    (source : ∀ x,domain x → actual x=known x+native x+nonlinear x) :
    ∀ x,domain x → actual x=(known x+D x)+native x+(nonlinear x-D x) := by
  intro x hx
  exact PreparedSpatialDefect.complete_promotion _ _ _ _ _ (source x hx)

/-- Paid complete pullbacks propagate a promoted source component to each
whole read. The same shift applies to both heads and every intermediate. -/
theorem complete_promotion_transport {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (shift injection : ℕ → E)
    (operator : ℕ → E →ₗ[ℝ] E) (read : ℕ → E →ₗ[ℝ] ℝ)
    (initial : shift 0=0)
    (source : ∀ i<n,shift (i+1)=operator i (shift i)+injection i)
    (pullback : ∀ i<n,read i=(read (i+1)).comp (operator i)) :
    read n (shift n)=∑ i∈range n,read (i+1) (injection i) := by
  have h := CommonOriginalField.complete_source_forcing n shift (fun _ => 0)
    (fun _ => 0) injection operator read
    (by intro i hi; simpa using source i hi) pullback
  simpa [initial] using h

/-- Preparation alone can cross the later response's test. -/
example : PreparedSpatialDefect.defect (-1) 2 0=1 := by
  norm_num [PreparedSpatialDefect.defect]

/-- A prepared-field replacement still leaves an actual input discrepancy. -/
example : max ((-1:ℝ)+2+3) 0-max ((-1:ℝ)+2) 0=3 := by norm_num

/-- Complete signed terms sharing t may cancel exactly. -/
example (t : ℝ) : max (t-(1:ℝ)/2) 0-max (t-1/2) 0=0 := sub_self _

end VerificationKernel.Mechanics.Calibration.PreparedSpatialDefectPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.QuadraticNativePullbackPublic
open Recovered.QuadraticNativePullback

theorem contact_square_cannot_be_dropped :
    ¬((0:ℝ)≤form 0 1 0 (0+1)) ∧ lower 0 1 0 0 1=(-1:ℝ) := by
  norm_num [form,lower]

theorem nonzero_box_slack_at_exact_source :
    form 0 1 0 (0+0)-lower 0 1 0 0 1=(1:ℝ) := by
  norm_num [form,lower]

theorem zero_radius_is_exact (l k b a : ℝ) : lower l k b a 0=form l k b a := by
  simp [lower]

/-- Pricing two routes separately loses a cancellation of the same contact. -/
theorem merge_supplier_before_support :
    lower 1 0 0 0 1+lower (-1) 0 0 0 1=(-2:ℝ) ∧
    lower (1+(-1)) 0 0 0 1=0 := by norm_num [lower,form]

theorem separate_consumers_do_not_share_an_extremizer :
    ¬∃ e : ℝ, form 1 0 0 e=(-1:ℝ) ∧ form (-1) 0 0 e=(-1:ℝ) := by
  rintro ⟨e,h1,h2⟩
  dsimp [form] at h1 h2
  linarith

theorem complete_public {I : Type*} [Fintype I]
    (l k b a e E : I → ℝ) (c actual target : ℝ)
    (hk : ∀ i, 0≤k i) (he : ∀ i, |e i|≤E i)
    (head : c+(∑ i, form (l i) (k i) (b i) (a i+e i))≤actual)
    (wholeSource : target≤c+(∑ i, lower (l i) (k i) (b i) (a i) (E i))) :
    target≤actual := by
  exact wholeSource.trans (complete_native_lower l k b a e E c actual hk he head)

/-- The feature chord is safe with admitted native widths. An actual source
must still supply this feature relationship, not just its endpoint values. -/
theorem safe_segment_public {I : Type*} [Fintype I]
    (l k b a0 a1 E0 E1 E e : I → ℝ) (c t actual target : ℝ)
    (hk : ∀ i, 0≤k i) (hE0 : ∀ i, 0≤E0 i) (hE1 : ∀ i, 0≤E1 i)
    (hE : ∀ i, 0≤E i) (ht0 : 0≤t) (ht1 : t≤1)
    (radius : ∀ i, E i≤(1-t)*E0 i+t*E1 i) (native : ∀ i, |e i|≤E i)
    (left : target≤c+∑ i, lower (l i) (k i) (b i) (a0 i) (E0 i))
    (right : target≤c+∑ i, lower (l i) (k i) (b i) (a1 i) (E1 i))
    (head : c+(∑ i, form (l i) (k i) (b i) ((1-t)*a0 i+t*a1 i+e i))≤actual) :
    target≤actual := by
  have source := complete_safe_chord l k b a0 a1 E0 E1 E c t target
    hk hE0 hE1 hE ht0 ht1 radius left right
  exact source.trans (complete_native_lower l k b (fun i => (1-t)*a0 i+t*a1 i)
    e E c actual hk native head)

end VerificationKernel.Mechanics.Calibration.QuadraticNativePullbackPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.RectifiedPreparedSupportPublic
open VerificationKernel.Mechanics.Recovered
open LinearMap (BilinForm)
noncomputable section

/-- A paid source rectifier guard is enough to exclude a negative response
candidate. It does not make the other orthant points source-realizable. -/
theorem reject_negative_response (test actual candidate : ℝ)
    (source : actual=max test 0) (bad : candidate<0) : actual≠candidate := by
  have h := RectifiedPreparedSupport.response_nonnegative test actual source
  intro equal
  rw [equal] at h
  linarith

/-- Both complete consumers retain their own thresholds and source slacks. -/
theorem paired_observation (policy value lp lv tp tv : ℝ)
    (policyBound : lp≤policy) (valueBound : lv≤value)
    (policyCondition : tp≤lp) (valueCondition : tv≤lv) :
    tp≤policy ∧ tv≤value := ⟨policyCondition.trans policyBound,valueCondition.trans valueBound⟩

-- A negative unconstrained critical point is excluded by x>=0.
example : (0:ℝ)≤0 ∧ (0:ℝ)^2+2*0=0 ∧ (-1:ℝ)^2+2*(-1)= -1 := by norm_num
-- A negative departure can correspond to a valid positive response.
example : (-1:ℝ)+2≥0 ∧ (-1:ℝ)<0 := by norm_num
-- Coupling changes the edge KKT guard; coordinatewise minimization misses it.
example : (1:ℝ)*0-(1/2)*(-2)=1 ∧ (1:ℝ)*0-(-1/2)*(-2)= -1 := by norm_num

end
end VerificationKernel.Mechanics.Calibration.RectifiedPreparedSupportPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.SharedChordDynamicsPublic
open VerificationKernel.Mechanics.Recovered

/-- The comparison need not preserve an argument chord even with zero departure. -/
theorem comparison_chord_forcing :
    SharedChordDynamics.forcing (fun x : ℝ => max x 0) (1/2) (-1) 1 = -(1/2:ℝ) := by
  norm_num [SharedChordDynamics.forcing,JointChordSource.chord]

/-- Zero forcing is not a bound on the actual source departure. -/
theorem zero_forcing_not_source_bound :
    SharedChordDynamics.forcing (fun x : ℝ => x) (1/2) 0 1=0 ∧
      JointChordSource.defect (1/2) (3/2:ℝ) 0 1=1 := by
  norm_num [SharedChordDynamics.forcing,JointChordSource.chord,JointChordSource.defect]

/-- Taking absolute component allowances loses a complete signed cancellation. -/
theorem forcing_covariance_cancels :
    (2:ℝ)*(-3)-(-6)=0 ∧ |(2:ℝ)*(-3)|+|(-6:ℝ)|=12 := by norm_num

theorem native_field_public (G S E : ℝ → ℝ) (L t a a0 a1 : ℝ)
    (native : ∀ x, G x=S x+E x)
    (field : ∀ x y, ∃ k : ℝ, 0≤k ∧ k≤L ∧ S x-S y=k*(x-y)) :
    ∃ k : ℝ, 0≤k ∧ k≤L ∧
      JointChordSource.defect t (G a) (G a0) (G a1)=
        k*JointChordSource.defect t a a0 a1+SharedChordDynamics.forcing S t a0 a1+
          JointChordSource.defect t (E a) (E a0) (E a1) :=
  SharedChordDynamics.field_deviation G S E L t a a0 a1 native field

theorem complete_signed_forcing_public {I : Type*} [Fintype I]
    (w p H covariance : I → ℝ) (t : ℝ) :
    (∑ i, w i*(p i*(t*(1-t)*H i)-t*(1-t)*covariance i)) =
      t*(1-t)*(∑ i, w i*(p i*H i-covariance i)) :=
  SharedChordDynamics.collective_forcing w p H covariance t

end VerificationKernel.Mechanics.Calibration.SharedChordDynamicsPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.SharedContrastBudgetPublic
open Recovered.SharedContrastBudget

theorem public_pair (vi vj b yi yj : ℝ)
    (hi : yi=max (vi+b) 0) (hj : yj=max (vj+b) 0) :
    (yi-yj)^2≤(yi-yj)*(vi-vj) := pair_budget vi vj b yi yj hi hj

theorem public_native_minor (g pi pj mi mj epi epj : ℝ)
    (hi : mi=g*pi+epi) (hj : mj=g*pj+epj) :
    (mi-epi)*pj-(mj-epj)*pi=0 := native_product_minor g pi pj mi mj epi epj hi hj

theorem public_diameter_ball {I : Type*} (s : Finset I) (y v : I → ℝ)
    (h : (∑ i∈s,(y i)^2)≤∑ i∈s,y i*v i) :
    (∑ i∈s,(y i-v i/2)^2)≤(∑ i∈s,(v i)^2)/4 := diameter_ball s y v h

theorem public_path (E0 E1 E2 E3 E4 W0 W1 W2 W3 D0 D1 D2 D3 G0 G1 G2 G3 : ℝ)
    (h0 : W0-D0-(E1-E0)=2*G0) (h1 : W1-D1-(E2-E1)=2*G1)
    (h2 : W2-D2-(E3-E2)=2*G2) (h3 : W3-D3-(E4-E3)=2*G3)
    (g0 : 0≤G0) (g1 : 0≤G1) (g2 : 0≤G2) (g3 : 0≤G3) :
    E4-E0≤W0-D0+W1-D1+W2-D2+W3-D3 :=
  Recovered.SharedContrastPath.four_refinement_budget E0 E1 E2 E3 E4 W0 W1 W2 W3
    D0 D1 D2 D3 G0 G1 G2 G3 h0 h1 h2 h3 g0 g1 g2 g3

/-- Concrete SCB budget specialization of the owned complete-consumer factor.
Here H is the contrast metric and b is its SAME preactivation contrast read. -/
theorem public_consumer_join {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H K M : LinearMap.BilinForm ℝ E) (q b : E →ₗ[ℝ] ℝ) (u p : E)
    (actual P0 lam : ℝ) (source : P0+q u-K u u≤actual)
    (firm : H u u≤b u) (price : 0≤lam)
    (nonnegative : 0≤M (u+p) (u+p))
    (shift : M u u=lam*H u u-K u u)
    (normal : M u p+M p u=q u-lam*b u) :
    P0-M p p≤actual := by
  have h := Recovered.JointControllerCurvature.complete_eliminated_source_lower
    H K M q b u p actual P0 0 0 lam source (by linarith) price nonnegative shift normal
  simpa using h

end VerificationKernel.Mechanics.Calibration.SharedContrastBudgetPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.SourceCoerciveControllerPublic
open Recovered Recovered.JointChordSource Recovered.SourceCoerciveController

/-- Logical witnesses only; these are not original learned-source states. -/
theorem old_zero_slope_freedom :
    ((0:ℝ)^2-1*1*0≤0) ∧
      ¬((0:ℝ)^2-(1/2+1)*1*0+(1/2)*1*1^2≤0) := by norm_num

theorem same_native_gain_distinct_argument :
    ((1/1000:ℝ)-(1/1000)=0) ∧ (0< (1/1000:ℝ)) := by norm_num

theorem projection_contact_matters :
    ((1:ℝ)*1+(-1)=0) ∧ (2*(1:ℝ)+0=2) ∧ (1:ℝ)≠0 := by norm_num

theorem more_rows_not_injective :
    ((1:ℝ)+(-1)=0) ∧ (2*(1:ℝ)+2*(-1)=0) ∧
      ¬((1:ℝ)=0 ∧ (-1:ℝ)=0) := by norm_num

theorem public_source_condition (S : ℝ → ℝ) (m L t x x0 x1 : ℝ)
    (order : m≤L) (ht0 : 0≤t) (ht1 : t≤1)
    (left : ∃ k : ℝ, m≤k ∧ k≤L ∧ S x-S x0=k*(x-x0))
    (right : ∃ k : ℝ, m≤k ∧ k≤L ∧ S x-S x1=k*(x-x1)) :
    (defect t (S x) (S x0) (S x1))^2-
      (m+L)*defect t x x0 x1*defect t (S x) (S x0) (S x1)+
      m*L*(defect t x x0 x1)^2 ≤
        t*(1-t)*((S x1-S x0)-m*(x1-x0))*(L*(x1-x0)-(S x1-S x0)) :=
  source_chord S m L t x x0 x1 order ht0 ht1 left right

theorem public_whole_controller {C H : Type*} [Fintype C] [Fintype H]
    (W : C → H → ℝ) (departure : H → ℝ)
    (m projection center contact w : C → ℝ) (L : ℝ)
    (binding : ∀ c, projection c-center c=∑ j, W c j*departure j)
    (normal : ∀ j, (∑ c, (2*m c*L*(center c+contact c)-(m c+L)*w c)*W c j)=0) :
    form m L projection contact w=
      (∑ c, m c*L*(projection c-center c)^2)+form m L center contact w :=
  centered_controller W departure m projection center contact w L binding normal

end VerificationKernel.Mechanics.Calibration.SourceCoerciveControllerPublic

end

section

namespace VerificationKernel.Mechanics.Calibration.SpatialPortCompositionPublic
open Recovered.SpatialPortComposition

theorem public_border_mean {J : Type*} (s : Finset J) (w b c : J → ℝ)
    (k : ℝ) (hw : ∀ j ∈ s, w j=k+b j) (hc : (∑ j ∈ s, c j)=0) :
    (∑ j ∈ s, w j*c j)=(∑ j ∈ s, b j*c j) :=
  boundary_read s w b c k hw hc

theorem public_full_state {V A : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup A] [Module ℝ A] (M : V →ₗ[ℝ] A) (E : A →ₗ[ℝ] V) (x : V) :
    E (M x)+center M E x=x := reconstruct M E x

theorem public_original_family (plus minus t ep em : ℝ) :
    plus*(t+ep)+minus*(1-t+em)=minus+(plus-minus)*t+plus*ep+minus*em :=
  original_amplitudes plus minus t ep em

end VerificationKernel.Mechanics.Calibration.SpatialPortCompositionPublic

end

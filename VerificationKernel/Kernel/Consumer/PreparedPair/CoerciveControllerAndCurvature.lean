import VerificationKernel.Kernel.Consumer.FiniteTransport
import VerificationKernel.Kernel.Consumer.OriginalSupport
import VerificationKernel.Kernel.Consumer.QuadraticDemand
import VerificationKernel.Kernel.Consumer.QuadraticResponse
import VerificationKernel.Kernel.Consumer.SignedRead
import VerificationKernel.Kernel.Discovery.SpatialRead

/-! Source-coercive controllers and joint controller curvature lower bounds. -/

section

/-! Positive comparison slopes are admitted on a source range, never inferred
for a native map. All controller rows, contacts and common source roles remain.
The finite source matrices and their positive LDL factors have separate receipts. -/
namespace VerificationKernel.Mechanics.Recovered.SourceCoerciveController
open Finset
open JointChordSource

theorem lower_segment {I : Type*} (s : Finset I)
    (change length : I → ℝ) (m : ℝ)
    (lower : ∀ i ∈ s, m*length i≤change i) :
    m*(∑ i ∈ s, length i)≤∑ i ∈ s, change i := by
  simpa only [mul_sum] using (sum_le_sum lower)

theorem joined_identity (t m L r w D V : ℝ) :
    (1-t)*((w+t*V-m*(r+t*D))*(L*(r+t*D)-(w+t*V)))+
      t*((w-(1-t)*V-m*(r-(1-t)*D))*(L*(r-(1-t)*D)-(w-(1-t)*V))) =
      (m+L)*r*w-w^2-m*L*r^2+t*(1-t)*(V-m*D)*(L*D-V) := by ring

theorem joined_bound (t m L r w D V : ℝ) (ht0 : 0≤t) (ht1 : t≤1)
    (left : 0≤(w+t*V-m*(r+t*D))*(L*(r+t*D)-(w+t*V)))
    (right : 0≤(w-(1-t)*V-m*(r-(1-t)*D))*(L*(r-(1-t)*D)-(w-(1-t)*V))) :
    w^2-(m+L)*r*w+m*L*r^2≤t*(1-t)*(V-m*D)*(L*D-V) := by
  have h := add_nonneg (mul_nonneg (by linarith : 0≤1-t) left)
    (mul_nonneg ht0 right)
  rw [joined_identity] at h
  linarith

/-- Only the actual source and its two anchors are requested. -/
theorem source_chord (S : ℝ → ℝ) (m L t x x0 x1 : ℝ)
    (order : m≤L) (ht0 : 0≤t) (ht1 : t≤1)
    (left : ∃ k : ℝ, m≤k ∧ k≤L ∧ S x-S x0=k*(x-x0))
    (right : ∃ k : ℝ, m≤k ∧ k≤L ∧ S x-S x1=k*(x-x1)) :
    (defect t (S x) (S x0) (S x1))^2-
      (m+L)*defect t x x0 x1*defect t (S x) (S x0) (S x1)+
      m*L*(defect t x x0 x1)^2 ≤
        t*(1-t)*((S x1-S x0)-m*(x1-x0))*(L*(x1-x0)-(S x1-S x0)) := by
  have pair (d z : ℝ) (slope : ∃ k : ℝ, m≤k ∧ k≤L ∧ z=k*d) :
      0≤(z-m*d)*(L*d-z) := by
    obtain ⟨k,hm,hL,hz⟩ := slope
    have shifted : ∃ k' : ℝ, 0≤k' ∧ k'≤L-m ∧ z-m*d=k'*d := by
      refine ⟨k-m,by linarith,by linarith,?_⟩
      rw [hz]
      ring
    have hs := (CompleteQuadraticCondition.finite_sector_iff
      d (z-m*d) 0 (L-m) (sub_nonneg.mpr order)).mp (by simpa using shifted)
    convert hs using 1; ring
  have h0 := pair (x-x0) (S x-S x0) left
  have h1 := pair (x-x1) (S x-S x1) right
  apply joined_bound t m L (defect t x x0 x1)
    (defect t (S x) (S x0) (S x1)) (x1-x0) (S x1-S x0) ht0 ht1
  · convert h0 using 1; unfold defect chord; ring
  · convert h1 using 1; unfold defect chord; ring

/-- Native equal outputs need not have equal comparison outputs. -/
theorem native_chord_read (G S E : ℝ → ℝ) (t x x0 x1 : ℝ)
    (source : ∀ a, G a=S a+E a) :
    defect t (G x) (G x0) (G x1)-defect t (E x) (E x0) (E x1)=
      defect t (S x) (S x0) (S x1) := by
  simp only [defect,chord,source]
  ring

/-- A nonzero lower slope removes the old zero-gain free-argument direction. -/
theorem zero_comparison_forces_zero_argument (m L r : ℝ)
    (hm : 0<m) (hL : 0<L) (source : m*L*r^2≤0) : r=0 := by
  have hp : 0<m*L := mul_pos hm hL
  have hsq : r^2≤0 := by
    by_contra hn
    have hpos := mul_pos hp (lt_of_not_ge hn)
    linarith
  exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg r))

noncomputable def form {C : Type*} [Fintype C]
    (m : C → ℝ) (L : ℝ) (projection contact w : C → ℝ) : ℝ :=
  Finset.univ.sum (fun c : C => (w c)^2-(m c+L)*(projection c+contact c)*w c+
    m c*L*(projection c+contact c)^2)

/-- This sum is over complete learned rows, not separate free scalar gains. -/
theorem collective_projection_bound {C : Type*} [Fintype C]
    (m projection contact w budget : C → ℝ) (L t : ℝ)
    (source : ∀ c, (w c)^2-(m c+L)*(projection c+contact c)*w c+
      m c*L*(projection c+contact c)^2≤t*(1-t)*budget c) :
    form m L projection contact w≤t*(1-t)*(∑ c, budget c) := by
  unfold form
  simpa only [mul_sum] using (sum_le_sum (s:=univ) fun c _ => source c)

/-- Reuse the owned full Gram/contact expansion; both cross terms remain. -/
theorem complete_contact_account {C : Type*} [Fintype C]
    (m projection contact w : C → ℝ) (L : ℝ) :
    form m L projection contact w =
      (∑ c, m c*L*(projection c)^2)+
      2*(∑ c, m c*L*projection c*contact c)+
      (∑ c, m c*L*(contact c)^2)-
      (∑ c, (m c+L)*projection c*w c)-
      (∑ c, (m c+L)*contact c*w c)+(∑ c, (w c)^2) := by
  have h := JoinedControllerEnergy.projection_contact_account
    (fun c => m c*L) projection contact
  have expand : form m L projection contact w =
      (∑ c, m c*L*(projection c+contact c)^2)-
      (∑ c, (m c+L)*projection c*w c)-
      (∑ c, (m c+L)*contact c*w c)+(∑ c, (w c)^2) := by
    unfold form
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    ring
  rw [expand,h]

/-- At a constrained center, the complete source form is one ellipsoid.
The balance must hold on the controller image, not independently on each row. -/
theorem centered_account {C : Type*} [Fintype C]
    (m projection center contact w : C → ℝ) (L : ℝ)
    (balance : (∑ c, (2*m c*L*(center c+contact c)-(m c+L)*w c)*
      (projection c-center c))=0) :
    form m L projection contact w=
      (∑ c, m c*L*(projection c-center c)^2)+form m L center contact w := by
  have h : form m L projection contact w=
      (∑ c, m c*L*(projection c-center c)^2)+form m L center contact w+
      (∑ c, (2*m c*L*(center c+contact c)-(m c+L)*w c)*
        (projection c-center c)) := by
    unfold form
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    ring
  rw [balance,add_zero] at h
  exact h

/-- Solve the normal equation on the shared controller coordinates. Do not
require the gradient to vanish in the larger, independently selectable row space. -/
theorem controller_image_balance {C H : Type*} [Fintype C] [Fintype H]
    (W : C → H → ℝ) (gradient : C → ℝ) (departure : H → ℝ)
    (normal : ∀ j, (∑ c, gradient c*W c j)=0) :
    (∑ c, gradient c*(∑ j, W c j*departure j))=0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  calc
    (∑ c, gradient c*(W c j*departure j)) =
        (∑ c, gradient c*W c j)*departure j := by
      rw [sum_mul]
      apply sum_congr rfl
      intro c _
      ring
    _ = 0 := by rw [normal j,zero_mul]

/-- Exact expansion of the admitted controller ellipsoid from a normal
equation in the original16-dimensional shared image. -/
theorem centered_controller {C H : Type*} [Fintype C] [Fintype H]
    (W : C → H → ℝ) (departure : H → ℝ)
    (m projection center contact w : C → ℝ) (L : ℝ)
    (binding : ∀ c, projection c-center c=∑ j, W c j*departure j)
    (normal : ∀ j, (∑ c, (2*m c*L*(center c+contact c)-(m c+L)*w c)*W c j)=0) :
    form m L projection contact w=
      (∑ c, m c*L*(projection c-center c)^2)+form m L center contact w := by
  apply centered_account
  simp_rw [binding]
  exact controller_image_balance W
    (fun c => 2*m c*L*(center c+contact c)-(m c+L)*w c) departure normal

/-- The radius is nonnegative for an admitted source, even though independently
supplied gain/contact assignments can give an empty outer ellipsoid. -/
theorem admitted_centered_budget {C : Type*} [Fintype C]
    (m projection center contact w : C → ℝ) (L budget : ℝ)
    (hm : ∀ c, 0≤m c*L)
    (balance : (∑ c, (2*m c*L*(center c+contact c)-(m c+L)*w c)*
      (projection c-center c))=0)
    (source : form m L projection contact w≤budget) :
    (∑ c, m c*L*(projection c-center c)^2)≤budget-form m L center contact w ∧
      0≤budget-form m L center contact w := by
  have h := centered_account m projection center contact w L balance
  have hn : 0≤∑ c, m c*L*(projection c-center c)^2 :=
    sum_nonneg fun c _ => mul_nonneg (hm c) (sq_nonneg _)
  constructor <;> linarith

end VerificationKernel.Mechanics.Recovered.SourceCoerciveController

end

section

/-! Join a complete concave quadratic consumer to the same source-controller
budgets. Actual residuals, centers, radii, and linear terms remain source-dependent;
no original-domain output sign or independent source attainment is asserted here. -/
namespace VerificationKernel.Mechanics.Recovered.JointControllerCurvature
open Finset
open LinearMap (BilinForm)
noncomputable section

theorem complete_center {I : Type*} (s : Finset I)
    (l k b a d : I → ℝ) (constant : ℝ) :
    constant + s.sum (fun i => l i*(a i+d i)-k i*(a i+d i)^2+b i) =
      (constant + s.sum (fun i => l i*a i-k i*(a i)^2+b i)) +
      s.sum (fun i => (l i-2*k i*a i)*d i) - s.sum (fun i => k i*(d i)^2) := by
  calc
    _ = constant + s.sum (fun i =>
        (l i*a i-k i*(a i)^2+b i)+(l i-2*k i*a i)*d i-k i*(d i)^2) := by
      congr 1
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by simp only [sum_sub_distrib,sum_add_distrib]; ring

/-- Weighted Cauchy on the paid LDL coordinates, with no diagonal replacement
of the original learned metric. -/
theorem weighted_row_bound {I : Type*} (s : Finset I) (r D y : I → ℝ)
    (positive : ∀ i ∈ s, 0<D i) :
    (∑ i ∈ s, r i*y i)^2 ≤
      (∑ i ∈ s, (r i)^2/D i) * ∑ i ∈ s, D i*(y i)^2 := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul s
  · intro i hi
    exact div_nonneg (sq_nonneg _) (le_of_lt (positive i hi))
  · intro i hi
    exact mul_nonneg (le_of_lt (positive i hi)) (sq_nonneg _)
  · intro i hi
    have hd : D i≠0 := ne_of_gt (positive i hi)
    apply le_of_eq
    field_simp

theorem complete_curvature_bound {I : Type*} (s : Finset I)
    (k row gamma : I → ℝ) (energy : ℝ)
    (nonnegative : ∀ i ∈ s, 0≤k i)
    (rows : ∀ i ∈ s, (row i)^2≤gamma i*energy) :
    (∑ i ∈ s, k i*(row i)^2) ≤ (∑ i ∈ s, k i*gamma i)*energy := by
  calc
    _ ≤ ∑ i ∈ s, k i*(gamma i*energy) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (rows i hi) (nonnegative i hi)
    _ = _ := by simp only [← mul_assoc, sum_mul]

theorem joined_budget (h1 h2 B1 B2 : ℝ) (first : h1≤B1) (second : h2≤B2) :
    h1+h2≤B1+B2 := add_le_add first second

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Matrix positivity is established by the complete weighted row factors. -/
theorem shifted_positive (H K M : BilinForm ℝ E) (alpha lam : ℝ)
    (positive : ∀ v : E, v≠0 → 0<H v v)
    (cap : ∀ v : E, K v v≤alpha*H v v)
    (shift : ∀ v : E, M v v=lam*H v v-K v v)
    (strict : alpha<lam) : ∀ v : E, v≠0 → 0<M v v := by
  intro v hv
  have hp := positive v hv
  have hc := cap v
  have hs := shift v
  have gap : 0<(lam-alpha)*H v v := mul_pos (sub_pos.mpr strict) hp
  nlinarith

/-- The signed linear read and the FULL negative curvature complete the same
square. Both directions of the bilinear cross term are retained. -/
theorem joint_factor_identity (H K M : BilinForm ℝ E)
    (ell : E →ₗ[ℝ] ℝ) (v p : E) (C B lam : ℝ)
    (shift : M v v=lam*H v v-K v v)
    (normal : M v p+M p v=ell v) :
    (C+ell v-K v v)-(C-lam*B-M p p) =
      M (v+p) (v+p)+lam*(B-H v v) := by
  have expand : M (v+p) (v+p)=M v v+M v p+M p v+M p p := by
    simp only [map_add, LinearMap.add_apply]
    ring
  rw [expand]
  nlinarith [shift,normal]

/-- Conditional support of the COMPLETE native-priced consumer. Source
residuals and proof parameters may depend on the same actual source. -/
theorem complete_source_lower (H K M : BilinForm ℝ E)
    (ell : E →ₗ[ℝ] ℝ) (v p : E) (actual C B lam : ℝ)
    (source : C+ell v-K v v≤actual)
    (budget : H v v≤B) (price : 0≤lam)
    (nonnegative : 0≤M (v+p) (v+p))
    (shift : M v v=lam*H v v-K v v)
    (normal : M v p+M p v=ell v) :
    C-lam*B-M p p≤actual := by
  have factor := joint_factor_identity H K M ell v p C B lam shift normal
  have slack : 0≤lam*(B-H v v) := mul_nonneg price (sub_nonneg.mpr budget)
  linarith

theorem zero_budget_forces_center (H : BilinForm ℝ E) (v : E)
    (positive : ∀ x : E, x≠0 → 0<H x x) (budget : H v v≤0) : v=0 := by
  by_contra h
  exact (not_lt_of_ge budget) (positive v h)

/-- Uncentered Schur reduction. The gain/contact linear and constant terms
come from the SAME SCG source form, not separately optimized budgets. -/
theorem source_elimination_identity (H K M : BilinForm ℝ E)
    (g b : E →ₗ[ℝ] ℝ) (u p : E) (P0 C beta lam : ℝ)
    (shift : M u u=lam*H u u-K u u)
    (normal : M u p+M p u=g u-lam*b u) :
    (P0+g u-K u u)-(P0+lam*C-lam*beta-M p p) =
      M (u+p) (u+p)+lam*(beta-(H u u-b u+C)) := by
  have expand : M (u+p) (u+p)=M u u+M u p+M p u+M p p := by
    simp only [map_add, LinearMap.add_apply]
    ring
  rw [expand]
  nlinarith [shift,normal]

theorem complete_eliminated_source_lower (H K M : BilinForm ℝ E)
    (g b : E →ₗ[ℝ] ℝ) (u p : E) (actual P0 C beta lam : ℝ)
    (source : P0+g u-K u u≤actual)
    (budget : H u u-b u+C≤beta) (price : 0≤lam)
    (nonnegative : 0≤M (u+p) (u+p))
    (shift : M u u=lam*H u u-K u u)
    (normal : M u p+M p u=g u-lam*b u) :
    P0+lam*C-lam*beta-M p p≤actual := by
  have factor := source_elimination_identity H K M g b u p P0 C beta lam shift normal
  have slack : 0≤lam*(beta-(H u u-b u+C)) := mul_nonneg price (sub_nonneg.mpr budget)
  linarith

end
end VerificationKernel.Mechanics.Recovered.JointControllerCurvature

end

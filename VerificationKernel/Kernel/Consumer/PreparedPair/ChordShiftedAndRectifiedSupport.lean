import VerificationKernel.Kernel.Consumer.PreparedPair.PreparedSupportAndFactorSlack

/-! Chord-shifted departure budgets, prepared normal reads, and rectified co-prepared face supports. -/

section

/-! Full-state source departure budgets reuse the exact chord forcing.
No within-state spatial claim is extended to different source offsets. -/
namespace VerificationKernel.Mechanics.Recovered.ChordShiftedBudget
open Finset JointChordSource

theorem corrected_sector (t z z0 z1 : ℝ) :
    0 ≤ (defect t (max z 0) (max z0 0) (max z1 0)+responseGap t z0 z1)*
      (defect t z z0 z1-
        (defect t (max z 0) (max z0 0) (max z1 0)+responseGap t z0 z1)) := by
  obtain ⟨theta,h0,h1,h⟩ := response_chord t z z0 z1
  have binding : defect t (max z 0) (max z0 0) (max z1 0)+responseGap t z0 z1=
      theta*defect t z z0 z1+0 := by linarith
  simpa only [sub_zero,one_mul] using
    (CompleteQuadraticCondition.finite_sector_iff (defect t z z0 z1)
      (defect t (max z 0) (max z0 0) (max z1 0)+responseGap t z0 z1) 0 1
      (by norm_num)).mp ⟨theta,h0,h1,binding⟩

theorem full_field_budget {I : Type*} (s : Finset I) (r j z : I → ℝ)
    (sector : ∀ i∈s,0≤(r i+j i)*(z i-(r i+j i))) :
    (∑ i∈s,(r i+j i)^2)≤∑ i∈s,(r i+j i)*z i := by
  apply sum_le_sum
  intro i hi
  nlinarith [sector i hi]

theorem shifted_ball {I : Type*} (s : Finset I) (r j z : I → ℝ)
    (firm : (∑ i∈s,(r i+j i)^2)≤∑ i∈s,(r i+j i)*z i) :
    (∑ i∈s,(r i+j i-z i/2)^2)≤(∑ i∈s,(z i)^2)/4 :=
  SharedContrastBudget.diameter_ball s (fun i=>r i+j i) z firm

theorem zero_argument (r j : ℝ) (sector : 0≤(r+j)*(0-(r+j))) : r = -j := by
  nlinarith [sq_nonneg (r+j)]

theorem coordinate_work (x y w j : ℝ) :
    2*y*w-(y-x)^2+2*j*(x+w-2*y)-2*j^2-(y^2-x^2)=
      2*((y+j)*(x+w)-(y+j)^2) := by ring

theorem complete_work {I : Type*} (s : Finset I) (x y w j : I → ℝ) :
    2*(∑ i∈s,y i*w i)-(∑ i∈s,(y i-x i)^2)+
      2*(∑ i∈s,j i*(x i+w i-2*y i))-2*(∑ i∈s,(j i)^2)-
        ((∑ i∈s,(y i)^2)-(∑ i∈s,(x i)^2))=
    2*((∑ i∈s,(y i+j i)*(x i+w i))-(∑ i∈s,(y i+j i)^2)) := by
  have h : (∑ i∈s,(2*y i*w i-(y i-x i)^2+2*j i*(x i+w i-2*y i)-
      2*(j i)^2-((y i)^2-(x i)^2)))=
      ∑ i∈s,2*((y i+j i)*(x i+w i)-(y i+j i)^2) :=
    sum_congr rfl fun i _ => coordinate_work (x i) (y i) (w i) (j i)
  simpa only [sum_sub_distrib,sum_add_distrib,←mul_sum,mul_assoc] using h

theorem four_step_account
    (E0 E1 E2 E3 E4 W0 W1 W2 W3 D0 D1 D2 D3 Q0 Q1 Q2 Q3 G0 G1 G2 G3 : ℝ)
    (h0 : W0-D0+Q0-(E1-E0)=2*G0) (h1 : W1-D1+Q1-(E2-E1)=2*G1)
    (h2 : W2-D2+Q2-(E3-E2)=2*G2) (h3 : W3-D3+Q3-(E4-E3)=2*G3) :
    (W0-D0+Q0+W1-D1+Q1+W2-D2+Q2+W3-D3+Q3)-(E4-E0)=
      2*(G0+G1+G2+G3) := by linarith

theorem four_step_budget
    (E0 E1 E2 E3 E4 W0 W1 W2 W3 D0 D1 D2 D3 Q0 Q1 Q2 Q3 G0 G1 G2 G3 : ℝ)
    (h0 : W0-D0+Q0-(E1-E0)=2*G0) (h1 : W1-D1+Q1-(E2-E1)=2*G1)
    (h2 : W2-D2+Q2-(E3-E2)=2*G2) (h3 : W3-D3+Q3-(E4-E3)=2*G3)
    (g0 : 0≤G0) (g1 : 0≤G1) (g2 : 0≤G2) (g3 : 0≤G3) :
    E4-E0≤W0-D0+Q0+W1-D1+Q1+W2-D2+Q2+W3-D3+Q3 := by
  have h := four_step_account E0 E1 E2 E3 E4 W0 W1 W2 W3 D0 D1 D2 D3
    Q0 Q1 Q2 Q3 G0 G1 G2 G3 h0 h1 h2 h3
  linarith

/-- Keep both bilinear orientations. Symmetry holds for the actual JQ Gram,
but is not needed to establish the exact source shift. -/
theorem complete_quadratic_shift {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : LinearMap.BilinForm ℝ E) (q : E →ₗ[ℝ] ℝ) (a j : E) (C : ℝ) :
    C+q (a-j)-K (a-j) (a-j)=
      (C-q j-K j j)+(q a+K a j+K j a)-K a a := by
  simp only [map_sub,LinearMap.sub_apply]
  ring

theorem offset_changes_departure_contrast :
    (((max ((-1:ℝ)+1/2) 0-max (-1:ℝ) 0)-
      (max ((1:ℝ)+1/2) 0-max (1:ℝ) 0))^2=1/4) ∧
    (((-1:ℝ)-(-1))-((1:ℝ)-1))^2=0 := by norm_num

end VerificationKernel.Mechanics.Recovered.ChordShiftedBudget

end

section

/-! Source applications of the owned spatial and complete quadratic calculus.
The source map includes actual shared contacts and the homogeneous constant.
No source sign, state quotient, native reassociation or future is asserted. -/
namespace VerificationKernel.Mechanics.Recovered.PreparedNormalRead
open LinearMap (BilinForm)
noncomputable section

variable {V W A E F S : Type*}
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable [AddCommGroup A] [Module ℝ A] [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F] [AddCommGroup S] [Module ℝ S]

/-- One actual mean read keeps convolution, normalization and mean contacts
separate, with the same signed read applied to their combined source. -/
theorem actual_mean_read (M : W →ₗ[ℝ] A) (D : W →ₗ[ℝ] W)
    (L : V →ₗ[ℝ] W) (q : A →ₗ[ℝ] ℝ) (x : V)
    (b shift eC eN : W) (eM : A) :
    q (M (D (L x+b+eC)+shift+eN)+eM) =
      ((q.comp M).comp (D.comp L)) x + q (M (D b+shift)) +
      q (M (D eC+eN)+eM) := by
  simp only [LinearMap.comp_apply, map_add]
  ring

/-- Q contains the COMPLETE c-target account, including its homogeneous
constant. Pullback carries its entire quadratic alongside the normal field. -/
theorem source_condition_pullback (Q : BilinForm ℝ E) (N : E →ₗ[ℝ] F)
    (J : BilinForm ℝ F) (delta : ℝ) (R : S →ₗ[ℝ] E) :
    QuadraticReadDemand.read ((4*delta) • Q-QuadraticReadDemand.read J N) R =
      (4*delta) • QuadraticReadDemand.read Q R-
        QuadraticReadDemand.read J (N.comp R) := by
  ext u v
  rfl

/-- Exact source substitution preserves the complete cleared condition. -/
theorem source_condition_value (Q : BilinForm ℝ E) (N : E →ₗ[ℝ] F)
    (J : BilinForm ℝ F) (delta : ℝ) (R : S →ₗ[ℝ] E) (s : S) :
    ((4*delta) • QuadraticReadDemand.read Q R-
      QuadraticReadDemand.read J (N.comp R)) s s =
      4*delta*Q (R s) (R s)-J (N (R s)) (N (R s)) := rfl

end
end VerificationKernel.Mechanics.Recovered.PreparedNormalRead

end

section

/-! Exact face support of the complete co-prepared quadratic. This is a
source-guard application of PCS translation, not a source-state optimizer.
The shifted nonnegative response and all complete source fields are retained. -/
namespace VerificationKernel.Mechanics.Recovered.RectifiedPreparedSupport
open LinearMap (BilinForm)
open Finset
noncomputable section

theorem response_nonnegative (test response : ℝ) (source : response=max test 0) :
    0≤response := ((SourceConstraintTransport.positive_graph test response).mp source).1

theorem shifted_scalar (b ell c a x : ℝ) :
    c+ell*(x-a)+b*(x-a)^2 =
      (c-ell*a+b*a^2)+(ell-2*b*a)*x+b*x^2 := by ring

theorem complementary_account {I : Type*} [Fintype I]
    (B : BilinForm ℝ (I → ℝ)) (g : (I → ℝ) →ₗ[ℝ] ℝ)
    (x z k : I → ℝ) (gamma : ℝ)
    (gradient : ∀ y, B z y+B y z+g y=∑ i : I,k i*y i)
    (complementary : ∑ i : I,k i*z i=0) :
    (gamma+B x x+g x)-(gamma+B z z+g z)=
      B (x-z) (x-z)+∑ i : I,k i*x i := by
  have h := PreparedControllerSupport.quadratic_translation B g x z
  rw [gradient] at h
  have hs : (∑ i : I,k i*(x-z) i)=(∑ i : I,k i*x i)-(∑ i : I,k i*z i) := by
    simp only [Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [hs,complementary,sub_zero] at h
  linarith

/-- The complete source, budget slack and head gap enter once. -/
theorem complete_source_lower {I : Type*} [Fintype I]
    (B : BilinForm ℝ (I → ℝ)) (g : (I → ℝ) →ₗ[ℝ] ℝ)
    (x z k : I → ℝ) (gamma actual lam slack headGap : ℝ)
    (gradient : ∀ y, B z y+B y z+g y=∑ i : I,k i*y i)
    (complementary : ∑ i : I,k i*z i=0)
    (source : ∀ i, 0≤x i) (dual : ∀ i, 0≤k i)
    (quad : 0≤B (x-z) (x-z)) (price : 0≤lam)
    (budget : 0≤slack) (head : 0≤headGap)
    (account : actual=gamma+B x x+g x+lam*slack+headGap) :
    gamma+B z z+g z≤actual := by
  have h := complementary_account B g x z k gamma gradient complementary
  have hk : 0≤∑ i : I,k i*x i := sum_nonneg fun i _ => mul_nonneg (dual i) (source i)
  have hl := mul_nonneg price budget
  linarith

/-- Exact PCS refund. It does not imply source attainability of z. -/
theorem source_face_refund {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : BilinForm ℝ E) (g : E →ₗ[ℝ] ℝ) (z p : E) (gamma : ℝ)
    (normal : B z p+B p z=g z) :
    (gamma+B z z+g z)-(gamma-B p p)=B (z+p) (z+p) :=
  PreparedControllerSupport.old_support_refund B g z p gamma normal

/-- Origin, edge1, edge2 failing forces the first interior coordinate. -/
theorem interior_first (b d e g h : ℝ) (hb : 0<b) (hd : 0<d)
    (det : 0<b*d-e^2)
    (no0 : ¬(0≤g ∧ 0≤h))
    (no1 : ¬(g≤0 ∧ 0≤b*h-e*g))
    (no2 : ¬(h≤0 ∧ 0≤d*g-e*h)) : d*g-e*h≤0 := by
  by_contra hn
  have hm1 : 0<d*g-e*h := lt_of_not_ge hn
  have hh : 0<h := lt_of_not_ge fun h0 => no2 ⟨h0,le_of_lt hm1⟩
  have hg : g<0 := lt_of_not_ge fun g0 => no0 ⟨g0,le_of_lt hh⟩
  have hm2 : b*h-e*g<0 := lt_of_not_ge fun h0 => no1 ⟨le_of_lt hg,h0⟩
  have he : e<0 := by
    by_contra he0
    have he' : 0≤e := le_of_not_gt he0
    nlinarith [mul_neg_of_pos_of_neg hd hg,mul_nonneg he' (le_of_lt hh)]
  have left1 := mul_pos hb hm1
  have left2 := mul_pos_of_neg_of_neg he hm2
  have right := mul_neg_of_pos_of_neg det hg
  nlinarith

/-- Exact four-face coverage; no optimizer or outcome-based nomination. -/
theorem face_cover (b d e g h : ℝ) (hb : 0<b) (hd : 0<d)
    (det : 0<b*d-e^2) :
    (0≤g ∧ 0≤h) ∨ (g≤0 ∧ 0≤b*h-e*g) ∨
    (h≤0 ∧ 0≤d*g-e*h) ∨ (0≤e*h-d*g ∧ 0≤e*g-b*h) := by
  by_cases h0 : 0≤g ∧ 0≤h
  · exact Or.inl h0
  by_cases h1 : g≤0 ∧ 0≤b*h-e*g
  · exact Or.inr (Or.inl h1)
  by_cases h2 : h≤0 ∧ 0≤d*g-e*h
  · exact Or.inr (Or.inr (Or.inl h2))
  have first := interior_first b d e g h hb hd det h0 h1 h2
  have ds : 0<d*b-e^2 := by nlinarith
  have ns : ¬(0≤h ∧ 0≤g) := fun t => h0 ⟨t.2,t.1⟩
  have second := interior_first d b e h g hd hb ds ns h2 h1
  exact Or.inr (Or.inr (Or.inr ⟨by linarith,by linarith⟩))

theorem edge_kkt (b e g h : ℝ) (hb : 0<b) (hg : g≤0)
    (other : 0≤b*h-e*g) :
    0≤ -g/(2*b) ∧ 2*b*(-g/(2*b))+g=0 ∧ 0≤h+2*e*(-g/(2*b)) := by
  have hb0 : b≠0 := ne_of_gt hb
  have hz : 0≤ -g/(2*b) := div_nonneg (neg_nonneg.mpr hg) (by linarith)
  have heq : 2*b*(-g/(2*b))+g=0 := by field_simp; ring
  have second : h+2*e*(-g/(2*b))=(b*h-e*g)/b := by field_simp; ring
  exact ⟨hz,heq,second ▸ div_nonneg other (le_of_lt hb)⟩

theorem interior_kkt (b d e g h : ℝ) (det : 0<b*d-e^2)
    (first : 0≤e*h-d*g) (second : 0≤e*g-b*h) :
    0≤(e*h-d*g)/(2*(b*d-e^2)) ∧
    0≤(e*g-b*h)/(2*(b*d-e^2)) ∧
    2*b*((e*h-d*g)/(2*(b*d-e^2)))+
      2*e*((e*g-b*h)/(2*(b*d-e^2)))+g=0 ∧
    2*e*((e*h-d*g)/(2*(b*d-e^2)))+
      2*d*((e*g-b*h)/(2*(b*d-e^2)))+h=0 := by
  have hD : 2 * (b * d - e ^ 2) ≠ 0 := ne_of_gt (by linarith)
  exact ⟨div_nonneg first (by linarith), div_nonneg second (by linarith),
    (mul_eq_zero.mp (by simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hD]; ring)).resolve_right hD,
    (mul_eq_zero.mp (by simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hD]; ring)).resolve_right hD⟩

end
end VerificationKernel.Mechanics.Recovered.RectifiedPreparedSupport

end

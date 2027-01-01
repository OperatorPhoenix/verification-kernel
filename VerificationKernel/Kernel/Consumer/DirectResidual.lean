import VerificationKernel.Kernel.Consumer.FiniteTransport
import VerificationKernel.Kernel.Consumer.PreparedPair
import VerificationKernel.Kernel.Discovery.InternalCommunication

/-!
# Direct Residual

Distinguish the complete actual source residual from independent local approximations.
-/

section

/-! A common original coordinate across a spatial proposal and its consumer.
The calculation supplies the source contacts and interval inclusions. -/
namespace VerificationKernel.Mechanics.Recovered.CausalSecantCover
open JointChordSource

theorem two_secants (t a b f₀ f f₁ k₀ k₁ : ℝ)
    (left : f-f₀=k₀*(chord t a b-a))
    (right : f₁-f=k₁*(b-chord t a b)) :
    f-chord t f₀ f₁=t*(1-t)*(k₀-k₁)*(b-a) := by
  change f-((1-t)*f₀+t*f₁)=_
  unfold chord at left right
  linear_combination (1-t)*left-t*right

theorem moving_product (t p₀ p₁ g₀ g₁ eP eG pStar gStar : ℝ) :
    (chord t p₀ p₁+eP)*(chord t g₀ g₁+eG)-chord t (p₀*g₀) (p₁*g₁)=
    gStar*eP+pStar*eG+
      ((chord t g₀ g₁-gStar)*eP+(chord t p₀ p₁-pStar)*eG+eP*eG-
        t*(1-t)*(p₁-p₀)*(g₁-g₀)) := by
  have shared := product_chord t (chord t p₀ p₁ + eP) p₀ p₁ (chord t g₀ g₁ + eG) g₀ g₁
  unfold defect at shared
  linear_combination shared

theorem rectified_chord (t a b error D : ℝ) :
    max (chord t a b+error) 0-chord t (max a 0) (max b 0)-D*error =
    (max (chord t a b+error) 0-D*(chord t a b+error))-
    chord t (max a 0-D*a) (max b 0-D*b) := by unfold chord; ring

/-- Both endpoint inequalities and the full residual radius imply the
complete condition at every original on this cell. -/
theorem complete_cell (t a b error radius target : ℝ)
    (lo : 0≤t) (hi : t≤1) (contact : -radius≤error)
    (left : target≤a-radius) (right : target≤b-radius) :
    target≤chord t a b+error := by
  have h₀ := mul_nonneg (show 0≤1-t by linarith) (sub_nonneg.mpr left)
  have h₁ := mul_nonneg lo (sub_nonneg.mpr right)
  unfold chord
  linarith

end VerificationKernel.Mechanics.Recovered.CausalSecantCover

end

section

/-! Consequences of same-original exclusion of rectified controller writes.
The source certificate supplies the guard disjunction on a complete cover. -/
namespace VerificationKernel.Mechanics.Recovered.ExclusiveControllerWrites
noncomputable section

theorem exclusive_of_test_guards (u v : ℝ) (guards : u≤0 ∨ v≤0) :
    max u 0*max v 0=0 := by
  rcases guards with h | h
  · rw [max_eq_right h,zero_mul]
  · rw [max_eq_right h,mul_zero]

theorem signed_parts (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (exclusive : a*b=0) :
    max (a-b) 0=a ∧ max (-(a-b)) 0=b := by
  rcases mul_eq_zero.mp exclusive with h | h
  · subst a
    simp [max_eq_left hb,max_eq_right (neg_nonpos.mpr hb)]
  · subst b
    simp [max_eq_left ha,max_eq_right (neg_nonpos.mpr ha)]

theorem causal_refusal (a b : ℝ) (exclusive : a*b=0) (active : 0<a) : b=0 :=
  (mul_eq_zero.mp exclusive).resolve_left (ne_of_gt active)

/-- The third write can be skipped on either earlier active branch. -/
theorem third_availability (a b c : ℝ) (ac : a*c=0) (bc : b*c=0) :
    (0<a ∨ 0<b) → c=0 := fun h => h.elim (causal_refusal a c ac) (causal_refusal b c bc)

def halfLower (b g : ℝ) : ℝ := -((min g 0)^2)/(4*b)

theorem half_lower (b g x : ℝ) (hb : 0<b) (hx : 0≤x) :
    halfLower b g≤b*x^2+g*x := by
  unfold halfLower
  rcases le_total 0 g with hg | hg
  · rw [min_eq_right hg]
    simpa using add_nonneg (mul_nonneg (le_of_lt hb) (sq_nonneg x)) (mul_nonneg hg hx)
  · rw [min_eq_left hg]
    apply (div_le_iff₀ (show 0<4*b by linarith)).mpr
    nlinarith [sq_nonneg (2*b*x+g)]

/-- The cross term drops on the actual response axes after the reference
shift has already entered gamma and the linear coefficients. -/
theorem axes_lower (gamma b e d g h x y : ℝ) (hb : 0<b) (hd : 0<d)
    (hx : 0≤x) (hy : 0≤y) (exclusive : x*y=0) :
    gamma+min (halfLower b g) (halfLower d h) ≤
      gamma+b*x^2+2*e*x*y+d*y^2+g*x+h*y := by
  rcases mul_eq_zero.mp exclusive with h₀ | h₀
  · subst x
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,
      zero_mul,add_zero]
    linarith [half_lower d h y hd hy, min_le_right (halfLower b g) (halfLower d h)]
  · subst y
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,
      zero_mul,add_zero]
    linarith [half_lower b g x hb hx, min_le_left (halfLower b g) (halfLower d h)]

end
end VerificationKernel.Mechanics.Recovered.ExclusiveControllerWrites

end

section

/-! A signed argument read can replace a whole bank of private rectifier prices. -/
namespace VerificationKernel.Mechanics.Recovered.JointRectifierRead
open JointChordSource Finset

theorem inactive_upper (t a b e : ℝ) (ht : 0≤t) (hu : t≤1) :
    max (chord t a b+e) 0 - chord t (max a 0) (max b 0) ≤ max e 0 := by
  have h := JointChordSource.response_gap_nonnegative t a b ht hu
  unfold responseGap at h
  have step : max (chord t a b+e) 0 ≤ max (chord t a b) 0 + max e 0 := by
    apply max_le
    · exact add_le_add (le_max_left _ _) (le_max_left _ _)
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  linarith

theorem active_upper (t a b e : ℝ) (ht : 0≤t) (hu : t≤1) :
    max (chord t a b+e) 0 - chord t (max a 0) (max b 0) - e ≤ max (-e) 0 := by
  have parts : max e 0 - max (-e) 0 = e := posPart_sub_negPart e
  linarith only [inactive_upper t a b e ht hu, parts]

theorem weighted_majorant {w m l x u : ℝ}
    (hm : 0≤m) (hw : m≤w) (lx : l≤x) (xu : x≤u) :
    w * max 0 x ≤ m*x + max (-m*l) ((w-m)*u) := by
  rcases le_total 0 x with hp|hn
  · rw [max_eq_right hp]
    have a := mul_le_mul_of_nonneg_left xu (sub_nonneg.mpr hw)
    have b := le_max_right (-m*l) ((w-m)*u)
    linarith
  · rw [max_eq_left hn,mul_zero]
    have a := mul_le_mul_of_nonneg_left lx hm
    have b := le_max_left (-m*l) ((w-m)*u)
    linarith

theorem joint_bank {I : Type*} (s : Finset I) (w m l x u : I → ℝ) (joint : ℝ)
    (coef : ∀ i∈s, 0≤m i ∧ m i≤w i) (range : ∀ i∈s, l i≤x i ∧ x i≤u i)
    (paid : ∑ i∈s, m i*x i ≤ joint) :
    ∑ i∈s, w i*max 0 (x i) ≤ joint + ∑ i∈s, max (-m i*l i) ((w i-m i)*u i) := by
  calc
    _ ≤ ∑ i∈s, (m i*x i + max (-m i*l i) ((w i-m i)*u i)) := by
      exact sum_le_sum fun i hi => weighted_majorant (coef i hi).1 (coef i hi).2
        (range i hi).1 (range i hi).2
    _ = _ + _ := sum_add_distrib
    _ ≤ _ := add_le_add paid le_rfl

end VerificationKernel.Mechanics.Recovered.JointRectifierRead

end

section

namespace VerificationKernel.Mechanics.Recovered.LocalSecantPrice

theorem local_price (m M k : ℝ) (lo : m≤k) (hi : k≤M) :
    |k-(m+M)/2|≤(M-m)/2 := by
  rw [abs_le]
  constructor <;> linarith

theorem actual_gain_product (barG barP starG starP eG eP cov : ℝ) :
    (barG-starG)*eP+(barP-starP)*eG+eP*eG-cov =
    (barG+eG-starG)*eP+(barP-starP)*eG-cov := by ring

/-- Intersect two read warranties on the same actual observation after
rebinding the different comparison constructions. -/
theorem same_source_bounds (a l h l' h' : ℝ)
    (first : l≤a ∧ a≤h) (second : l'≤a ∧ a≤h') :
    max l l'≤a ∧ a≤min h h' := ⟨max_le first.1 second.1,le_min first.2 second.2⟩

end VerificationKernel.Mechanics.Recovered.LocalSecantPrice

end

section

/-! Price the local adjoint residual on its own actual source departure. -/
namespace VerificationKernel.Mechanics.Recovered.DirectSourceResidual
open Finset

theorem complete_account {E : Type*} [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (state fresh : ℕ → E) (op : ℕ → E →ₗ[ℝ] E)
    (read : ℕ → E →ₗ[ℝ] ℝ)
    (source : ∀ i<n, state (i+1)=op i (state i)+fresh i) :
    read n (state n)=read 0 (state 0)+
      ∑ i∈range n, (read (i+1) (fresh i)+
        ((read (i+1)).comp (op i)-read i) (state i)) := by
  apply JoinedControllerPullback.telescope (fun i=>read i (state i))
  intro i hi
  rw [source i hi,map_add,LinearMap.sub_apply,LinearMap.comp_apply]
  ring

end VerificationKernel.Mechanics.Recovered.DirectSourceResidual

end

section

/-! A new source consumer can reuse retained comparison hulls after separating
the old radius from the reference chord. Both prices concern the same wire. -/
namespace VerificationKernel.Mechanics.Recovered.RetainedGuardRead

theorem replace_price {L U r a b x lo hi e : ℝ}
    (storedLow : L ≤ a-r) (storedHigh : b+r ≤ U)
    (reference : a ≤ x ∧ x ≤ b) (signed : lo ≤ e ∧ e ≤ hi) :
    L+r+lo ≤ x+e ∧ x+e ≤ U-r+hi := by
  rcases reference with ⟨h₁,h₂⟩
  rcases signed with ⟨h₃,h₄⟩
  constructor <;> linarith

/-- Either sign can be settled without recovering the discarded chord endpoints. -/
theorem guard_signs {L U r a b x lo hi e : ℝ}
    (storedLow : L ≤ a-r) (storedHigh : b+r ≤ U)
    (reference : a ≤ x ∧ x ≤ b) (signed : lo ≤ e ∧ e ≤ hi) :
    (0 < L+r+lo → 0 < x+e) ∧ (U-r+hi ≤ 0 → max (x+e) 0 = 0) := by
  obtain ⟨low,high⟩ := replace_price storedLow storedHigh reference signed
  exact ⟨fun h => h.trans_le low,fun h => max_eq_right (high.trans h)⟩

end VerificationKernel.Mechanics.Recovered.RetainedGuardRead

end

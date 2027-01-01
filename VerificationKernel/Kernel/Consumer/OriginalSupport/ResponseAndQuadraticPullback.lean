import VerificationKernel.Kernel.Algebra.Extrema
import VerificationKernel.Kernel.Consumer.QuadraticResponse
import VerificationKernel.Kernel.Decisions.Grain

/-! Independent response ceilings, joint source support, and quadratic native pullback lower bounds. -/

section

/-! Endpoint interpolation bounds an entire affine replacement class.
The intervals and complete signed consumer are fixed; source-conditioned
or joint nonlinear replacements are not in this class. -/
namespace VerificationKernel.Mechanics.Recovered.IndependentResponseCeiling
open Finset

theorem affine_chord_ceiling (m b l u a fl fu : ℝ)
    (lu : l<u) (la : l≤a) (au : a≤u)
    (left : m*l+b≤fl) (right : m*u+b≤fu) :
    m*a+b ≤ ((u-a)*fl+(a-l)*fu)/(u-l) := by
  have hd : 0<u-l := sub_pos.mpr lu
  apply (le_div_iff₀ hd).mpr
  have hleft := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr au)
  have hright := mul_le_mul_of_nonneg_left right (sub_nonneg.mpr la)
  have he : (m*a+b)*(u-l)=(u-a)*(m*l+b)+(a-l)*(m*u+b) := by ring
  rw [he]
  exact add_le_add hleft hright

noncomputable def ceiling (q l u a : ℝ) : ℝ :=
  if 0≤q then q*max a 0 else q*u*(a-l)/(u-l)

theorem negative_relu_ceiling (m b q l u a : ℝ)
    (hl : l<0) (hu : 0<u) (la : l≤a) (au : a≤u)
    (valid : ∀ z, l≤z → z≤u → m*z+b≤q*max z 0) :
    m*a+b ≤ q*u*(a-l)/(u-l) := by
  have lu : l<u := lt_trans hl hu
  have left := valid l (le_refl _) (le_of_lt lu)
  have right := valid u (le_of_lt lu) (le_refl _)
  rw [max_eq_right (le_of_lt hl)] at left
  rw [max_eq_left (le_of_lt hu)] at right
  have hc := affine_chord_ceiling m b l u a 0 (q*u) lu la au (by simpa using left) right
  convert hc using 1; ring

theorem signed_relu_ceiling (m b q l u a : ℝ)
    (hl : l<0) (hu : 0<u) (la : l≤a) (au : a≤u)
    (valid : ∀ z, l≤z → z≤u → m*z+b≤q*max z 0) :
    m*a+b ≤ ceiling q l u a := by
  unfold ceiling
  split_ifs with hq
  · exact valid a la au
  · exact negative_relu_ceiling m b q l u a hl hu la au valid

theorem pointwise_ceiling_attained (q l u a : ℝ)
    (hl : l<0) (hu : 0<u) :
    ∃ m b : ℝ, (∀ z, l≤z → z≤u → m*z+b≤q*max z 0) ∧
      m*a+b=ceiling q l u a := by
  by_cases hq : 0≤q
  · by_cases ha : 0≤a
    · exact ⟨q, 0, fun z _ _ => by simpa using mul_le_mul_of_nonneg_left (le_max_left z 0) hq,
        by simp [ceiling, hq, max_eq_left ha]⟩
    · exact ⟨0, 0, fun z _ _ => by simpa using mul_nonneg hq (le_max_right z 0),
        by simp [ceiling, hq, max_eq_right (le_of_lt (lt_of_not_ge ha))]⟩
  · have hd : u-l≠0 := ne_of_gt (by linarith)
    have formula (z : ℝ) : (q*u/(u-l))*z+(-q*u*l/(u-l))=q*(u*(z-l)/(u-l)) := by
      field_simp; ring
    refine ⟨q*u/(u-l), -q*u*l/(u-l), fun z hz₁ hz₂ => ?_, ?_⟩
    · rw [formula]
      exact mul_le_mul_of_nonpos_left
        (NativeContactCertificate.positive_chord z l u hl hu hz₁ hz₂)
        (le_of_lt (lt_of_not_ge hq))
    · rw [formula]; simp only [ceiling, if_neg hq]; ring

theorem complete_class_ceiling {I : Type*} [Fintype I]
    (m b q l u a : I → ℝ) (constant : ℝ)
    (hl : ∀ i, l i<0) (hu : ∀ i, 0<u i)
    (la : ∀ i, l i≤a i) (au : ∀ i, a i≤u i)
    (valid : ∀ i z, l i≤z → z≤u i → m i*z+b i≤q i*max z 0) :
    constant + Finset.univ.sum (fun i : I => m i * a i + b i) ≤
      constant + Finset.univ.sum (fun i : I => ceiling (q i) (l i) (u i) (a i)) := by
  exact add_le_add (le_refl constant) (sum_le_sum fun i _ =>
    signed_relu_ceiling (m i) (b i) (q i) (l i) (u i) (a i)
      (hl i) (hu i) (la i) (au i) (valid i))

/-- One admitted original refutes a proposed uniform proof through this lower
program; it does not refute the actual source's target inequality. -/
theorem rules_out_uniform_lower {X : Type*} (admitted : X → Prop)
    (program : X → ℝ) (x0 : X) (bound target : ℝ)
    (hx : admitted x0) (ceilingAt : program x0≤bound) (failure : bound<target) :
    ¬ (∀ x, admitted x → target≤program x) := by
  intro uniform
  have h := uniform x0 hx
  linarith

end VerificationKernel.Mechanics.Recovered.IndependentResponseCeiling

end

section

/-! Source-specific applications of owned exact support. No optimizer,
source attainment, native monotonicity, or whole-original cover is assumed. -/
namespace VerificationKernel.Mechanics.Recovered.JointSourceSupport
open Finset Matrix

/-- Finite slope, rather than a derivative of the native primitive. -/
theorem centered_strip (v d k L r : ℝ) (hk : 0 ≤ k) (hkL : k ≤ L)
    (hd : |d| ≤ r) (hv : v=k*d) : |v-L*d/2| ≤ L*r/2 := by
  have hL : 0 ≤ L := le_trans hk hkL
  have ha : |k-L/2| ≤ L/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hprod := mul_le_mul ha hd (abs_nonneg d) (by positivity : 0 ≤ L/2)
  calc |v-L*d/2| = |(k-L/2)*d| := by rw [hv]; congr 1; ring
    _ = |k-L/2| * |d| := abs_mul _ _
    _ ≤ (L/2)*r := hprod
    _ = L*r/2 := by ring

/-- The exact comparison strip plus the separately retained native residual. -/
theorem native_strip (g s x m L r el eh e : ℝ)
    (source : g=s+e) (nativeLower : el ≤ e) (nativeUpper : e ≤ eh)
    (comparison : |s-L*(x-m)/2| ≤ L*r/2) :
    -L*r/2+el ≤ g-L*(x-m)/2 ∧ g-L*(x-m)/2 ≤ L*r/2+eh := by
  have h := abs_le.mp comparison
  constructor <;> linarith

/-- These four sides preserve one shared product and its own contact. -/
theorem native_product_rectangle (p g m a b l h e E : ℝ)
    (pa : a ≤ p) (pb : p ≤ b) (gl : l ≤ g) (gh : g ≤ h)
    (source : m=p*g+e) (el : -E ≤ e) (eh : e ≤ E) :
    l*p+a*g-m ≤ a*l+E ∧ h*p+b*g-m ≤ b*h+E ∧
      m-h*p-a*g ≤ -a*h+E ∧ m-l*p-b*g ≤ -b*l+E := by
  have h1 := mul_nonneg (sub_nonneg.mpr pa) (sub_nonneg.mpr gl)
  have h2 := mul_nonneg (sub_nonneg.mpr pb) (sub_nonneg.mpr gh)
  have h3 := mul_nonneg (sub_nonneg.mpr pa) (sub_nonneg.mpr gh)
  have h4 := mul_nonneg (sub_nonneg.mpr pb) (sub_nonneg.mpr gl)
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem outward_row (lhs b b' : ℝ) (source : lhs ≤ b) (rounding : b ≤ b') :
    lhs ≤ b' := le_trans source rounding

/-- Direct use of the owned priced-row theorem. The residual is NOT set to0. -/
theorem complete_source_lower {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (c l u x : J → ℝ) (lambda b : I → ℝ) (d : ℝ)
    (prices : ∀ i, 0 ≤ lambda i)
    (sourceRows : ∀ i, (A *ᵥ x) i ≤ b i)
    (sourceBox : ∀ j, l j ≤ x j ∧ x j ≤ u j) :
    d+pricedBound A c (fun i => -lambda i) (fun _ => 0) b l u ≤ d+c ⬝ᵥ x := by
  have hb : pricedBound A c (fun i => -lambda i) (fun _ => 0) b l u ≤ c ⬝ᵥ x := by
    apply priced_weak_duality
    · intro i hi
      have hp := prices i
      linarith
    · intro i _
      exact sourceRows i
    · intro j _
      exact (sourceBox j).1
    · intro j _
      exact (sourceBox j).2
  linarith

/-- A useful sign needs the certified bound, not the mere existence of prices. -/
theorem complete_source_sign {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (c l u x : J → ℝ) (lambda b : I → ℝ) (d : ℝ)
    (prices : ∀ i, 0 ≤ lambda i)
    (sourceRows : ∀ i, (A *ᵥ x) i ≤ b i)
    (sourceBox : ∀ j, l j ≤ x j ∧ x j ≤ u j)
    (certificate : 0 ≤ d+pricedBound A c (fun i => -lambda i) (fun _ => 0) b l u) :
    0 ≤ d+c ⬝ᵥ x :=
  le_trans certificate (complete_source_lower A c l u x lambda b d prices sourceRows sourceBox)

end VerificationKernel.Mechanics.Recovered.JointSourceSupport

end

section

/-! Explicit native-contact factors for a complete signed concave quadratic
read. Box optimality is not native attainment or source-family support. -/
namespace VerificationKernel.Mechanics.Recovered.QuadraticNativePullback
open Finset

noncomputable def form (l k b a : ℝ) : ℝ := l*a-k*a^2+b
noncomputable def lower (l k b a E : ℝ) : ℝ :=
  form l k b a-k*E^2-E*|l-2*k*a|

theorem contact_gap (l k b a e E : ℝ) :
    form l k b (a+e)-lower l k b a E =
      ((l-2*k*a)*e+|l-2*k*a| * E)+k*(E^2-e^2) := by
  dsimp [form,lower]
  ring

theorem contact_lower (l k b a e E : ℝ) (hk : 0≤k) (he : |e|≤E) :
    lower l k b a E≤form l k b (a+e) := by
  have linear := NativeContactCertificate.signed_contact_lower (l-2*k*a) e E he
  have square := NativeContactCertificate.contact_bound_product e E
    (abs_le.mp he).1 (abs_le.mp he).2
  have weighted := mul_nonneg hk square
  have account := contact_gap l k b a e E
  linarith

/-- An attaining contact exists in the interval, not necessarily in the source. -/
theorem interval_attainment (l k b a E : ℝ) (hE : 0≤E) :
    ∃ e : ℝ, |e|≤E ∧ form l k b (a+e)=lower l k b a E := by
  by_cases hp : 0≤l-2*k*a
  · refine ⟨-E, by simp [abs_of_nonneg hE], ?_⟩
    unfold lower form; rw [abs_of_nonneg hp]; ring
  · refine ⟨E, by simp [abs_of_nonneg hE], ?_⟩
    unfold lower form; rw [abs_of_nonpos (le_of_lt (lt_of_not_ge hp))]; ring

theorem positive_price_factor (l k a e E : ℝ) (hp : 0≤l-2*k*a) :
    (l-2*k*a)*e+|l-2*k*a| * E=(l-2*k*a)*(E+e) := by
  rw [abs_of_nonneg hp]
  ring

theorem negative_price_factor (l k a e E : ℝ) (hp : l-2*k*a≤0) :
    (l-2*k*a)*e+|l-2*k*a| * E=(-(l-2*k*a))*(E-e) := by
  rw [abs_of_nonpos hp]
  ring

theorem complete_contact_gap {I : Type*} [Fintype I]
    (l k b a e E : I → ℝ) (constant : ℝ) :
    (constant+∑ i, form (l i) (k i) (b i) (a i+e i))-
      (constant+∑ i, lower (l i) (k i) (b i) (a i) (E i)) =
    univ.sum (fun i : I => ((l i-2*k i*a i)*e i+|l i-2*k i*a i| * E i)+k i*((E i)^2-(e i)^2)) := by
  have h := sum_congr (s₁:=univ) rfl fun (i : I) _ =>
    contact_gap (l i) (k i) (b i) (a i) (e i) (E i)
  rw [sum_sub_distrib] at h
  linarith

/-- Every term uses its actual predecessor and its own admitted contact. -/
theorem complete_native_lower {I : Type*} [Fintype I]
    (l k b a e E : I → ℝ) (constant actual : ℝ)
    (hk : ∀ i, 0≤k i) (he : ∀ i, |e i|≤E i)
    (head : constant+(∑ i, form (l i) (k i) (b i) (a i+e i))≤actual) :
    constant+(∑ i, lower (l i) (k i) (b i) (a i) (E i))≤actual := by
  have h := sum_le_sum (s:=univ) fun i _ =>
    contact_lower (l i) (k i) (b i) (a i) (e i) (E i) (hk i) (he i)
  linarith

/-- This exact minimum, rather than an independent gradient bound, preserves
the concavity needed by the complete decision chart. -/
theorem endpoint_min (l k b a E : ℝ) (hE : 0≤E) :
    lower l k b a E=min (form l k b (a-E)) (form l k b (a+E)) := by
  by_cases hp : 0≤l-2*k*a
  · have h := mul_nonneg hE hp
    rw [min_eq_left (by dsimp [form]; nlinarith : form l k b (a-E)≤form l k b (a+E))]
    dsimp [lower, form]; rw [abs_of_nonneg hp]; ring
  · have hn : l-2*k*a≤0 := le_of_lt (lt_of_not_ge hp)
    have h := mul_nonpos_of_nonneg_of_nonpos hE hn
    rw [min_eq_right (by dsimp [form]; nlinarith : form l k b (a+E)≤form l k b (a-E))]
    dsimp [lower, form]; rw [abs_of_nonpos hn]; ring

theorem radius_antitone (l k b a E F : ℝ) (hk : 0≤k) (hE : 0≤E) (hEF : E≤F) :
    lower l k b a F≤lower l k b a E := by
  obtain ⟨e,he,attains⟩ := interval_attainment l k b a E hE
  have h := contact_lower l k b a e F hk (he.trans hEF)
  rwa [attains] at h

/-- Reuse the owned quadratic chord identity without adding new native interpolation. -/
theorem lower_chord (l k b a0 a1 E0 E1 t : ℝ) (hk : 0≤k)
    (hE0 : 0≤E0) (hE1 : 0≤E1) (ht0 : 0≤t) (ht1 : t≤1) :
    (1-t)*lower l k b a0 E0+t*lower l k b a1 E1 ≤
      lower l k b ((1-t)*a0+t*a1) ((1-t)*E0+t*E1) := by
  have ht : 0≤1-t := by linarith
  have hf (x y : ℝ) : (1-t)*form l k b x+t*form l k b y≤form l k b ((1-t)*x+t*y) := by
    have h := JointResponseQuadratic.source_chord_account l k b x y t 0
    have pos := mul_nonneg (mul_nonneg (mul_nonneg hk ht0) ht) (sq_nonneg (y-x))
    dsimp [form]; nlinarith
  have hm0 := endpoint_min l k b a0 E0 hE0
  have hm1 := endpoint_min l k b a1 E1 hE1
  rw [endpoint_min l k b _ _ (add_nonneg (mul_nonneg ht hE0) (mul_nonneg ht0 hE1))]
  refine le_min ?_ ?_
  · have h := (add_le_add (mul_le_mul_of_nonneg_left (hm0 ▸ min_le_left _ _) ht)
      (mul_le_mul_of_nonneg_left (hm1 ▸ min_le_left _ _) ht0)).trans (hf (a0-E0) (a1-E1))
    convert h using 1; congr 1; ring
  · have h := (add_le_add (mul_le_mul_of_nonneg_left (hm0 ▸ min_le_right _ _) ht)
      (mul_le_mul_of_nonneg_left (hm1 ▸ min_le_right _ _) ht0)).trans (hf (a0+E0) (a1+E1))
    convert h using 1; congr 1; ring

/-- A convex source-dependent radius also preserves the supported chord. -/
theorem lower_chord_radius (l k b a0 a1 E0 E1 E t : ℝ) (hk : 0≤k)
    (hE0 : 0≤E0) (hE1 : 0≤E1) (hE : 0≤E)
    (ht0 : 0≤t) (ht1 : t≤1) (radius : E≤(1-t)*E0+t*E1) :
    (1-t)*lower l k b a0 E0+t*lower l k b a1 E1 ≤
      lower l k b ((1-t)*a0+t*a1) E := by
  exact (lower_chord l k b a0 a1 E0 E1 t hk hE0 hE1 ht0 ht1).trans
    (radius_antitone l k b _ E _ hk hE radius)

/-- Each complete directed observation has a convex safe feature set, provided
its precursor is affine and its nonnegative native radius is convex. -/
theorem complete_safe_chord {I : Type*} [Fintype I]
    (l k b a0 a1 E0 E1 E : I → ℝ) (c t target : ℝ)
    (hk : ∀ i, 0≤k i) (hE0 : ∀ i, 0≤E0 i) (hE1 : ∀ i, 0≤E1 i)
    (hE : ∀ i, 0≤E i) (ht0 : 0≤t) (ht1 : t≤1)
    (radius : ∀ i, E i≤(1-t)*E0 i+t*E1 i)
    (left : target≤c+∑ i, lower (l i) (k i) (b i) (a0 i) (E0 i))
    (right : target≤c+∑ i, lower (l i) (k i) (b i) (a1 i) (E1 i)) :
    target≤c+∑ i, lower (l i) (k i) (b i) ((1-t)*a0 i+t*a1 i) (E i) := by
  have h := sum_le_sum (s:=univ) fun i _ =>
    lower_chord_radius (l i) (k i) (b i) (a0 i) (a1 i) (E0 i) (E1 i) (E i) t
      (hk i) (hE0 i) (hE1 i) (hE i) ht0 ht1 (radius i)
  simp only [sum_add_distrib,← mul_sum] at h
  have hleft := mul_le_mul_of_nonneg_left left (by linarith : 0≤1-t)
  have hright := mul_le_mul_of_nonneg_left right ht0
  nlinarith

end VerificationKernel.Mechanics.Recovered.QuadraticNativePullback

end

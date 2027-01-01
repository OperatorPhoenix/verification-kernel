import VerificationKernel.Kernel.Algebra.Extrema
import VerificationKernel.Kernel.Consumer.QuadraticDemand
import VerificationKernel.Kernel.Consumer.SharedField
import VerificationKernel.Kernel.Semantics.Simulation

/-!
# Spatial Read

Track the source demands of a spatial read through mean/contrast decomposition, composed ports and support.
-/

section

/-! The mean and spatial-contrast ports of one source-selected rectifier.
This is a full-state representation, not a native mean replacement or a
state quotient. Mask/source and native-contact premises stay with callers. -/
namespace VerificationKernel.Mechanics.Recovered.MeanContrastExchange
open Finset

theorem selector_response (x : ℝ) :
    (if 0 < x then (1 : ℝ) else 0) * x = max x 0 := by
  by_cases h : 0 < x
  · simp [h, max_eq_left (le_of_lt h)]
  · simp [h, max_eq_right (le_of_not_gt h)]

theorem centered_selector_sum {I : Type*} (s : Finset I) (d : I → ℝ)
    (a : ℝ) (mean : (∑ i ∈ s, d i) = (s.card : ℝ)*a) :
    (∑ i ∈ s, (d i-a)) = 0 := by
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [mean]
  ring

theorem exchange_variance {I : Type*} (s : Finset I) (d : I → ℝ)
    (a : ℝ) (binary : ∀ i ∈ s, d i*d i=d i)
    (mean : (∑ i ∈ s, d i)=(s.card : ℝ)*a) :
    (∑ i ∈ s, (d i-a)^2)=(s.card : ℝ)*a*(1-a) := by
  have terms : (∑ i ∈ s, (d i-a)^2) = ∑ i ∈ s, (d i-2*a*d i+a^2) := by
    apply sum_congr rfl
    intro i hi
    nlinarith [binary i hi]
  rw [terms]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, nsmul_eq_mul]
  rw [mean]
  ring

theorem contrast_read {I : Type*} (s : Finset I) (d c : I → ℝ)
    (a : ℝ) (zeroMean : (∑ i ∈ s, c i)=0) :
    (∑ i ∈ s, d i*c i)=(∑ i ∈ s, (d i-a)*c i) := by
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, zeroMean, mul_zero, sub_zero]

theorem mean_read {I : Type*} (s : Finset I) (d c : I → ℝ)
    (a m : ℝ) (mean : (∑ i ∈ s, d i)=(s.card : ℝ)*a)
    (zeroMean : (∑ i ∈ s, c i)=0) :
    (∑ i ∈ s, d i*(m+c i))=(s.card : ℝ)*a*m+
      (∑ i ∈ s, (d i-a)*c i) := by
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  rw [mean, contrast_read s d c a zeroMean]

theorem exchange_energy {I : Type*} (s : Finset I) (d c : I → ℝ)
    (a : ℝ) (binary : ∀ i ∈ s, d i*d i=d i)
    (mean : (∑ i ∈ s, d i)=(s.card : ℝ)*a)
    (zeroMean : (∑ i ∈ s, c i)=0) :
    (∑ i ∈ s, d i*c i)^2 ≤
      ((s.card : ℝ)*a*(1-a))*(∑ i ∈ s, c i^2) := by
  rw [contrast_read s d c a zeroMean]
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => d i-a) c
  rw [exchange_variance s d a binary mean] at h
  exact h

theorem exchange_energy64 {I : Type*} (s : Finset I) (d c : I → ℝ)
    (a : ℝ) (size : s.card=64) (binary : ∀ i ∈ s, d i*d i=d i)
    (mean : (∑ i ∈ s, d i)=64*a) (zeroMean : (∑ i ∈ s, c i)=0) :
    ((∑ i ∈ s, d i*c i)/64)^2 ≤
      a*(1-a)/64*(∑ i ∈ s, c i^2) := by
  have hm : (∑ i ∈ s, d i)=(s.card : ℝ)*a := by simpa [size] using mean
  have h := exchange_energy s d c a binary hm zeroMean
  simp only [size, Nat.cast_ofNat] at h
  nlinarith

theorem maximal_exchange (a : ℝ) : a*(1-a) ≤ 1/4 := by
  nlinarith [sq_nonneg (a-1/2)]

theorem exchange_available (n a : ℝ) (hn : 0<n) (ha : 0<a) (hb : a<1) :
    0<n*a*(1-a) := mul_pos (mul_pos hn ha) (sub_pos.mpr hb)

theorem two_mode_action (d a m b r : ℝ) (binary : d*d=d) :
    d*(m+(d-a)*b+r)=
      (a*m+a*(1-a)*b)+(d-a)*(m+(1-a)*b)+d*r := by
  have hz : b*(d*d-d)=0 := by rw [binary]; ring
  nlinarith only [hz]

theorem two_mode_projection (a m b : ℝ) :
    a*(a*m+a*(1-a)*b)+a*(1-a)*(m+(1-a)*b)=a*m+a*(1-a)*b ∧
    (a*m+a*(1-a)*b)+(1-a)*(m+(1-a)*b)=m+(1-a)*b := by
  constructor <;> ring

theorem orthogonal_remainder_invariant {I : Type*} (s : Finset I)
    (d r : I → ℝ) (a : ℝ) (binary : ∀ i ∈ s, d i*d i=d i)
    (zeroMean : (∑ i ∈ s, r i)=0)
    (orthogonal : (∑ i ∈ s, (d i-a)*r i)=0) :
    (∑ i ∈ s, d i*r i)=0 ∧ (∑ i ∈ s, (d i-a)*(d i*r i))=0 := by
  have hz : (∑ i ∈ s, d i*r i)=0 := by
    rw [contrast_read s d r a zeroMean, orthogonal]
  refine ⟨hz, ?_⟩
  calc
    _ = ∑ i ∈ s, (1-a)*(d i*r i) := by
      apply sum_congr rfl
      intro i hi
      have h := congrArg (fun x : ℝ => x*r i) (binary i hi)
      nlinarith only [h]
    _ = 0 := by rw [← mul_sum, hz, mul_zero]

theorem full_update_split (d a x p cx cp g b em ec leakage : ℝ) :
    d*((x+cx)+g*(p+cp)+b+(em+ec))=
      (a*(x+g*p+b+em)+leakage)+
      (d*(cx+g*cp+ec)+(d-a)*(x+g*p+b+em)-leakage) := by ring

theorem complete_linear_read {I : Type*} (s : Finset I) (w c : I → ℝ)
    (m : ℝ) : (∑ i ∈ s, w i*(m+c i))=
      (∑ i ∈ s, w i)*m+(∑ i ∈ s, w i*c i) := by
  simp only [mul_add, sum_add_distrib, ← sum_mul]

theorem retained_contrast_decomposition {I : Type*} (s : Finset I)
    (v c : I → ℝ) (m : ℝ) (vzero : (∑ i ∈ s, v i)=0)
    (czero : (∑ i ∈ s, c i)=0) (nonzero : (∑ i ∈ s, v i^2)≠0) :
    let b := (∑ i ∈ s, v i*c i)/(∑ i ∈ s, v i^2)
    let r := fun i => c i-v i*b
    (∀ i, m+c i=m+v i*b+r i) ∧
      (∑ i ∈ s, r i)=0 ∧ (∑ i ∈ s, v i*r i)=0 := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · intro i; ring
  · simp only [sum_sub_distrib, ← sum_mul, vzero, czero, zero_mul, sub_self]
  · calc
      _ = (∑ i ∈ s, v i*c i)-(∑ i ∈ s, v i^2)*
          ((∑ i ∈ s, v i*c i)/(∑ i ∈ s, v i^2)) := by
        simp only [mul_sub, sum_sub_distrib]
        congr 1
        rw [sum_mul]
        apply sum_congr rfl
        intro i hi
        ring
      _ = 0 := by field_simp; ring

theorem degenerate_exchange {I : Type*} (s : Finset I) (d : I → ℝ)
    (a : ℝ) (binary : ∀ i ∈ s, d i*d i=d i)
    (mean : (∑ i ∈ s, d i)=(s.card : ℝ)*a) (degenerate : a=0 ∨ a=1) :
    ∀ i ∈ s, d i-a=0 := by
  have hv := exchange_variance s d a binary mean
  have hz : (∑ i ∈ s, (d i-a)^2)=0 := by
    rcases degenerate with h | h <;> simpa [h] using hv
  intro i hi
  have h := single_le_sum (fun j _ => sq_nonneg (d j-a)) hi
  rw [hz] at h
  nlinarith [sq_nonneg (d i-a)]

theorem occupancy_not_exchange_direction :
    let d : Fin 2 → ℝ := ![1,0]
    let e : Fin 2 → ℝ := ![0,1]
    let c : Fin 2 → ℝ := ![1,-1]
    (∑ i, d i)=(∑ i, e i) ∧
      (∑ i, (d i-1/2)*c i)=1 ∧ (∑ i, (e i-1/2)*c i)=-1 := by
  norm_num [Fin.sum_univ_two]

end VerificationKernel.Mechanics.Recovered.MeanContrastExchange

end

section

/-! Exact spatial ports of an affine source, their source contacts, and the
boundary read of padded convolutions. Source geometry and coefficient bindings
are checked separately. No reassociation of native execution is asserted. -/
namespace VerificationKernel.Mechanics.Recovered.SpatialPortComposition
open Finset
noncomputable section

variable {V W U A B : Type*}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup A] [Module ℝ A]
  [AddCommGroup B] [Module ℝ B]

def center (M : V →ₗ[ℝ] A) (E : A →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  LinearMap.id - E.comp M

theorem reconstruct (M : V →ₗ[ℝ] A) (E : A →ₗ[ℝ] V) (x : V) :
    E (M x) + center M E x = x := by
  simp [center]

theorem centered_mean (M : V →ₗ[ℝ] A) (E : A →ₗ[ℝ] V)
    (h : ∀ a, M (E a) = a) (x : V) : M (center M E x) = 0 := by
  simp [center, h]

/-- Automatic summary diagnosis: a complete linear consumer factors through
the nominated mean precisely when it annihilates its entire contrast carrier.
This is a full-inlet statement; restriction to an actual source image is a
separate, potentially weaker condition. -/
theorem read_factors_iff_no_contrast (M : V →ₗ[ℝ] A) (E : A →ₗ[ℝ] V)
    (L : V →ₗ[ℝ] W) (rightInverse : ∀ a, M (E a) = a) :
    (∃ read : A → W, ∀ x, L x = read (M x)) ↔
      ∀ x, L (center M E x) = 0 := by
  constructor
  · rintro ⟨read, law⟩ x
    rw [law, centered_mean M E rightInverse]
    have atZero := law 0
    simpa using atZero.symm
  · intro zero
    refine ⟨fun a => L (E a), ?_⟩
    intro x
    have h := congrArg L (reconstruct M E x)
    rw [map_add, zero, add_zero] at h
    exact h.symm

/-- If the proposed mean summary is insufficient, retaining the complete
consumer's contrast read repairs that observation uniformly. It is not a
state quotient or a future guarantee without the separate commuting law. -/
theorem repaired_read (M : V →ₗ[ℝ] A) (E : A →ₗ[ℝ] V)
    (L : V →ₗ[ℝ] W) (x : V) :
    L x = L (E (M x)) + L (center M E x) := by
  simpa only [map_add] using (congrArg L (reconstruct M E x)).symm

theorem center_broadcast (M : V →ₗ[ℝ] A) (E : A →ₗ[ℝ] V)
    (h : ∀ a, M (E a) = a) (a : A) : center M E (E a) = 0 := by
  simp [center, h]

/-- The SAME actual contact supplies the two ports, with no independent error. -/
theorem affine_mean (L : V →ₗ[ℝ] W) (E : A →ₗ[ℝ] V)
    (N : W →ₗ[ℝ] B) (F : B →ₗ[ℝ] W) (h : ∀ b, N (F b) = b)
    (m : A) (c : V) (b : B) (e : W) :
    N (L (E m+c)+F b+e) = N (L (E m))+N (L c)+b+N e := by
  simp [map_add, h]

theorem affine_center (L : V →ₗ[ℝ] W) (E : A →ₗ[ℝ] V)
    (N : W →ₗ[ℝ] B) (F : B →ₗ[ℝ] W) (h : ∀ b, N (F b) = b)
    (m : A) (c : V) (b : B) (e : W) :
    center N F (L (E m+c)+F b+e) =
      center N F (L (E m))+center N F (L c)+center N F e := by
  simp only [map_add]
  rw [center_broadcast N F h]
  simp

/-- Composition carries and joins contacts before subsequent reads. -/
theorem compose_contact (L : V →ₗ[ℝ] W) (T : W →ₗ[ℝ] U)
    (x : V) (b e : W) (d f : U) :
    T (L x+b+e)+d+f = (T.comp L) x+(T b+d)+(T e+f) := by
  simp only [map_add, LinearMap.comp_apply]
  abel

theorem complete_column_read {I J : Type*} (rows : Finset I) (cols : Finset J)
    (w : I → J → ℝ) (x : J → ℝ) :
    (∑ i ∈ rows, ∑ j ∈ cols, w i j*x j) =
      ∑ j ∈ cols, (∑ i ∈ rows, w i j)*x j := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact (sum_mul rows (fun i => w i j) (x j)).symm

/-- One channel pair: all bulk coefficients cancel on the centered carrier. -/
theorem boundary_read {J : Type*} (s : Finset J) (coefficient correction x : J → ℝ)
    (k : ℝ) (binding : ∀ j ∈ s, coefficient j = k+correction j)
    (centered : (∑ j ∈ s, x j)=0) :
    (∑ j ∈ s, coefficient j*x j)=(∑ j ∈ s, correction j*x j) := by
  calc
    _ = ∑ j ∈ s, (k+correction j)*x j :=
      sum_congr rfl (fun j hj => by rw [binding j hj])
    _ = _ := by simp [add_mul, sum_add_distrib, ← mul_sum, centered]

theorem boundary_support {J : Type*} [DecidableEq J]
    (s border : Finset J) (correction x : J → ℝ)
    (support : ∀ j ∈ s, j ∉ border → correction j=0) :
    (∑ j ∈ s, correction j*x j)=∑ j ∈ s ∩ border, correction j*x j := by
  symm
  apply sum_subset inter_subset_left
  intro j hj hnot
  have hb : j ∉ border := by
    intro h
    exact hnot (mem_inter.mpr ⟨hj,h⟩)
  simp [support j hj hb]

/-- The 3x3 padding defect vanishes at every interior grid coordinate. -/
theorem interior_three (j o : ℤ) (hj : 1 ≤ j ∧ j ≤ 6)
    (ho : -1 ≤ o ∧ o ≤ 1) :
    (0 ≤ j-o ∧ j-o < 8) ∧ (0 ≤ j+o ∧ j+o < 8) := by omega

theorem one_by_one_defect (j : ℤ) (hj : 0 ≤ j ∧ j < 8) :
    ((if 0 ≤ j-0 ∧ j-0 < 8 then (1 : ℝ) else 0)-1)=0 ∧
    ((if 0 ≤ j+0 ∧ j+0 < 8 then (1 : ℝ) else 0)-1)=0 := by
  simp [hj]

/-- Arbitrary learned channel mixing preserves zero spatial sum. -/
theorem channel_mix_centered {I J : Type*} (channels : Finset I) (sites : Finset J)
    (w : I → ℝ) (c : I → J → ℝ)
    (hc : ∀ i ∈ channels, (∑ j ∈ sites, c i j)=0) :
    (∑ j ∈ sites, ∑ i ∈ channels, w i*c i j)=0 := by
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [← mul_sum, hc i hi, mul_zero]

/-- Source normalization retains its original four-store contact in e. -/
theorem fixed_normalization (gamma divisor shift storedMean x e : ℝ)
    (hd : divisor ≠ 0) :
    gamma*((x-storedMean)/divisor)+shift+e =
      (gamma/divisor)*x+(shift-(gamma/divisor)*storedMean)+e := by
  field_simp [hd]
  <;> ring

/-- The complete dense head reads both mean and contrast, all signed terms. -/
theorem complete_dense_read {I J : Type*} (channels : Finset I) (sites : Finset J)
    (w : I → J → ℝ) (m : I → ℝ) (c : I → J → ℝ) :
    (∑ i ∈ channels, ∑ j ∈ sites, w i j*(m i+c i j)) =
      (∑ i ∈ channels, (∑ j ∈ sites, w i j)*m i)+
      (∑ i ∈ channels, ∑ j ∈ sites, w i j*c i j) := by
  simp_rw [MeanContrastExchange.complete_linear_read]
  rw [sum_add_distrib]

/-- The two input stores remain shared but separate native contacts. -/
theorem original_amplitudes (plus minus t ep em : ℝ) :
    plus*(t+ep)+minus*(1-t+em) =
      minus+(plus-minus)*t+plus*ep+minus*em := by ring

/-- Orthogonal spatial coordinates do not erase a learned quadratic cross term. -/
theorem complete_quadratic_ports (k dm dc : ℝ) :
    k*(dm+dc)^2=k*dm^2+2*k*dm*dc+k*dc^2 := by ring

end
end VerificationKernel.Mechanics.Recovered.SpatialPortComposition

end

section

/-! Source demand at an assembled, multiscale spatial read. Arithmetic and
the physical patch binding are established separately at the learned source. -/
namespace VerificationKernel.Mechanics.Recovered.SpatialReadBank
variable {A B C I J K : Type*}

/-- A bank component consumes all of its supplied sites on one common grid. -/
def patch (offset : I → ℤ × ℤ) (read : (I → A) → B)
    (x : ℤ × ℤ → A) (p : ℤ × ℤ) : B :=
  read fun i => x (p + offset i)

theorem compose_patch (a : I → ℤ × ℤ) (b : J → ℤ × ℤ)
    (f : (I → A) → B) (g : (J → B) → C) (x : ℤ × ℤ → A) (p : ℤ × ℤ) :
    patch b g (patch a f x) p = g (fun j => f (fun i => x (p + (b j + a i)))) := by
  simp only [patch, add_assoc]

/-- Every component at a join may demand a different footprint. -/
theorem joined_halo {D : I → Type*} (offset : (i : I) → D i → ℤ × ℤ)
    (view : (i : I) → (D i → A) → B) (fuse : (I → B) → C)
    (x y : ℤ × ℤ → A) (p : ℤ × ℤ)
    (same : ∀ i k, x (p + offset i k) = y (p + offset i k)) :
    fuse (fun i => patch (offset i) (view i) x p) =
      fuse (fun i => patch (offset i) (view i) y p) := by
  apply congrArg fuse
  funext i
  apply congrArg (view i)
  funext k
  exact same i k

theorem shifted_patch (a : I → ℤ × ℤ) (f : (I → A) → B)
    (x : ℤ × ℤ → A) (d p : ℤ × ℤ) :
    patch a f (fun q => x (d+q)) p = patch a f x (d+p) := by
  simp only [patch, add_assoc]

/-- An attained original collision separates all programs that keep only the tile. -/
theorem missing_halo (tile : A → B) (returned : A → C) {x y : A}
    (same : tile x = tile y) (different : returned x ≠ returned y) :
    ¬ ∃ f : B → C, ∀ a, returned a = f (tile a) :=
  no_factor_of_witness tile returned same different

/-- Equality at a signed original binds a phase writer, including all its colors. -/
theorem phase_return (order : I → J → K) (x y : K → A) (hx : ∀ p c, x (order p c) = y (order p c)) :
    (fun p c => x (order p c)) = fun p c => y (order p c) := by
  funext p c
  exact hx p c

/-- The maximum horizontal displacement forces each signed spatial step to its extreme. -/
theorem extreme_split (u v r s : ℤ) (hu : u ≤ r) (hv : v ≤ s)
    (arrival : u + v = r + s) : u = r ∧ v = s := by omega

/-- A fixed activation sign on the ends of an affine chart holds throughout it. -/
theorem nonnegative_segment (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hu : t ≤ 1) : 0 ≤ (1-t)*a+t*b := by positivity

end VerificationKernel.Mechanics.Recovered.SpatialReadBank

end

section

namespace VerificationKernel.Mechanics.Recovered.SpatialReadBank
open Finset
variable {I : Type*}

/-- Specialize the owned exact box support to a spatial perturbation ball. -/
theorem centered_support (s : Finset I) (w : I → ℝ) (d : ℝ) :
    boxSupport s w (fun _ => -d) (fun _ => d) = -(∑ i ∈ s, |w i|)*d := by
  unfold boxSupport
  calc
    _ = ∑ i ∈ s, -(|w i| * d) := by
      apply sum_congr rfl
      intro i _
      have parts : max (w i) 0 + max (-(w i)) 0 = |w i| := posPart_add_negPart (w i)
      rw [← parts]
      ring
    _ = _ := by rw [sum_neg_distrib, ← sum_mul]; ring

theorem complete_chart_row (s : Finset I) (w : I → ℝ) (z d : ℝ) (hd : 0 ≤ d) :
    (∀ x : I → ℝ, (∀ i ∈ s, -d ≤ x i ∧ x i ≤ d) → 0 ≤ z + ∑ i ∈ s, w i*x i) ↔
      (∑ i ∈ s, |w i|)*d ≤ z := by
  rw [box_lower_iff s w (l := fun _ => -d) (u := fun _ => d) (fun _ _ => by linarith) z 0,
      centered_support]
  constructor <;> intro h <;> linarith

/-- A residue screens the integer numerator; no map from all rationals to a finite field is assumed. -/
theorem dyadic_nonzero (a p : ℤ) (e : ℕ) (h : a % p ≠ 0) :
    (a : ℝ) / 2^e ≠ 0 := by
  have ha : a ≠ 0 := by intro h0; subst a; simp at h
  exact div_ne_zero (by exact_mod_cast ha) (pow_ne_zero _ (by norm_num))

/-- A named original color is indispensable for this signed observer if one allowed change separates it. -/
theorem one_color [Fintype I] [DecidableEq I] (w : I → ℝ) (i : I) (d z : ℝ)
    (hw : w i ≠ 0) (hd : d ≠ 0) :
    z + (∑ j, w j * (if j=i then d else 0)) ≠ z := by
  classical
  simpa [mul_ite] using mul_ne_zero hw hd

end VerificationKernel.Mechanics.Recovered.SpatialReadBank

end

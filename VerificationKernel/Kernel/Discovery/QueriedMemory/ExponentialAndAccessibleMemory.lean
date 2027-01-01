import VerificationKernel.Kernel.Discovery.QueriedMemory.EndogenousCertificates
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Vandermonde

/-! Finite exponential key families and accessible append-induced query fields. -/

section

/-! A finite exponential source key family supplies a complete finite query
certificate. Interpolation is the owned Vandermonde theorem, not a sampled claim. -/
namespace VerificationKernel.Mechanics.Recovered.ExponentialMemory
open QueryMemory QueryMemoryFeatures QueryMemoryCertificate Finset
noncomputable section
variable {Q R D V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

def feature (g : Q → ℝ) (L : Fin n → V →ₗ[ℝ] ℝ) (x : Q → V) (q : Q) (i : Fin n) : ℝ :=
  Real.exp (g q + L i (x q))

def coefficient (tag : R → Fin n) (bias : R → ℝ) (r : R) (i : Fin n) : ℝ :=
  if i = tag r then Real.exp (bias r) else 0

def weight (g : Q → ℝ) (L : Fin n → V →ₗ[ℝ] ℝ) (x : Q → V)
    (tag : R → Fin n) (bias : R → ℝ) (q : Q) (r : R) : ℝ :=
  Real.exp (g q + L (tag r) (x q) + bias r)

theorem binding (g : Q → ℝ) (L : Fin n → V →ₗ[ℝ] ℝ) (x : Q → V)
    (tag : R → Fin n) (bias : R → ℝ) (q : Q) (r : R) :
    weight g L x tag bias q r = ∑ i, feature g L x q i * coefficient tag bias r i := by
  simp [weight, feature, coefficient, mul_ite, Real.exp_add]

theorem positive (g : Q → ℝ) (L : Fin n → V →ₗ[ℝ] ℝ) (x : Q → V)
    (tag : R → Fin n) (bias : R → ℝ) (q : Q) (r : R) :
    0 < weight g L x tag bias q r := Real.exp_pos _

theorem sampled_feature (g : Q → ℝ) (L : Fin n → V →ₗ[ℝ] ℝ) (x : Q → V)
    (sample : Fin n → Q) (x0 d : V)
    (hx : ∀ j, x (sample j) = x0 + (j.val : ℝ) • d) (j i : Fin n) :
    feature g L x (sample j) i =
      Real.exp (g (sample j)) * Real.exp (L i x0) * Real.exp (L i d)^j.val := by
  simp [feature, hx, map_add, map_smul, smul_eq_mul, Real.exp_add, Real.exp_nat_mul, mul_assoc]

theorem powers_faithful (node scale : Fin n → ℝ) (hn : Function.Injective node)
    (hs : ∀ i, scale i ≠ 0) : Faithful (fun j i : Fin n => scale i * node i ^ j.val) := by
  intro a b h
  have hz : (fun i => scale i * (a i - b i)) = (0 : Fin n → ℝ) :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hn fun j => by
      have hj : (∑ i, (scale i * node i ^ j.val) * a i) = ∑ i, (scale i * node i ^ j.val) * b i := congrFun h j
      have he : (∑ i, scale i * (a i - b i) * node i ^ j.val) =
          (∑ i, (scale i * node i ^ j.val) * a i) - ∑ i, (scale i * node i ^ j.val) * b i := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [he, hj, sub_self]
  exact funext fun i => sub_eq_zero.mp ((mul_eq_zero.mp (congrFun hz i)).resolve_left (hs i))

theorem row_scale_faithful {I J : Type*} [Fintype I] (phi : J → I → ℝ)
    (s : J → ℝ) (hs : ∀ j, s j ≠ 0) (hf : Faithful phi) :
    Faithful (fun j i => s j * phi j i) := by
  intro a b h
  apply hf
  funext j
  apply mul_left_cancel₀ (hs j)
  have hj := congrFun h j
  simpa [mul_sum, mul_assoc] using hj

theorem samples_faithful (g : Q → ℝ) (L : Fin n → V →ₗ[ℝ] ℝ) (x : Q → V)
    (sample : Fin n → Q) (x0 d : V)
    (hx : ∀ j, x (sample j) = x0 + (j.val : ℝ) • d)
    (hd : Function.Injective (fun i => L i d)) :
    Faithful (fun j i => feature g L x (sample j) i) := by
  have hn : Function.Injective (fun i => Real.exp (L i d)) :=
    fun _ _ h => hd (Real.exp_injective h)
  have hp := powers_faithful (fun i => Real.exp (L i d)) (fun i => Real.exp (L i x0))
    hn (fun _ => Real.exp_ne_zero _)
  have he : (fun j i => feature g L x (sample j) i) =
      (fun j i => Real.exp (g (sample j)) * (Real.exp (L i x0) * Real.exp (L i d)^j.val)) := by
    funext j i
    rw [sampled_feature g L x sample x0 d hx]
    exact mul_assoc _ _ _
  rw [he]
  exact row_scale_faithful _ _ (fun _ => Real.exp_ne_zero _) hp

theorem finite_source_future (g : Q → ℝ) (L : Fin n → V →ₗ[ℝ] ℝ) (x : Q → V)
    (tag : R → Fin n) (bias : R → ℝ) (v : R → D → ℝ)
    (sample : Fin n → Q) (x0 d : V)
    (hline : ∀ j, x (sample j) = x0 + (j.val : ℝ) • d)
    (hsep : Function.Injective (fun i => L i d))
    (a b : R) (i : D) (hv : v a i ≠ v b i)
    (xs ys : List R) (hx : xs ≠ []) (hy : ys ≠ []) :
    ProbeAgreement (weight g L x tag bias) v sample a b xs ys ↔
      ∀ w, (source (weight g L x tag bias) v).fullTrace xs w =
        (source (weight g L x tag bias) v).fullTrace ys w :=
  probes_iff_future _ _ _ _ (binding g L x tag bias) sample
    (samples_faithful g L x sample x0 d hline hsep)
    (positive g L x tag bias) a b i hv xs ys hx hy

end
end VerificationKernel.Mechanics.Recovered.ExponentialMemory

end

section

/-! The observable field retains only queries induced by actual append records.
The pair premise is source admission, not a finite empirical probe roster. -/
namespace VerificationKernel.Mechanics.Recovered.AccessibleMemory
open QueryMemory
noncomputable section
variable {Q R D : Type*}

def pull (qr : R → Q) (f : Field Q D) : Field R D :=
  (fun r => f.1 (qr r), fun r => f.2 (qr r))

theorem source_trace (k : Q → R → ℝ) (v : R → D → ℝ)
    (qr : R → Q) (rho : R → D → ℝ) (xs : List R) (w : List R) :
    (EndogenousMemory.source k v qr rho).fullTrace xs w =
      (EndogenousMemory.program (fun r s => k (qr r) s) v id rho).fullTrace
        (pull qr (build k v xs)) w := by
  apply DecidingComposition.projection_fullTrace
  · intro ys r
    change pull qr (build k v (ys ++ [r])) = _
    rw [build_snoc]
    rfl
  · intro ys r; rfl
  · intro ys; rfl

theorem field_of_appends (k : Q → R → ℝ) (v : R → D → ℝ)
    (qr : R → Q) (rho : R → D → ℝ) (hk : ∀ q r, 0 < k q r)
    (pairs : ∀ a, ∃ b i, qr b = qr a ∧
      k (qr a) a = k (qr a) b ∧ v a i ≠ v b i)
    (xs ys : List R)
    (h : ∀ r, EndogenousMemory.emit k v qr rho (build k v xs) r =
      EndogenousMemory.emit k v qr rho (build k v ys) r) :
    pull qr (build k v xs) = pull qr (build k v ys) := by
  have hp r : (build k v xs).1 (qr r) = (build k v ys).1 (qr r) ∧
      (build k v xs).2 (qr r) = (build k v ys).2 (qr r) := by
    obtain ⟨b, i, hq, hm, hv⟩ := pairs r
    exact EndogenousMemory.point_of_pair k v qr rho _ _ (qr r) r b i
      (mass_nonneg k v hk xs _) (mass_nonneg k v hk ys _)
      (hk _ _) rfl hq hm hv (h r) (h b)
  exact Prod.ext (funext (fun r => (hp r).1)) (funext (fun r => (hp r).2))

theorem future_iff_field (k : Q → R → ℝ) (v : R → D → ℝ)
    (qr : R → Q) (rho : R → D → ℝ) (hk : ∀ q r, 0 < k q r)
    (pairs : ∀ a, ∃ b i, qr b = qr a ∧
      k (qr a) a = k (qr a) b ∧ v a i ≠ v b i) (xs ys : List R) :
    (∀ w, (EndogenousMemory.source k v qr rho).fullTrace xs w =
      (EndogenousMemory.source k v qr rho).fullTrace ys w) ↔
        pull qr (build k v xs) = pull qr (build k v ys) := by
  constructor
  · intro h
    apply field_of_appends k v qr rho hk pairs xs ys
    intro r
    simpa [EndogenousMemory.source, Transducer.fullTrace, Transducer.trace] using h [r]
  · intro h w
    rw [source_trace, source_trace, h]

theorem appends_iff_future (k : Q → R → ℝ) (v : R → D → ℝ)
    (qr : R → Q) (rho : R → D → ℝ) (hk : ∀ q r, 0 < k q r)
    (pairs : ∀ a, ∃ b i, qr b = qr a ∧
      k (qr a) a = k (qr a) b ∧ v a i ≠ v b i) (xs ys : List R) :
    (∀ r, EndogenousMemory.emit k v qr rho (build k v xs) r =
      EndogenousMemory.emit k v qr rho (build k v ys) r) ↔
    (∀ w, (EndogenousMemory.source k v qr rho).fullTrace xs w =
      (EndogenousMemory.source k v qr rho).fullTrace ys w) := by
  constructor
  · intro h
    exact (future_iff_field k v qr rho hk pairs xs ys).mpr
      (field_of_appends k v qr rho hk pairs xs ys h)
  · intro h r
    simpa [EndogenousMemory.source, Transducer.fullTrace, Transducer.trace] using h [r]

end
end VerificationKernel.Mechanics.Recovered.AccessibleMemory

end

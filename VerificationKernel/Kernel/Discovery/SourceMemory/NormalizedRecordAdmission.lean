import VerificationKernel.Kernel.Discovery.QueriedMemory
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Normalized record admission and source-admitted exponential queries

Paired-append role premises (`SharedRecordProbes`), unit-ball normalization and directional
equivalence (`NormalizedRecordAdmission`), induced-query separation (`NormalizedMemory`), and
explicit Vandermonde/avoidance sample construction (`SourceAdmittedQueries`).
-/

section

namespace VerificationKernel.Mechanics.Recovered.SharedRecordProbes
noncomputable section
variable {R D V U W : Type*}
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
variable [AddCommGroup W] [Module ℝ W]

def address (K : V →ₗ[ℝ] W) (pairing : U → W →ₗ[ℝ] ℝ)
    (bias : V →ₗ[ℝ] ℝ) (q : U) : V →ₗ[ℝ] ℝ := (pairing q).comp K + bias

def weight (z : R → V) (K : V →ₗ[ℝ] W) (pairing : U → W →ₗ[ℝ] ℝ)
    (bias : V →ₗ[ℝ] ℝ) (g : U → ℝ) (q : U) (r : R) : ℝ :=
  Real.exp (g q + address K pairing bias q (z r))

omit [AddCommGroup U] [Module ℝ U] in
theorem weight_positive (z : R → V) (K : V →ₗ[ℝ] W) (pairing : U → W →ₗ[ℝ] ℝ)
    (bias : V →ₗ[ℝ] ℝ) (g : U → ℝ) (q : U) (r : R) :
    0 < weight z K pairing bias g q r := Real.exp_pos _

theorem paired_roles (z : R → V) (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W)
    (C : V →ₗ[ℝ] (D → ℝ)) (pairing : U → W →ₗ[ℝ] ℝ)
    (bias : V →ₗ[ℝ] ℝ) (g : U → ℝ) (a b : R) (u : V) (i : D)
    (hz : z b = z a + u) (hq : J u = 0)
    (hs : address K pairing bias (J (z a)) u = 0) (hv : C u i ≠ 0) :
    J (z b) = J (z a) ∧
      weight z K pairing bias g (J (z a)) a = weight z K pairing bias g (J (z a)) b ∧
      C (z a) i ≠ C (z b) i := by
  have hscore : address K pairing bias (J (z a)) (z b) =
      address K pairing bias (J (z a)) (z a) := by rw [hz, map_add, hs, add_zero]
  refine ⟨by rw [hz, map_add, hq, add_zero], by simp only [weight, hscore], fun he => hv ?_⟩
  have hc : C (z b) i = C (z a) i + C u i := by rw [hz, map_add]; rfl
  linarith

end
end VerificationKernel.Mechanics.Recovered.SharedRecordProbes

end

section

namespace VerificationKernel.Mechanics.Recovered.NormalizedRecordAdmission
open SharedRecordProbes
noncomputable section
variable {E V U W D : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
variable [AddCommGroup W] [Module ℝ W]

def normalize (r : E) : E := (Homeomorph.unitBall r : E)

def prepared (z0 : V) (A : E →ₗ[ℝ] V) (r : E) : V := z0 + A (normalize r)

omit [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] in
theorem normalize_lt (a : E) : ‖normalize a‖ < 1 :=
  mem_ball_zero_iff.mp (Homeomorph.unitBall a).property

omit [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] in
theorem admitted_shift (a u : E) :
    ∃ b : E, ∃ t : ℝ, 0 < t ∧ normalize b = normalize a + t • u := by
  let y := normalize a
  let t : ℝ := (1 - ‖y‖) / (1 + ‖u‖)
  have hy : ‖y‖ < 1 := normalize_lt a
  have hd : 0 < 1 + ‖u‖ := by positivity
  have ht : 0 < t := div_pos (by linarith) hd
  have htu : t * ‖u‖ < 1 - ‖y‖ := by
    dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ hd]; nlinarith
  have hn : ‖y + t • u‖ < 1 := by
    have h := norm_add_le y (t • u)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
    linarith
  obtain ⟨b, hb⟩ := (Homeomorph.unitBall (E := E)).surjective ⟨y + t • u, mem_ball_zero_iff.mpr hn⟩
  exact ⟨b, t, ht, congrArg Subtype.val hb⟩

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W] in
theorem prepared_shift (z0 : V) (A : E →ₗ[ℝ] V) (a b u : E) (t : ℝ)
    (h : normalize b = normalize a + t • u) :
    prepared z0 A b = prepared z0 A a + t • A u := by
  simp only [prepared, h, map_add, map_smul, add_assoc]

theorem pair_iff_direction (z0 : V) (A : E →ₗ[ℝ] V)
    (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W) (C : V →ₗ[ℝ] (D → ℝ))
    (pairing : U → W →ₗ[ℝ] ℝ) (bias : V →ₗ[ℝ] ℝ)
    (g : U → ℝ) (a : E) (i : D) :
    (∃ b : E, J (prepared z0 A b) = J (prepared z0 A a) ∧
      weight (prepared z0 A) K pairing bias g (J (prepared z0 A a)) a =
        weight (prepared z0 A) K pairing bias g (J (prepared z0 A a)) b ∧
      C (prepared z0 A a) i ≠ C (prepared z0 A b) i) ↔
    (∃ u : E, J (A u) = 0 ∧
      address K pairing bias (J (prepared z0 A a)) (A u) = 0 ∧
      C (A u) i ≠ 0) := by
  constructor
  · rintro ⟨b, hq, hm, hv⟩
    let u := normalize b - normalize a
    have hz : prepared z0 A b = prepared z0 A a + A u := by
      simp only [prepared, u, map_sub]; abel
    have hj : J (A u) = 0 := add_left_cancel (by simpa only [hz, map_add, add_zero] using hq)
    have hs := add_left_cancel (Real.exp_injective hm)
    rw [hz, map_add] at hs
    refine ⟨u, hj, by linarith, fun hc => hv ?_⟩
    have h : C (prepared z0 A b) i = C (prepared z0 A a) i + C (A u) i := by rw [hz, map_add]; rfl
    linarith
  · rintro ⟨u, hq, hs, hv⟩
    obtain ⟨b, t, ht, hb⟩ := admitted_shift a u
    exact ⟨b, paired_roles (prepared z0 A) J K C pairing bias g a b (t • A u) i
      (prepared_shift z0 A a b u t hb)
      (by simp only [map_smul, hq, smul_zero])
      (by simp only [map_smul, hs, smul_zero])
      (by simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using mul_ne_zero (ne_of_gt ht) hv)⟩

end
end VerificationKernel.Mechanics.Recovered.NormalizedRecordAdmission

end

section

namespace VerificationKernel.Mechanics.Recovered.NormalizedMemory
open QueryMemory NormalizedRecordAdmission SharedRecordProbes
noncomputable section
variable {E V U W D : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
variable [AddCommGroup W] [Module ℝ W]

def Separates (z0 : V) (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U)
    (K : V →ₗ[ℝ] W) (C : V →ₗ[ℝ] (D → ℝ))
    (pairing : U → W →ₗ[ℝ] ℝ) (bias : V →ₗ[ℝ] ℝ) : Prop :=
  ∀ a : E, ∃ u : E, ∃ i : D, J (A u) = 0 ∧
    address K pairing bias (J (prepared z0 A a)) (A u) = 0 ∧ C (A u) i ≠ 0

theorem source_pairs (z0 : V) (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U)
    (K : V →ₗ[ℝ] W) (C : V →ₗ[ℝ] (D → ℝ))
    (pairing : U → W →ₗ[ℝ] ℝ) (bias : V →ₗ[ℝ] ℝ) (g : U → ℝ)
    (h : Separates z0 A J K C pairing bias) :
    ∀ a : E, ∃ b : E, ∃ i : D,
      J (prepared z0 A b) = J (prepared z0 A a) ∧
      weight (prepared z0 A) K pairing bias g (J (prepared z0 A a)) a =
        weight (prepared z0 A) K pairing bias g (J (prepared z0 A a)) b ∧
      C (prepared z0 A a) i ≠ C (prepared z0 A b) i := fun a =>
  let ⟨u, i, hu⟩ := h a
  let ⟨b, hb⟩ := (pair_iff_direction z0 A J K C pairing bias g a i).mpr ⟨u, hu⟩
  ⟨b, i, hb⟩

theorem future_iff_field (z0 : V) (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U)
    (K : V →ₗ[ℝ] W) (C : V →ₗ[ℝ] (D → ℝ))
    (pairing : U → W →ₗ[ℝ] ℝ) (bias : V →ₗ[ℝ] ℝ) (g : U → ℝ)
    (rho : E → D → ℝ) (h : Separates z0 A J K C pairing bias) (xs ys : List E) :
    let k := weight (prepared z0 A) K pairing bias g
    let v := fun r => C (prepared z0 A r)
    let qr := fun r => J (prepared z0 A r)
    (∀ w, (EndogenousMemory.source k v qr rho).fullTrace xs w =
      (EndogenousMemory.source k v qr rho).fullTrace ys w) ↔
        AccessibleMemory.pull qr (build k v xs) =
          AccessibleMemory.pull qr (build k v ys) :=
  AccessibleMemory.future_iff_field _ _ _ rho
    (weight_positive _ K pairing bias g) (source_pairs z0 A J K C pairing bias g h) xs ys

theorem appends_iff_future (z0 : V) (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U)
    (K : V →ₗ[ℝ] W) (C : V →ₗ[ℝ] (D → ℝ))
    (pairing : U → W →ₗ[ℝ] ℝ) (bias : V →ₗ[ℝ] ℝ) (g : U → ℝ)
    (rho : E → D → ℝ) (h : Separates z0 A J K C pairing bias) (xs ys : List E) :
    let k := weight (prepared z0 A) K pairing bias g
    let v := fun r => C (prepared z0 A r)
    let qr := fun r => J (prepared z0 A r)
    (∀ r, EndogenousMemory.emit k v qr rho (build k v xs) r =
      EndogenousMemory.emit k v qr rho (build k v ys) r) ↔
    (∀ w, (EndogenousMemory.source k v qr rho).fullTrace xs w =
      (EndogenousMemory.source k v qr rho).fullTrace ys w) :=
  AccessibleMemory.appends_iff_future _ _ _ rho
    (weight_positive _ K pairing bias g) (source_pairs z0 A J K C pairing bias g h) xs ys

end
end VerificationKernel.Mechanics.Recovered.NormalizedMemory

end

section

namespace VerificationKernel.Mechanics.Recovered.SourceAdmittedQueries
open Finset QueryMemoryFeatures NormalizedRecordAdmission
noncomputable section
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finite_avoidance (s : Finset I) (L : I → E →ₗ[ℝ] ℝ)
    (hn : ∀ i ∈ s, L i ≠ 0) : ∃ d : E, ∀ i ∈ s, L i d ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v, hv⟩ := ih fun j hj => hn j (mem_insert_of_mem hj)
    by_cases hvi : L i v = 0
    · obtain ⟨u, hu⟩ : ∃ u, L i u ≠ 0 := by
        by_contra h; push Not at h; exact hn i (mem_insert_self _ _) (LinearMap.ext h)
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
        (insert 0 (s.image fun j => -(L j v) / L j u))
      have ht0 : t ≠ 0 := fun h => ht (by simp [h])
      refine ⟨v + t • u, fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl | hj
      · simpa [map_add, map_smul, hvi, smul_eq_mul] using mul_ne_zero ht0 hu
      · by_cases hju : L j u = 0
        · simpa [map_add, map_smul, hju, smul_eq_mul] using hv j hj
        · intro he
          have he' : L j v + t * L j u = 0 := by simpa [map_add, map_smul, smul_eq_mul] using he
          have ht' : t = -(L j v) / L j u := (eq_div_iff hju).mpr (by linarith)
          exact ht (ht' ▸ mem_insert_of_mem (mem_image_of_mem _ hj))
    · exact ⟨v, fun j hj => (mem_insert.mp hj).elim (fun h => h ▸ hvi) (hv j)⟩

theorem separating_direction {n : ℕ} (L : Fin n → E →ₗ[ℝ] ℝ)
    (hL : Function.Injective L) : ∃ d : E, Function.Injective (fun i => L i d) := by
  classical
  let P := {p : Fin n × Fin n // p.1 ≠ p.2}
  obtain ⟨d, hd⟩ := finite_avoidance (univ : Finset P) (fun p => L p.val.1 - L p.val.2)
    fun p _ h => p.property (hL (sub_eq_zero.mp h))
  refine ⟨d, fun i j hij => by_contra fun hne => ?_⟩
  exact hd ⟨(i, j), hne⟩ (mem_univ _) (by simpa [LinearMap.sub_apply] using sub_eq_zero.mpr hij)

def stepSize (n : ℕ) (d : E) : ℝ := 1 / (((n : ℝ) + 1) * (1 + ‖d‖))

omit [NormedSpace ℝ E] in
theorem stepSize_pos (n : ℕ) (d : E) : 0 < stepSize n d := by
  unfold stepSize; positivity

theorem sample_norm_lt {n : ℕ} (d : E) (j : Fin n) :
    ‖((j.val : ℝ) * stepSize n d) • d‖ < 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  have hd : 0 < ((n : ℝ) + 1) * (1 + ‖d‖) := by positivity
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (stepSize_pos n d).le), stepSize,
    mul_one_div, div_mul_eq_mul_div, div_lt_one hd]
  nlinarith [norm_nonneg d]

def sample {n : ℕ} (d : E) (j : Fin n) : E :=
  Homeomorph.unitBall.symm
    ⟨((j.val : ℝ) * stepSize n d) • d, mem_ball_zero_iff.mpr (sample_norm_lt d j)⟩

theorem normalize_sample {n : ℕ} (d : E) (j : Fin n) :
    normalize (sample d j) = ((j.val : ℝ) * stepSize n d) • d :=
  congrArg Subtype.val (Homeomorph.unitBall.apply_symm_apply _)

theorem samples_faithful {n : ℕ} (L : Fin n → E →ₗ[ℝ] ℝ) (g : E → ℝ)
    (d : E) (hd : Function.Injective (fun i => L i d)) :
    Faithful (fun j i : Fin n => Real.exp (g (sample d j) + L i (normalize (sample d j)))) :=
  ExponentialMemory.samples_faithful g L normalize (sample d) 0 (stepSize n d • d)
    (fun j => by simp [normalize_sample, smul_smul])
    (fun _ _ hij => hd <| mul_left_cancel₀ (ne_of_gt (stepSize_pos n d)) <| by
      simpa [map_smul, smul_eq_mul] using hij)

theorem exists_faithful_samples {n : ℕ} (L : Fin n → E →ₗ[ℝ] ℝ)
    (hL : Function.Injective L) (g : E → ℝ) :
    ∃ s : Fin n → E,
      Faithful (fun j i => Real.exp (g (s j) + L i (normalize (s j)))) :=
  let ⟨d, hd⟩ := separating_direction L hL
  ⟨sample d, samples_faithful L g d hd⟩

end
end VerificationKernel.Mechanics.Recovered.SourceAdmittedQueries

end

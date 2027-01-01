import VerificationKernel.Kernel.Discovery.SourceMemory.DynamicKeyAndCertificate
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Normalized finite memory, decision admission, and source-image midpoints

Bilinear addressing binding (`NormalizedFiniteMemory`), reciprocal-scaled finite repeated
translations (`NormalizedDecisionAdmission`), and kernel-cover midpoint compensation
(`SourceImageMemory`).
-/

section

namespace VerificationKernel.Mechanics.Recovered.NormalizedFiniteMemory
open QueryMemory NormalizedRecordAdmission SharedRecordProbes
noncomputable section
variable {E V U W D : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
variable [AddCommGroup W] [Module ℝ W]

def key (z0 : V) (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W)
    (B : U →ₗ[ℝ] (W →ₗ[ℝ] ℝ)) (r : E) : DynamicKeyMemory.Key E :=
  (B.flip (K (prepared z0 A r))).comp (J.comp A)

def amplitude (z0 : V) (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W)
    (B : U →ₗ[ℝ] (W →ₗ[ℝ] ℝ)) (bias : V →ₗ[ℝ] ℝ) (r : E) : ℝ :=
  Real.exp (B (J z0) (K (prepared z0 A r)) + bias (prepared z0 A r))

theorem amplitude_pos (z0 : V) (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U)
    (K : V →ₗ[ℝ] W) (B : U →ₗ[ℝ] (W →ₗ[ℝ] ℝ))
    (bias : V →ₗ[ℝ] ℝ) (r : E) :
    0 < amplitude z0 A J K B bias r := Real.exp_pos _

theorem binding (z0 : V) (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U)
    (K : V →ₗ[ℝ] W) (B : U →ₗ[ℝ] (W →ₗ[ℝ] ℝ))
    (bias : V →ₗ[ℝ] ℝ) (g : U → ℝ) (s r : E) :
    weight (prepared z0 A) K (fun q => B q) bias g (J (prepared z0 A s)) r =
      DynamicKeyMemory.weight (key z0 A J K B) (amplitude z0 A J K B bias)
        (fun a => g (J (prepared z0 A a))) s r := by
  have hb : B (J (prepared z0 A s)) (K (prepared z0 A r)) =
      B (J z0) (K (prepared z0 A r)) + key z0 A J K B r (normalize s) := by
    simp only [prepared, key, map_add, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.flip_apply]; ring
  simp only [weight, address, LinearMap.add_apply, LinearMap.comp_apply,
    DynamicKeyMemory.weight, amplitude]
  rw [← Real.exp_add, hb]; congr 1; ring

theorem source_program (z0 : V) (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U)
    (K : V →ₗ[ℝ] W) (C : V →ₗ[ℝ] (D → ℝ))
    (B : U →ₗ[ℝ] (W →ₗ[ℝ] ℝ)) (bias : V →ₗ[ℝ] ℝ)
    (g : U → ℝ) (rho : E → D → ℝ) (xs w : List E) :
    let k := weight (prepared z0 A) K (fun q => B q) bias g
    let v := fun r => C (prepared z0 A r)
    let qr := fun r => J (prepared z0 A r)
    let keys := key z0 A J K B
    let amp := amplitude z0 A J K B bias
    (EndogenousMemory.source k v qr rho).fullTrace xs w =
      (DynamicKeyMemory.program keys amp (fun a => g (qr a)) v rho).fullTrace
        (DynamicKeyMemory.state keys amp v xs) w :=
  SourceFiniteCertificate.source_trace _ _ _ rho _ _ _ (binding z0 A J K B bias g) xs w

theorem complete_certificate (z0 : V) (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U)
    (K : V →ₗ[ℝ] W) (C : V →ₗ[ℝ] (D → ℝ))
    (B : U →ₗ[ℝ] (W →ₗ[ℝ] ℝ)) (bias : V →ₗ[ℝ] ℝ)
    (g : U → ℝ) (rho : E → D → ℝ)
    (h : NormalizedMemory.Separates z0 A J K C (fun q => B q) bias)
    (xs ys : List E) :
    let k := weight (prepared z0 A) K (fun q => B q) bias g
    let v := fun r => C (prepared z0 A r)
    let qr := fun r => J (prepared z0 A r)
    let state := DynamicKeyMemory.state (key z0 A J K B) (amplitude z0 A J K B bias) v
    ∃ n, n = SourceFiniteCertificate.comparisonSize (key z0 A J K B) xs ys ∧
      n ≤ xs.length + ys.length ∧ ∃ a b : Fin n → E,
      (∀ j, qr (b j) = qr (a j) ∧ k (qr (a j)) (a j) = k (qr (a j)) (b j) ∧
        ∃ i, v (a j) i ≠ v (b j) i) ∧
      (EndogenousMemory.PairedAgreement k v qr rho a b xs ys ↔ state xs = state ys) ∧
      ((∀ w, (EndogenousMemory.source k v qr rho).fullTrace xs w =
        (EndogenousMemory.source k v qr rho).fullTrace ys w) ↔ state xs = state ys) :=
  SourceFiniteCertificate.exists_certificate _ _ _ rho _ _ _
    (binding z0 A J K B bias g) (weight_positive _ K (fun q => B q) bias g)
    (NormalizedMemory.source_pairs z0 A J K C (fun q => B q) bias g h) xs ys

end
end VerificationKernel.Mechanics.Recovered.NormalizedFiniteMemory

end

section

namespace VerificationKernel.Mechanics.Recovered.NormalizedDecisionAdmission
open NormalizedRecordAdmission SharedRecordProbes
noncomputable section
variable {E V U W I : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
variable [AddCommGroup W] [Module ℝ W]

omit [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] in
/-- Exact reciprocal scaling admits a finite repetition inside the unit ball. -/
theorem reciprocal_shift (a u : E) :
    ∃ b : E, ∃ n : ℕ, 0 < n ∧
      normalize b = normalize a + (1 / (n : ℝ)) • u := by
  have hm : 0 < 1 - ‖normalize a‖ := sub_pos.mpr (normalize_lt a)
  obtain ⟨n, hn⟩ := exists_nat_gt (‖u‖ / (1 - ‖normalize a‖))
  have hnR : (0 : ℝ) < n := (div_nonneg (norm_nonneg u) hm.le).trans_lt hn
  have hsmall : ‖u‖ / (n : ℝ) < 1 - ‖normalize a‖ :=
    (div_lt_iff₀ hnR).mpr (by have := (div_lt_iff₀ hm).mp hn; nlinarith)
  have hb : ‖normalize a + (1 / (n : ℝ)) • u‖ < 1 := by
    have h := norm_add_le (normalize a) ((1 / (n : ℝ)) • u)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hnR), one_div_mul_eq_div] at h
    linarith
  obtain ⟨b, he⟩ := (Homeomorph.unitBall (E := E)).surjective
    ⟨normalize a + (1 / (n : ℝ)) • u, mem_ball_zero_iff.mpr hb⟩
  exact ⟨b, n, Nat.cast_pos.mp hnR, congrArg Subtype.val he⟩

/-- Shared query and scalar address constraints with attainable centered consumer directions. -/
def FiberOnto (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W)
    (C : V →ₗ[ℝ] (I → ℝ)) (pairing : U → W →ₗ[ℝ] ℝ)
    (bias : V →ₗ[ℝ] ℝ) (o : I) (q : U) : Prop :=
  ∀ t : I → ℝ, t o = 0 → ∃ u : E,
    J (A u) = 0 ∧ address K pairing bias q (A u) = 0 ∧
      ∀ i, C (A u) i - C (A u) o = t i

/-- Neutral record at every induced query together with its shared-role fiber surjectivity. -/
def Ready (z0 : V) (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W)
    (C : V →ₗ[ℝ] (I → ℝ)) (pairing : U → W →ₗ[ℝ] ℝ)
    (bias : V →ₗ[ℝ] ℝ) (o : I) : Prop :=
  ∀ a : E, ∃ b : E, J (prepared z0 A b) = J (prepared z0 A a) ∧
    (∀ i, C (prepared z0 A b) i = C (prepared z0 A b) o) ∧
      FiberOnto A J K C pairing bias o (J (prepared z0 A a))

/-- Realize a single joint nullspace direction as a finite repeated-record translation. -/
theorem realize_direction (z0 : V) (A : E →ₗ[ℝ] V)
    (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W) (C : V →ₗ[ℝ] (I → ℝ))
    (pairing : U → W →ₗ[ℝ] ℝ) (bias : V →ₗ[ℝ] ℝ) (g : U → ℝ)
    (o : I) (q : U) (a : E) (hqa : J (prepared z0 A a) = q)
    (neutral : ∀ i, C (prepared z0 A a) i = C (prepared z0 A a) o)
    (u : E) (hju : J (A u) = 0)
    (hlu : address K pairing bias q (A u) = 0)
    (t : I → ℝ)
    (hcu : ∀ i, C (A u) i - C (A u) o =
      t i / weight (prepared z0 A) K pairing bias g q a) :
    ∃ r : E, ∃ n : ℕ, 0 < n ∧ J (prepared z0 A r) = q ∧
      ∀ i, (n : ℝ) * DecisionMemory.increment o
        (weight (prepared z0 A) K pairing bias g) (fun s => C (prepared z0 A s))
        q r i = t i := by
  let k0 := weight (prepared z0 A) K pairing bias g q a
  have hk : k0 ≠ 0 := ne_of_gt (weight_positive _ _ _ _ _ q a)
  obtain ⟨r, n, hn, hr⟩ := reciprocal_shift a u
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hz := prepared_shift z0 A a r u (1 / (n : ℝ)) hr
  have hqr : J (prepared z0 A r) = q := by
    rw [hz, map_add, map_smul, hju, smul_zero, add_zero, hqa]
  have hkr : weight (prepared z0 A) K pairing bias g q r = k0 := by
    dsimp [weight, k0]; rw [hz, map_add, map_smul, hlu, smul_zero, add_zero]
  refine ⟨r, n, hn, hqr, fun i => ?_⟩
  have hc : C (prepared z0 A r) i - C (prepared z0 A r) o = (1 / (n : ℝ)) * (t i / k0) := by
    have hri : C (prepared z0 A r) i = C (prepared z0 A a) i + (1 / (n : ℝ)) * C (A u) i := by
      rw [hz, map_add, map_smul]; rfl
    have hro : C (prepared z0 A r) o = C (prepared z0 A a) o + (1 / (n : ℝ)) * C (A u) o := by
      rw [hz, map_add, map_smul]; rfl
    rw [hri, hro, ← hcu i, neutral i]; ring
  rw [DecisionMemory.increment, hkr, hc]; field_simp

theorem realize_translation (z0 : V) (A : E →ₗ[ℝ] V)
    (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W) (C : V →ₗ[ℝ] (I → ℝ))
    (pairing : U → W →ₗ[ℝ] ℝ) (bias : V →ₗ[ℝ] ℝ) (g : U → ℝ)
    (o : I) (q : U) (a : E) (hqa : J (prepared z0 A a) = q)
    (neutral : ∀ i, C (prepared z0 A a) i = C (prepared z0 A a) o)
    (onto : FiberOnto A J K C pairing bias o q)
    (t : I → ℝ) (ht : t o = 0) :
    ∃ r : E, ∃ n : ℕ, 0 < n ∧ J (prepared z0 A r) = q ∧
      ∀ i, (n : ℝ) * DecisionMemory.increment o
        (weight (prepared z0 A) K pairing bias g) (fun s => C (prepared z0 A s))
        q r i = t i :=
  let ⟨u, hju, hlu, hcu⟩ := onto
    (fun i => t i / weight (prepared z0 A) K pairing bias g q a) (by rw [ht, zero_div])
  realize_direction z0 A J K C pairing bias g o q a hqa neutral u hju hlu t hcu

theorem repeated_translations (z0 : V) (A : E →ₗ[ℝ] V)
    (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W) (C : V →ₗ[ℝ] (I → ℝ))
    (pairing : U → W →ₗ[ℝ] ℝ) (bias : V →ₗ[ℝ] ℝ) (g : U → ℝ)
    (o : I) (h : Ready z0 A J K C pairing bias o) :
    DecisionMemory.RepeatedTranslations o (weight (prepared z0 A) K pairing bias g)
      (fun r => C (prepared z0 A r)) (fun r => J (prepared z0 A r)) := fun a t ht =>
  let ⟨b, hq, hn, ho⟩ := h a
  realize_translation z0 A J K C pairing bias g o _ b hq hn ho t ht

variable [LinearOrder I] [Fintype I]

theorem future_iff_state (z0 : V) (A : E →ₗ[ℝ] V)
    (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W) (C : V →ₗ[ℝ] (I → ℝ))
    (pairing : U → W →ₗ[ℝ] ℝ) (bias : V →ₗ[ℝ] ℝ) (g : U → ℝ)
    (o : I) (h : Ready z0 A J K C pairing bias o) (xs ys : List E) :
    let k := weight (prepared z0 A) K pairing bias g
    let v := fun r => C (prepared z0 A r)
    let qr := fun r => J (prepared z0 A r)
    (∀ w, (DecisionMemory.source k v qr).fullTrace xs w =
      (DecisionMemory.source k v qr).fullTrace ys w) ↔
        DecisionMemory.state o k v qr xs = DecisionMemory.state o k v qr ys :=
  DecisionMemory.future_iff_state o _ _ _ (weight_positive _ _ _ _ _)
    (repeated_translations z0 A J K C pairing bias g o h) xs ys

end
end VerificationKernel.Mechanics.Recovered.NormalizedDecisionAdmission

end

section

namespace VerificationKernel.Mechanics.Recovered.SourceImageMemory
open NormalizedRecordAdmission SharedRecordProbes
noncomputable section
variable {E V U W I : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
variable [AddCommGroup W] [Module ℝ W]

omit [AddCommGroup V] [Module ℝ V] in
/-- Kernel-sum characterization: every content change has a representative leaving `P` fixed. -/
theorem kernel_cover_iff (P : E →ₗ[ℝ] U) (B : E →ₗ[ℝ] W) :
    P.ker ⊔ B.ker = ⊤ ↔ ∀ u : E, ∃ w : E, P w = 0 ∧ B w = B u := by
  constructor
  · intro h u
    obtain ⟨w, hw, z, hz, hsum⟩ := Submodule.mem_sup.mp (h ▸ Submodule.mem_top (x := u))
    exact ⟨w, LinearMap.mem_ker.mp hw, by rw [← hsum, map_add, LinearMap.mem_ker.mp hz, add_zero]⟩
  · intro h
    refine le_antisymm le_top fun u _ => ?_
    obtain ⟨w, hp, hb⟩ := h u
    exact Submodule.mem_sup.mpr ⟨w, LinearMap.mem_ker.mpr hp, u - w,
      LinearMap.mem_ker.mpr (by rw [map_sub, hb, sub_self]), by abel⟩

def centered (C : V →ₗ[ℝ] (I → ℝ)) (o : I) : V →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi (fun i => (LinearMap.proj i).comp C - (LinearMap.proj o).comp C)

def readMap (A : E →ₗ[ℝ] V) (C : V →ₗ[ℝ] (I → ℝ)) (o : I) :
    E →ₗ[ℝ] (I → ℝ) := (centered C o).comp A

def roleMap (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W)
    (pairing : U → W →ₗ[ℝ] ℝ) (bias : V →ₗ[ℝ] ℝ) (q : U) :
    E →ₗ[ℝ] (U × ℝ) := (J.comp A).prod ((address K pairing bias q).comp A)

def Compensates (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W)
    (C : V →ₗ[ℝ] (I → ℝ)) (pairing : U → W →ₗ[ℝ] ℝ)
    (bias : V →ₗ[ℝ] ℝ) (o : I) (q : U) : Prop :=
  (roleMap A J K pairing bias q).ker ⊔ (readMap A C o).ker = ⊤

def Ready (z0 : V) (A : E →ₗ[ℝ] V) (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W)
    (C : V →ₗ[ℝ] (I → ℝ)) (pairing : U → W →ₗ[ℝ] ℝ)
    (bias : V →ₗ[ℝ] ℝ) (o : I) : Prop :=
  ∀ a : E, ∃ b : E, J (prepared z0 A b) = J (prepared z0 A a) ∧
    (∀ i, C (prepared z0 A b) i = C (prepared z0 A b) o) ∧
      Compensates A J K C pairing bias o (J (prepared z0 A a))

omit [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] in
/-- Source-direction representative for a history relative to a neutral record `b`. -/
def displacement (k : U → E → ℝ) (q : U) (b : E) (xs : List E) : E :=
  (xs.map (fun r => k q r • (normalize r - normalize b))).sum

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W] in
theorem record_image (z0 : V) (A : E →ₗ[ℝ] V) (C : V →ₗ[ℝ] (I → ℝ))
    (o : I) (b : E) (neutral : ∀ i, C (prepared z0 A b) i = C (prepared z0 A b) o)
    (r : E) : readMap A C o (normalize r - normalize b) =
      fun i => C (prepared z0 A r) i - C (prepared z0 A r) o := by
  funext i
  have hn := neutral i
  simp only [prepared, map_add, Pi.add_apply] at hn
  change C (A (normalize r - normalize b)) i - C (A (normalize r - normalize b)) o = _
  simp only [map_sub, Pi.sub_apply, prepared, map_add, Pi.add_apply]; linarith

omit [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W] in
theorem history_image (z0 : V) (A : E →ₗ[ℝ] V) (C : V →ₗ[ℝ] (I → ℝ))
    (o : I) (k : U → E → ℝ) (q : U) (b : E)
    (neutral : ∀ i, C (prepared z0 A b) i = C (prepared z0 A b) o) (xs : List E) :
    readMap A C o (displacement k q b xs) =
      DecisionMemory.contrast o k (fun r => C (prepared z0 A r)) xs q := by
  funext i
  induction xs with
  | nil => simp [displacement, DecisionMemory.contrast, QueryMemory.build, QueryMemory.zero]
  | cons r xs ih =>
      have hd : displacement k q b (r :: xs) =
          k q r • (normalize r - normalize b) + displacement k q b xs := by
        simp only [displacement, List.map_cons, List.sum_cons]
      rw [hd, map_add, map_smul]
      change k q r * (readMap A C o (normalize r - normalize b)) i +
        (readMap A C o (displacement k q b xs)) i = _
      rw [record_image z0 A C o b neutral r, ih]
      dsimp [DecisionMemory.contrast, QueryMemory.build, QueryMemory.add]; ring

theorem admits_midpoints (z0 : V) (A : E →ₗ[ℝ] V)
    (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W) (C : V →ₗ[ℝ] (I → ℝ))
    (pairing : U → W →ₗ[ℝ] ℝ) (bias : V →ₗ[ℝ] ℝ) (g : U → ℝ)
    (o : I) (h : Ready z0 A J K C pairing bias o) :
    MidpointMemory.AdmitsMidpoints o (weight (prepared z0 A) K pairing bias g)
      (fun r => C (prepared z0 A r)) (fun r => J (prepared z0 A r)) := by
  intro xs ys a
  obtain ⟨b, hq, neutral, hc⟩ := h a
  let q := J (prepared z0 A a)
  let k := weight (prepared z0 A) K pairing bias g
  let u0 : E := -(1 / (2 * k q b)) • (displacement k q b xs + displacement k q b ys)
  obtain ⟨u, hp, hb⟩ := (kernel_cover_iff (roleMap A J K pairing bias q) (readMap A C o)).mp hc u0
  refine NormalizedDecisionAdmission.realize_direction z0 A J K C pairing bias g
    o q b hq neutral u (congrArg Prod.fst hp) (congrArg Prod.snd hp) _ fun i => ?_
  have hi := congrFun hb i
  dsimp only [u0] at hi
  rw [map_smul, map_add, history_image z0 A C o k q b neutral xs,
    history_image z0 A C o k q b neutral ys] at hi
  change C (A u) i - C (A u) o = _ at hi
  rw [hi]; dsimp [MidpointMemory.midpointShift, k, q]; ring

variable [LinearOrder I] [Fintype I]

theorem future_iff_state (z0 : V) (A : E →ₗ[ℝ] V)
    (J : V →ₗ[ℝ] U) (K : V →ₗ[ℝ] W) (C : V →ₗ[ℝ] (I → ℝ))
    (pairing : U → W →ₗ[ℝ] ℝ) (bias : V →ₗ[ℝ] ℝ) (g : U → ℝ)
    (o : I) (h : Ready z0 A J K C pairing bias o) (xs ys : List E) :
    let k := weight (prepared z0 A) K pairing bias g
    let v := fun r => C (prepared z0 A r)
    let qr := fun r => J (prepared z0 A r)
    (∀ w, (DecisionMemory.source k v qr).fullTrace xs w =
      (DecisionMemory.source k v qr).fullTrace ys w) ↔
        DecisionMemory.state o k v qr xs = DecisionMemory.state o k v qr ys :=
  MidpointMemory.future_iff_state o _ _ _ (weight_positive _ _ _ _ _)
    (admits_midpoints z0 A J K C pairing bias g o h) xs ys

end
end VerificationKernel.Mechanics.Recovered.SourceImageMemory

end

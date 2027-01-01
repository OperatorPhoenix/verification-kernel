import VerificationKernel.Kernel.Discovery.SourceMemory.NormalizedRecordAdmission
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Dynamic key memory and finite-history comparison certificates

Persistent finitely-supported key-packet state (`DynamicKeyMemory`) and finite dictionary
certificates binding two compared histories via paired source appends (`SourceFiniteCertificate`).
-/

section

namespace VerificationKernel.Mechanics.Recovered.DynamicKeyMemory
open QueryMemory NormalizedRecordAdmission
noncomputable section
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Key (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →ₗ[ℝ] ℝ
abbrev Packet (D : Type*) := ℝ × (D → ℝ)
abbrev State (E D : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Key E →₀ Packet D

def weight (key : E → Key E) (amp g : E → ℝ) (s r : E) : ℝ :=
  Real.exp (g s + key r (normalize s)) * amp r

def record (key : E → Key E) (amp : E → ℝ) (v : E → D → ℝ) (r : E) : State E D :=
  Finsupp.single (key r) (amp r, fun i => amp r * v r i)

def state (key : E → Key E) (amp : E → ℝ) (v : E → D → ℝ) : List E → State E D
  | [] => 0
  | r :: rs => state key amp v rs + record key amp v r

def evaluation (g : E → ℝ) (s : E) : State E D →ₗ[ℝ] Packet D :=
  Finsupp.lsum ℝ (fun l => Real.exp (g s + l (normalize s)) • LinearMap.id)

def field (g : E → ℝ) (f : State E D) : Field E D :=
  (fun s => (evaluation g s f).1, fun s => (evaluation g s f).2)

theorem evaluation_record (key : E → Key E) (amp g : E → ℝ)
    (v : E → D → ℝ) (s r : E) :
    evaluation g s (record key amp v r) =
      (weight key amp g s r, fun i => weight key amp g s r * v r i) := by
  simp only [evaluation, record, Finsupp.lsum_single, LinearMap.smul_apply,
    LinearMap.id_apply, Prod.smul_mk, smul_eq_mul, weight]
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem field_zero (g : E → ℝ) : field g (0 : State E D) = zero := by
  refine Prod.ext (funext fun s => by simp [field, zero])
    (funext fun s => funext fun i => by simp [field, zero])

theorem field_add_record (key : E → Key E) (amp g : E → ℝ)
    (v : E → D → ℝ) (f : State E D) (r : E) :
    field g (f + record key amp v r) = add (weight key amp g) v (field g f) r := by
  refine Prod.ext (funext fun s => by simp [field, map_add, evaluation_record, add])
    (funext fun s => funext fun i => by simp [field, map_add, evaluation_record, add])

theorem source_field (key : E → Key E) (amp g : E → ℝ)
    (v : E → D → ℝ) (xs : List E) :
    field g (state key amp v xs) = build (weight key amp g) v xs := by
  induction xs with
  | nil => exact field_zero g
  | cons r rs ih => simp only [state, field_add_record, ih, build]

theorem state_snoc (key : E → Key E) (amp : E → ℝ)
    (v : E → D → ℝ) (xs : List E) (r : E) :
    state key amp v (xs ++ [r]) = state key amp v xs + record key amp v r := by
  induction xs with
  | nil => simp [state]
  | cons a xs ih => simp only [List.cons_append, state, ih]; abel

def program (key : E → Key E) (amp g : E → ℝ) (v rho : E → D → ℝ) :
    Transducer (State E D) E (D → ℝ) Unit where
  step f r := f + record key amp v r
  out f r := fun i => rho r i + response (field g (f + record key amp v r)) r i
  obs _ := ()

theorem source_trace (key : E → Key E) (amp g : E → ℝ)
    (v rho : E → D → ℝ) (xs w : List E) :
    (EndogenousMemory.source (weight key amp g) v id rho).fullTrace xs w =
      (program key amp g v rho).fullTrace (state key amp v xs) w := by
  apply DecidingComposition.projection_fullTrace
  · exact state_snoc key amp v
  · intro ys r; funext i
    rw [EndogenousMemory.source_output]
    change _ = rho r i + response (field g (state key amp v ys + record key amp v r)) r i
    rw [← state_snoc, source_field]; rfl
  · intro _; rfl

theorem future_of_state (key : E → Key E) (amp g : E → ℝ)
    (v rho : E → D → ℝ) (xs ys : List E)
    (h : state key amp v xs = state key amp v ys) (w : List E) :
    (EndogenousMemory.source (weight key amp g) v id rho).fullTrace xs w =
      (EndogenousMemory.source (weight key amp g) v id rho).fullTrace ys w := by
  rw [source_trace, source_trace, h]

def atomic (key : E → Key E) (amp : E → ℝ) (l : Key E) (r : E) : ℝ := by
  classical
  exact if l = key r then amp r else 0

theorem state_apply (key : E → Key E) (amp : E → ℝ)
    (v : E → D → ℝ) (xs : List E) (l : Key E) :
    state key amp v xs l =
      ((build (atomic key amp) v xs).1 l, (build (atomic key amp) v xs).2 l) := by
  classical
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [state, Finsupp.add_apply, ih, record, Finsupp.single_apply, build, add, atomic]
    by_cases h : l = key r
    · simp only [if_pos h, if_pos h.symm]; rfl
    · simp only [if_neg h, if_neg (Ne.symm h), zero_mul, add_zero]

theorem state_zero_outside (key : E → Key E) (amp : E → ℝ)
    (v : E → D → ℝ) (xs : List E) (l : Key E)
    (h : ∀ r ∈ xs, l ≠ key r) : state key amp v xs l = 0 := by
  classical
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp [state, Finsupp.add_apply, ih (fun s hs => h s (List.mem_cons_of_mem r hs)),
      record, h r List.mem_cons_self]

end
end VerificationKernel.Mechanics.Recovered.DynamicKeyMemory

end

section

namespace VerificationKernel.Mechanics.Recovered.SourceFiniteCertificate
open QueryMemory QueryMemoryFeatures AccessibleMemory DynamicKeyMemory Finset
noncomputable section
variable {E D Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem pull_build {P R T : Type*} (k : P → R → ℝ) (v : R → D → ℝ)
    (q : T → P) (xs : List R) :
    pull q (build k v xs) = build (fun t r => k (q t) r) v xs := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    change add (fun t r => k (q t) r) v (pull q (build k v rs)) r = _
    rw [ih]; rfl

def localState (L : Fin n → Key E) (f : State E D) : Field (Fin n) D :=
  (fun i => (f (L i)).1, fun i => (f (L i)).2)

theorem local_source_state (L : Fin n → Key E) (key : E → Key E)
    (amp : E → ℝ) (v : E → D → ℝ) (xs : List E) :
    localState L (state key amp v xs) =
      build (fun i r => atomic key amp (L i) r) v xs := by
  rw [← pull_build (atomic key amp) v L xs]
  exact Prod.ext (funext fun i => congrArg Prod.fst (state_apply key amp v xs (L i)))
    (funext fun i => congrArg Prod.snd (state_apply key amp v xs (L i)))

def feature (g : E → ℝ) (L : Fin n → Key E) (s : E) (i : Fin n) : ℝ :=
  Real.exp (g s + L i (NormalizedRecordAdmission.normalize s))

theorem record_binding (key : E → Key E) (amp g : E → ℝ)
    (L : Fin n → Key E) (hL : Function.Injective L)
    (r : E) (hr : ∃ i, L i = key r) (s : E) :
    weight key amp g s r = ∑ i, feature g L s i * atomic key amp (L i) r := by
  classical
  obtain ⟨j, hj⟩ := hr
  simp [weight, feature, atomic, ← hj, hL.eq_iff]

theorem evaluate_build_on {P R I : Type*} [Fintype I]
    (k : P → R → ℝ) (phi : P → I → ℝ) (c : R → I → ℝ)
    (v : R → D → ℝ) (xs : List R)
    (hb : ∀ r ∈ xs, ∀ q, k q r = ∑ i, phi q i * c r i) :
    evaluate phi (build (fun i r => c r i) v xs) = build k v xs := by
  induction xs with
  | nil => exact evaluate_zero phi
  | cons r rs ih =>
    rw [build, evaluate_add, ih (fun s hs => hb s (List.mem_cons_of_mem r hs))]
    have hr := hb r List.mem_cons_self
    exact Prod.ext (funext fun q => by simp only [build, add, kernel, ← hr q])
      (funext fun q => funext fun i => by simp only [build, add, kernel, ← hr q])

theorem current_field (key : E → Key E) (amp g : E → ℝ)
    (v : E → D → ℝ) (L : Fin n → Key E) (hL : Function.Injective L)
    (xs : List E) (hc : ∀ r ∈ xs, ∃ i, L i = key r) :
    evaluate (feature g L) (localState L (state key amp v xs)) =
      build (weight key amp g) v xs := by
  rw [local_source_state]
  exact evaluate_build_on _ _ _ v xs fun r hr s => record_binding key amp g L hL r (hc r hr) s

theorem pull_source_field (k : Q → E → ℝ) (qr : E → Q) (v : E → D → ℝ)
    (key : E → Key E) (amp g : E → ℝ)
    (hb : ∀ s r, k (qr s) r = weight key amp g s r) (xs : List E) :
    pull qr (build k v xs) = build (weight key amp g) v xs := by
  rw [pull_build]; congr 1; exact funext fun s => funext (hb s)

theorem state_eq_of_local (key : E → Key E) (amp : E → ℝ)
    (v : E → D → ℝ) (L : Fin n → Key E) (xs ys : List E)
    (hc : ∀ r ∈ xs ++ ys, ∃ i, L i = key r)
    (h : localState L (state key amp v xs) = localState L (state key amp v ys)) :
    state key amp v xs = state key amp v ys := by
  classical
  refine Finsupp.ext fun l => ?_
  by_cases hl : ∃ i, L i = l
  · obtain ⟨i, rfl⟩ := hl
    exact Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i)
  · have hn : ∀ r ∈ xs ++ ys, l ≠ key r := fun r hr he =>
      let ⟨i, hi⟩ := hc r hr; hl ⟨i, hi.trans he.symm⟩
    rw [state_zero_outside key amp v xs l (fun r hr => hn r (List.mem_append_left _ hr)),
      state_zero_outside key amp v ys l (fun r hr => hn r (List.mem_append_right _ hr))]

def comparisonSize (key : E → Key E) (xs ys : List E) : ℕ := by
  classical
  exact ((xs ++ ys).map key).toFinset.card

theorem finite_current_cover (key : E → Key E) (xs ys : List E) :
    ∃ n, ∃ L : Fin n → Key E, Function.Injective L ∧
      (∀ r ∈ xs ++ ys, ∃ i, L i = key r) ∧
      n = comparisonSize key xs ys ∧ n ≤ xs.length + ys.length := by
  classical
  let S := ((xs ++ ys).map key).toFinset
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective,
    fun r hr => ⟨e ⟨key r, List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)⟩, by simp⟩,
    by simp [comparisonSize, S], by simpa [S] using List.toFinset_card_le ((xs ++ ys).map key)⟩

theorem state_of_pairs (k : Q → E → ℝ) (qr : E → Q) (v rho : E → D → ℝ)
    (key : E → Key E) (amp g : E → ℝ)
    (hb : ∀ s r, k (qr s) r = weight key amp g s r)
    (hk : ∀ q r, 0 < k q r)
    (L : Fin n → Key E) (hL : Function.Injective L) (xs ys : List E)
    (hc : ∀ r ∈ xs ++ ys, ∃ i, L i = key r)
    (a b : Fin n → E) (coord : Fin n → D)
    (hs : Faithful (fun j i => feature g L (a j) i))
    (hq : ∀ j, qr (b j) = qr (a j))
    (hm : ∀ j, k (qr (a j)) (a j) = k (qr (a j)) (b j))
    (hv : ∀ j, v (a j) (coord j) ≠ v (b j) (coord j))
    (h : EndogenousMemory.PairedAgreement k v qr rho a b xs ys) :
    state key amp v xs = state key amp v ys := by
  have hx := current_field key amp g v L hL xs fun r hr => hc r (List.mem_append_left _ hr)
  have hy := current_field key amp g v L hL ys fun r hr => hc r (List.mem_append_right _ hr)
  have hp (j : Fin n) :
      (build (weight key amp g) v xs).1 (a j) = (build (weight key amp g) v ys).1 (a j) ∧
      (build (weight key amp g) v xs).2 (a j) = (build (weight key amp g) v ys).2 (a j) := by
    rw [← pull_source_field k qr v key amp g hb xs, ← pull_source_field k qr v key amp g hb ys]
    exact EndogenousMemory.point_of_pair k v qr rho _ _ _ (a j) (b j) (coord j)
      (mass_nonneg k v hk xs _) (mass_nonneg k v hk ys _) (hk _ _) rfl (hq j)
      (hm j) (hv j) (h.1 j) (h.2 j)
  apply state_eq_of_local key amp v L xs ys hc
  apply evaluate_injective (fun j i => feature g L (a j) i) hs
  exact Prod.ext
    (funext fun j => (congrFun (congrArg Prod.fst hx) (a j)).trans
      ((hp j).1.trans (congrFun (congrArg Prod.fst hy) (a j)).symm))
    (funext fun j => (congrFun (congrArg Prod.snd hx) (a j)).trans
      ((hp j).2.trans (congrFun (congrArg Prod.snd hy) (a j)).symm))

theorem source_trace (k : Q → E → ℝ) (qr : E → Q) (v rho : E → D → ℝ)
    (key : E → Key E) (amp g : E → ℝ)
    (hb : ∀ s r, k (qr s) r = weight key amp g s r) (xs w : List E) :
    (EndogenousMemory.source k v qr rho).fullTrace xs w =
      (DynamicKeyMemory.program key amp g v rho).fullTrace (state key amp v xs) w := by
  have he : (fun s r => k (qr s) r) = weight key amp g := funext fun s => funext (hb s)
  rw [AccessibleMemory.source_trace, he, pull_source_field k qr v key amp g hb,
    ← EndogenousMemory.source_trace (weight key amp g) v id rho]
  exact DynamicKeyMemory.source_trace key amp g v rho xs w

theorem future_of_state (k : Q → E → ℝ) (qr : E → Q) (v rho : E → D → ℝ)
    (key : E → Key E) (amp g : E → ℝ)
    (hb : ∀ s r, k (qr s) r = weight key amp g s r) (xs ys : List E)
    (h : state key amp v xs = state key amp v ys) (w : List E) :
    (EndogenousMemory.source k v qr rho).fullTrace xs w =
      (EndogenousMemory.source k v qr rho).fullTrace ys w := by
  rw [source_trace k qr v rho key amp g hb, source_trace k qr v rho key amp g hb, h]

theorem pairs_iff_state (k : Q → E → ℝ) (qr : E → Q) (v rho : E → D → ℝ)
    (key : E → Key E) (amp g : E → ℝ)
    (hb : ∀ s r, k (qr s) r = weight key amp g s r)
    (hk : ∀ q r, 0 < k q r)
    (L : Fin n → Key E) (hL : Function.Injective L) (xs ys : List E)
    (hc : ∀ r ∈ xs ++ ys, ∃ i, L i = key r)
    (a b : Fin n → E) (coord : Fin n → D)
    (hs : Faithful (fun j i => feature g L (a j) i))
    (hq : ∀ j, qr (b j) = qr (a j))
    (hm : ∀ j, k (qr (a j)) (a j) = k (qr (a j)) (b j))
    (hv : ∀ j, v (a j) (coord j) ≠ v (b j) (coord j)) :
    EndogenousMemory.PairedAgreement k v qr rho a b xs ys ↔
      state key amp v xs = state key amp v ys := by
  refine ⟨state_of_pairs k qr v rho key amp g hb hk L hL xs ys hc a b coord hs hq hm hv, fun h => ?_⟩
  have hf := future_of_state k qr v rho key amp g hb xs ys h
  constructor <;> intro j
  · simpa [EndogenousMemory.source, Transducer.fullTrace, Transducer.trace] using hf [a j]
  · simpa [EndogenousMemory.source, Transducer.fullTrace, Transducer.trace] using hf [b j]

theorem exists_certificate (k : Q → E → ℝ) (qr : E → Q) (v rho : E → D → ℝ)
    (key : E → Key E) (amp g : E → ℝ)
    (hb : ∀ s r, k (qr s) r = weight key amp g s r)
    (hk : ∀ q r, 0 < k q r)
    (pairs : ∀ a, ∃ b i, qr b = qr a ∧ k (qr a) a = k (qr a) b ∧ v a i ≠ v b i)
    (xs ys : List E) :
    ∃ n, n = comparisonSize key xs ys ∧ n ≤ xs.length + ys.length ∧ ∃ a b : Fin n → E,
      (∀ j, qr (b j) = qr (a j) ∧ k (qr (a j)) (a j) = k (qr (a j)) (b j) ∧
        ∃ i, v (a j) i ≠ v (b j) i) ∧
      (EndogenousMemory.PairedAgreement k v qr rho a b xs ys ↔
        state key amp v xs = state key amp v ys) ∧
      ((∀ w, (EndogenousMemory.source k v qr rho).fullTrace xs w =
        (EndogenousMemory.source k v qr rho).fullTrace ys w) ↔
          state key amp v xs = state key amp v ys) := by
  classical
  obtain ⟨n, L, hL, hc, hnKeys, hn⟩ := finite_current_cover key xs ys
  obtain ⟨a, ha⟩ := SourceAdmittedQueries.exists_faithful_samples L hL g
  choose b i hq hm hv using fun j => pairs (a j)
  have he := pairs_iff_state k qr v rho key amp g hb hk L hL xs ys hc a b i ha hq hm hv
  refine ⟨n, hnKeys, hn, a, b, fun j => ⟨hq j, hm j, i j, hv j⟩, he,
    ⟨fun hf => he.mp ⟨fun j => by
        simpa [EndogenousMemory.source, Transducer.fullTrace, Transducer.trace] using hf [a j],
      fun j => by
        simpa [EndogenousMemory.source, Transducer.fullTrace, Transducer.trace] using hf [b j]⟩,
      fun h => future_of_state k qr v rho key amp g hb xs ys h⟩⟩

/-- A checked finite certificate supplies an explicit first-append distinguishing probe. -/
theorem distinguishing_probe (k : Q → E → ℝ) (qr : E → Q) (v rho : E → D → ℝ)
    (key : E → Key E) (amp : E → ℝ) (xs ys : List E) (a b : Fin n → E)
    (he : EndogenousMemory.PairedAgreement k v qr rho a b xs ys ↔
      state key amp v xs = state key amp v ys)
    (hne : state key amp v xs ≠ state key amp v ys) :
    ∃ j, EndogenousMemory.emit k v qr rho (build k v xs) (a j) ≠
        EndogenousMemory.emit k v qr rho (build k v ys) (a j) ∨
      EndogenousMemory.emit k v qr rho (build k v xs) (b j) ≠
        EndogenousMemory.emit k v qr rho (build k v ys) (b j) := by
  classical
  have hp : ¬ EndogenousMemory.PairedAgreement k v qr rho a b xs ys := fun h => hne (he.mp h)
  unfold EndogenousMemory.PairedAgreement at hp
  rcases not_and_or.mp hp with ha | hb
  · obtain ⟨j, hj⟩ := not_forall.mp ha; exact ⟨j, Or.inl hj⟩
  · obtain ⟨j, hj⟩ := not_forall.mp hb; exact ⟨j, Or.inr hj⟩

end
end VerificationKernel.Mechanics.Recovered.SourceFiniteCertificate

end

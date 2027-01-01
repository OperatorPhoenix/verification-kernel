import VerificationKernel.Kernel.Discovery.QueriedMemory.QueryMemoryFeatures

/-! Finite probe certificates and endogenous query/payload append memory. -/

section

/-! Exact finite probes, justified by a source-bound separating evaluation.
The pointwise two-append law and all-future correspondence remain owned. -/
namespace VerificationKernel.Mechanics.Recovered.QueryMemoryCertificate
open QueryMemory QueryMemoryFeatures
noncomputable section
variable {Q R D I : Type*} [Fintype I] {m : ℕ}

def ProbeAgreement (k : Q → R → ℝ) (v : R → D → ℝ) (sample : Fin m → Q)
    (a b : R) (xs ys : List R) : Prop :=
  (∀ j, query (build k v xs) (sample j) = query (build k v ys) (sample j)) ∧
  (∀ j, query (build k v (xs ++ [a])) (sample j) = query (build k v (ys ++ [a])) (sample j)) ∧
  (∀ j, query (build k v (xs ++ [b])) (sample j) = query (build k v (ys ++ [b])) (sample j))

theorem faithful_of_samples (phi : Q → I → ℝ) (sample : Fin m → Q)
    (hs : Faithful (fun j i => phi (sample j) i)) : Faithful phi := by
  intro a b h
  apply hs
  exact funext (fun j => congrFun h (sample j))

theorem mass_sample (k : Q → R → ℝ) (phi : Q → I → ℝ) (c : R → I → ℝ)
    (v : R → D → ℝ) (hb : ∀ q r, k q r = ∑ i, phi q i * c r i)
    (sample : Fin m → Q) (rs : List R) (j : Fin m) :
    (evaluate (fun t i => phi (sample t) i) (build (fun i r => c r i) v rs)).1 j =
      (build k v rs).1 (sample j) := by
  change (evaluate phi (build (fun i r => c r i) v rs)).1 (sample j) = _
  rw [source_field k phi c v hb]

theorem query_sample (k : Q → R → ℝ) (phi : Q → I → ℝ) (c : R → I → ℝ)
    (v : R → D → ℝ) (hb : ∀ q r, k q r = ∑ i, phi q i * c r i)
    (sample : Fin m → Q) (rs : List R) (j : Fin m) :
    query (evaluate (fun t i => phi (sample t) i) (build (fun i r => c r i) v rs)) j =
      query (build k v rs) (sample j) := by
  change query (evaluate phi (build (fun i r => c r i) v rs)) (sample j) = _
  rw [source_field k phi c v hb]

theorem coefficients_of_probes (k : Q → R → ℝ) (phi : Q → I → ℝ) (c : R → I → ℝ)
    (v : R → D → ℝ) (hb : ∀ q r, k q r = ∑ i, phi q i * c r i)
    (sample : Fin m → Q) (hs : Faithful (fun j i => phi (sample j) i))
    (hk : ∀ q r, 0 < k q r) (a b : R) (i : D) (hv : v a i ≠ v b i)
    (xs ys : List R) (hx : xs ≠ []) (hy : ys ≠ [])
    (hp : ProbeAgreement k v sample a b xs ys) :
    build (fun i r => c r i) v xs = build (fun i r => c r i) v ys := by
  let ps := fun j i => phi (sample j) i
  have hpos : ∀ j r, 0 < kernel ps c j r := fun j r => by rw [show kernel ps c j r = k (sample j) r from (hb _ _).symm]; exact hk _ _
  refine evaluate_injective ps hs (field_of_probes (kernel ps c) v hpos _ _
    (fun j => by rw [mass_sample k phi c v hb sample xs j]; exact mass_pos k v hk xs hx _)
    (fun j => by rw [mass_sample k phi c v hb sample ys j]; exact mass_pos k v hk ys hy _) a b i hv
    (fun j => by rw [query_sample k phi c v hb sample xs, query_sample k phi c v hb sample ys]; exact hp.1 j)
    (fun j => by rw [← evaluate_add, ← evaluate_add, ← build_snoc, ← build_snoc,
      query_sample k phi c v hb sample (xs ++ [a]), query_sample k phi c v hb sample (ys ++ [a])]; exact hp.2.1 j)
    (fun j => by rw [← evaluate_add, ← evaluate_add, ← build_snoc, ← build_snoc,
      query_sample k phi c v hb sample (xs ++ [b]), query_sample k phi c v hb sample (ys ++ [b])]; exact hp.2.2 j))

theorem probes_of_coefficients (k : Q → R → ℝ) (phi : Q → I → ℝ) (c : R → I → ℝ)
    (v : R → D → ℝ) (hb : ∀ q r, k q r = ∑ i, phi q i * c r i)
    (sample : Fin m → Q) (a b : R) (xs ys : List R)
    (he : build (fun i r => c r i) v xs = build (fun i r => c r i) v ys) :
    ProbeAgreement k v sample a b xs ys := by
  have hf : build k v xs = build k v ys := by
    rw [← source_field k phi c v hb xs, ← source_field k phi c v hb ys, he]
  refine ⟨fun _ => by rw [hf], ?_, ?_⟩
  · intro j; rw [build_snoc, build_snoc, hf]
  · intro j; rw [build_snoc, build_snoc, hf]

theorem probes_iff_future (k : Q → R → ℝ) (phi : Q → I → ℝ) (c : R → I → ℝ)
    (v : R → D → ℝ) (hb : ∀ q r, k q r = ∑ i, phi q i * c r i)
    (sample : Fin m → Q) (hs : Faithful (fun j i => phi (sample j) i))
    (hk : ∀ q r, 0 < k q r) (a b : R) (i : D) (hv : v a i ≠ v b i)
    (xs ys : List R) (hx : xs ≠ []) (hy : ys ≠ []) :
    ProbeAgreement k v sample a b xs ys ↔
      ∀ w, (source k v).fullTrace xs w = (source k v).fullTrace ys w := by
  rw [future_iff_coefficients k phi c v hb (faithful_of_samples phi sample hs) hk a b i hv xs ys hx hy]
  exact ⟨coefficients_of_probes k phi c v hb sample hs hk a b i hv xs ys hx hy,
    probes_of_coefficients k phi c v hb sample a b xs ys⟩

end
end VerificationKernel.Mechanics.Recovered.QueryMemoryCertificate

end

section

/-! The appended source record supplies the query, address, payload and residual.
Only record appends are events. Finite exact probes require admitted paired roles. -/
namespace VerificationKernel.Mechanics.Recovered.EndogenousMemory
open QueryMemory QueryMemoryFeatures
noncomputable section
variable {Q R D I : Type*} [Fintype I] {m : ℕ}

def emit (k : Q → R → ℝ) (v : R → D → ℝ) (qr : R → Q)
    (rho : R → D → ℝ) (f : Field Q D) (r : R) : D → ℝ :=
  fun i => rho r i + response (add k v f r) (qr r) i

def source (k : Q → R → ℝ) (v : R → D → ℝ) (qr : R → Q)
    (rho : R → D → ℝ) : Transducer (List R) R (D → ℝ) Unit where
  step rs r := rs ++ [r]
  out rs r := emit k v qr rho (build k v rs) r
  obs _ := ()

def program (k : Q → R → ℝ) (v : R → D → ℝ) (qr : R → Q)
    (rho : R → D → ℝ) : Transducer (Field Q D) R (D → ℝ) Unit where
  step f r := add k v f r
  out f r := emit k v qr rho f r
  obs _ := ()

def compiled (phi : Q → I → ℝ) (c : R → I → ℝ) (v : R → D → ℝ)
    (qr : R → Q) (rho : R → D → ℝ) : Transducer (Field I D) R (D → ℝ) Unit where
  step f r := add (fun i r => c r i) v f r
  out f r := emit (kernel phi c) v qr rho (evaluate phi f) r
  obs _ := ()

theorem source_output (k : Q → R → ℝ) (v : R → D → ℝ) (qr : R → Q)
    (rho : R → D → ℝ) (rs : List R) (r : R) (i : D) :
    (source k v qr rho).out rs r i =
      rho r i + response (build k v (rs ++ [r])) (qr r) i := by
  rw [build_snoc]; rfl

theorem source_trace (k : Q → R → ℝ) (v : R → D → ℝ) (qr : R → Q)
    (rho : R → D → ℝ) (rs : List R) (w : List R) :
    (source k v qr rho).fullTrace rs w =
      (program k v qr rho).fullTrace (build k v rs) w := by
  apply DecidingComposition.projection_fullTrace
  · intro xs r; exact build_snoc k v xs r
  · intro xs r; rfl
  · intro xs; rfl

theorem compiled_trace (phi : Q → I → ℝ) (c : R → I → ℝ) (v : R → D → ℝ)
    (qr : R → Q) (rho : R → D → ℝ) (f : Field I D) (w : List R) :
    (compiled phi c v qr rho).fullTrace f w =
      (program (kernel phi c) v qr rho).fullTrace (evaluate phi f) w := by
  apply DecidingComposition.projection_fullTrace
  · intro z r; exact evaluate_add phi c v z r
  · intro z r; rfl
  · intro z; rfl

theorem source_compiled_trace (k : Q → R → ℝ) (phi : Q → I → ℝ) (c : R → I → ℝ)
    (v : R → D → ℝ) (hb : ∀ q r, k q r = ∑ i, phi q i * c r i)
    (qr : R → Q) (rho : R → D → ℝ) (rs : List R) (w : List R) :
    (source k v qr rho).fullTrace rs w =
      (compiled phi c v qr rho).fullTrace (build (fun i r => c r i) v rs) w := by
  have he : k = kernel phi c := funext (fun q => funext (hb q))
  rw [he, source_trace, compiled_trace, evaluate_build]

/-- Two equal-mass append observations replace the free current-query premise. -/
theorem mass_moment_of_pair (Z Y Z' Y' a p t : ℝ)
    (hZ : 0 ≤ Z) (hZ' : 0 ≤ Z') (ha : 0 < a) (hpt : p ≠ t)
    (hp : (Y+a*p)/(Z+a) = (Y'+a*p)/(Z'+a))
    (ht : (Y+a*t)/(Z+a) = (Y'+a*t)/(Z'+a)) : Z = Z' ∧ Y = Y' := by
  have hz := ne_of_gt (add_pos_of_nonneg_of_pos hZ ha)
  have hz' := ne_of_gt (add_pos_of_nonneg_of_pos hZ' ha)
  have hp' := (div_eq_div_iff hz hz').mp hp
  have ht' := (div_eq_div_iff hz hz').mp ht
  have hd : a*(p-t)*(Z'-Z)=0 := by nlinarith [hp', ht']
  have he : Z = Z' := (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left
    (mul_ne_zero (ne_of_gt ha) (sub_ne_zero.mpr hpt)))).symm
  refine ⟨he, ?_⟩
  rw [← he] at hp
  exact add_right_cancel ((div_left_inj' hz).mp hp)

theorem point_of_pair (k : Q → R → ℝ) (v : R → D → ℝ) (qr : R → Q)
    (rho : R → D → ℝ) (f g : Field Q D) (q : Q) (a b : R) (i : D)
    (hf : 0 ≤ f.1 q) (hg : 0 ≤ g.1 q) (hk : 0 < k q a)
    (hqa : qr a = q) (hqb : qr b = q) (hmass : k q a = k q b)
    (hv : v a i ≠ v b i)
    (ha : emit k v qr rho f a = emit k v qr rho g a)
    (hb : emit k v qr rho f b = emit k v qr rho g b) :
    f.1 q = g.1 q ∧ f.2 q = g.2 q := by
  have hpa (j : D) : (f.2 q j+k q a*v a j)/(f.1 q+k q a) =
      (g.2 q j+k q a*v a j)/(g.1 q+k q a) := by
    have h := congrFun ha j
    simp only [emit, response, add, hqa] at h
    exact add_left_cancel h
  have hpb (j : D) : (f.2 q j+k q a*v b j)/(f.1 q+k q a) =
      (g.2 q j+k q a*v b j)/(g.1 q+k q a) := by
    have h := congrFun hb j
    simp only [emit, response, add, hqb, ← hmass] at h
    exact add_left_cancel h
  have hz := (mass_moment_of_pair _ _ _ _ _ _ _ hf hg hk hv (hpa i) (hpb i)).1
  refine ⟨hz, ?_⟩
  funext j
  have h := hpa j
  rw [← hz] at h
  exact add_right_cancel ((div_left_inj' (ne_of_gt (add_pos_of_nonneg_of_pos hf hk))).mp h)

def PairedAgreement (k : Q → R → ℝ) (v : R → D → ℝ) (qr : R → Q)
    (rho : R → D → ℝ) (a b : Fin m → R) (xs ys : List R) : Prop :=
  (∀ j, emit k v qr rho (build k v xs) (a j) = emit k v qr rho (build k v ys) (a j)) ∧
  (∀ j, emit k v qr rho (build k v xs) (b j) = emit k v qr rho (build k v ys) (b j))

theorem coefficients_of_pairs (k : Q → R → ℝ) (phi : Q → I → ℝ) (c : R → I → ℝ)
    (v : R → D → ℝ) (hb : ∀ q r, k q r = ∑ i, phi q i * c r i)
    (qr : R → Q) (rho : R → D → ℝ) (sample : Fin m → Q)
    (hs : Faithful (fun j i => phi (sample j) i)) (hk : ∀ q r, 0 < k q r)
    (a b : Fin m → R) (coord : Fin m → D)
    (hqa : ∀ j, qr (a j) = sample j) (hqb : ∀ j, qr (b j) = sample j)
    (hm : ∀ j, k (sample j) (a j) = k (sample j) (b j))
    (hv : ∀ j, v (a j) (coord j) ≠ v (b j) (coord j))
    (xs ys : List R) (hp : PairedAgreement k v qr rho a b xs ys) :
    build (fun i r => c r i) v xs = build (fun i r => c r i) v ys := by
  have hpoint j := point_of_pair k v qr rho (build k v xs) (build k v ys) (sample j)
    (a j) (b j) (coord j) (mass_nonneg k v hk xs _) (mass_nonneg k v hk ys _)
    (hk _ _) (hqa j) (hqb j) (hm j) (hv j) (hp.1 j) (hp.2 j)
  apply evaluate_injective (fun j i => phi (sample j) i) hs
  apply Prod.ext
  · funext j
    change (evaluate phi (build (fun i r => c r i) v xs)).1 (sample j) =
      (evaluate phi (build (fun i r => c r i) v ys)).1 (sample j)
    rw [source_field k phi c v hb, source_field k phi c v hb]
    exact (hpoint j).1
  · funext j i
    change (evaluate phi (build (fun i r => c r i) v xs)).2 (sample j) i =
      (evaluate phi (build (fun i r => c r i) v ys)).2 (sample j) i
    rw [source_field k phi c v hb, source_field k phi c v hb]
    exact congrFun (hpoint j).2 i

theorem pairs_of_coefficients (k : Q → R → ℝ) (phi : Q → I → ℝ) (c : R → I → ℝ)
    (v : R → D → ℝ) (hb : ∀ q r, k q r = ∑ i, phi q i * c r i)
    (qr : R → Q) (rho : R → D → ℝ) (a b : Fin m → R) (xs ys : List R)
    (he : build (fun i r => c r i) v xs = build (fun i r => c r i) v ys) :
    PairedAgreement k v qr rho a b xs ys := by
  have hf : build k v xs = build k v ys := by
    rw [← source_field k phi c v hb xs, ← source_field k phi c v hb ys, he]
  exact ⟨fun _ => by rw [hf], fun _ => by rw [hf]⟩

theorem future_iff_coefficients (k : Q → R → ℝ) (phi : Q → I → ℝ) (c : R → I → ℝ)
    (v : R → D → ℝ) (hb : ∀ q r, k q r = ∑ i, phi q i * c r i)
    (qr : R → Q) (rho : R → D → ℝ) (sample : Fin m → Q)
    (hs : Faithful (fun j i => phi (sample j) i)) (hk : ∀ q r, 0 < k q r)
    (a b : Fin m → R) (coord : Fin m → D)
    (hqa : ∀ j, qr (a j) = sample j) (hqb : ∀ j, qr (b j) = sample j)
    (hm : ∀ j, k (sample j) (a j) = k (sample j) (b j))
    (hv : ∀ j, v (a j) (coord j) ≠ v (b j) (coord j)) (xs ys : List R) :
    (∀ w, (source k v qr rho).fullTrace xs w = (source k v qr rho).fullTrace ys w) ↔
      build (fun i r => c r i) v xs = build (fun i r => c r i) v ys := by
  constructor
  · intro h
    apply coefficients_of_pairs k phi c v hb qr rho sample hs hk a b coord hqa hqb hm hv xs ys
    constructor
    · intro j
      simpa [source, Transducer.fullTrace, Transducer.trace] using h [a j]
    · intro j
      simpa [source, Transducer.fullTrace, Transducer.trace] using h [b j]
  · intro he w
    rw [source_compiled_trace k phi c v hb, source_compiled_trace k phi c v hb, he]

theorem pairs_iff_future (k : Q → R → ℝ) (phi : Q → I → ℝ) (c : R → I → ℝ)
    (v : R → D → ℝ) (hb : ∀ q r, k q r = ∑ i, phi q i * c r i)
    (qr : R → Q) (rho : R → D → ℝ) (sample : Fin m → Q)
    (hs : Faithful (fun j i => phi (sample j) i)) (hk : ∀ q r, 0 < k q r)
    (a b : Fin m → R) (coord : Fin m → D)
    (hqa : ∀ j, qr (a j) = sample j) (hqb : ∀ j, qr (b j) = sample j)
    (hm : ∀ j, k (sample j) (a j) = k (sample j) (b j))
    (hv : ∀ j, v (a j) (coord j) ≠ v (b j) (coord j)) (xs ys : List R) :
    PairedAgreement k v qr rho a b xs ys ↔
      ∀ w, (source k v qr rho).fullTrace xs w = (source k v qr rho).fullTrace ys w := by
  rw [future_iff_coefficients k phi c v hb qr rho sample hs hk a b coord hqa hqb hm hv]
  exact ⟨coefficients_of_pairs k phi c v hb qr rho sample hs hk a b coord hqa hqb hm hv xs ys,
    pairs_of_coefficients k phi c v hb qr rho a b xs ys⟩

end
end VerificationKernel.Mechanics.Recovered.EndogenousMemory

end

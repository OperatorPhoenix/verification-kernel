import VerificationKernel.Kernel.Composition.SelectedTransition
import VerificationKernel.Kernel.Numerics.NativeAlgebra
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Exact query/append future state, finite kernel feature expansions, and singleton retrieval demand. -/

section

/-! Exact query/append future state. Append algebra and generic simulation are
owned; the new converse requires two admitted distinct payloads. -/
namespace VerificationKernel.Mechanics.Recovered.QueryMemory
noncomputable section
variable {Q R D : Type*}

abbrev Field (Q D : Type*) := (Q → ℝ) × (Q → D → ℝ)

def zero : Field Q D := (fun _ => 0, fun _ _ => 0)

def add (k : Q → R → ℝ) (v : R → D → ℝ) (f : Field Q D) (r : R) : Field Q D :=
  (fun q => f.1 q + k q r, fun q i => f.2 q i + k q r * v r i)

def build (k : Q → R → ℝ) (v : R → D → ℝ) : List R → Field Q D
  | [] => zero
  | r :: rs => add k v (build k v rs) r

def response (f : Field Q D) (q : Q) : D → ℝ := fun i => f.2 q i / f.1 q

def query (f : Field Q D) (q : Q) : Option (D → ℝ) :=
  if 0 < f.1 q then some (response f q) else none

theorem add_comm (k : Q → R → ℝ) (v : R → D → ℝ) (f : Field Q D) (a b : R) :
    add k v (add k v f a) b = add k v (add k v f b) a := by
  apply Prod.ext <;> funext q
  · simp only [add]; ring
  · funext i; simp only [add]; ring

theorem build_snoc (k : Q → R → ℝ) (v : R → D → ℝ) (rs : List R) (r : R) :
    build k v (rs ++ [r]) = add k v (build k v rs) r := by
  induction rs with
  | nil => rfl
  | cons a rs ih => simpa only [List.cons_append, build, ih] using add_comm k v (build k v rs) r a

theorem mass_nonneg (k : Q → R → ℝ) (v : R → D → ℝ)
    (hk : ∀ q r, 0 < k q r) (rs : List R) (q : Q) : 0 ≤ (build k v rs).1 q := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih => exact add_nonneg ih (hk q r).le

theorem mass_pos (k : Q → R → ℝ) (v : R → D → ℝ)
    (hk : ∀ q r, 0 < k q r) (rs : List R) (hn : rs ≠ []) (q : Q) :
    0 < (build k v rs).1 q := by
  cases rs with
  | nil => exact (hn rfl).elim
  | cons r rs => exact add_pos_of_nonneg_of_pos (mass_nonneg k v hk rs q) (hk q r)

theorem query_eq_iff (f g : Field Q D) (q : Q) (hf : 0 < f.1 q) (hg : 0 < g.1 q) :
    query f q = query g q ↔ response f q = response g q := by
  simp [query, hf, hg]

/-- Reuses RC-Q1; neither append mass nor payload may be independently rebound. -/
theorem same_append_iff (Z Y Z' Y' a p : ℝ) (hZ : 0 < Z) (hZ' : 0 < Z')
    (ha : 0 < a) (hm : Y / Z = Y' / Z') :
    (Y + a*p)/(Z+a) = (Y' + a*p)/(Z'+a) ↔ Z = Z' ∨ p = Y/Z := by
  have hz : Z ≠ 0 := ne_of_gt hZ
  have hz' : Z' ≠ 0 := ne_of_gt hZ'
  have hza : Z+a ≠ 0 := ne_of_gt (add_pos hZ ha)
  have hza' : Z'+a ≠ 0 := ne_of_gt (add_pos hZ' ha)
  have h₁ := append_response Z Y a p hz hza
  have h₂ := append_response Z' Y' a p hz' hza'
  rw [← hm] at h₂
  have hd : (Y+a*p)/(Z+a) - (Y'+a*p)/(Z'+a) =
      a*(Z'-Z)*(p-Y/Z)/((Z+a)*(Z'+a)) := by
    calc
      _ = (a/(Z+a)-a/(Z'+a))*(p-Y/Z) := by nlinarith [h₁, h₂]
      _ = _ := by field_simp; ring
  rw [← sub_eq_zero, hd]
  simp [div_eq_zero_iff, mul_eq_zero, ne_of_gt ha, hza, hza', sub_eq_zero, eq_comm]

theorem mass_of_two_probes (Z Y Z' Y' a b p t : ℝ)
    (hZ : 0 < Z) (hZ' : 0 < Z') (ha : 0 < a) (hb : 0 < b)
    (hpt : p ≠ t) (hm : Y/Z = Y'/Z')
    (hp : (Y+a*p)/(Z+a) = (Y'+a*p)/(Z'+a))
    (ht : (Y+b*t)/(Z+b) = (Y'+b*t)/(Z'+b)) : Z = Z' := by
  rcases (same_append_iff Z Y Z' Y' a p hZ hZ' ha hm).mp hp with h | h
  · exact h
  rcases (same_append_iff Z Y Z' Y' b t hZ hZ' hb hm).mp ht with h' | h'
  · exact h'
  exact (hpt (h.trans h'.symm)).elim

theorem field_of_probes (k : Q → R → ℝ) (v : R → D → ℝ)
    (hk : ∀ q r, 0 < k q r) (f g : Field Q D)
    (hf : ∀ q, 0 < f.1 q) (hg : ∀ q, 0 < g.1 q)
    (a b : R) (i : D) (hv : v a i ≠ v b i)
    (hnow : ∀ q, query f q = query g q)
    (ha : ∀ q, query (add k v f a) q = query (add k v g a) q)
    (hb : ∀ q, query (add k v f b) q = query (add k v g b) q) : f = g := by
  have hm q := (query_eq_iff f g q (hf q) (hg q)).mp (hnow q)
  have hz q : f.1 q = g.1 q := by
    have hpa := (query_eq_iff _ _ q (add_pos (hf q) (hk q a))
      (add_pos (hg q) (hk q a))).mp (ha q)
    have hpb := (query_eq_iff _ _ q (add_pos (hf q) (hk q b))
      (add_pos (hg q) (hk q b))).mp (hb q)
    exact mass_of_two_probes _ _ _ _ _ _ _ _ (hf q) (hg q) (hk q a) (hk q b)
      hv (congrFun (hm q) i) (congrFun hpa i) (congrFun hpb i)
  apply Prod.ext (funext hz)
  funext q j
  have h := congrFun (hm q) j
  change f.2 q j / f.1 q = g.2 q j / g.1 q at h
  rw [← hz q] at h
  exact (div_left_inj' (ne_of_gt (hf q))).mp h

def source (k : Q → R → ℝ) (v : R → D → ℝ) :
    Transducer (List R) (Q ⊕ R) (Option (D → ℝ)) Unit where
  step rs e := match e with | .inl _ => rs | .inr r => rs ++ [r]
  out rs e := match e with | .inl q => query (build k v rs) q | .inr _ => none
  obs _ := ()

def program (k : Q → R → ℝ) (v : R → D → ℝ) :
    Transducer (Field Q D) (Q ⊕ R) (Option (D → ℝ)) Unit where
  step f e := match e with | .inl _ => f | .inr r => add k v f r
  out f e := match e with | .inl q => query f q | .inr _ => none
  obs _ := ()

theorem source_trace (k : Q → R → ℝ) (v : R → D → ℝ) (rs : List R) (w : List (Q ⊕ R)) :
    (source k v).fullTrace rs w = (program k v).fullTrace (build k v rs) w := by
  apply DecidingComposition.projection_fullTrace
  · intro xs e; cases e with
    | inl q => rfl
    | inr r => exact build_snoc k v xs r
  · intro xs e; cases e <;> rfl
  · intro xs; rfl

theorem field_of_short_traces (k : Q → R → ℝ) (v : R → D → ℝ)
    (hk : ∀ q r, 0 < k q r) (a b : R) (i : D) (hv : v a i ≠ v b i)
    (xs ys : List R) (hx : xs ≠ []) (hy : ys ≠ [])
    (h : ∀ w : List (Q ⊕ R), w.length ≤ 2 →
      (source k v).fullTrace xs w = (source k v).fullTrace ys w) : build k v xs = build k v ys := by
  apply field_of_probes k v hk _ _ (mass_pos k v hk xs hx) (mass_pos k v hk ys hy) a b i hv
  · intro q
    simpa [source, Transducer.fullTrace, Transducer.trace] using h [.inl q] (by simp)
  · intro q
    simpa [source, Transducer.fullTrace, Transducer.trace, build_snoc] using h [.inr a,.inl q] (by simp)
  · intro q
    simpa [source, Transducer.fullTrace, Transducer.trace, build_snoc] using h [.inr b,.inl q] (by simp)

theorem future_iff_field (k : Q → R → ℝ) (v : R → D → ℝ)
    (hk : ∀ q r, 0 < k q r) (a b : R) (i : D) (hv : v a i ≠ v b i)
    (xs ys : List R) (hx : xs ≠ []) (hy : ys ≠ []) :
    (∀ w, (source k v).fullTrace xs w = (source k v).fullTrace ys w) ↔
      build k v xs = build k v ys := by
  constructor
  · intro h; exact field_of_short_traces k v hk a b i hv xs ys hx hy (fun w _ => h w)
  · intro h w; rw [source_trace, source_trace, h]

theorem short_iff_future (k : Q → R → ℝ) (v : R → D → ℝ)
    (hk : ∀ q r, 0 < k q r) (a b : R) (i : D) (hv : v a i ≠ v b i)
    (xs ys : List R) (hx : xs ≠ []) (hy : ys ≠ []) :
    (∀ w : List (Q ⊕ R), w.length ≤ 2 →
      (source k v).fullTrace xs w = (source k v).fullTrace ys w) ↔
      (∀ w, (source k v).fullTrace xs w = (source k v).fullTrace ys w) := by
  constructor
  · intro h
    exact (future_iff_field k v hk a b i hv xs ys hx hy).mpr
      (field_of_short_traces k v hk a b i hv xs ys hx hy h)
  · exact fun h w _ => h w

theorem short_witness (k : Q → R → ℝ) (v : R → D → ℝ)
    (hk : ∀ q r, 0 < k q r) (a b : R) (i : D) (hv : v a i ≠ v b i)
    (xs ys : List R) (hx : xs ≠ []) (hy : ys ≠ []) (hne : build k v xs ≠ build k v ys) :
    ∃ w : List (Q ⊕ R), w.length ≤ 2 ∧
      (source k v).fullTrace xs w ≠ (source k v).fullTrace ys w := by
  by_contra h
  push Not at h
  exact hne (field_of_short_traces k v hk a b i hv xs ys hx hy h)

def available (rs : List R) : Bool := !rs.isEmpty

def constantProgram (c : D → ℝ) : Transducer Bool (Q ⊕ R) (Option (D → ℝ)) Unit where
  step present e := match e with | .inl _ => present | .inr _ => true
  out present e := match e with | .inl _ => if present then some c else none | .inr _ => none
  obs _ := ()

theorem constant_moment (k : Q → R → ℝ) (v : R → D → ℝ) (c : D → ℝ)
    (hc : ∀ r, v r = c) (rs : List R) (q : Q) (i : D) :
    (build k v rs).2 q i = (build k v rs).1 q * c i := by
  induction rs with
  | nil => simp [build, zero]
  | cons r rs ih => simp only [build, add, ih, hc r]; ring

theorem constant_query (k : Q → R → ℝ) (v : R → D → ℝ)
    (hk : ∀ q r, 0 < k q r) (c : D → ℝ) (hc : ∀ r, v r = c) (rs : List R) (q : Q) :
    query (build k v rs) q = if available rs then some c else none := by
  cases rs with
  | nil => simp [query, build, zero, available]
  | cons r rs =>
    have hp := mass_pos k v hk (r::rs) (by simp) q
    have he : response (build k v (r::rs)) q = c := by
      funext i
      unfold response
      rw [constant_moment k v c hc]
      field_simp
    simp [query, hp, he, available]

theorem constant_trace (k : Q → R → ℝ) (v : R → D → ℝ)
    (hk : ∀ q r, 0 < k q r) (c : D → ℝ) (hc : ∀ r, v r = c)
    (rs : List R) (w : List (Q ⊕ R)) :
    (source k v).fullTrace rs w = (constantProgram c).fullTrace (available rs) w := by
  apply DecidingComposition.projection_fullTrace
  · intro xs e; cases e <;> simp [source, constantProgram, available]
  · intro xs e; cases e with
    | inl q => exact constant_query k v hk c hc xs q
    | inr r => rfl
  · intro xs; rfl

end
end VerificationKernel.Mechanics.Recovered.QueryMemory

end

section

/-! A source-proved finite kernel expansion yields an accumulating coefficient
program. Basis faithfulness is separate from source/kernel positivity. -/
namespace VerificationKernel.Mechanics.Recovered.QueryMemoryFeatures
open QueryMemory Finset
noncomputable section
variable {Q R D I : Type*} [Fintype I]

def kernel (phi : Q → I → ℝ) (c : R → I → ℝ) (q : Q) (r : R) : ℝ :=
  ∑ j, phi q j * c r j

def evaluate (phi : Q → I → ℝ) (f : Field I D) : Field Q D :=
  (fun q => ∑ j, phi q j * f.1 j, fun q i => ∑ j, phi q j * f.2 j i)

def compiled (phi : Q → I → ℝ) (c : R → I → ℝ) (v : R → D → ℝ) :
    Transducer (Field I D) (Q ⊕ R) (Option (D → ℝ)) Unit where
  step f e := match e with | .inl _ => f | .inr r => add (fun j r => c r j) v f r
  out f e := match e with | .inl q => query (evaluate phi f) q | .inr _ => none
  obs _ := ()

theorem evaluate_zero (phi : Q → I → ℝ) : evaluate phi (zero : Field I D) = zero := by
  apply Prod.ext <;> funext q
  · simp [evaluate, zero]
  · funext i; simp [evaluate, zero]

theorem evaluate_add (phi : Q → I → ℝ) (c : R → I → ℝ) (v : R → D → ℝ)
    (f : Field I D) (r : R) :
    evaluate phi (add (fun j r => c r j) v f r) = add (kernel phi c) v (evaluate phi f) r := by
  apply Prod.ext <;> funext q
  · simp [evaluate, add, kernel, mul_add, sum_add_distrib]
  · funext i
    simp only [evaluate, add, kernel, mul_add, sum_add_distrib]
    rw [Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _; ring

theorem evaluate_build (phi : Q → I → ℝ) (c : R → I → ℝ) (v : R → D → ℝ) (rs : List R) :
    evaluate phi (build (fun j r => c r j) v rs) = build (kernel phi c) v rs := by
  induction rs with
  | nil => exact evaluate_zero phi
  | cons r rs ih => simp only [build, evaluate_add, ih]

theorem source_field (k : Q → R → ℝ) (phi : Q → I → ℝ) (c : R → I → ℝ)
    (v : R → D → ℝ) (hb : ∀ q r, k q r = ∑ j, phi q j * c r j) (rs : List R) :
    evaluate phi (build (fun j r => c r j) v rs) = build k v rs := by
  have he : k = kernel phi c := funext (fun q => funext (hb q))
  rw [he]
  exact evaluate_build phi c v rs

theorem compiled_trace (phi : Q → I → ℝ) (c : R → I → ℝ) (v : R → D → ℝ)
    (f : Field I D) (w : List (Q ⊕ R)) :
    (compiled phi c v).fullTrace f w = (program (kernel phi c) v).fullTrace (evaluate phi f) w := by
  apply DecidingComposition.projection_fullTrace
  · intro z e; cases e with
    | inl q => rfl
    | inr r => exact evaluate_add phi c v z r
  · intro z e; cases e <;> rfl
  · intro z; rfl

theorem source_compiled_trace (k : Q → R → ℝ) (phi : Q → I → ℝ) (c : R → I → ℝ)
    (v : R → D → ℝ) (hb : ∀ q r, k q r = ∑ j, phi q j * c r j)
    (rs : List R) (w : List (Q ⊕ R)) :
    (source k v).fullTrace rs w = (compiled phi c v).fullTrace (build (fun j r => c r j) v rs) w := by
  have he : k = kernel phi c := funext (fun q => funext (hb q))
  rw [he, source_trace, compiled_trace, evaluate_build]

def Faithful (phi : Q → I → ℝ) : Prop :=
  Function.Injective (fun a : I → ℝ => fun q => ∑ j, phi q j * a j)

theorem evaluate_injective (phi : Q → I → ℝ) (hf : Faithful phi) :
    Function.Injective (evaluate phi : Field I D → Field Q D) := by
  intro f g h
  apply Prod.ext
  · apply hf
    exact congrArg Prod.fst h
  · funext j i
    have hcoord : (fun q => ∑ t, phi q t * f.2 t i) = (fun q => ∑ t, phi q t * g.2 t i) :=
      funext (fun q => congrFun (congrFun (congrArg Prod.snd h) q) i)
    exact congrFun (hf hcoord) j

theorem future_iff_coefficients (k : Q → R → ℝ) (phi : Q → I → ℝ) (c : R → I → ℝ)
    (v : R → D → ℝ) (hb : ∀ q r, k q r = ∑ j, phi q j * c r j)
    (hf : Faithful phi) (hk : ∀ q r, 0 < k q r)
    (a b : R) (i : D) (hv : v a i ≠ v b i)
    (xs ys : List R) (hx : xs ≠ []) (hy : ys ≠ []) :
    (∀ w, (source k v).fullTrace xs w = (source k v).fullTrace ys w) ↔
      build (fun j r => c r j) v xs = build (fun j r => c r j) v ys := by
  rw [future_iff_field k v hk a b i hv xs ys hx hy]
  constructor
  · intro h
    apply evaluate_injective phi hf
    rw [source_field k phi c v hb, source_field k phi c v hb, h]
  · intro h
    rw [← source_field k phi c v hb xs, ← source_field k phi c v hb ys, h]

end
end VerificationKernel.Mechanics.Recovered.QueryMemoryFeatures

end

section

namespace VerificationKernel.Mechanics.Recovered.SingletonRetrievalDemand
open QueryMemory
noncomputable section
variable {Q R D : Type*}

/-- Every head at a single eligible record returns its own bound payload. -/
theorem singleton (k : Q → R → ℝ) (v : R → D → ℝ) (q : Q) (r : R)
    (hk : 0 < k q r) : query (build k v [r]) q = some (v r) := by
  simp only [build, add, zero, query, zero_add, hk, ↓reduceIte]
  congr 1
  funext i
  change k q r * v r i / k q r = v r i
  field_simp [ne_of_gt hk]

/-- Reusing the paid append converse gives exactly when the dropped mass
becomes visible to a subsequent same-query consumer. -/
theorem singleton_append_iff (m n v a p : ℝ) (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) :
    (m*v+a*p)/(m+a) = (n*v+a*p)/(n+a) ↔ m=n ∨ p=v := by
  have h₁ : m*v/m = v := by field_simp
  have h₂ : n*v/n = v := by field_simp
  simpa only [h₁] using
    (same_append_iff m (m*v) n (n*v) a p hm hn ha (h₁.trans h₂.symm))

end
end VerificationKernel.Mechanics.Recovered.SingletonRetrievalDemand

end

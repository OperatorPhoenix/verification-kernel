import VerificationKernel.Kernel.Source.NativeExecution.GuardedSource

/-! Fresh complete-state versions from finite source trees and literal record custody. -/

section

/-! Derive fresh complete-state versions from a finite source tree with
arbitrary overwrites. Primitive execution remains the owned source step. -/
namespace VerificationKernel.Mechanics.Recovered.VersionedSource
open SourceFrontier FunctionalSource GuardedSource
noncomputable section
variable {V : Type*} {A : V → Type*} [DecidableEq V]

def height : Tree A → ℕ
  | .done => 0
  | .write _ t => height t + 1
  | .branch _ l r => max (height l) (height r)

def slot (N k : ℕ) : Fin (N + 2) := ⟨k % (N + 2), Nat.mod_lt _ (by omega)⟩

theorem slot_val (N k : ℕ) (h : k < N + 2) : (slot N k).val = k := Nat.mod_eq_of_lt h

def available (N k : ℕ) : Set (Fin (N + 2)) := {i | i.val ≤ k}

theorem available_zero (N : ℕ) : available N 0 = {slot N 0} := by
  ext i
  change i.val ≤ 0 ↔ i = slot N 0
  rw [Fin.ext_iff, slot_val N 0 (by omega)]
  omega

theorem available_succ (N k : ℕ) (h : k + 1 < N + 2) :
    insert (slot N (k + 1)) (available N k) = available N (k + 1) := by
  ext i
  change (i = slot N (k + 1) ∨ i.val ≤ k) ↔ i.val ≤ k + 1
  rw [Fin.ext_iff, slot_val N (k + 1) h]
  omega

theorem current_available (N k : ℕ) (h : k < N + 2) :
    {slot N k} ⊆ available N k := by
  intro i hi
  obtain rfl := Set.mem_singleton_iff.mp hi
  change (slot N k).val ≤ k
  rw [slot_val N k h]

theorem next_fresh (N k : ℕ) (h : k + 1 < N + 2) :
    slot N (k + 1) ∉ available N k := by
  change ¬ (slot N (k + 1)).val ≤ k
  rw [slot_val N (k + 1) h]
  omega

theorem final_fresh (N k : ℕ) (h : k ≤ N) : slot N (N + 1) ∉ available N k := by
  change ¬ (slot N (N + 1)).val ≤ k
  rw [slot_val N (N + 1) (by omega)]
  omega

def liftWriter (N k : ℕ) (w : Writer A) : Writer (fun _ : Fin (N + 2) => ∀ v, A v) where
  dest := slot N (k + 1)
  reads := {slot N k}
  produce := fun z => step w (z (slot N k))
  produce_local := by
    intro x y h
    exact congrArg (step w) (h _ (Set.mem_singleton _))

def liftGuard (N k : ℕ) (g : Guard A) : Guard (fun _ : Fin (N + 2) => ∀ v, A v) where
  reads := {slot N k}
  test := fun z => g.test (z (slot N k))
  test_local := by
    intro x y h
    exact congrArg g.test (h _ (Set.mem_singleton _))

def finishCopy (N k : ℕ) : Writer (fun _ : Fin (N + 2) => ∀ v, A v) where
  dest := slot N (N + 1)
  reads := {slot N k}
  produce := fun z => z (slot N k)
  produce_local := fun _ _ h => h _ (Set.mem_singleton _)

def lower (N : ℕ) : ℕ → Tree A → Tree (fun _ : Fin (N + 2) => ∀ v, A v)
  | k, .done => .write (finishCopy N k) .done
  | k, .write w t => .write (liftWriter N k w) (lower N (k + 1) t)
  | k, .branch g l r => .branch (liftGuard N k g) (lower N k l) (lower N k r)

def routes (N : ℕ) : (k : ℕ) → (T : Tree A) → Route T ≃ Route (lower N k T)
  | _, .done => Equiv.refl Unit
  | k, .write _ t => routes N (k + 1) t
  | k, .branch _ l r => Equiv.sumCongr (routes N k l) (routes N k r)

theorem choose_correspondence (N k : ℕ) (T : Tree A) (z : Fin (N + 2) → ∀ v, A v) :
    choose (lower N k T) z = routes N k T (choose T (z (slot N k))) := by
  induction T generalizing k z with
  | done => rfl
  | write w t ih =>
    change choose (lower N (k + 1) t) (step (liftWriter N k w) z) =
      routes N (k + 1) t (choose t (step w (z (slot N k))))
    exact (ih (k + 1) _).trans
      (congrArg (fun s => routes N (k + 1) t (choose t s)) (step_dest (liftWriter N k w) z))
  | branch g l r il ir =>
    cases hg : g.test (z (slot N k)) with
    | false =>
      simp only [lower, choose, liftGuard, routes, hg, Bool.false_eq_true, ↓reduceIte]
      exact congrArg Sum.inr (ir k z)
    | true =>
      simp only [lower, choose, liftGuard, routes, hg, ↓reduceIte]
      exact congrArg Sum.inl (il k z)

theorem finish_correspondence (N k : ℕ) (T : Tree A) (z : Fin (N + 2) → ∀ v, A v) :
    finish (lower N k T) z (slot N (N + 1)) = finish T (z (slot N k)) := by
  induction T generalizing k z with
  | done => exact step_dest (finishCopy N k) z
  | write w t ih =>
    change finish (lower N (k + 1) t) (step (liftWriter N k w) z) (slot N (N + 1)) =
      finish t (step w (z (slot N k)))
    exact (ih (k + 1) _).trans (congrArg (finish t) (step_dest (liftWriter N k w) z))
  | branch g l r il ir =>
    rw [lower, finish_branch, finish_branch]
    cases hg : g.test (z (slot N k)) with
    | false => simpa only [liftGuard, hg, Bool.false_eq_true, ↓reduceIte] using ir k z
    | true => simpa only [liftGuard, hg, ↓reduceIte] using il k z

theorem lower_wf (N k : ℕ) (T : Tree A) (h : k + height T ≤ N) :
    GuardedSource.WellFormed (available N k) (lower N k T) := by
  induction T generalizing k with
  | done =>
    exact ⟨final_fresh N k (by simpa only [height, Nat.add_zero] using h),
      current_available N k (by simp only [height] at h; omega), trivial⟩
  | write w t ih =>
    have hb : k + 1 < N + 2 := by simp only [height] at h; omega
    refine ⟨next_fresh N k hb, current_available N k (by omega), ?_⟩
    change GuardedSource.WellFormed (insert (slot N (k + 1)) (available N k))
      (lower N (k + 1) t)
    rw [available_succ N k hb]
    exact ih (k + 1) (by simp only [height] at h; omega)
  | branch g l r il ir =>
    refine ⟨current_available N k (by simp only [height] at h; omega), ?_, ?_⟩
    · exact il k (by simp only [height] at h; omega)
    · exact ir k (by simp only [height] at h; omega)

theorem compiled_wf (T : Tree A) :
    GuardedSource.WellFormed {slot (height T) 0} (lower (height T) 0 T) := by
  rw [← available_zero]
  exact lower_wf (height T) 0 T (by omega)

end
end VerificationKernel.Mechanics.Recovered.VersionedSource

end

section

/-! Raw original inputs, complete executed consumer and literal record custody
through the owned guarded-source and frontier compilers. -/
namespace VerificationKernel.Mechanics.Recovered.VersionedSource
open SourceFrontier FunctionalSource GuardedSource BoundarySupport
noncomputable section
variable {V : Type*} {A : V → Type*}

def initial (N : ℕ) (d x : ∀ v, A v) : Fin (N + 2) → ∀ v, A v :=
  Function.update (fun _ => d) (slot N 0) x

theorem initial_input (N : ℕ) (d x : ∀ v, A v) : initial N d x (slot N 0) = x := by
  simp [initial]

theorem initial_canonical (N : ℕ) (d x : ∀ v, A v) :
    mask (fun _ => d) {slot N 0} (initial N d x) = initial N d x := by
  funext i
  by_cases hi : i = slot N 0 <;> simp [initial, mask, hi]

theorem canonical_initial (N : ℕ) (d : ∀ v, A v) (z : Fin (N + 2) → ∀ v, A v)
    (h : mask (fun _ => d) {slot N 0} z = z) : initial N d (z (slot N 0)) = z := by
  have he : initial N d (z (slot N 0)) = mask (fun _ => d) {slot N 0} z := by
    funext i
    by_cases hi : i = slot N 0 <;> simp [initial, mask, hi]
  exact he.trans h

def inputPredicate (N : ℕ) (P : (∀ v, A v) → Prop) : (Fin (N + 2) → ∀ v, A v) → Prop :=
  fun z => P (z (slot N 0))

theorem input_local (N : ℕ) (P : (∀ v, A v) → Prop)
    (x y : Fin (N + 2) → ∀ v, A v) (h : Agree {slot N 0} x y) :
    inputPredicate N P x ↔ inputPredicate N P y := by
  unfold inputPredicate
  rw [h _ (Set.mem_singleton _)]

def outputRead (N : ℕ) (C : (∀ v, A v) → ℝ) : Readout (fun _ : Fin (N + 2) => ∀ v, A v) where
  scope := {slot N (N + 1)}
  observe := fun z => C (z (slot N (N + 1)))
  observe_local := fun _ _ h => congrArg C (h _ (Set.mem_singleton _))

variable [DecidableEq V]

def Domain (P : (∀ v, A v) → Prop) (T : Tree A) (p : Route T) : Set (∀ v, A v) :=
  {x | P x ∧ choose T x = p}

theorem initial_region (N : ℕ) (d : ∀ v, A v) (P : (∀ v, A v) → Prop)
    (T : Tree A) (p : Route T) (x : ∀ v, A v) :
    initial N d x ∈ Region (fun _ => d) {slot N 0} (inputPredicate N P)
      (lower N 0 T) (routes N 0 T p) ↔ x ∈ Domain P T p := by
  change ((mask (fun _ => d) {slot N 0} (initial N d x) = initial N d x ∧
    P (initial N d x (slot N 0))) ∧
    choose (lower N 0 T) (initial N d x) = routes N 0 T p) ↔ (P x ∧ choose T x = p)
  simp only [initial_canonical, initial_input, choose_correspondence,
    Equiv.apply_eq_iff_eq, true_and]

def sourceFactors (d : ∀ v, A v) (P : (∀ v, A v) → Prop)
    (T : Tree A) (p : Route T) (C : (∀ v, A v) → ℝ) :=
  GuardedSource.factors (fun _ => d) {slot (height T) 0}
    (inputPredicate (height T) P) (input_local (height T) P)
    (lower (height T) 0 T) (routes (height T) 0 T p) (outputRead (height T) C)

variable [Fintype (∀ v, A v)]

def sourceBinding (d : ∀ v, A v) (P : (∀ v, A v) → Prop)
    (T : Tree A) (p : Route T) (C : (∀ v, A v) → ℝ) :
    SourceBinding (Domain P T p) (fun x => C (finish T x))
      (compile (fun _ => d) ∅ (sourceFactors d P T p C)) (fun _ => d) (fun _ => d) := by
  let N := height T
  let B := routeBinding (fun _ => d) {slot N 0} (inputPredicate N P) (input_local N P)
    (lower N 0 T) (routes N 0 T p) (outputRead N C) (compiled_wf T)
  refine { encode := fun x => B.encode (initial N d x)
           decode := fun rs => B.decode rs (slot N 0)
           admitted := ?_
           original_roundtrip := ?_
           realized := ?_ }
  · intro x hx
    have ht := B.admitted (initial N d x) ((initial_region N d P T p x).mpr hx)
    simpa only [outputRead, finish_correspondence, initial_input, sourceFactors, N] using ht
  · intro x hx
    change B.decode (B.encode (initial N d x)) (slot N 0) = x
    rw [B.original_roundtrip _ ((initial_region N d P T p x).mpr hx), initial_input]
  · intro rs v ht
    obtain ⟨hz, he, hv⟩ := B.realized rs v ht
    have hi := canonical_initial N d (B.decode rs) hz.1.1
    refine ⟨(initial_region N d P T p _).mp (by rwa [hi]), ?_, ?_⟩
    · rw [hi]
      exact he
    · have hf := congrArg C (finish_correspondence N 0 T (B.decode rs))
      exact hf.symm.trans hv

theorem source_support_iff (d : ∀ v, A v) (P : (∀ v, A v) → Prop)
    (T : Tree A) (p : Route T) (C : (∀ v, A v) → ℝ) (M : ℝ) :
    evaluate (compile (fun _ => d) ∅ (sourceFactors d P T p C)) (fun _ => d) (fun _ => d)
      ≤ ↑M ↔ ∀ x ∈ Domain P T p, C (finish T x) ≤ M :=
  bound_from_binding (sourceBinding d P T p C) M

theorem all_source_routes_bound (d : ∀ v, A v) (P : (∀ v, A v) → Prop)
    (T : Tree A) (C : (∀ v, A v) → ℝ) (M : ℝ) :
    (∀ p, evaluate (compile (fun _ => d) ∅ (sourceFactors d P T p C))
      (fun _ => d) (fun _ => d) ≤ ↑M) ↔ ∀ x, P x → C (finish T x) ≤ M := by
  constructor
  · intro h x hx
    exact (source_support_iff d P T (choose T x) C M).mp (h _) x ⟨hx, rfl⟩
  · intro h p
    apply (source_support_iff d P T p C M).mpr
    exact fun x hx => h x hx.1

end
end VerificationKernel.Mechanics.Recovered.VersionedSource

end

import VerificationKernel.Kernel.Composition.SelectedTransition
import VerificationKernel.Kernel.Source.NativeExecution
import Mathlib.Order.FixedPoints

/-!
# Demand

Recover the source slice required by the selected observations and attach its continuation contract.
-/

section

/-! Source-derived demand and a justified slice. Branch routes remain protected;
only writes outside the complete successor demand may be omitted. -/
namespace VerificationKernel.Mechanics.Recovered.SourceDemand
open SourceFrontier FunctionalSource GuardedSource
noncomputable section
variable {V : Type*} {A : V → Type*}

def writeNeed (w : Writer A) (K : Set V) : Set V :=
  (K \ {w.dest}) ∪ {v | w.dest ∈ K ∧ v ∈ w.reads}

theorem writeNeed_mono (w : Writer A) : Monotone (writeNeed w) := by
  intro K L h v hv
  rcases hv with ⟨hk, hn⟩ | ⟨hd, hr⟩
  · exact Or.inl ⟨h hk, hn⟩
  · exact Or.inr ⟨h hd, hr⟩

theorem needed_reads (w : Writer A) (K : Set V) (hd : w.dest ∈ K) :
    w.reads ⊆ writeNeed w K := fun _ hv => Or.inr ⟨hd, hv⟩

theorem needed_other (w : Writer A) (K : Set V) (v : V) (hv : v ∈ K) (hd : v ≠ w.dest) :
    v ∈ writeNeed w K := Or.inl ⟨hv, fun h => hd (Set.mem_singleton_iff.mp h)⟩

def need : Tree A → Set V → Set V
  | .done, O => O
  | .write w t, O => writeNeed w (need t O)
  | .branch g l r, O => (g.reads ∪ need l O) ∪ need r O

theorem need_mono (T : Tree A) : Monotone (need T) := by
  induction T with
  | done => exact fun _ _ h => h
  | write w t ih => exact fun _ _ h => writeNeed_mono w (ih h)
  | branch g l r il ir =>
    exact fun _ _ h => Set.union_subset_union
      (Set.union_subset_union Set.Subset.rfl (il h)) (ir h)

/-- Keep the target tree and its route equivalence together, so no branch
identity is inferred from endpoint equality. -/
def build (O : Set V) : (T : Tree A) → Σ R : Tree A, Route T ≃ Route R := by
  classical
  exact fun
    | .done => ⟨.done, Equiv.refl Unit⟩
    | .write w t =>
      let r := build O t
      if w.dest ∈ need t O then ⟨.write w r.1, r.2⟩ else ⟨r.1, r.2⟩
    | .branch g l r =>
      let a := build O l
      let b := build O r
      ⟨.branch g a.1 b.1, Equiv.sumCongr a.2 b.2⟩

def slice (T : Tree A) (O : Set V) : Tree A := (build O T).1
def routes (T : Tree A) (O : Set V) : Route T ≃ Route (slice T O) := (build O T).2

def demandOperator (T : Tree A) (O : Set V) : Set V →o Set V where
  toFun := fun L => O ∪ need T L
  monotone' := fun _ _ h => Set.union_subset_union Set.Subset.rfl (need_mono T h)

def closure (T : Tree A) (O : Set V) : Set V := (demandOperator T O).lfp

theorem closure_fixed (T : Tree A) (O : Set V) : O ∪ need T (closure T O) = closure T O :=
  (demandOperator T O).map_lfp

theorem observation_in_closure (T : Tree A) (O : Set V) : O ⊆ closure T O := by
  rw [← closure_fixed]
  exact Set.subset_union_left

theorem need_in_closure (T : Tree A) (O : Set V) : need T (closure T O) ⊆ closure T O := by
  calc
    need T (closure T O) ⊆ O ∪ need T (closure T O) := Set.subset_union_right
    _ = closure T O := closure_fixed T O

theorem closure_le (T : Tree A) (O L : Set V) (ho : O ⊆ L) (hn : need T L ⊆ L) :
    closure T O ⊆ L := (demandOperator T O).lfp_le (Set.union_subset ho hn)

theorem closure_mono (T : Tree A) : Monotone (closure T) := by
  intro O P h
  exact closure_le T O (closure T P)
    (h.trans (observation_in_closure T P)) (need_in_closure T P)

variable [DecidableEq V]

theorem updated_agree (w : Writer A) (K : Set V) (x y : ∀ v, A v)
    (h : Agree (writeNeed w K) x y) : Agree K (step w x) (step w y) := by
  intro v hv
  by_cases hd : v = w.dest
  · subst v
    rw [step_dest, step_dest]
    exact w.produce_local x y (agree_mono (needed_reads w K hv) h)
  · rw [step_other w x v hd, step_other w y v hd]
    exact h v (needed_other w K v hv hd)

theorem dropped_agree (w : Writer A) (K : Set V) (x y : ∀ v, A v)
    (hd : w.dest ∉ K) (h : Agree (writeNeed w K) x y) : Agree K (step w x) y := by
  intro v hv
  have hn : v ≠ w.dest := fun he => hd (he ▸ hv)
  rw [step_other w x v hn]
  exact h v (needed_other w K v hv hn)

theorem slice_correct (T : Tree A) (O : Set V) (x y : ∀ v, A v)
    (h : Agree (need T O) x y) :
    choose (slice T O) y = routes T O (choose T x) ∧
      Agree O (finish T x) (finish (slice T O) y) := by
  classical
  induction T generalizing x y with
  | done => exact ⟨rfl, h⟩
  | write w t ih =>
    let claim (r : Σ R : Tree A, Route t ≃ Route R) : Prop :=
      choose r.1 y = r.2 (choose t (step w x)) ∧
        Agree O (finish t (step w x)) (finish r.1 y)
    change claim (build O (.write w t))
    by_cases hd : w.dest ∈ need t O
    · have he : build O (.write w t) = ⟨.write w (build O t).1, (build O t).2⟩ := by
        simp only [build, hd, ↓reduceIte]
      exact Eq.mpr (congrArg claim he)
        (ih (step w x) (step w y) (updated_agree w (need t O) x y h))
    · have he : build O (.write w t) = ⟨(build O t).1, (build O t).2⟩ := by
        simp only [build, hd, ↓reduceIte]
      exact Eq.mpr (congrArg claim he)
        (ih (step w x) y (dropped_agree w (need t O) x y hd h))
  | branch g l r il ir =>
    have hg : g.test x = g.test y := g.test_local x y
      (agree_mono (fun _ hv => Or.inl (Or.inl hv)) h)
    cases hx : g.test x with
    | false =>
      have hy : g.test y = false := hg.symm.trans hx
      have hr := ir x y (agree_mono (fun _ hv => Or.inr hv) h)
      refine ⟨?_, ?_⟩
      · simp only [slice, routes, build, choose, hx, hy, Bool.false_eq_true, ↓reduceIte]
        exact congrArg Sum.inr hr.1
      · simpa only [slice, build, finish_branch, hx, hy, Bool.false_eq_true,
          ↓reduceIte] using hr.2
    | true =>
      have hy : g.test y = true := hg.symm.trans hx
      have hl := il x y (agree_mono (fun _ hv => Or.inl (Or.inr hv)) h)
      refine ⟨?_, ?_⟩
      · simp only [slice, routes, build, choose, hx, hy, ↓reduceIte]
        exact congrArg Sum.inl hl.1
      · simpa only [slice, build, finish_branch, hx, hy, ↓reduceIte] using hl.2

/-- The already-owned slice gives a common continuation for two arrivals that
agree on its complete demand. Routes include all retained source guards; this
does not assert that either supplied arrival is reachable from an original. -/
theorem same_continuation (T : Tree A) (O : Set V) (x y : ∀ v, A v)
    (h : Agree (need T O) x y) :
    choose T x = choose T y ∧ Agree O (finish T x) (finish T y) := by
  have hx := slice_correct T O x y h
  have hy := slice_correct T O y y (fun _ _ => rfl)
  refine ⟨(routes T O).injective (hx.1.symm.trans hy.1), ?_⟩
  intro v hv
  exact (hx.2 v hv).trans (hy.2 v hv).symm

end
end VerificationKernel.Mechanics.Recovered.SourceDemand

end

section

/-! Acquire a closed component from source demand, then reuse owned trace and
first-hit theorems. Least structural demand is not minimal behavioral state. -/
namespace VerificationKernel.Mechanics.Recovered.SourceComponent
open SourceFrontier FunctionalSource GuardedSource SourceDemand DecisionPullback
noncomputable section
variable {V : Type*} {A : V → Type*} {P : Type*} [DecidableEq V]

def project (d : ∀ v, A v) (T : Tree A) (O : Set V) (x : ∀ v, A v) : ∀ v, A v :=
  mask d (closure T O) x

def advance (d : ∀ v, A v) (T : Tree A) (O : Set V) (x : ∀ v, A v) : ∀ v, A v :=
  project d T O (finish (slice T (closure T O)) x)

omit [DecidableEq V] in
theorem source_agrees (d : ∀ v, A v) (T : Tree A) (O : Set V) (x : ∀ v, A v) :
    Agree (need T (closure T O)) x (project d T O x) :=
  fun v hv => ((mask_agrees d x (closure T O)) v (need_in_closure T O hv)).symm

theorem projected_step (d : ∀ v, A v) (T : Tree A) (O : Set V) (x : ∀ v, A v) :
    project d T O (finish T x) = advance d T O (project d T O x) :=
  mask_eq_of_agree d (closure T O) _ _ (slice_correct T (closure T O) x _
    (source_agrees d T O x)).2

theorem projected_route (d : ∀ v, A v) (T : Tree A) (O : Set V) (x : ∀ v, A v) :
    (routes T (closure T O)).symm (choose (slice T (closure T O)) (project d T O x)) =
      choose T x := by
  rw [(slice_correct T (closure T O) x _ (source_agrees d T O x)).1]
  exact (routes T (closure T O)).symm_apply_apply _

omit [DecidableEq V] in
theorem projected_idempotent (d : ∀ v, A v) (T : Tree A) (O : Set V) (x : ∀ v, A v) :
    project d T O (project d T O x) = project d T O x :=
  mask_mask d x Set.Subset.rfl

theorem advance_canonical (d : ∀ v, A v) (T : Tree A) (O : Set V) (x : ∀ v, A v) :
    project d T O (advance d T O x) = advance d T O x :=
  projected_idempotent d T O _

omit [DecidableEq V] in
theorem protected_observation (d : ∀ v, A v) (T : Tree A) (O : Set V)
    (obs : (∀ v, A v) → P) (hl : ∀ x y, Agree O x y → obs x = obs y)
    (x : ∀ v, A v) : obs x = obs (project d T O x) :=
  hl x _ (fun v hv => ((mask_agrees d x (closure T O)) v
    (observation_in_closure T O hv)).symm)

def source (T : Tree A) (obs : (∀ v, A v) → P) :
    Transducer (∀ v, A v) Unit (Route T) P where
  step := fun x _ => finish T x
  out := fun x _ => choose T x
  obs := obs

def program (d : ∀ v, A v) (T : Tree A) (O : Set V) (obs : (∀ v, A v) → P) :
    Transducer (∀ v, A v) Unit (Route T) P where
  step := fun x _ => advance d T O x
  out := fun x _ => (routes T (closure T O)).symm (choose (slice T (closure T O)) x)
  obs := obs

theorem full_trace (d : ∀ v, A v) (T : Tree A) (O : Set V)
    (obs : (∀ v, A v) → P) (hl : ∀ x y, Agree O x y → obs x = obs y)
    (x : ∀ v, A v) (w : List Unit) :
    (source T obs).fullTrace x w = (program d T O obs).fullTrace (project d T O x) w := by
  have ht := lockstep_trace (source T obs) (program d T O obs) (fun _ => True)
    (project d T O) id id id (fun _ _ _ => trivial)
    (fun x _ _ => projected_step d T O x)
    (fun x _ _ => (projected_route d T O x).symm)
    (fun x _ => protected_observation d T O obs hl x) x w trivial
  have ht' : (source T obs).trace x w = (program d T O obs).trace (project d T O x) w := by
    simpa using ht
  exact Prod.ext (protected_observation d T O obs hl x) ht'

theorem represented_future (d : ∀ v, A v) (T : Tree A) (O : Set V)
    (obs : (∀ v, A v) → P) (hl : ∀ x y, Agree O x y → obs x = obs y)
    (x y : ∀ v, A v) (hq : project d T O x = project d T O y) (w : List Unit) :
    (source T obs).fullTrace x w = (source T obs).fullTrace y w := by
  rw [full_trace d T O obs hl x w, full_trace d T O obs hl y w, hq]

theorem first_hit (d : ∀ v, A v) (T : Tree A) (O : Set V)
    (obs : (∀ v, A v) → P) (hl : ∀ x y, Agree O x y → obs x = obs y)
    (H : Set P) (x : ∀ v, A v) (n : ℕ) :
    FirstHit (finish T) (obs ⁻¹' H) x n ↔
      FirstHit (advance d T O) (obs ⁻¹' H) (project d T O x) n := by
  apply CertifiedContinuation.guarded_firstHit_iff (finish T) (advance d T O) Set.univ
    (project d T O) (fun _ _ => trivial) (fun x _ => projected_step d T O x)
    (obs ⁻¹' H) (obs ⁻¹' H) _ x (Set.mem_univ x) n
  intro y _
  change obs y ∈ H ↔ obs (project d T O y) ∈ H
  rw [protected_observation d T O obs hl y]

end
end VerificationKernel.Mechanics.Recovered.SourceComponent

end

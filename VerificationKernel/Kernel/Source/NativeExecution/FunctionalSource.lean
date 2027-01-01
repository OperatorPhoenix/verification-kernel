import VerificationKernel.Kernel.Semantics.Simulation
import VerificationKernel.Kernel.Source.CompleteRecords

/-! Fresh-write functional procedures, complete final-store equation graphs, and public record bindings. -/

section

/-! A fresh-write procedure has a complete final-store equation graph.
Execution uses the owned Transducer evaluator. All producers read one store. -/
namespace VerificationKernel.Mechanics.Recovered.FunctionalSource
open SourceFrontier
noncomputable section
variable {V : Type*} {A : V → Type*}

structure Writer (A : V → Type*) where
  dest : V
  reads : Set V
  produce : (∀ v, A v) → A dest
  produce_local : ∀ x y, Agree reads x y → produce x = produce y

def outputs : List (Writer A) → Set V
  | [] => ∅
  | w :: ws => insert w.dest (outputs ws)

def available (I : Set V) (W : List (Writer A)) : Set V := I ∪ outputs W

def WellFormed : Set V → List (Writer A) → Prop
  | _, [] => True
  | I, w :: ws => w.dest ∉ I ∧ w.reads ⊆ I ∧ WellFormed (insert w.dest I) ws

def Equations : List (Writer A) → (∀ v, A v) → Prop
  | [], _ => True
  | w :: ws, y => y w.dest = w.produce y ∧ Equations ws y

theorem available_cons (I : Set V) (w : Writer A) (ws : List (Writer A)) :
    available I (w :: ws) = available (insert w.dest I) ws := by
  ext v
  simp only [available, outputs, Set.mem_union, Set.mem_insert_iff]
  tauto

variable [DecidableEq V]

def step (w : Writer A) (x : ∀ v, A v) : ∀ v, A v :=
  Function.update x w.dest (w.produce x)

def machine : Transducer (∀ v, A v) (Writer A) Unit (∀ v, A v) where
  step := fun x w => step w x
  out := fun _ _ => ()
  obs := id

def run (W : List (Writer A)) (x : ∀ v, A v) : ∀ v, A v := machine.run x W

theorem step_dest (w : Writer A) (x : ∀ v, A v) : step w x w.dest = w.produce x := by
  simp [step]

theorem step_other (w : Writer A) (x : ∀ v, A v) (v : V) (hv : v ≠ w.dest) :
    step w x v = x v := by
  simp [step, hv]

theorem step_preserves (I : Set V) (w : Writer A) (x : ∀ v, A v) (fresh : w.dest ∉ I) :
    Agree I (step w x) x := by
  intro v hv
  apply step_other
  intro he
  exact fresh (he ▸ hv)

theorem step_matches (I : Set V) (w : Writer A) (x y : ∀ v, A v)
    (fresh : w.dest ∉ I) (deps : w.reads ⊆ I) (same : Agree I x y)
    (equation : y w.dest = w.produce y) : Agree (insert w.dest I) (step w x) y := by
  intro v hv
  rcases hv with rfl | hv
  · rw [step_dest, w.produce_local x y (agree_mono deps same), equation]
  · exact (step_preserves I w x fresh v hv).trans (same v hv)

theorem run_preserves (I : Set V) (W : List (Writer A)) (x : ∀ v, A v)
    (wf : WellFormed I W) : Agree I (run W x) x := by
  induction W generalizing I x with
  | nil => exact fun _ _ => rfl
  | cons w ws ih =>
    change Agree I (run ws (step w x)) x
    intro v hv
    exact (ih _ _ wf.2.2 v (Or.inr hv)).trans (step_preserves I w x wf.1 v hv)

theorem run_satisfies (I : Set V) (W : List (Writer A)) (x : ∀ v, A v)
    (wf : WellFormed I W) : Equations W (run W x) := by
  induction W generalizing I x with
  | nil => trivial
  | cons w ws ih =>
    change (run ws (step w x)) w.dest = w.produce (run ws (step w x)) ∧
      Equations ws (run ws (step w x))
    have keep := run_preserves (insert w.dest I) ws (step w x) wf.2.2
    have reads : Agree w.reads (run ws (step w x)) x := by
      intro v hv
      exact (keep v (Or.inr (wf.2.1 hv))).trans (step_preserves I w x wf.1 v (wf.2.1 hv))
    refine ⟨?_, ih _ _ wf.2.2⟩
    exact (keep w.dest (Or.inl rfl)).trans
      ((step_dest w x).trans (w.produce_local _ x reads).symm)

theorem run_matches (I : Set V) (W : List (Writer A)) (x y : ∀ v, A v)
    (wf : WellFormed I W) (same : Agree I x y) (eqs : Equations W y) :
    Agree (available I W) (run W x) y := by
  induction W generalizing I x with
  | nil => simpa [available, outputs, run, Transducer.run] using same
  | cons w ws ih =>
    change Agree (available I (w :: ws)) (run ws (step w x)) y
    rw [available_cons]
    exact ih _ _ wf.2.2 (step_matches I w x y wf.1 wf.2.1 same eqs.1) eqs.2

theorem solution_iff (I : Set V) (W : List (Writer A)) (x y : ∀ v, A v)
    (wf : WellFormed I W) (cover : available I W = Set.univ) :
    Equations W y ∧ Agree I y x ↔ y = run W x := by
  constructor
  · rintro ⟨he, hs⟩
    have h := run_matches I W x y wf (fun v hv => (hs v hv).symm) he
    rw [cover] at h
    funext v
    exact (h v (Set.mem_univ v)).symm
  · rintro rfl
    exact ⟨run_satisfies I W x wf, run_preserves I W x wf⟩

theorem run_of_solution (d : ∀ v, A v) (I : Set V) (W : List (Writer A))
    (wf : WellFormed I W) (cover : available I W = Set.univ) (y : ∀ v, A v)
    (hy : Equations W y) : run W (mask d I y) = y := by
  have h := run_matches I W (mask d I y) y wf (mask_agrees d y I) hy
  rw [cover] at h
  exact funext (fun v => h v (Set.mem_univ v))

theorem input_of_run (d : ∀ v, A v) (I : Set V) (W : List (Writer A)) (x : ∀ v, A v)
    (wf : WellFormed I W) : mask d I (run W x) = mask d I x :=
  mask_eq_of_agree d I _ _ (run_preserves I W x wf)

end
end VerificationKernel.Mechanics.Recovered.FunctionalSource

end

section

/-! Derive factor completeness and a public record binding for original inputs
of the actual fresh-write execution. No global factorization premise is supplied. -/
namespace VerificationKernel.Mechanics.Recovered.FunctionalSource
open SourceFrontier BoundarySupport
noncomputable section
variable {V : Type*} {A : V → Type*}

structure Readout (A : V → Type*) where
  scope : Set V
  observe : (∀ v, A v) → ℝ
  observe_local : ∀ x y, Agree scope x y → observe x = observe y

def writerFactor (w : Writer A) : Factor A where
  scope := insert w.dest w.reads
  valid := fun y => y w.dest = w.produce y
  read := fun _ => 0
  valid_local := by
    intro x y h
    rw [h w.dest (Or.inl rfl), w.produce_local x y (agree_mono (Set.subset_insert _ _) h)]
  read_local := fun _ _ _ => rfl

def readFactor (C : Readout A) : Factor A where
  scope := C.scope
  valid := fun _ => True
  read := C.observe
  valid_local := fun _ _ _ => Iff.rfl
  read_local := C.observe_local

def body (C : Readout A) : List (Writer A) → List (Factor A)
  | [] => [readFactor C]
  | w :: ws => writerFactor w :: body C ws

def inputFactor (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) : Factor A where
  scope := I
  valid := P
  read := fun _ => 0
  valid_local := pl
  read_local := fun _ _ _ => rfl

def factors (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (W : List (Writer A)) (C : Readout A) :
    List (Factor A) := inputFactor I P pl :: body C W

theorem body_valid (W : List (Writer A)) (C : Readout A) (x : ∀ v, A v) :
    valid (body C W) x ↔ Equations W x := by
  induction W with
  | nil => simp [body, valid, readFactor, Equations]
  | cons w ws ih => simpa only [body, valid, writerFactor, Equations] using and_congr Iff.rfl ih

theorem body_total (W : List (Writer A)) (C : Readout A) (x : ∀ v, A v) :
    total (body C W) x = C.observe x := by
  induction W with
  | nil => simp [body, total, readFactor]
  | cons w ws ih => simpa [body, total, writerFactor] using ih

theorem outputs_in_body (W : List (Writer A)) (C : Readout A) : outputs W ⊆ vars (body C W) := by
  induction W with
  | nil => exact Set.empty_subset _
  | cons w ws ih =>
    intro v hv
    rcases hv with rfl | hv
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (ih hv)

theorem factors_valid (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (W : List (Writer A)) (C : Readout A)
    (x : ∀ v, A v) : valid (factors I P pl W C) x ↔ P x ∧ Equations W x :=
  and_congr Iff.rfl (body_valid W C x)

theorem factors_total (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (W : List (Writer A)) (C : Readout A)
    (x : ∀ v, A v) : total (factors I P pl W C) x = C.observe x := by
  simpa only [factors, total, inputFactor, zero_add] using body_total W C x

theorem factors_cover (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (W : List (Writer A)) (C : Readout A)
    (cover : available I W = Set.univ) : vars (factors I P pl W C) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  have hv : v ∈ available I W := by rw [cover]; trivial
  rcases hv with hv | hv
  · exact Or.inl hv
  · exact Or.inr (outputs_in_body W C hv)

def Originals (d : ∀ v, A v) (I : Set V) (P : (∀ v, A v) → Prop) : Set (∀ v, A v) :=
  {x | mask d I x = x ∧ P x}

variable [DecidableEq V]

theorem executed_valid (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (W : List (Writer A)) (C : Readout A)
    (wf : WellFormed I W) (x : ∀ v, A v) (hx : P x) :
    valid (factors I P pl W C) (run W x) :=
  (factors_valid I P pl W C _).mpr
    ⟨(pl _ x (run_preserves I W x wf)).mpr hx, run_satisfies I W x wf⟩

variable [Fintype V] [∀ v, Fintype (A v)]

def actualBinding (d : ∀ v, A v) (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (W : List (Writer A)) (C : Readout A)
    (wf : WellFormed I W) (cover : available I W = Set.univ) :
    SourceBinding (Originals d I P) (fun x => C.observe (run W x))
      (compile d ∅ (factors I P pl W C)) d d := by
  let B := binding d (factors I P pl W C) (factors_cover I P pl W C cover)
  refine { encode := fun x => B.encode (run W x)
           decode := fun rs => mask d I (B.decode rs)
           admitted := ?_
           original_roundtrip := ?_
           realized := ?_ }
  · intro x hx
    have ht := B.admitted (run W x) (executed_valid I P pl W C wf x hx.2)
    simpa only [factors_total] using ht
  · intro x hx
    rw [B.original_roundtrip _ (executed_valid I P pl W C wf x hx.2), input_of_run d I W x wf, hx.1]
  · intro rs v ht
    obtain ⟨hy, he, hv⟩ := B.realized rs v ht
    obtain ⟨hp, hq⟩ := (factors_valid I P pl W C (B.decode rs)).mp hy
    have hr : run W (mask d I (B.decode rs)) = B.decode rs :=
      run_of_solution d I W wf cover _ hq
    refine ⟨⟨mask_mask d _ Set.Subset.rfl, (pl _ _ (mask_agrees d (B.decode rs) I)).mpr hp⟩, ?_, ?_⟩
    · rw [hr]
      exact he
    · rw [hr]
      simpa only [factors_total] using hv

theorem actual_support_iff (d : ∀ v, A v) (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (W : List (Writer A)) (C : Readout A)
    (wf : WellFormed I W) (cover : available I W = Set.univ) (M : ℝ) :
    evaluate (compile d ∅ (factors I P pl W C)) d d ≤ ↑M ↔
      ∀ x ∈ Originals d I P, C.observe (run W x) ≤ M :=
  bound_from_binding (actualBinding d I P pl W C wf cover) M

end
end VerificationKernel.Mechanics.Recovered.FunctionalSource

end

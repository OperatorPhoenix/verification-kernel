import VerificationKernel.Kernel.Source.NativeExecution.FunctionalSource

/-! Selected finite guarded paths, inactive frames, and route-level public record bindings. -/

section

/-! Actual selected finite paths and their complete final-store graph.
Numerical execution remains the owned writer Transducer.run. -/
namespace VerificationKernel.Mechanics.Recovered.GuardedSource
open SourceFrontier FunctionalSource
noncomputable section
variable {V : Type*} {A : V → Type*}

structure Guard (A : V → Type*) where
  reads : Set V
  test : (∀ v, A v) → Bool
  test_local : ∀ x y, Agree reads x y → test x = test y

/-- A writer's proved operating law also constrains complete equation records.
This excludes the opposite guard branch, without searching for an original.
The caller must establish `P` on its actual arrival; this is not global safety. -/
theorem writer_forces_guard [DecidableEq V] (w : Writer A) (g : Guard A)
    (P : (∀ v, A v) → Prop) (b : Bool)
    (law : ∀ x, P x → g.test (step w x) = b)
    (y : ∀ v, A v) (hy : P y) (equation : y w.dest = w.produce y) :
    g.test y = b := by
  classical
  have fixed : step w y = y := by simp [step, ← equation]
  simpa only [fixed] using law y hy

inductive Tree (A : V → Type*) where
  | done : Tree A
  | write : Writer A → Tree A → Tree A
  | branch : Guard A → Tree A → Tree A → Tree A

def Route : Tree A → Type
  | .done => Unit
  | .write _ t => Route t
  | .branch _ l r => Route l ⊕ Route r

def writers : (T : Tree A) → Route T → List (Writer A)
  | .done, _ => []
  | .write w t, p => w :: writers t p
  | .branch _ l _, .inl p => writers l p
  | .branch _ _ r, .inr p => writers r p

def WellFormed : Set V → Tree A → Prop
  | _, .done => True
  | I, .write w t => w.dest ∉ I ∧ w.reads ⊆ I ∧ WellFormed (insert w.dest I) t
  | I, .branch g l r => g.reads ⊆ I ∧ WellFormed I l ∧ WellFormed I r

def Accept : (T : Tree A) → Route T → (∀ v, A v) → Prop
  | .done, _, _ => True
  | .write w t, p, y => y w.dest = w.produce y ∧ Accept t p y
  | .branch g l _, .inl p, y => g.test y = true ∧ Accept l p y
  | .branch g _ r, .inr p, y => g.test y = false ∧ Accept r p y

def outside (I : Set V) (W : List (Writer A)) : Set V := (available I W)ᶜ

theorem path_wf (T : Tree A) (I : Set V) (p : Route T) (wf : WellFormed I T) :
    FunctionalSource.WellFormed I (writers T p) := by
  induction T generalizing I with
  | done => trivial
  | write w t ih => exact ⟨wf.1, wf.2.1, ih _ p wf.2.2⟩
  | branch g l r il ir =>
    cases p with
    | inl p => exact il I p wf.2.1
    | inr p => exact ir I p wf.2.2

theorem accept_equations (T : Tree A) (p : Route T) (y : ∀ v, A v)
    (h : Accept T p y) : Equations (writers T p) y := by
  induction T with
  | done => trivial
  | write w t ih => exact ⟨h.1, ih p h.2⟩
  | branch g l r il ir =>
    cases p with
    | inl p => exact il p h.2
    | inr p => exact ir p h.2

variable [DecidableEq V]

def choose : (T : Tree A) → (∀ v, A v) → Route T
  | .done, _ => ()
  | .write w t, x => choose t (step w x)
  | .branch g l r, x => if g.test x then .inl (choose l x) else .inr (choose r x)

def finish (T : Tree A) (x : ∀ v, A v) : ∀ v, A v := run (writers T (choose T x)) x

theorem finish_write (w : Writer A) (t : Tree A) (x : ∀ v, A v) :
    finish (.write w t) x = finish t (step w x) := rfl

theorem finish_branch (g : Guard A) (l r : Tree A) (x : ∀ v, A v) :
    finish (.branch g l r) x = if g.test x then finish l x else finish r x := by
  cases h : g.test x <;> simp [finish, choose, writers, h]

theorem finish_preserves (T : Tree A) (I : Set V) (x : ∀ v, A v) (wf : WellFormed I T) :
    Agree I (finish T x) x := run_preserves I _ x (path_wf T I _ wf)

theorem run_outside_outputs (W : List (Writer A)) (x : ∀ v, A v) :
    Agree (outputs W)ᶜ (run W x) x := by
  induction W generalizing x with
  | nil => exact fun _ _ => rfl
  | cons w ws ih =>
    intro v hv
    change run ws (step w x) v = x v
    exact (ih (step w x) v (fun h => hv (Or.inr h))).trans
      (step_other w x v (fun h => hv (Or.inl h)))

theorem run_frame (I : Set V) (W : List (Writer A)) (x : ∀ v, A v) :
    Agree (outside I W) (run W x) x :=
  agree_mono (fun _ hv ho => hv (Or.inr ho)) (run_outside_outputs W x)

theorem framed_solution (I : Set V) (W : List (Writer A)) (x y : ∀ v, A v)
    (wf : FunctionalSource.WellFormed I W) :
    Equations W y ∧ Agree I y x ∧ Agree (outside I W) y x ↔ y = run W x := by
  constructor
  · rintro ⟨he, hi, hf⟩
    have hm := run_matches I W x y wf (fun v hv => (hi v hv).symm) he
    funext v
    by_cases hv : v ∈ available I W
    · exact (hm v hv).symm
    · exact (hf v hv).trans ((run_frame I W x) v hv).symm
  · rintro rfl
    exact ⟨run_satisfies I W x wf, run_preserves I W x wf, run_frame I W x⟩

theorem actual_accept (T : Tree A) (I : Set V) (x : ∀ v, A v) (wf : WellFormed I T) :
    Accept T (choose T x) (finish T x) := by
  induction T generalizing I x with
  | done => trivial
  | write w t ih =>
    refine ⟨?_, ih _ _ wf.2.2⟩
    exact (run_satisfies I (writers (.write w t) (choose (.write w t) x)) x
      (path_wf (.write w t) I _ wf)).1
  | branch g l r il ir =>
    cases h : g.test x with
    | false =>
      simp only [choose, h, Bool.false_eq_true, ↓reduceIte, finish_branch, Accept]
      exact ⟨(g.test_local _ x (agree_mono wf.1 (finish_preserves r I x wf.2.2))).trans h,
        ir I x wf.2.2⟩
    | true =>
      simp only [choose, h, ↓reduceIte, finish_branch, Accept]
      exact ⟨(g.test_local _ x (agree_mono wf.1 (finish_preserves l I x wf.2.1))).trans h,
        il I x wf.2.1⟩

theorem choose_from_accept (T : Tree A) (I : Set V) (p : Route T) (x y : ∀ v, A v)
    (wf : WellFormed I T) (same : Agree I x y) (accept : Accept T p y) : choose T x = p := by
  induction T generalizing I x with
  | done => cases p; rfl
  | write w t ih =>
    exact ih _ p _ wf.2.2 (step_matches I w x y wf.1 wf.2.1 same accept.1) accept.2
  | branch g l r il ir =>
    cases p with
    | inl p =>
      have hg : g.test x = true := (g.test_local x y (agree_mono wf.1 same)).trans accept.1
      simp only [choose, hg, ↓reduceIte]
      exact congrArg Sum.inl (il I p x wf.2.1 same accept.2)
    | inr p =>
      have hg : g.test x = false := (g.test_local x y (agree_mono wf.1 same)).trans accept.1
      simp only [choose, hg, Bool.false_eq_true, ↓reduceIte]
      exact congrArg Sum.inr (ir I p x wf.2.2 same accept.2)

theorem complete_graph (T : Tree A) (I : Set V) (p : Route T) (x y : ∀ v, A v)
    (wf : WellFormed I T) :
    Accept T p y ∧ Agree I y x ∧ Agree (outside I (writers T p)) y x ↔
      p = choose T x ∧ y = finish T x := by
  constructor
  · rintro ⟨ha, hi, hf⟩
    have hp := choose_from_accept T I p x y wf (fun v hv => (hi v hv).symm) ha
    have hy := (framed_solution I (writers T p) x y (path_wf T I p wf)).mp
      ⟨accept_equations T p y ha, hi, hf⟩
    exact ⟨hp.symm, by simpa only [finish, hp] using hy⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨actual_accept T I x wf, finish_preserves T I x wf, run_frame I _ x⟩

theorem route_condition (T : Tree A) (I : Set V) (p : Route T) (x : ∀ v, A v)
    (wf : WellFormed I T) : Accept T p (run (writers T p) x) ↔ choose T x = p := by
  constructor
  · intro ha
    exact choose_from_accept T I p x _ wf
      (fun v hv => (run_preserves I _ x (path_wf T I p wf) v hv).symm) ha
  · intro hp
    simpa only [finish, hp] using actual_accept T I x wf

theorem canonical_outside (d : ∀ v, A v) (I : Set V) (W : List (Writer A))
    (x : ∀ v, A v) (hx : mask d I x = x) : Agree (outside I W) (run W x) d := by
  intro v hv
  have hi : v ∉ I := fun h => hv (Or.inl h)
  have h := congrFun hx v
  simp only [mask, hi, if_false] at h
  exact (run_frame I W x v hv).trans h.symm

theorem projected_graph (d : ∀ v, A v) (T : Tree A) (I : Set V) (p : Route T)
    (y : ∀ v, A v) (wf : WellFormed I T) (ha : Accept T p y)
    (hf : Agree (outside I (writers T p)) y d) :
    p = choose T (mask d I y) ∧ y = finish T (mask d I y) := by
  apply (complete_graph T I p (mask d I y) y wf).mp
  refine ⟨ha, fun v hv => (mask_agrees d y I v hv).symm, ?_⟩
  intro v hv
  have hi : v ∉ I := fun h => hv (Or.inl h)
  simpa only [mask, hi, if_false] using hf v hv

end
end VerificationKernel.Mechanics.Recovered.GuardedSource

end

section

/-! Compile each actual guarded route with its inactive frame, then bind the
complete source partition through the existing public record/support interface. -/
namespace VerificationKernel.Mechanics.Recovered.GuardedSource
open SourceFrontier FunctionalSource BoundarySupport
noncomputable section
variable {V : Type*} {A : V → Type*}

def guardFactor (g : Guard A) (b : Bool) : Factor A where
  scope := g.reads
  valid := fun y => g.test y = b
  read := fun _ => 0
  valid_local := by intro x y h; rw [g.test_local x y h]
  read_local := fun _ _ _ => rfl

def frameFactor (d : ∀ v, A v) (S : Set V) : Factor A where
  scope := S
  valid := fun y => Agree S y d
  read := fun _ => 0
  valid_local := by
    intro x y h
    exact ⟨fun hx v hv => (h v hv).symm.trans (hx v hv),
      fun hy v hv => (h v hv).trans (hy v hv)⟩
  read_local := fun _ _ _ => rfl

def pathFactors : (T : Tree A) → Route T → List (Factor A) → List (Factor A)
  | .done, _, tail => tail
  | .write w t, p, tail => writerFactor w :: pathFactors t p tail
  | .branch g l _, .inl p, tail => guardFactor g true :: pathFactors l p tail
  | .branch g _ r, .inr p, tail => guardFactor g false :: pathFactors r p tail

theorem path_valid (T : Tree A) (p : Route T) (tail : List (Factor A)) (y : ∀ v, A v) :
    valid (pathFactors T p tail) y ↔ Accept T p y ∧ valid tail y := by
  induction T with
  | done => simp [pathFactors, Accept]
  | write w t ih =>
    simp only [pathFactors, valid, writerFactor, Accept, ih]
    tauto
  | branch g l r il ir =>
    cases p with
    | inl p =>
      simp only [pathFactors, valid, guardFactor, Accept, il]
      tauto
    | inr p =>
      simp only [pathFactors, valid, guardFactor, Accept, ir]
      tauto

theorem path_total (T : Tree A) (p : Route T) (tail : List (Factor A)) (y : ∀ v, A v) :
    total (pathFactors T p tail) y = total tail y := by
  induction T with
  | done => rfl
  | write w t ih => simpa only [pathFactors, total, writerFactor, zero_add] using ih p
  | branch g l r il ir =>
    cases p with
    | inl p => simpa only [pathFactors, total, guardFactor, zero_add] using il p
    | inr p => simpa only [pathFactors, total, guardFactor, zero_add] using ir p

theorem outputs_in_path (T : Tree A) (p : Route T) (tail : List (Factor A)) :
    outputs (writers T p) ⊆ vars (pathFactors T p tail) := by
  induction T with
  | done => exact Set.empty_subset _
  | write w t ih =>
    intro v hv
    rcases hv with rfl | hv
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (ih p hv)
  | branch g l r il ir =>
    cases p with
    | inl p => exact fun _ hv => Or.inr (il p hv)
    | inr p => exact fun _ hv => Or.inr (ir p hv)

theorem tail_in_path (T : Tree A) (p : Route T) (tail : List (Factor A)) :
    vars tail ⊆ vars (pathFactors T p tail) := by
  induction T with
  | done => exact Set.Subset.rfl
  | write w t ih => exact fun _ hv => Or.inr (ih p hv)
  | branch g l r il ir =>
    cases p with
    | inl p => exact fun _ hv => Or.inr (il p hv)
    | inr p => exact fun _ hv => Or.inr (ir p hv)

def factors (d : ∀ v, A v) (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (T : Tree A) (p : Route T) (C : Readout A) :
    List (Factor A) := inputFactor I P pl ::
      pathFactors T p [frameFactor d (outside I (writers T p)), readFactor C]

theorem factors_valid (d : ∀ v, A v) (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (T : Tree A) (p : Route T) (C : Readout A)
    (y : ∀ v, A v) : valid (factors d I P pl T p C) y ↔
      P y ∧ Accept T p y ∧ Agree (outside I (writers T p)) y d := by
  simp only [factors, valid, inputFactor, path_valid, frameFactor, readFactor, and_true]

theorem factors_total (d : ∀ v, A v) (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (T : Tree A) (p : Route T) (C : Readout A)
    (y : ∀ v, A v) : total (factors d I P pl T p C) y = C.observe y := by
  simp only [factors, total, inputFactor, path_total, frameFactor, readFactor, zero_add, add_zero]

theorem factors_cover (d : ∀ v, A v) (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (T : Tree A) (p : Route T) (C : Readout A) :
    vars (factors d I P pl T p C) = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro v
  by_cases hi : v ∈ I
  · exact Or.inl hi
  · by_cases ho : v ∈ outputs (writers T p)
    · exact Or.inr (outputs_in_path T p _ ho)
    · exact Or.inr (tail_in_path T p _ (Or.inl (fun h => h.elim hi ho)))

variable [DecidableEq V]

def Region (d : ∀ v, A v) (I : Set V) (P : (∀ v, A v) → Prop) (T : Tree A) (p : Route T) :
    Set (∀ v, A v) := {x | x ∈ Originals d I P ∧ choose T x = p}

theorem finished_valid (d : ∀ v, A v) (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (T : Tree A) (p : Route T) (C : Readout A)
    (wf : WellFormed I T) (x : ∀ v, A v) (hx : x ∈ Region d I P T p) :
    valid (factors d I P pl T p C) (finish T x) := by
  apply (factors_valid d I P pl T p C _).mpr
  refine ⟨(pl _ x (finish_preserves T I x wf)).mpr hx.1.2, ?_, ?_⟩
  · simpa only [hx.2] using actual_accept T I x wf
  · rw [← hx.2]
    exact canonical_outside d I _ x hx.1.1

variable [Fintype V] [∀ v, Fintype (A v)]

def routeBinding (d : ∀ v, A v) (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (T : Tree A) (p : Route T) (C : Readout A)
    (wf : WellFormed I T) :
    SourceBinding (Region d I P T p) (fun x => C.observe (finish T x))
      (compile d ∅ (factors d I P pl T p C)) d d := by
  let B := binding d (factors d I P pl T p C) (factors_cover d I P pl T p C)
  refine { encode := fun x => B.encode (finish T x)
           decode := fun rs => mask d I (B.decode rs)
           admitted := ?_
           original_roundtrip := ?_
           realized := ?_ }
  · intro x hx
    have ht := B.admitted (finish T x) (finished_valid d I P pl T p C wf x hx)
    simpa only [factors_total] using ht
  · intro x hx
    rw [B.original_roundtrip _ (finished_valid d I P pl T p C wf x hx),
      mask_eq_of_agree d I _ _ (finish_preserves T I x wf), hx.1.1]
  · intro rs v ht
    obtain ⟨hy, he, hv⟩ := B.realized rs v ht
    obtain ⟨hp, ha, hf⟩ := (factors_valid d I P pl T p C (B.decode rs)).mp hy
    obtain ⟨hr, hx⟩ := projected_graph d T I p (B.decode rs) wf ha hf
    refine ⟨⟨⟨mask_mask d _ Set.Subset.rfl,
      (pl _ _ (mask_agrees d (B.decode rs) I)).mpr hp⟩, hr.symm⟩, ?_, ?_⟩
    · rw [← hx]
      exact he
    · rw [← hx]
      simpa only [factors_total] using hv

theorem route_support_iff (d : ∀ v, A v) (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (T : Tree A) (p : Route T) (C : Readout A)
    (wf : WellFormed I T) (M : ℝ) : evaluate (compile d ∅ (factors d I P pl T p C)) d d ≤ ↑M ↔
      ∀ x ∈ Region d I P T p, C.observe (finish T x) ≤ M :=
  bound_from_binding (routeBinding d I P pl T p C wf) M

theorem all_routes_bound (d : ∀ v, A v) (I : Set V) (P : (∀ v, A v) → Prop)
    (pl : ∀ x y, Agree I x y → (P x ↔ P y)) (T : Tree A) (C : Readout A)
    (wf : WellFormed I T) (M : ℝ) :
    (∀ p, evaluate (compile d ∅ (factors d I P pl T p C)) d d ≤ ↑M) ↔
      ∀ x ∈ Originals d I P, C.observe (finish T x) ≤ M := by
  constructor
  · intro h x hx
    exact (route_support_iff d I P pl T (choose T x) C wf M).mp (h _) x ⟨hx, rfl⟩
  · intro h p
    apply (route_support_iff d I P pl T p C wf M).mpr
    exact fun x hx => h x hx.1

end
end VerificationKernel.Mechanics.Recovered.GuardedSource

end

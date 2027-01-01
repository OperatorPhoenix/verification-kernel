import VerificationKernel.Kernel.Decisions.CoupledSupport
import VerificationKernel.Kernel.Source.CompleteRecords
import VerificationKernel.Kernel.Source.NativeExecution

/-!
# Frontier And Functional Controls

Source-bound examples and counterexamples for frontier compilation and typed functional sources.
-/

section

namespace VerificationKernel.Mechanics.Calibration.FrontierCompilerControls
open Finset VerificationKernel.Mechanics.Recovered SourceFrontier BoundarySupport
open DecidingComposition.SourceCeiling ConsumerSupport
noncomputable section

def bit (b : Bool) : ℝ := if b then 1 else 0

def base : Fin 3 → Bool := fun _ => false

def edge (i j : Fin 3) (invert : Bool) (w : ℝ) : Factor (fun _ : Fin 3 => Bool) where
  scope := {i, j}
  valid := fun x => if invert then x i ≠ x j else x i = x j
  read := fun x => w * bit (x i)
  valid_local := fun _ _ h => by rw [h i (by simp), h j (by simp)]
  read_local := fun _ _ h => by rw [h i (by simp)]

def factors (bad : Bool) (w h : ℝ) : List (Factor (fun _ : Fin 3 => Bool)) :=
  [edge 0 1 false w, edge 1 2 false h, edge 2 0 bad (-w)]

theorem coverage (bad : Bool) (w h : ℝ) : vars (factors bad w h) = Set.univ := by
  ext v; fin_cases v <;> simp [factors, vars, edge]

theorem consistent_iff (w h : ℝ) (x : Fin 3 → Bool) :
    valid (factors false w h) x ↔ x 0 = x 1 ∧ x 1 = x 2 :=
  ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun ⟨h01, h12⟩ => ⟨h01, h12, h12.symm.trans h01.symm, trivial⟩⟩

theorem inconsistent_source (w h : ℝ) (x : Fin 3 → Bool) :
    ¬ valid (factors true w h) x := fun hx => hx.2.2.1 (hx.2.1.symm.trans hx.1.symm)

theorem inconsistent_compilation (w h : ℝ) :
    evaluate (compile base ∅ (factors true w h)) base base = ⊥ := by
  by_contra hn
  obtain ⟨_, hx, _, _, _⟩ := bound_attained_same_records
    (binding base (factors true w h) (coverage true w h)) hn
  exact inconsistent_source w h _ hx

theorem joint_read (w h : ℝ) (x : Fin 3 → Bool) (hx : valid (factors false w h) x) :
    total (factors false w h) x = h * bit (x 0) := by
  obtain ⟨h01, h12⟩ := (consistent_iff w h x).mp hx
  change w * bit (x 0) + (h * bit (x 1) + ((-w) * bit (x 2) + 0)) = _
  rw [← h12, ← h01]; ring

theorem uniform_upper (w h : ℝ) (x : Fin 3 → Bool) (hx : valid (factors false w h) x) :
    total (factors false w h) x ≤ max 0 h := by
  rw [joint_read w h x hx]; cases x 0 <;> simp [bit]

theorem constant_valid (w h : ℝ) (b : Bool) : valid (factors false w h) (fun _ => b) :=
  (consistent_iff w h _).mpr ⟨rfl, rfl⟩

theorem original_maximum (w h : ℝ) :
    ∃ x, valid (factors false w h) x ∧ total (factors false w h) x = max 0 h := by
  by_cases hh : 0 ≤ h
  · exact ⟨fun _ => true, constant_valid w h true, by
      rw [joint_read w h _ (constant_valid w h true)]; simp [bit, max_eq_right hh]⟩
  · exact ⟨fun _ => false, constant_valid w h false, by
      rw [joint_read w h _ (constant_valid w h false)]; simp [bit, max_eq_left (le_of_not_ge hh)]⟩

theorem compiled_exact (w h : ℝ) :
    evaluate (compile base ∅ (factors false w h)) base base = ↑(max 0 h) := by
  apply le_antisymm
  · exact (compiled_support_iff base (factors false w h) (coverage false w h) _).mpr
      (uniform_upper w h)
  · obtain ⟨x, hx, hm⟩ := original_maximum w h
    have hb := realizes_le ((realizes_iff_trace _ _ _ _).mpr
      ⟨_, (binding base (factors false w h) (coverage false w h)).admitted x hx⟩)
    rwa [hm] at hb

theorem nonadjacent_coordinate_retained (w h : ℝ) :
    (0 : Fin 3) ∈ bag (edge 0 1 false w).scope (edge 1 2 false h) [edge 2 0 true (-w)] ∧
      (0 : Fin 3) ∉ (edge 1 2 false h).scope := by
  norm_num [bag, SourceFrontier.frontier, vars, edge]; decide

def lateChange : Fin 3 → Bool := fun v => if v = 0 then true else false

theorem naive_neighbors_pass (w h : ℝ) :
    (edge 0 1 false w).valid base ∧ (edge 1 2 false h).valid base ∧
      (edge 2 0 true (-w)).valid lateChange ∧ base 1 = base 1 ∧ base 2 = lateChange 2 := by
  norm_num [edge, base, lateChange]; decide

theorem complete_boundary_refuses (w h : ℝ) :
    (stage base (edge 0 1 false w).scope (edge 1 2 false h) [edge 2 0 true (-w)]).right base ≠
      (stage base ((edge 0 1 false w).scope ∪ (edge 1 2 false h).scope)
        (edge 2 0 true (-w)) []).left lateChange := fun he => by
  have hz := congrFun he 0
  norm_num [stage, mask, SourceFrontier.frontier, vars, edge, base, lateChange] at hz

theorem literal_local_records (w h : ℝ) :
    base ∈ (stage base ∅ (edge 0 1 false w) [edge 1 2 false h, edge 2 0 true (-w)]).rows ∧
    base ∈ (stage base (edge 0 1 false w).scope (edge 1 2 false h) [edge 2 0 true (-w)]).rows ∧
    lateChange ∈ (stage base ((edge 0 1 false w).scope ∪ (edge 1 2 false h).scope)
      (edge 2 0 true (-w)) []).rows := by
  simp only [stage_mem]
  refine ⟨⟨funext fun _ => by simp [mask, base], by simp [edge, base]⟩,
    ⟨funext fun _ => by simp [mask, base], by simp [edge, base]⟩,
    ⟨funext fun v => by fin_cases v <;> norm_num [mask, bag, SourceFrontier.frontier, vars, edge, base, lateChange],
     by norm_num [edge, lateChange]; decide⟩⟩

theorem uncovered_original_no_decoder :
    ¬ ∃ dec : List (Fin 3 → Bool) → (Fin 3 → Bool),
      ∀ x, dec (encode base ∅ ([] : List (Factor (fun _ : Fin 3 => Bool))) x) = x := by
  rintro ⟨_, hd⟩
  have hz := congrFun ((hd base).symm.trans (hd lateChange)) 0
  norm_num [base, lateChange] at hz

def nativeScore (w h : ℝ) (x : Fin 3 → Bool) (e : ℝ) (r : Bool) : ℝ :=
  if r then 0 else total (factors false w h) x - (max 0 h + 1) + e

theorem complete_native_decision (w h : ℝ) (x : Fin 3 → Bool)
    (hx : valid (factors false w h) x) (e : ℝ)
    (he : e ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) :
    ∀ r, r ≠ true → nativeScore w h x e r < nativeScore w h x e true :=
  ConsumerSupport.native_all_rivals ()
    (fun (_ : Bool) (_ : Unit) (_ : Unit) y => total (factors false w h) y - (max 0 h + 1))
    (fun _ _ => -1) {y | valid (factors false w h) y} x hx true (nativeScore w h x e)
    (univ : Finset Unit) (fun _ _ => 1) (fun _ => e)
    (fun _ => -(1 / 4 : ℝ)) (fun _ => (1 / 4 : ℝ))
    (fun r hr => by cases r; simp [nativeScore, envelope, finiteMaximum_const]; exact (hr rfl).elim)
    (fun y hy _ _ _ => by have := uniform_upper w h y hy; simp only [Fintype.sum_unique]; linarith)
    (fun _ _ _ _ hneg => by norm_num at hneg)
    (fun _ _ _ _ _ => he.2)
    (fun _ _ => by norm_num [finiteMaximum_const, boxSupport])

end
end VerificationKernel.Mechanics.Calibration.FrontierCompilerControls

end

section

/-! Typed complete execution, protected later reuse, and two precise refusals. -/
namespace VerificationKernel.Mechanics.Calibration.FunctionalSourceControls
open VerificationKernel.Mechanics.Recovered FunctionalSource SourceFrontier BoundarySupport
noncomputable section

abbrev Cell (v : Fin 4) : Type := match v.val with
  | 1 => Fin 3
  | _ => Bool

instance cellFintype (v : Fin 4) : Fintype (Cell v) := by
  unfold Cell; split <;> infer_instance

def original (b : Bool) : ∀ v, Cell v :=
  Fin.cases b (Fin.cases (0 : Fin 3) (Fin.cases false (Fin.cases false (fun i => Fin.elim0 i))))

def finished (b : Bool) : ∀ v, Cell v :=
  Fin.cases b (Fin.cases (if b then (2 : Fin 3) else (1 : Fin 3))
    (Fin.cases true (Fin.cases b (fun i => Fin.elim0 i))))

def first : Writer Cell where
  dest := 1
  reads := {0}
  produce := fun x => if x 0 then (2 : Fin 3) else (1 : Fin 3)
  produce_local := fun _ _ h => by rw [h 0 (by simp)]

def current : Writer Cell where
  dest := 2
  reads := {1}
  produce := fun x => (fun z : Fin 3 => decide (z ≤ 2)) (x 1)
  produce_local := fun _ _ h => by rw [h 1 (by simp)]

def later : Writer Cell where
  dest := 3
  reads := {1}
  produce := fun x => (fun z : Fin 3 => decide (z = 2)) (x 1)
  produce_local := fun _ _ h => by rw [h 1 (by simp)]

def procedure : List (Writer Cell) := [first, current, later]
def inputs : Set (Fin 4) := {0}

theorem procedure_wf : WellFormed inputs procedure := by
  norm_num [WellFormed, inputs, procedure, first, current, later, Set.subset_def]; decide

theorem procedure_cover : available inputs procedure = Set.univ := by
  ext v; fin_cases v <;> simp [available, inputs, outputs, procedure, first, current, later]

theorem literal_run (b : Bool) : run procedure (original b) = finished b :=
  funext fun v => by fin_cases v <;> cases b <;> rfl

theorem complete_equations (b : Bool) : Equations procedure (finished b) := by
  rw [← literal_run]
  exact run_satisfies inputs procedure (original b) procedure_wf

def currentRead : Readout Cell where
  scope := {2}
  observe := fun x => if x 2 then 1 else 0
  observe_local := fun _ _ h => by rw [h 2 (by simp)]

def laterRead : Readout Cell where
  scope := {3}
  observe := fun x => if x 3 then 1 else 0
  observe_local := fun _ _ h => by rw [h 3 (by simp)]

theorem current_constant (b : Bool) : currentRead.observe (run procedure (original b)) = 1 := by
  rw [literal_run]; rfl

theorem later_input (b : Bool) : laterRead.observe (run procedure (original b)) = if b then 1 else 0 := by
  rw [literal_run]; rfl

theorem protected_value_varies :
    (run procedure (original false)) 1 ≠ (run procedure (original true)) 1 := by
  rw [literal_run, literal_run]; change (1 : Fin 3) ≠ 2; decide

theorem equal_current_different_later :
    currentRead.observe (run procedure (original false)) = currentRead.observe (run procedure (original true)) ∧
    laterRead.observe (run procedure (original false)) ≠ laterRead.observe (run procedure (original true)) := by
  simp [current_constant, later_input]

theorem input_mask (x : ∀ v, Cell v) : mask (original false) inputs x = original (x 0) :=
  funext fun v => by fin_cases v <;> simp [mask, inputs] <;> rfl

theorem original_admitted (b : Bool) : original b ∈ Originals (original false) inputs (fun _ => True) :=
  ⟨by rw [input_mask]; rfl, trivial⟩

theorem original_characterization (x : ∀ v, Cell v)
    (hx : x ∈ Originals (original false) inputs (fun _ => True)) : x = original (x 0) := by
  simpa only [input_mask] using hx.1.symm

theorem inputLocal : ∀ x y : (∀ v, Cell v), Agree inputs x y → (True ↔ True) := fun _ _ _ => Iff.rfl

def publicBinding : SourceBinding (Originals (original false) inputs (fun _ => True))
    (fun x => currentRead.observe (run procedure x))
    (compile (original false) ∅ (factors inputs (fun _ => True) inputLocal procedure currentRead))
    (original false) (original false) :=
  actualBinding (original false) inputs (fun _ => True) inputLocal procedure currentRead procedure_wf procedure_cover

theorem public_original_roundtrip (b : Bool) :
    publicBinding.decode (publicBinding.encode (original b)) = original b :=
  publicBinding.original_roundtrip _ (original_admitted b)

theorem public_exact_support (M : ℝ) :
    evaluate (compile (original false) ∅ (factors inputs (fun _ => True) inputLocal procedure currentRead))
      (original false) (original false) ≤ ↑M ↔ 1 ≤ M := by
  rw [actual_support_iff (original false) inputs (fun _ => True) inputLocal procedure currentRead
    procedure_wf procedure_cover]
  exact ⟨fun h => by simpa only [current_constant] using h (original false) (original_admitted false),
    fun h x hx => by rw [original_characterization x hx, current_constant]; exact h⟩

def copy (i j : Fin 3) : Writer (fun _ : Fin 3 => Bool) where
  dest := i
  reads := {j}
  produce := fun x => x j
  produce_local := fun _ _ h => h j (by simp)

def forward : List (Writer (fun _ : Fin 3 => Bool)) := [copy 1 2, copy 2 0]
def forwardInput : Fin 3 → Bool :=
  Fin.cases true (Fin.cases false (Fin.cases false (fun i => Fin.elim0 i)))

theorem forward_actual :
    run forward forwardInput 1 = false ∧ run forward forwardInput 2 = true := ⟨rfl, rfl⟩

theorem forward_refused : ¬ WellFormed ({0} : Set (Fin 3)) forward := fun h =>
  (by decide : (2 : Fin 3) ≠ 0) (h.2.1 (by simp [copy]))

theorem forward_fails_final_equations : ¬ Equations forward (run forward forwardInput) := fun h => by
  have wrong : run forward forwardInput 1 = run forward forwardInput 2 := h.1
  rw [forward_actual.1, forward_actual.2] at wrong; contradiction

def overwrite : Writer (fun _ : Fin 1 => Bool) where
  dest := 0
  reads := {0}
  produce := fun x => !(x 0)
  produce_local := fun _ _ h => congrArg Bool.not (h 0 (by simp))

theorem overwrite_refused : ¬ WellFormed ({0} : Set (Fin 1)) [overwrite] := fun h =>
  h.1 (by simp [overwrite])

theorem overwrite_executes (b : Bool) : run [overwrite] (fun _ => b) 0 = !b := by
  simp [run, machine, Transducer.run, step, overwrite]

theorem overwrite_no_equation : ¬ ∃ y, Equations [overwrite] y := by
  rintro ⟨y, hy⟩
  have wrong : y 0 = !(y 0) := hy.1
  cases h : y 0 <;> simp [h] at wrong

end
end VerificationKernel.Mechanics.Calibration.FunctionalSourceControls

end

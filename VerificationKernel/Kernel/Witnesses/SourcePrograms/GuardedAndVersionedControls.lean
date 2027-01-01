import VerificationKernel.Kernel.Source.NativeExecution

/-!
# Guarded And Versioned Controls

Source-bound examples and counterexamples for guarded branching and versioned lowering.
-/

section

namespace VerificationKernel.Mechanics.Calibration.GuardedSourceControls
open VerificationKernel.Mechanics.Recovered SourceFrontier FunctionalSource GuardedSource BoundarySupport
noncomputable section

def original (b : Bool) (v : Fin 4) : Bool := if v = 0 then b else false
def inputs : Set (Fin 4) := {0}

def first : Writer (fun _ : Fin 4 => Bool) where
  dest := 1
  reads := {0}
  produce := fun x => !(x 0)
  produce_local := fun _ _ h => congrArg Bool.not (h 0 (by simp))

def put (i : Fin 4) (b : Bool) : Writer (fun _ : Fin 4 => Bool) where
  dest := i
  reads := ∅
  produce := fun _ => b
  produce_local := fun _ _ _ => rfl

def gate : Guard (fun _ : Fin 4 => Bool) where
  reads := {1}
  test := fun x => x 1
  test_local := fun _ _ h => h 1 (by simp)

def procedure : Tree (fun _ : Fin 4 => Bool) :=
  .write first (.branch gate (.write (put 2 true) .done) (.write (put 3 true) .done))

def left : Route procedure := .inl ()
def right : Route procedure := .inr ()

def finished (b : Bool) (v : Fin 4) : Bool :=
  if v = 0 then b else if v = 1 then !b else if v = 2 then !b else b

theorem procedure_wf : GuardedSource.WellFormed inputs procedure := by
  norm_num [GuardedSource.WellFormed, inputs, procedure, first, gate, put, Set.subset_def]; decide

theorem literal_route (b : Bool) : choose procedure (original b) = if b then right else left := by
  cases b <;> rfl

theorem literal_finish (b : Bool) : finish procedure (original b) = finished b :=
  funext fun v => by fin_cases v <;> cases b <;> rfl

def bit (b : Bool) : ℝ := if b then 1 else 0

def consumer : Readout (fun _ : Fin 4 => Bool) where
  scope := {2, 3}
  observe := fun x => bit (x 2) - 2 * bit (x 3)
  observe_local := fun _ _ h => by rw [h 2 (by simp), h 3 (by simp)]

def activity : Readout (fun _ : Fin 4 => Bool) where
  scope := {2, 3}
  observe := fun x => bit (x 2) + bit (x 3)
  observe_local := fun _ _ h => by rw [h 2 (by simp), h 3 (by simp)]

theorem consumer_value (b : Bool) :
    consumer.observe (finish procedure (original b)) = if b then -2 else 1 := by
  rw [literal_finish]; cases b <;> norm_num [consumer, bit, finished, Fin.ext_iff]

theorem protected_activity (b : Bool) : activity.observe (finish procedure (original b)) = 1 := by
  rw [literal_finish]; cases b <;> norm_num [activity, bit, finished, Fin.ext_iff]

theorem input_mask (x : Fin 4 → Bool) : mask (original false) inputs x = original (x 0) :=
  funext fun v => by fin_cases v <;> simp [mask, inputs, original, Fin.ext_iff]

theorem original_admitted (b : Bool) : original b ∈ Originals (original false) inputs (fun _ => True) :=
  ⟨by rw [input_mask]; rfl, trivial⟩

theorem canonical_inputs (x : Fin 4 → Bool)
    (hx : x ∈ Originals (original false) inputs (fun _ => True)) : x = original (x 0) := by
  simpa only [input_mask] using hx.1.symm

theorem inputLocal : ∀ x y : Fin 4 → Bool, Agree inputs x y → (True ↔ True) := fun _ _ _ => Iff.rfl

def publicBinding (p : Route procedure) :
    SourceBinding (Region (original false) inputs (fun _ => True) procedure p)
      (fun x => consumer.observe (finish procedure x))
      (compile (original false) ∅ (GuardedSource.factors (original false) inputs (fun _ => True)
        inputLocal procedure p consumer)) (original false) (original false) :=
  routeBinding (original false) inputs (fun _ => True) inputLocal procedure p consumer procedure_wf

theorem public_roundtrip (b : Bool) :
    (publicBinding (choose procedure (original b))).decode
      ((publicBinding (choose procedure (original b))).encode (original b)) = original b :=
  (publicBinding _).original_roundtrip _ ⟨original_admitted b, rfl⟩

theorem public_whole_support (M : ℝ) :
    (∀ p, evaluate (compile (original false) ∅ (GuardedSource.factors (original false) inputs
      (fun _ => True) inputLocal procedure p consumer)) (original false) (original false) ≤ ↑M) ↔ 1 ≤ M := by
  rw [all_routes_bound (original false) inputs (fun _ => True) inputLocal procedure consumer procedure_wf]
  constructor
  · intro h
    simpa only [consumer_value, Bool.false_eq_true, ↓reduceIte] using
      h (original false) (original_admitted false)
  · intro h x hx
    rw [canonical_inputs x hx, consumer_value]
    split_ifs <;> linarith

theorem left_region (x : Fin 4 → Bool) :
    x ∈ Region (original false) inputs (fun _ => True) procedure left ↔ x = original false := by
  refine ⟨fun hx => ?_, by rintro rfl; exact ⟨original_admitted false, rfl⟩⟩
  have hc := canonical_inputs x hx.1; have hp := hx.2; rw [hc, literal_route] at hp
  cases hb : x 0 with
  | false => simpa only [hb] using hc
  | true => simp [hb, left, right] at hp

theorem right_region (x : Fin 4 → Bool) :
    x ∈ Region (original false) inputs (fun _ => True) procedure right ↔ x = original true := by
  refine ⟨fun hx => ?_, by rintro rfl; exact ⟨original_admitted true, rfl⟩⟩
  have hc := canonical_inputs x hx.1; have hp := hx.2; rw [hc, literal_route] at hp
  cases hb : x 0 with
  | false => simp [hb, left, right] at hp
  | true => simpa only [hb] using hc

theorem left_support (M : ℝ) :
    evaluate (compile (original false) ∅ (GuardedSource.factors (original false) inputs
      (fun _ => True) inputLocal procedure left consumer)) (original false) (original false) ≤ ↑M ↔ 1 ≤ M := by
  rw [route_support_iff (original false) inputs (fun _ => True) inputLocal procedure left consumer procedure_wf]
  simp only [left_region, forall_eq, consumer_value, Bool.false_eq_true, ↓reduceIte]

theorem right_support (M : ℝ) :
    evaluate (compile (original false) ∅ (GuardedSource.factors (original false) inputs
      (fun _ => True) inputLocal procedure right consumer)) (original false) (original false) ≤ ↑M ↔ -2 ≤ M := by
  rw [route_support_iff (original false) inputs (fun _ => True) inputLocal procedure right consumer procedure_wf]
  simp only [right_region, forall_eq, consumer_value, ↓reduceIte]

def mixed (v : Fin 4) : Bool := decide (v ≠ 0)

theorem mixed_accepted_without_frame : Accept procedure left mixed := ⟨rfl, rfl, rfl, True.intro⟩

theorem mixed_consumer : consumer.observe mixed = -1 := by
  change (1 : ℝ) - 2 * 1 = -1; norm_num

theorem mixed_frame_refused : ¬ Agree (outside inputs (writers procedure left)) mixed (original false) := fun h => by
  have hv : (3 : Fin 4) ∈ outside inputs (writers procedure left) := by
    change (3 : Fin 4) ∉ available inputs [first, put 2 true]
    norm_num [available, inputs, outputs, first, put, Fin.ext_iff]
  have wrong := h 3 hv; change true = false at wrong; contradiction

theorem mixed_not_source (b : Bool) : mixed ≠ finish procedure (original b) := by
  rw [literal_finish]; intro h
  cases b with
  | false => have wrong := congrFun h 3; change true = false at wrong; contradiction
  | true => have wrong := congrFun h 0; change false = true at wrong; contradiction

theorem wrong_route_refused : ¬ Accept procedure right (finish procedure (original false)) := fun ha => by
  have hp := choose_from_accept procedure inputs right (original false) _ procedure_wf
    (fun v hv => (finish_preserves procedure inputs (original false) procedure_wf v hv).symm) ha
  change (Sum.inl () : Unit ⊕ Unit) = Sum.inr () at hp; contradiction

def futureGuard : Tree (fun _ : Fin 4 => Bool) :=
  .branch gate (.write (put 1 false) .done) (.write (put 1 true) .done)

theorem future_guard_actual : choose futureGuard (original false) = Sum.inr () ∧
    finish futureGuard (original false) 1 = true := ⟨rfl, rfl⟩

theorem future_guard_refused : ¬ GuardedSource.WellFormed inputs futureGuard := fun h =>
  (by decide : (1 : Fin 4) ≠ 0) (h.1 (by simp [gate]))

theorem future_guard_final_disagrees :
    ¬ Accept futureGuard (choose futureGuard (original false)) (finish futureGuard (original false)) := fun h => by
  have wrong := h.1; change true = false at wrong; contradiction

end
end VerificationKernel.Mechanics.Calibration.GuardedSourceControls

end

section

namespace VerificationKernel.Mechanics.Calibration.VersionedSourceControls
open VerificationKernel.Mechanics.Recovered SourceFrontier FunctionalSource GuardedSource BoundarySupport
open VersionedSource
noncomputable section

def original (b c : Bool) (i : Fin 2) : Bool := if i = 0 then b else c
def base : Fin 2 → Bool := fun _ => false

def flip : Writer (fun _ : Fin 2 => Bool) where
  dest := 0
  reads := {0}
  produce := fun x => !(x 0)
  produce_local := fun _ _ h => congrArg Bool.not (h 0 (by simp))

def gate : Guard (fun _ : Fin 2 => Bool) where
  reads := {0}
  test := fun x => x 0
  test_local := fun _ _ h => h 0 (by simp)

def procedure : Tree (fun _ : Fin 2 => Bool) :=
  .branch gate
    (.write flip (.branch gate .done (.write flip .done)))
    (.write flip (.branch gate (.write flip .done) .done))

def ll : Route procedure := .inl (.inl ())
def lr : Route procedure := .inl (.inr ())
def rl : Route procedure := .inr (.inl ())
def rr : Route procedure := .inr (.inr ())

theorem procedure_height : height procedure = 2 := rfl

theorem literal_route (x : Fin 2 → Bool) : choose procedure x = if x 0 then lr else rl := by
  cases hx : x 0 <;> simp [procedure, choose, gate, flip, step, hx, lr, rl]

theorem double_flip (x : Fin 2 → Bool) : step flip (step flip x) = x :=
  funext fun i => by by_cases hi : i = 0 <;> simp [step, flip, hi]

theorem literal_finish (x : Fin 2 → Bool) : finish procedure x = x := by
  unfold GuardedSource.finish; rw [literal_route]
  cases x 0 <;> exact double_flip x

theorem protected_cell (x : Fin 2 → Bool) : finish procedure x 1 = x 1 := by rw [literal_finish]

theorem source_not_fresh : ¬ GuardedSource.WellFormed Set.univ procedure := fun h =>
  h.2.1.1 (Set.mem_univ 0)

theorem versioned_wf : GuardedSource.WellFormed {slot 2 0} (lower 2 0 procedure) :=
  compiled_wf procedure

theorem insufficient_capacity_refused :
    ¬ GuardedSource.WellFormed {slot 0 0} (lower 0 0 procedure) := fun h =>
  h.2.1.2.2.2.2.1 (Or.inr (Set.mem_singleton_iff.mpr rfl))

theorem lowered_route (x : Fin 2 → Bool) :
    choose (lower 2 0 procedure) (initial 2 base x) =
      routes 2 0 procedure (if x 0 then lr else rl) := by
  rw [choose_correspondence, initial_input, literal_route]

theorem lowered_finish (x : Fin 2 → Bool) :
    finish (lower 2 0 procedure) (initial 2 base x) (slot 2 3) = x := by
  rw [finish_correspondence, initial_input, literal_finish]

theorem middle_version_retained (x : Fin 2 → Bool) :
    finish (lower 2 0 procedure) (initial 2 base x) (slot 2 1) = step flip x := by
  unfold GuardedSource.finish; rw [lowered_route]
  cases x 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    change step (finishCopy 2 2)
      (step (liftWriter 2 1 flip) (step (liftWriter 2 0 flip) (initial 2 base x)))
      (slot 2 1) = step flip x
    rw [step_other (finishCopy 2 2) _ _ (by decide), step_other (liftWriter 2 1 flip) _ _ (by decide)]
    change step (liftWriter 2 0 flip) (initial 2 base x) (liftWriter 2 0 flip).dest = _
    rw [step_dest]; exact congrArg (step flip) (initial_input 2 base x)

theorem opposite_queries (x : Fin 2 → Bool) :
    (gate.test x, gate.test (step flip x)) = (x 0, !(x 0)) := by simp [gate, step, flip]

theorem stale_guard_wrong (x : Fin 2 → Bool) : gate.test (step flip x) ≠ gate.test x := by
  cases hx : x 0 <;> simp [gate, step, flip, hx]

theorem final_guard_wrong_at_middle (x : Fin 2 → Bool) :
    gate.test (step flip x) ≠ gate.test (finish procedure x) := by
  rw [literal_finish]; exact stale_guard_wrong x

theorem same_side_routes_impossible (x : Fin 2 → Bool) :
    choose procedure x ≠ ll ∧ choose procedure x ≠ rr := by
  rw [literal_route]
  cases x 0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ⟨fun h => (by cases h), fun h => by have hi := Sum.inr.inj h; cases hi⟩
  · exact ⟨fun h => (by have hi := Sum.inl.inj h; cases hi), fun h => by cases h⟩

def bit (b : Bool) : ℝ := if b then 1 else 0
def consumer (x : Fin 2 → Bool) : ℝ := bit (x 0) - 2 * bit (x 1)

theorem complete_consumer (b c : Bool) :
    consumer (finish procedure (original b c)) = bit b - 2 * bit c := by
  rw [literal_finish]; simp [consumer, original, Fin.ext_iff]

def publicBinding (p : Route procedure) := sourceBinding base (fun _ => True) procedure p consumer

theorem original_roundtrip (x : Fin 2 → Bool) :
    (publicBinding (choose procedure x)).decode ((publicBinding (choose procedure x)).encode x) = x :=
  (publicBinding (choose procedure x)).original_roundtrip x ⟨trivial, rfl⟩

theorem record_roundtrip (p : Route procedure)
    (rs : List (Fin 4 → Fin 2 → Bool)) (v : ℝ)
    (h : RecordTrace (compile (fun _ => base) ∅ (sourceFactors base (fun _ => True) procedure p consumer))
      rs (fun _ => base) (fun _ => base) v) :
    (publicBinding p).encode ((publicBinding p).decode rs) = rs :=
  ((publicBinding p).realized rs v h).2.1

theorem public_whole_bound :
    ∀ p, evaluate (compile (fun _ => base) ∅ (sourceFactors base (fun _ => True) procedure p consumer))
      (fun _ => base) (fun _ => base) ≤ ↑(1 : ℝ) :=
  (all_source_routes_bound base (fun _ => True) procedure consumer 1).mpr fun x _ => by
    rw [literal_finish]; cases hx0 : x 0 <;> cases hx1 : x 1 <;> norm_num [consumer, bit, hx0, hx1]

theorem impossible_route_bottom (p : Route procedure) (hp : p = ll ∨ p = rr) :
    evaluate (compile (fun _ => base) ∅ (sourceFactors base (fun _ => True) procedure p consumer))
      (fun _ => base) (fun _ => base) = ⊥ :=
  (evaluate_eq_bot_iff _ _ _).mpr fun ⟨v, hv⟩ => by
    obtain ⟨rs, ht⟩ := (realizes_iff_trace _ _ _ _).mp hv
    have hx := ((publicBinding p).realized rs v ht).1.2
    rcases hp with rfl | rfl
    · exact (same_side_routes_impossible _).1 hx
    · exact (same_side_routes_impossible _).2 hx

theorem left_left_bottom :
    evaluate (compile (fun _ => base) ∅ (sourceFactors base (fun _ => True) procedure ll consumer))
      (fun _ => base) (fun _ => base) = ⊥ := impossible_route_bottom ll (Or.inl rfl)

theorem right_right_bottom :
    evaluate (compile (fun _ => base) ∅ (sourceFactors base (fun _ => True) procedure rr consumer))
      (fun _ => base) (fun _ => base) = ⊥ := impossible_route_bottom rr (Or.inr rfl)

theorem left_right_exact_support :
    evaluate (compile (fun _ => base) ∅ (sourceFactors base (fun _ => True) procedure lr consumer))
      (fun _ => base) (fun _ => base) = ↑(1 : ℝ) := by
  apply le_antisymm (public_whole_bound lr)
  have ht := (publicBinding lr).admitted (original true false) ⟨trivial, rfl⟩
  simpa only [complete_consumer, bit, ↓reduceIte, Bool.false_eq_true, mul_zero, sub_zero] using
    realizes_le ((realizes_iff_trace _ _ _ _).mpr ⟨_, ht⟩)

end
end VerificationKernel.Mechanics.Calibration.VersionedSourceControls

end

import VerificationKernel.Kernel.Source.Demand

/-!
# Source Component And Quotient Controls

Source-bound examples and counterexamples for demand-sliced source components and exact quotient midpoints.
-/

section

namespace VerificationKernel.Mechanics.Calibration.SourceComponentControls
open VerificationKernel.Mechanics.Recovered SourceFrontier FunctionalSource GuardedSource
open SourceDemand SourceComponent DecisionPullback
noncomputable section

def pack (u v w g : Bool) (i : Fin 4) : Bool :=
  if i = 0 then u else if i = 1 then v else if i = 2 then w else g

def base : Fin 4 → Bool := fun _ => false
def observed : Set (Fin 4) := {2}
def live : Set (Fin 4) := {0, 1, 2}
def obs (x : Fin 4 → Bool) : Bool := x 2

def copy (dst src : Fin 4) : Writer (fun _ : Fin 4 => Bool) where
  dest := dst
  reads := {src}
  produce := fun x => x src
  produce_local := fun _ _ h => h src (by simp)

def flip (dst : Fin 4) : Writer (fun _ : Fin 4 => Bool) where
  dest := dst
  reads := {dst}
  produce := fun x => !(x dst)
  produce_local := fun _ _ h => congrArg Bool.not (h dst (by simp))

def gate : Guard (fun _ : Fin 4 => Bool) where
  reads := {2}
  test := fun x => x 2
  test_local := fun _ _ h => h 2 (by simp)

def body (b : Bool) : Tree (fun _ : Fin 4 => Bool) :=
  .write (copy 2 1) (.write (copy 1 0)
    (.write (if b then flip 0 else copy 0 0) (.write (flip 3) .done)))

def coreBody (b : Bool) : Tree (fun _ : Fin 4 => Bool) :=
  .write (copy 2 1) (.write (copy 1 0) (.write (if b then flip 0 else copy 0 0) .done))

def procedure : Tree (fun _ : Fin 4 => Bool) := .branch gate (body true) (body false)
def core : Tree (fun _ : Fin 4 => Bool) := .branch gate (coreBody true) (coreBody false)

theorem self_demand (w : Writer (fun _ : Fin 4 => Bool)) (K : Set (Fin 4))
    (hr : w.reads = {w.dest}) : writeNeed w K = K := by
  ext i; by_cases hi : i = w.dest <;> simp [writeNeed, hr, hi]

theorem flip_demand (i : Fin 4) (K : Set (Fin 4)) : writeNeed (flip i) K = K :=
  self_demand _ _ rfl

theorem copy_self_demand (i : Fin 4) (K : Set (Fin 4)) : writeNeed (copy i i) K = K :=
  self_demand _ _ rfl

theorem body_need (b : Bool) (K : Set (Fin 4)) :
    need (body b) K = writeNeed (copy 2 1) (writeNeed (copy 1 0) K) := by
  cases b <;> simp only [body, need, Bool.false_eq_true, ↓reduceIte, flip_demand, copy_self_demand]

theorem demand_formula (K : Set (Fin 4)) :
    need procedure K = {2} ∪ writeNeed (copy 2 1) (writeNeed (copy 1 0) K) := by
  simp only [procedure, need, body_need]
  change ({2} ∪ writeNeed (copy 2 1) (writeNeed (copy 1 0) K)) ∪
    writeNeed (copy 2 1) (writeNeed (copy 1 0) K) = _
  rw [Set.union_assoc, Set.union_self]

theorem need_coordinates (K : Set (Fin 4)) :
    (0 ∈ need procedure K ↔ 0 ∈ K ∨ 1 ∈ K) ∧
    (1 ∈ need procedure K ↔ 2 ∈ K) ∧
    2 ∈ need procedure K ∧ (3 ∈ need procedure K ↔ 3 ∈ K) := by
  simp [demand_formula, writeNeed, copy]

theorem live_fixed : need procedure live = live := by
  ext i; fin_cases i <;> simp [demand_formula, writeNeed, copy, live]

theorem closed_scope : closure procedure observed = live := by
  refine Set.Subset.antisymm (closure_le procedure observed live (by simp [observed, live, Set.subset_def]) live_fixed.subset) ?_
  have h2 : (2 : Fin 4) ∈ closure procedure observed := observation_in_closure _ _ (by simp [observed])
  have h1 : (1 : Fin 4) ∈ closure procedure observed := need_in_closure _ _ ((need_coordinates _).2.1.mpr h2)
  have h0 : (0 : Fin 4) ∈ closure procedure observed := need_in_closure _ _ ((need_coordinates _).1.mpr (Or.inr h1))
  rintro _ (rfl | rfl | rfl)
  · exact h0
  · exact h1
  · exact h2

theorem slice_live : slice procedure live = core := by
  simp only [slice, build, need, flip_demand, copy_self_demand, procedure, body, core, coreBody,
    Bool.false_eq_true, ↓reduceIte]
  simp [writeNeed, copy, flip, gate, live]

theorem source_fields (x : Fin 4 → Bool) :
    finish procedure x 0 = Bool.xor (x 0) (x 2) ∧
    finish procedure x 1 = x 0 ∧ finish procedure x 2 = x 1 ∧
    finish procedure x 3 = !(x 3) := by
  cases hw : x 2 <;> cases hu : x 0 <;>
    simp [finish, choose, writers, run, machine, Transducer.run, step,
      procedure, body, copy, flip, gate, hw, hu, Fin.ext_iff]

theorem core_fields (x : Fin 4 → Bool) :
    finish core x 0 = Bool.xor (x 0) (x 2) ∧
    finish core x 1 = x 0 ∧ finish core x 2 = x 1 ∧ finish core x 3 = x 3 := by
  cases hw : x 2 <;> cases hu : x 0 <;>
    simp [finish, choose, writers, run, machine, Transducer.run, step,
      core, coreBody, copy, flip, gate, hw, hu, Fin.ext_iff]

theorem project_formula (x : Fin 4 → Bool) :
    project base procedure observed x = pack (x 0) (x 1) (x 2) false := by
  unfold project; rw [closed_scope]
  funext i; fin_cases i <;> simp [mask, live, base, pack, Fin.ext_iff]

theorem represented_update (x : Fin 4 → Bool) :
    advance base procedure observed x = pack (Bool.xor (x 0) (x 2)) (x 0) (x 1) false := by
  simp only [advance, project, closed_scope, slice_live]
  funext i; fin_cases i
  · simpa [mask, live, pack, Fin.ext_iff] using (core_fields x).1
  · simpa [mask, live, pack, Fin.ext_iff] using (core_fields x).2.1
  · simpa [mask, live, pack, Fin.ext_iff] using (core_fields x).2.2.1
  · simp [mask, live, pack, base, Fin.ext_iff]

theorem source_second (x : Fin 4 → Bool) : finish procedure (finish procedure x) 2 = x 0 := by
  rw [(source_fields _).2.2.1, (source_fields x).2.1]

theorem present_not_next :
    obs (pack false false false false) = obs (pack false true false false) ∧
    obs (finish procedure (pack false false false false)) ≠
      obs (finish procedure (pack false true false false)) :=
  ⟨rfl, by change finish procedure _ 2 ≠ finish procedure _ 2; rw [(source_fields _).2.2.1, (source_fields _).2.2.1]; decide⟩

theorem one_step_not_two :
    Agree ({1, 2} : Set (Fin 4)) (pack false false false false) (pack true false false false) ∧
    finish procedure (finish procedure (pack false false false false)) 2 ≠
      finish procedure (finish procedure (pack true false false false)) 2 :=
  ⟨fun _ hi => by rcases hi with rfl | rfl <;> rfl, by rw [source_second, source_second]; decide⟩

theorem obs_local (x y : Fin 4 → Bool) (h : Agree observed x y) : obs x = obs y :=
  h 2 (by simp [observed])

theorem public_trace (x : Fin 4 → Bool) (w : List Unit) :
    (source procedure obs).fullTrace x w =
      (program base procedure observed obs).fullTrace (project base procedure observed x) w :=
  full_trace base procedure observed obs obs_local x w

theorem ghost_same_representation (u v w a b : Bool) :
    project base procedure observed (pack u v w a) = project base procedure observed (pack u v w b) := by
  rw [project_formula, project_formula]; rfl

theorem ghost_same_future (u v w a b : Bool) (events : List Unit) :
    (source procedure obs).fullTrace (pack u v w a) events =
      (source procedure obs).fullTrace (pack u v w b) events :=
  represented_future base procedure observed obs obs_local _ _ (ghost_same_representation u v w a b) events

theorem changed_observer_refused :
    project base procedure observed (pack false false false false) =
      project base procedure observed (pack false false false true) ∧
    pack false false false false 3 ≠ pack false false false true 3 :=
  ⟨ghost_same_representation _ _ _ _ _, by decide⟩

theorem enlarged_scope : closure procedure ({2, 3} : Set (Fin 4)) = Set.univ := by
  refine Set.Subset.antisymm (Set.subset_univ _) fun i _ => ?_
  have hl : live ⊆ closure procedure ({2, 3} : Set (Fin 4)) := by
    rw [← closed_scope]
    apply SourceDemand.closure_mono
    simp [observed, Set.subset_def]
  fin_cases i
  · exact hl (by simp [live])
  · exact hl (by simp [live])
  · exact hl (by simp [live])
  · exact observation_in_closure _ _ (by simp)

theorem pack_zero : pack false false false false = base := funext fun _ => by simp [pack, base]

theorem zero_projection (g : Bool) : project base procedure observed (pack false false false g) = base := by
  rw [project_formula]; exact pack_zero

theorem zero_advance : advance base procedure observed base = base := by
  rw [represented_update]; exact pack_zero

theorem zero_iterate (n : ℕ) : (advance base procedure observed)^[n] base = base := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, zero_advance]

theorem zero_never_stops (g : Bool) (n : ℕ) :
    ¬ FirstHit (finish procedure) (obs ⁻¹' {true}) (pack false false false g) n := fun h => by
  have hr := (first_hit base procedure observed obs obs_local {true} _ n).mp h
  rw [zero_projection] at hr
  have bad : (advance base procedure observed)^[n] base 2 = true := hr.1
  rw [zero_iterate] at bad; change false = true at bad; contradiction

end
end VerificationKernel.Mechanics.Calibration.SourceComponentControls

end


import VerificationKernel.Kernel.Witnesses.CubeDemand

/-! A nonpoint codomain interval can cover a vector response whose lanes
depend on the complete calling context. No scalarization of that response
is required for the numerical enclosure. -/
namespace VerificationKernel.Kernel.CubeDemand

open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage
open VerificationKernel.Mechanics.Calibration.OrderedRoundingImagePublic

abbrev VectorSigmoid := ℕ → WireBank → ℕ → Set.Icc (0 : ℝ) 1

noncomputable def vectorEval (P : NativeParams) (response : VectorSigmoid) (node : SourceNode)
    (x : WireBank) : WireStore :=
  match node with
  | .sigmoid dst _ n => clipAt n (fun e => (response dst x e : ℝ))
  | n => (n.writer P).eval x

noncomputable def vectorRun (P : NativeParams) (a : VectorSigmoid) : List SourceNode → WireBank → WireBank
  | [], x => x
  | n :: ns, x => vectorRun P a ns (Function.update x (n.writer P).dest (vectorEval P a n x))

theorem vector_step (P : NativeParams) (hp : P.Admitted) (a : VectorSigmoid)
    (node : SourceNode) (lo x hi : WireBank) (unused : intervalKeys node lo hi = [])
    (hx : ∀ r, Bracketed (lo r) (x r) (hi r)) :
    Bracketed ((node.writer P).rule lo hi).1 (vectorEval P a node x) ((node.writer P).rule lo hi).2 := by
  classical
  have ordinary := SourceNode.writer_sound P hp node lo x hi (fun r _ => hx r)
  cases node <;> try exact ordinary
  rename_i dst src n
  by_cases h : lo src = hi src
  · have hn : n = 0 := by simpa [intervalKeys, h] using unused
    subst n
    intro e
    simp [SourceNode.writer, unaryWriter, uRule, h, clipAt, vectorEval]
  · change Bracketed (uRule n (codOp P.S) (codRule 0 1) (lo src) (hi src)).1
      (clipAt n (fun e => (a dst x e : ℝ))) (uRule n (codOp P.S) (codRule 0 1) (lo src) (hi src)).2
    simpa only [uRule, if_neg h, codRule] using
      (bracketed_clipAt n (l := fun _ => 0) (h := fun _ => 1) (v := fun e => (a dst x e : ℝ))
        (fun e => (a dst x e).property))

/-- One complete reference interval bank serves arbitrary correlated,
context-sensitive, finite-range activation returns throughout the writer list.
All other writers retain their original operands, order and rounding. -/
theorem vector_enclosure (P : NativeParams) (hp : P.Admitted) (a : VectorSigmoid)
    (G : List SourceNode) (lo x hi : WireBank)
    (unused : intervalTrace P G lo hi = []) (hx : ∀ r, Bracketed (lo r) (x r) (hi r)) :
    let bounds := intervalRun (G.map (SourceNode.writer P)) lo hi
    ∀ r, Bracketed (bounds.1 r) (vectorRun P a G x r) (bounds.2 r) := by
  induction G generalizing lo x hi with
  | nil => exact hx
  | cons n ns ih =>
    let w := n.writer P
    let v := w.rule lo hi
    have hz := List.append_eq_nil_iff.mp unused
    have step := vector_step P hp a n lo x hi hz.1 hx
    apply ih (Function.update lo w.dest v.1) (Function.update x w.dest (vectorEval P a n x))
      (Function.update hi w.dest v.2) hz.2
    intro r
    by_cases hr : r = w.dest
    · subst r
      simpa only [Function.update_self] using step
    · simpa only [Function.update_of_ne hr] using hx r

/-- A reusable interval rule that never asks for point evaluations of the
activation. On genuine singleton inputs it can return a wider interval. -/
noncomputable def rangeRule (P : NativeParams) (node : SourceNode) (lo hi : WireBank) :
    WireStore × WireStore :=
  match node with
  | .sigmoid _ _ n => (clipAt n (fun _ => 0), clipAt n (fun _ => 1))
  | n => (n.writer P).rule lo hi

noncomputable def rangeRun (P : NativeParams) : List SourceNode → WireBank → WireBank → WireBank × WireBank
  | [], lo, hi => (lo, hi)
  | n :: ns, lo, hi =>
      let v := rangeRule P n lo hi
      rangeRun P ns (Function.update lo (n.writer P).dest v.1) (Function.update hi (n.writer P).dest v.2)

theorem range_step (P : NativeParams) (hp : P.Admitted) (a : VectorSigmoid)
    (node : SourceNode) (lo x hi : WireBank) (hx : ∀ r, Bracketed (lo r) (x r) (hi r)) :
    Bracketed (rangeRule P node lo hi).1 (vectorEval P a node x) (rangeRule P node lo hi).2 := by
  have ordinary := SourceNode.writer_sound P hp node lo x hi (fun r _ => hx r)
  cases node <;> try exact ordinary
  rename_i dst src n
  exact bracketed_clipAt n (fun e => (a dst x e).property)

/-- A region-wide endpoint program with no scalar activation correspondence,
no independence assumption between lanes and no point-trace premise. -/
theorem range_enclosure (P : NativeParams) (hp : P.Admitted) (a : VectorSigmoid)
    (G : List SourceNode) (lo x hi : WireBank) (hx : ∀ r, Bracketed (lo r) (x r) (hi r)) :
    ∀ r, Bracketed ((rangeRun P G lo hi).1 r) (vectorRun P a G x r) ((rangeRun P G lo hi).2 r) := by
  induction G generalizing lo x hi with
  | nil => exact hx
  | cons n ns ih =>
    let d := (n.writer P).dest
    let v := rangeRule P n lo hi
    have step := range_step P hp a n lo x hi hx
    apply ih (Function.update lo d v.1) (Function.update x d (vectorEval P a n x)) (Function.update hi d v.2)
    intro r
    by_cases hr : r = d
    · subst r
      simpa only [Function.update_self] using step
    · simpa only [Function.update_of_ne hr] using hx r

theorem range_rule_eq (P : NativeParams) (node : SourceNode) (lo hi : WireBank)
    (unused : intervalKeys node lo hi = []) :
    rangeRule P node lo hi = (node.writer P).rule lo hi := by
  classical
  cases node <;> try rfl
  rename_i dst src n
  by_cases h : lo src = hi src
  · have hn : n = 0 := by simpa [intervalKeys, h] using unused
    subst n
    have empty (f : WireStore) : clipAt 0 f = fun _ => 0 := by funext i; simp [clipAt]
    simp [rangeRule, SourceNode.writer, unaryWriter, uRule, empty]
  · simp [rangeRule, SourceNode.writer, unaryWriter, uRule, h, codRule]

theorem range_run_eq (P : NativeParams) (G : List SourceNode) (lo hi : WireBank)
    (unused : intervalTrace P G lo hi = []) :
    rangeRun P G lo hi = intervalRun (G.map (SourceNode.writer P)) lo hi := by
  induction G generalizing lo hi with
  | nil => rfl
  | cons n ns ih =>
    have hz := List.append_eq_nil_iff.mp unused
    simp only [rangeRun, List.map_cons, intervalRun, range_rule_eq P n lo hi hz.1]
    exact ih _ _ hz.2

end VerificationKernel.Kernel.CubeDemand

import VerificationKernel.Mechanics.Descent.MarkedPacketDescentGates

/-!
# Selected-trajectory gates over structural descent readiness

The structural Unit 10 gate calculus deliberately permits empty but
categorically effective groupoids.  This file leaves that calculus
unchanged and adds a separate evaluation layer for explicitly selected
objects or boundaries.

Each selected row has its own request type.  A request in turn determines
its witness type, and an `Option` records whether that row is actually
being evaluated.  Consequently selected applicability is derived from
typed request presence rather than an arbitrary Boolean flag.  A declared
request succeeds exactly when its corresponding witness type is inhabited.

The evaluated gate type is the disjoint sum of the existing structural
gates and the new selected-return rows.  Evaluated readiness is structural
`LadderReady` together with success of every declared selected request.

No control fixture, raw five-row ladder, concrete gate-witness mapping,
capstone certificate, or descent theorem is constructed here.
-/

open Set

namespace VerificationKernel.Mechanics.Descent.SelectedTrajectoryGates

open MarkedPacketDescentGates

universe uSelected

/-! ## Typed selected-return problems -/

/-- The three rows at which the permanent controls select an actual object
or extension boundary.  These are evaluation questions, not replacements
for the five structural row-effectivity gates. -/
inductive SelectedReturnRow where
  | selector
  | realization
  | admission
  deriving DecidableEq, Fintype

/-- A row-indexed family of typed evaluation problems.

`Request row` is the type of possible questions at that row,
`Witness row request` is the type of successful answers to that particular
question, and `selected row` records at most one question actually declared
for evaluation. -/
structure SelectedProblemFamily where
  Request : SelectedReturnRow → Type uSelected
  Witness :
    ∀ row : SelectedReturnRow, Request row → Type uSelected
  selected :
    ∀ row : SelectedReturnRow, Option (Request row)

namespace SelectedProblemFamily

variable (P : SelectedProblemFamily.{uSelected})

/-- A selected-return row is applicable exactly when an actual typed request
is present at that row. -/
def Applicable (row : SelectedReturnRow) : Prop :=
  ∃ request : P.Request row, P.selected row = some request

/-- A selected-return row holds when every request equal to the selected
request has an inhabitant of its own witness type.

For an undeclared row this proposition is vacuous, while applicability is
false.  For `selected row = some request`, the next theorem identifies this
proposition exactly with `Nonempty (P.Witness row request)`. -/
def Holds (row : SelectedReturnRow) : Prop :=
  ∀ request : P.Request row,
    P.selected row = some request →
      Nonempty (P.Witness row request)

/-- Once a request is selected, selected success is exactly inhabitance of
the witness type indexed by that request. -/
theorem holds_iff_of_selected
    {row : SelectedReturnRow}
    {request : P.Request row}
    (selected : P.selected row = some request) :
    P.Holds row ↔ Nonempty (P.Witness row request) := by
  constructor
  · intro holds
    exact holds request selected
  · intro witness other otherSelected
    have requestEq : other = request :=
      Option.some.inj (otherSelected.symm.trans selected)
    subst other
    exact witness

/-- Every and only the declared selected-return problems succeed. -/
def Ready : Prop :=
  ∀ row : SelectedReturnRow, P.Holds row

end SelectedProblemFamily

/-! ## Disjoint structural and selected evaluation gates -/

/-- Evaluated gates retain the historical structural gate as the left
summand and add selected-return questions as the right summand. -/
abbrev EvaluatedGate :=
  LadderGate ⊕ SelectedReturnRow

/-- An evaluated interpretation consists of the untouched structural
interpretation and a genuinely typed selected-problem family. -/
structure EvaluatedGateInterpretation where
  structural : LadderGateInterpretation
  selected : SelectedProblemFamily.{uSelected}

namespace EvaluatedGateInterpretation

variable (D : EvaluatedGateInterpretation.{uSelected})

/-- Structural applicability remains doctrine-sensitive exactly as before.
Selected applicability is derived only from presence of a typed request. -/
def GateApplicable : EvaluatedGate → Prop
  | .inl gate =>
      MarkedPacketDescentGates.GateApplicable D.structural gate
  | .inr row =>
      D.selected.Applicable row

/-- Structural truth is unchanged.  Selected truth is inhabitance of the
corresponding selected request's witness type, through
`SelectedProblemFamily.Holds`. -/
def GateHolds : EvaluatedGate → Prop
  | .inl gate =>
      D.structural.gateHolds gate
  | .inr row =>
      D.selected.Holds row

/-- All and only applicable evaluated gates that do not hold. -/
def FailedGates : Set EvaluatedGate :=
  {gate | D.GateApplicable gate ∧ ¬ D.GateHolds gate}

/-- Selected-trajectory readiness asks only that every declared selected
problem succeed.  It imposes no existence requirement at an undeclared
row. -/
def SelectedTrajectoryReady : Prop :=
  D.selected.Ready

/-- Evaluated readiness layers selected-trajectory success over the
unchanged structural readiness predicate. -/
def EvaluatedReady : Prop :=
  LadderReady D.structural ∧ D.SelectedTrajectoryReady

/-! ## Exact ledger formulas -/

/-- The structural summand of the evaluated failure ledger is exactly the
historical structural failure ledger. -/
@[simp]
theorem structural_mem_failedGates_iff
    (gate : LadderGate) :
    (Sum.inl gate : EvaluatedGate) ∈ D.FailedGates ↔
      gate ∈ MarkedPacketDescentGates.FailedGates D.structural :=
  Iff.rfl

/-- A selected-return row fails exactly when it carries an actual selected
request whose indexed witness type is empty. -/
@[simp]
theorem selected_mem_failedGates_iff
    (row : SelectedReturnRow) :
    (Sum.inr row : EvaluatedGate) ∈ D.FailedGates ↔
      ∃ request : D.selected.Request row,
        D.selected.selected row = some request ∧
          ¬ Nonempty (D.selected.Witness row request) := by
  constructor
  · rintro ⟨⟨request, selected⟩, notHolds⟩
    refine ⟨request, selected, ?_⟩
    intro witness
    apply notHolds
    intro other otherSelected
    have requestEq : other = request :=
      Option.some.inj (otherSelected.symm.trans selected)
    subst other
    exact witness
  · rintro ⟨request, selected, noWitness⟩
    refine ⟨⟨request, selected⟩, ?_⟩
    intro holds
    exact noWitness (holds request selected)

/-- Evaluated readiness is exactly emptiness of the disjoint evaluated
failure ledger. -/
theorem evaluatedReady_iff_failedGates_eq_empty :
    D.EvaluatedReady ↔ D.FailedGates = ∅ := by
  classical
  constructor
  · rintro ⟨structuralReady, selectedReady⟩
    ext gate
    constructor
    · intro failed
      cases gate with
      | inl gate =>
          exact
            (failed.2
              (structuralReady gate failed.1)).elim
      | inr row =>
          exact
            (failed.2
              (selectedReady row)).elim
    · intro impossible
      exact impossible.elim
  · intro noFailures
    constructor
    · intro gate applicable
      by_contra notHolds
      have failed :
          (Sum.inl gate : EvaluatedGate) ∈ D.FailedGates :=
        ⟨applicable, notHolds⟩
      rw [noFailures] at failed
      exact failed
    · intro row request selected
      by_contra noWitness
      have failed :
          (Sum.inr row : EvaluatedGate) ∈ D.FailedGates :=
        (D.selected_mem_failedGates_iff row).2
          ⟨request, selected, noWitness⟩
      rw [noFailures] at failed
      exact failed

/-- Forgetting selected evaluation data from an evaluated-ready object
recovers the original structural readiness theorem. -/
theorem evaluatedReady_implies_ladderReady
    (ready : D.EvaluatedReady) :
    LadderReady D.structural :=
  ready.1

/-- Generic honest singleton-failure criterion.  The target must be
applicable and false, while every other applicable evaluated gate must be
proved. -/
theorem failedGates_eq_singleton
    (target : EvaluatedGate)
    (targetApplicable : D.GateApplicable target)
    (targetFails : ¬ D.GateHolds target)
    (otherHolds :
      ∀ gate : EvaluatedGate,
        gate ≠ target →
          D.GateApplicable gate →
            D.GateHolds gate) :
    D.FailedGates = {target} := by
  ext gate
  constructor
  · intro failed
    by_cases isTarget : gate = target
    · exact Set.mem_singleton_iff.mpr isTarget
    · exact
        (failed.2
          (otherHolds gate isTarget failed.1)).elim
  · intro singleton
    have isTarget : gate = target := by
      exact Set.mem_singleton_iff.mp singleton
    subst gate
    exact ⟨targetApplicable, targetFails⟩

end EvaluatedGateInterpretation

/-!
## Scope boundary

`LadderGate`, structural `GateApplicable`, structural `FailedGates`, and
`LadderReady` are imported unchanged.  This file adds only an evaluation
layer for typed selected problems.  It supplies no concrete request family,
fixture, row equivalence, cover, packet, admission doctrine, full ladder,
control equation, or capstone certificate.
-/

end VerificationKernel.Mechanics.Descent.SelectedTrajectoryGates

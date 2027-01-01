import VerificationKernel.Mechanics.Descent.FiveRowCoverFormation
import VerificationKernel.Mechanics.Descent.SelectedTrajectoryGates

/-!
# Selected return problems indexed by one formed five-row ladder

The generic selected-trajectory calculus deliberately permits arbitrary
request and witness families.  Unit 10 controls need a stricter adapter:
every selected selector or extension question must belong to the same formed
five-row ladder whose structural gates are being evaluated.

This file supplies that adapter.  A selector request is a cartesian section
on the selected cover and succeeds when it is isomorphic to the degree-zero
part of an actual concrete Cech descent object.  Realization and admission
requests are boundaries in the fixed descended parent rows, and their
witnesses are the corresponding extension homotopy fibers.

No request is selected by formation.  The three `Option` fields below are
evaluation data, so undeclared later rows remain `NOT_APPLICABLE`.

This file contains no fixture, structural certificate, packet
Beck--Chevalley or cross-law witness, admission presentation, coverage,
control ledger equation, capstone theorem, or status claim.
-/

noncomputable section

open CategoryTheory

universe u

namespace VerificationKernel.Mechanics.Descent

open SelectedTrajectoryGates

variable
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    {q : U ⥤ B}
    (D : FiveRowCoverFormation q)

/-! ## Exact ladder-indexed request and witness types -/

/-- Restrict a selector already defined on the selected cover to the literal
concrete degree-zero Cech chart.

The required augmentation equality is the existing exact coordinate/cover
equation.  No descended object or effectivity witness is chosen here.
-/
abbrev selectorDegreeZeroBridge :
    CartesianSectionGroupoid
        (D.three.selectorTransport.pullback q) ⥤
      ConcreteDegreeSection q D.three.selectorTransport 0 :=
  canonicalRestrictionFunctorOfEq
    D.three.selectorTransport
    q
    (ConcreteCechDegree.baseFunctor q 0)
    (ConcreteCechDegree.coordinateFunctor q 0 0)
    (ConcreteCechDegree.coordinateFunctor_comp_cover q 0 0)

/-- A local selector returns precisely when it is the degree-zero part of an
actual concrete Cech selector-descent object.

The isomorphism is retained rather than replaced by equality, so the witness
does not depend on a strict presentation choice.
-/
abbrev SelectorReturnWitness
    (selector :
      CartesianSectionGroupoid
        (D.three.selectorTransport.pullback q)) :=
  Σ descended : D.three.DescendedSelector,
    ((selectorDegreeZeroBridge D).obj selector) ≅ descended.upstairs

/-- Request type at each selected-return row of this exact ladder. -/
def FiveRowSelectedRequest :
    SelectedReturnRow → Type u
  | .selector =>
      CartesianSectionGroupoid
        (D.three.selectorTransport.pullback q)
  | .realization =>
      D.three.DescendedPacket
  | .admission =>
      D.realization.descended

/-- Successful-answer type for a request in this exact ladder. -/
def FiveRowSelectedWitness :
    ∀ row : SelectedReturnRow,
      FiveRowSelectedRequest D row → Type u
  | .selector, selector =>
      SelectorReturnWitness D selector
  | .realization, packet =>
      VerificationKernel.Mechanics.Groupoid.extensionHomotopyFiber
        D.realization.descendedToParent packet
  | .admission, realization =>
      VerificationKernel.Mechanics.Groupoid.extensionHomotopyFiber
        D.admission.descendedToParent realization

/-! ## Optional requests and the generic selected-problem adapter -/

/-- At most one concrete request is evaluated at each selected-return row.

The fields are indexed by the formed ladder.  In particular, a fixture from
an unrelated stage tower cannot be inserted without an explicit type-level
identification or a proved base-change transport.
-/
structure FiveRowSelectedProblems where
  selector :
    Option
      (CartesianSectionGroupoid
        (D.three.selectorTransport.pullback q))
  realization :
    Option D.three.DescendedPacket
  admission :
    Option D.realization.descended

namespace FiveRowSelectedProblems

variable (P : FiveRowSelectedProblems D)

/-- The exact optional request at one selected-return row. -/
def selected :
    ∀ row : SelectedReturnRow,
      Option (FiveRowSelectedRequest D row)
  | .selector => P.selector
  | .realization => P.realization
  | .admission => P.admission

/-- Forget the ladder-indexed presentation to the already proved generic
selected-problem calculus.
-/
def toSelectedProblemFamily :
    SelectedProblemFamily.{u} where
  Request := FiveRowSelectedRequest D
  Witness := FiveRowSelectedWitness D
  selected := P.selected

@[simp]
theorem toSelectedProblemFamily_request_selector :
    P.toSelectedProblemFamily.Request .selector =
      CartesianSectionGroupoid
        (D.three.selectorTransport.pullback q) :=
  rfl

@[simp]
theorem toSelectedProblemFamily_request_realization :
    P.toSelectedProblemFamily.Request .realization =
      D.three.DescendedPacket :=
  rfl

@[simp]
theorem toSelectedProblemFamily_request_admission :
    P.toSelectedProblemFamily.Request .admission =
      D.realization.descended :=
  rfl

@[simp]
theorem toSelectedProblemFamily_selected_selector :
    P.toSelectedProblemFamily.selected .selector =
      P.selector :=
  rfl

@[simp]
theorem toSelectedProblemFamily_selected_realization :
    P.toSelectedProblemFamily.selected .realization =
      P.realization :=
  rfl

@[simp]
theorem toSelectedProblemFamily_selected_admission :
    P.toSelectedProblemFamily.selected .admission =
      P.admission :=
  rfl

/-! ## Exact applicability equations -/

@[simp]
theorem selector_applicable_iff :
    P.toSelectedProblemFamily.Applicable .selector ↔
      ∃ selector, P.selector = some selector :=
  Iff.rfl

@[simp]
theorem realization_applicable_iff :
    P.toSelectedProblemFamily.Applicable .realization ↔
      ∃ packet, P.realization = some packet :=
  Iff.rfl

@[simp]
theorem admission_applicable_iff :
    P.toSelectedProblemFamily.Applicable .admission ↔
      ∃ realization, P.admission = some realization :=
  Iff.rfl

/-! ## Exact selected-success equations -/

theorem selector_holds_iff
    {selector :
      CartesianSectionGroupoid
        (D.three.selectorTransport.pullback q)}
    (selected : P.selector = some selector) :
    P.toSelectedProblemFamily.Holds .selector ↔
      Nonempty (SelectorReturnWitness D selector) :=
  P.toSelectedProblemFamily.holds_iff_of_selected selected

theorem realization_holds_iff
    {packet : D.three.DescendedPacket}
    (selected : P.realization = some packet) :
    P.toSelectedProblemFamily.Holds .realization ↔
      Nonempty
        (VerificationKernel.Mechanics.Groupoid.extensionHomotopyFiber
          D.realization.descendedToParent packet) :=
  P.toSelectedProblemFamily.holds_iff_of_selected selected

theorem admission_holds_iff
    {realization : D.realization.descended}
    (selected : P.admission = some realization) :
    P.toSelectedProblemFamily.Holds .admission ↔
      Nonempty
        (VerificationKernel.Mechanics.Groupoid.extensionHomotopyFiber
          D.admission.descendedToParent realization) :=
  P.toSelectedProblemFamily.holds_iff_of_selected selected

/-! ## Evaluation-layer adapter -/

/-- Pair these exact selected problems with any structural interpretation of
the same raw ladder.

The structural interpretation remains an explicit argument because its
concrete typed witness family is the later Unit 10 capstone construction.
-/
def toEvaluatedGateInterpretation
    (structural :
      MarkedPacketDescentGates.LadderGateInterpretation) :
    EvaluatedGateInterpretation.{u} where
  structural := structural
  selected := P.toSelectedProblemFamily

@[simp]
theorem toEvaluatedGateInterpretation_structural
    (structural :
      MarkedPacketDescentGates.LadderGateInterpretation) :
    (toEvaluatedGateInterpretation D P structural).structural =
      structural :=
  rfl

@[simp]
theorem toEvaluatedGateInterpretation_selected
    (structural :
      MarkedPacketDescentGates.LadderGateInterpretation) :
    (toEvaluatedGateInterpretation D P structural).selected =
      P.toSelectedProblemFamily :=
  rfl

/-!
## Scope boundary

This adapter makes selected requests refer to the same formed ladder as the
eventual structural certificate.  It does not select any request, establish
any witness, transport an older fixture automatically, or assert structural
or evaluated readiness.
-/

end FiveRowSelectedProblems

end VerificationKernel.Mechanics.Descent

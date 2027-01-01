import VerificationKernel.Mechanics.Descent.MarkedPacketDescentGates
import VerificationKernel.Mechanics.Packet.CarrierChangingCoverProarrow

/-!
# Carrier-changing cover row coverage

This module specializes the raw carrier-changing cover proarrow to the five
rows of `MarkedPacketDescentGates.LadderRow`.

Coverage at one row means exactly that the separately supplied ledger for
that row is exhaustive.  It is not inferred from the four attachment-shadow
ledgers, source-totality of the realized graph, or any packet, incidence, or
witness certificate.

`coverageInterpretation` changes only the five `LadderGate.rowCoverage`
propositions in a caller-supplied gate interpretation.  It preserves the
selected admission mode and every noncoverage proposition exactly.  No
readiness or capstone result is asserted.
-/

universe uState uData uAttach

namespace VerificationKernel.Mechanics.Descent.CarrierChangingCoverCoverage

open VerificationKernel.Mechanics.Packet
open MarkedPacketDescentGates

variable
    {Y : Type uState}
    {LiteralPath : Type uData}
    {Disposition : Type uData}
    {Provenance : Type uData}
    {realize : LiteralPath → Y → PathOutcome Y Disposition}

/-- Exact coverage proposition for one row of the five-row descent ladder. -/
def RowCoverage
    (P :
      CarrierChangingCoverProarrow
        LadderRow Y LiteralPath Disposition Provenance realize)
    (row : LadderRow) :
    Prop :=
  (P.coverageLedger row).Exhaustive

/-- Proof-only certificate that all five ladder-row ledgers are exhaustive. -/
structure AllRowsCovered
    (P :
      CarrierChangingCoverProarrow
        LadderRow Y LiteralPath Disposition Provenance realize) :
    Prop where
  covers : ∀ row : LadderRow, RowCoverage P row

/-- Replace only the row-coverage propositions of an existing gate
interpretation.

The caller remains responsible for every noncoverage gate.  Values that the
base interpretation assigned to row-coverage gates are deliberately replaced
by the actual carrier-cover ledger propositions. -/
def coverageInterpretation
    (P :
      CarrierChangingCoverProarrow
        LadderRow Y LiteralPath Disposition Provenance realize)
    (base : LadderGateInterpretation) :
    LadderGateInterpretation where
  admissionMode := base.admissionMode
  gateHolds
    | .rowCoverage row => RowCoverage P row
    | gate => base.gateHolds gate

@[simp]
theorem coverageInterpretation_admissionMode
    (P :
      CarrierChangingCoverProarrow
        LadderRow Y LiteralPath Disposition Provenance realize)
    (base : LadderGateInterpretation) :
    (coverageInterpretation P base).admissionMode =
      base.admissionMode :=
  rfl

@[simp]
theorem coverageInterpretation_rowCoverage
    (P :
      CarrierChangingCoverProarrow
        LadderRow Y LiteralPath Disposition Provenance realize)
    (base : LadderGateInterpretation)
    (row : LadderRow) :
    (coverageInterpretation P base).gateHolds
        (.rowCoverage row) ↔
      RowCoverage P row :=
  Iff.rfl

/-- Every gate not of the form `rowCoverage row` retains the proposition
explicitly supplied by the base interpretation. -/
theorem coverageInterpretation_noncoverage
    (P :
      CarrierChangingCoverProarrow
        LadderRow Y LiteralPath Disposition Provenance realize)
    (base : LadderGateInterpretation)
    (gate : LadderGate)
    (noncoverage :
      ∀ row : LadderRow, gate ≠ .rowCoverage row) :
    (coverageInterpretation P base).gateHolds gate ↔
      base.gateHolds gate := by
  cases gate <;> simp_all [coverageInterpretation]

/-- Doctrine-sensitive applicability is unchanged because the selected
admission mode is preserved exactly. -/
theorem coverageInterpretation_gateApplicable
    (P :
      CarrierChangingCoverProarrow
        LadderRow Y LiteralPath Disposition Provenance realize)
    (base : LadderGateInterpretation)
    (gate : LadderGate) :
    GateApplicable (coverageInterpretation P base) gate ↔
      GateApplicable base gate := by
  cases gate <;> rfl

/-- The all-row proof-only certificate is exactly simultaneous truth of the
five interpreted row-coverage gates. -/
theorem allRowsCovered_iff_gateCoverage
    (P :
      CarrierChangingCoverProarrow
        LadderRow Y LiteralPath Disposition Provenance realize)
    (base : LadderGateInterpretation) :
    AllRowsCovered P ↔
      ∀ row : LadderRow,
        (coverageInterpretation P base).gateHolds
          (.rowCoverage row) := by
  constructor
  · intro covered row
    exact covered.covers row
  · intro covered
    exact ⟨covered⟩

end VerificationKernel.Mechanics.Descent.CarrierChangingCoverCoverage

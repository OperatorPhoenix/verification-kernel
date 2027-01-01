import VerificationKernel.Mechanics.Descent.MarkedPacketDescentGates

/-!
# Typed witnesses for the marked-packet ladder gates

The abstract Unit 10 gate calculus interprets each gate by a proposition.
The eventual full descent certificate, however, must retain actual
equivalences, natural isomorphisms, incidence comparisons, and coverage
proofs.  This file supplies the generic bridge: a gate may be interpreted as
the nonemptiness of its authored witness type, and readiness then amounts to
the existence of a simultaneous choice of witnesses for every applicable
gate.

This is not the full marked-packet-realization-admission certificate.  In
particular, it does not identify the witness types with the row-specific
mathematical objects, paste them into an iterated total-groupoid equivalence,
or discharge any gate.
-/

noncomputable section

namespace VerificationKernel.Mechanics.Descent.TypedLadderGateWitnesses

open MarkedPacketDescentGates

universe uWitness

/-- A typed gate interpretation retains the kind of mathematical witness
carried by each gate.  Nonapplicable gates may have arbitrary witness types;
they are not selected by `ApplicableGateWitnesses`. -/
structure TypedGateInterpretation where
  admissionMode : AdmissionMode
  Witness : LadderGate → Type uWitness

namespace TypedGateInterpretation

/-- Forget witness data to the proposition that the corresponding witness
type is inhabited. -/
def toGateInterpretation
    (D : TypedGateInterpretation) :
    LadderGateInterpretation where
  admissionMode := D.admissionMode
  gateHolds gate := Nonempty (D.Witness gate)

@[simp]
theorem toGateInterpretation_admissionMode
    (D : TypedGateInterpretation) :
    D.toGateInterpretation.admissionMode = D.admissionMode :=
  rfl

@[simp]
theorem toGateInterpretation_gateHolds
    (D : TypedGateInterpretation)
    (gate : LadderGate) :
    D.toGateInterpretation.gateHolds gate ↔
      Nonempty (D.Witness gate) :=
  Iff.rfl

/-- Actual simultaneous choices for all and only the applicable gates.
This contains typed witnesses, unlike the proposition-only
`LadderGateDischarge`. -/
structure ApplicableGateWitnesses
    (D : TypedGateInterpretation) where
  witness :
    ∀ gate,
      GateApplicable D.toGateInterpretation gate →
        D.Witness gate

/-- Readiness for a typed interpretation is exactly existence of a
simultaneous package of all applicable gate witnesses. -/
theorem ladderReady_iff_nonempty_applicableGateWitnesses
    (D : TypedGateInterpretation) :
    LadderReady D.toGateInterpretation ↔
      Nonempty (ApplicableGateWitnesses D) := by
  constructor
  · intro ready
    exact
      ⟨{
        witness := fun gate applicable =>
          Classical.choice (ready gate applicable)
      }⟩
  · rintro ⟨chosen⟩ gate applicable
    exact ⟨chosen.witness gate applicable⟩

/-- Equivalent failure-set form of the typed witness criterion. -/
theorem failedGates_eq_empty_iff_nonempty_applicableGateWitnesses
    (D : TypedGateInterpretation) :
    FailedGates D.toGateInterpretation = ∅ ↔
      Nonempty (ApplicableGateWitnesses D) := by
  rw [← ladderReady_iff_failedGates_eq_empty]
  exact D.ladderReady_iff_nonempty_applicableGateWitnesses

end TypedGateInterpretation

end VerificationKernel.Mechanics.Descent.TypedLadderGateWitnesses

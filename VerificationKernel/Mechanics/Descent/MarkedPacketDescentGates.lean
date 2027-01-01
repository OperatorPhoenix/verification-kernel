import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# Typed gates for marked-packet descent

F4 Unit 10, finite gate-calculus boundary.  This file records only the
five-row ladder, its two extension rows, the two admission doctrines, and
the finite roster of obligations that a later descent construction must
discharge.

The interpretation of a gate is deliberately abstract and proposition
valued.  Thus the roster and its applicability test are finite and
decidable without imposing decidability on the mathematical propositions
assigned to the gates.  The nonselected admission doctrine is
`notApplicable`; it is neither passed nor failed.

No selector, marking, packet, realization, admission, cover, comparison
functor, row equivalence, control, or capstone descent theorem is
constructed here.
-/

open Set

namespace VerificationKernel.Mechanics.Descent.MarkedPacketDescentGates

/-! ## The typed finite roster -/

/-- The five dependent rows of the corrected Unit 10 descent ladder. -/
inductive LadderRow where
  | selector
  | marked
  | packet
  | realization
  | admission
  deriving DecidableEq, Fintype

/-- The two rows presented as homotopy-fiber extension problems. -/
inductive ExtensionRow where
  | realization
  | admission
  deriving DecidableEq, Fintype

/-- The selected admission doctrine.  The two alternatives have different
effectivity obligations and are not silently interchangeable. -/
inductive AdmissionMode where
  | proposition
  | certificate
  deriving DecidableEq, Fintype

/-- The exhaustive finite gate roster from the reviewed Unit 10 statement.
Several gates may fail simultaneously, so failure is recorded as a set of
these values rather than as a first-failure row. -/
inductive LadderGate where
  | rowReturnEffectivity (row : LadderRow)
  | markingCoherenceFubini
  | packetCrossLaws
  | propositionAdmissionRecognitionReplete
  | certificateAdmissionEffectivity
  | extensionPullback (row : ExtensionRow)
  | packetBeckChevalley
  | incidence (row : ExtensionRow)
  | witnessLifting
  | rowCoverage (row : LadderRow)
  deriving DecidableEq, Fintype

namespace ExtensionRow

/-- The extension rows embed into the corresponding rows of the full
ladder. -/
def toLadderRow : ExtensionRow → LadderRow
  | .realization => .realization
  | .admission => .admission

@[simp]
theorem toLadderRow_realization :
    toLadderRow .realization = .realization :=
  rfl

@[simp]
theorem toLadderRow_admission :
    toLadderRow .admission = .admission :=
  rfl

end ExtensionRow

namespace AdmissionMode

/-- The doctrine-specific gate selected by an admission mode. -/
def selectedGate : AdmissionMode → LadderGate
  | .proposition => .propositionAdmissionRecognitionReplete
  | .certificate => .certificateAdmissionEffectivity

/-- The doctrine-specific gate excluded by an admission mode. -/
def unselectedGate : AdmissionMode → LadderGate
  | .proposition => .certificateAdmissionEffectivity
  | .certificate => .propositionAdmissionRecognitionReplete

end AdmissionMode

/-- The finite exhaustive roster, exposed independently of any
interpretation. -/
def allGates : Finset LadderGate :=
  Finset.univ

@[simp]
theorem mem_allGates (gate : LadderGate) :
    gate ∈ allGates :=
  Finset.mem_univ gate

/-! ## Abstract interpretation and doctrine-sensitive applicability -/

/-- Raw abstract gate data.  A later row-level construction may interpret
`gateHolds` by actual equivalence, Beck--Chevalley, incidence, coverage, or
witness-lifting propositions.  This structure itself supplies none of
those propositions. -/
structure LadderGateInterpretation where
  admissionMode : AdmissionMode
  gateHolds : LadderGate → Prop

/-- Applicability selects exactly the admission gate belonging to the
declared mode.  Every doctrine-independent gate remains applicable. -/
def GateApplicable
    (D : LadderGateInterpretation) :
    LadderGate → Prop
  | .propositionAdmissionRecognitionReplete =>
      D.admissionMode = .proposition
  | .certificateAdmissionEffectivity =>
      D.admissionMode = .certificate
  | _ => True

@[simp]
theorem selectedAdmissionGate_applicable
    (D : LadderGateInterpretation) :
    GateApplicable D D.admissionMode.selectedGate := by
  cases h : D.admissionMode <;>
    simp [AdmissionMode.selectedGate, GateApplicable, h]

@[simp]
theorem unselectedAdmissionGate_not_applicable
    (D : LadderGateInterpretation) :
    ¬ GateApplicable D D.admissionMode.unselectedGate := by
  cases h : D.admissionMode <;>
    simp [AdmissionMode.unselectedGate, GateApplicable, h]

theorem admissionGates_not_both_applicable
    (D : LadderGateInterpretation) :
    ¬ (GateApplicable D .propositionAdmissionRecognitionReplete ∧
      GateApplicable D .certificateAdmissionEffectivity) := by
  cases h : D.admissionMode <;> simp [GateApplicable, h]

/-! ## Passed, failed, and not-applicable are different statuses -/

/-- The three logical statuses of a gate.  `notApplicable` is an explicit
third status, not a successful gate. -/
inductive GateStatus where
  | notApplicable
  | passed
  | failed
  deriving DecidableEq, Fintype

/-- Proposition-valued classification of a gate.  This relation avoids
assuming that the interpreted mathematical proposition is decidable. -/
def HasGateStatus
    (D : LadderGateInterpretation)
    (gate : LadderGate) :
    GateStatus → Prop
  | .notApplicable => ¬ GateApplicable D gate
  | .passed => GateApplicable D gate ∧ D.gateHolds gate
  | .failed => GateApplicable D gate ∧ ¬ D.gateHolds gate

/-- Classical logic classifies every abstract proposition-valued gate in
exactly one of the three statuses; no `Decidable (D.gateHolds gate)`
instance is added to the public data. -/
theorem existsUnique_gateStatus
    (D : LadderGateInterpretation)
    (gate : LadderGate) :
    ∃! status, HasGateStatus D gate status := by
  classical
  by_cases applicable : GateApplicable D gate
  · by_cases holds : D.gateHolds gate
    · refine ⟨.passed, ⟨applicable, holds⟩, ?_⟩
      intro status hstatus
      cases status <;> simp_all [HasGateStatus]
    · refine ⟨.failed, ⟨applicable, holds⟩, ?_⟩
      intro status hstatus
      cases status <;> simp_all [HasGateStatus]
  · refine ⟨.notApplicable, applicable, ?_⟩
    intro status hstatus
    cases status <;> simp_all [HasGateStatus]

/-! ## Failure set and readiness -/

/-- All and only the applicable gates whose interpreted propositions do not
hold.  More than one gate may occur. -/
def FailedGates (D : LadderGateInterpretation) : Set LadderGate :=
  {gate | GateApplicable D gate ∧ ¬ D.gateHolds gate}

/-- The failure ledger is finite because its ambient gate roster is finite.
No decidability of `gateHolds` is required. -/
theorem failedGates_finite
    (D : LadderGateInterpretation) :
    (FailedGates D).Finite :=
  Set.toFinite _

@[simp]
theorem mem_failedGates_iff
    (D : LadderGateInterpretation)
    (gate : LadderGate) :
    gate ∈ FailedGates D ↔
      GateApplicable D gate ∧ ¬ D.gateHolds gate :=
  Iff.rfl

theorem notApplicable_not_mem_failedGates
    (D : LadderGateInterpretation)
    {gate : LadderGate}
    (notApplicable : ¬ GateApplicable D gate) :
    gate ∉ FailedGates D := by
  intro failed
  exact notApplicable failed.1

@[simp]
theorem unselectedAdmissionGate_not_mem_failedGates
    (D : LadderGateInterpretation) :
    D.admissionMode.unselectedGate ∉ FailedGates D :=
  notApplicable_not_mem_failedGates D
    (unselectedAdmissionGate_not_applicable D)

/-- Readiness means that every applicable gate holds.  It says nothing
about the nonselected admission doctrine. -/
def LadderReady (D : LadderGateInterpretation) : Prop :=
  ∀ gate, GateApplicable D gate → D.gateHolds gate

/-- The exact public failure-set characterization of readiness. -/
theorem ladderReady_iff_failedGates_eq_empty
    (D : LadderGateInterpretation) :
    LadderReady D ↔ FailedGates D = ∅ := by
  constructor
  · intro ready
    ext gate
    change
      (GateApplicable D gate ∧ ¬ D.gateHolds gate) ↔
        gate ∈ (∅ : Set LadderGate)
    constructor
    · rintro ⟨applicable, notHolds⟩
      exact (notHolds (ready gate applicable)).elim
    · intro impossible
      exact impossible.elim
  · intro noFailures gate applicable
    by_contra notHolds
    have failed : gate ∈ FailedGates D :=
      ⟨applicable, notHolds⟩
    rw [noFailures] at failed
    exact failed

/-! ## Abstract discharge shell -/

/-- A proof-only package discharging the applicable abstract gates.

This is intentionally not named as the Unit 10 descent equivalence
certificate: it contains no row categories, functors, natural
isomorphisms, or equivalences.  A later theorem may construct such a
certificate from concrete interpretations of these fields. -/
structure LadderGateDischarge (D : LadderGateInterpretation) : Prop where
  discharge :
    ∀ gate, GateApplicable D gate → D.gateHolds gate

/-- The abstract discharge shell packages exactly readiness and no more. -/
theorem ladderReady_iff_nonempty_gateDischarge
    (D : LadderGateInterpretation) :
    LadderReady D ↔ Nonempty (LadderGateDischarge D) := by
  constructor
  · intro ready
    exact ⟨⟨ready⟩⟩
  · rintro ⟨certificate⟩
    exact certificate.discharge

/-!
## Scope boundary

This file proves the finite gate/failure-set calculus only.  In particular,
`gateHolds` is supplied raw data, and `LadderGateDischarge` merely packages
those supplied propositions.  Nothing here proves marking Fubini, packet
cross-laws, row return effectivity, homotopy-fiber base change,
Beck--Chevalley, incidence, witness lifting, coverage, either admission
doctrine, any row equivalence, any control equation, or the Unit 10
capstone.
-/

end VerificationKernel.Mechanics.Descent.MarkedPacketDescentGates

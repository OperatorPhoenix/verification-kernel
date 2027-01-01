import VerificationKernel.Mechanics.Descent.CarrierChangingCoverCoverage
import VerificationKernel.Mechanics.Descent.FiveRowCoverReturn
import VerificationKernel.Mechanics.Descent.SelectedAdmissionPresentation
import VerificationKernel.Mechanics.Descent.TypedLadderGateWitnesses
import VerificationKernel.Mechanics.Packet.CarrierChangingAdmissionIncidence
import VerificationKernel.Mechanics.Packet.VerticalPacketCrossLawCertificate

/-!
# Marked-packet-realization-admission descent

This module assembles the common-universe structural capstone for the
formed five-row selected-cover ladder.

Raw data fixes the categorical formation and every semantic boundary before
any gate is tested:

* one coherent Unit 7 packet field;
* a vertical packet comparison boundary;
* a distinct shared carrier-cover boundary;
* exactly one selected admission presentation;
* pointwise admission-incidence readers and lies-over laws; and
* the coverage ledgers on both shared routes.

`StructuralGateWitness` is the concrete twenty-case witness family for the
finite gate roster.  Exactly one of its two doctrine cases is applicable,
so either admission mode has nineteen applicable gates.

The full certificate stores categorical five-row return, the vertical
packet cross-laws, the selected doctrine witness, one strong shared
packet-cover Beck--Chevalley certificate, additional admission incidence
indexed by the realization incidence projected from that same certificate,
and all-row coverage.  The canonical marking-Fubini witness comes directly
from the formed first-three-row package.  Realization incidence and witness
lifting are projected from strong packet Beck--Chevalley and are never
copied as independent certificate fields.

The capstone then reuses the existing five-row return engine to expose all
row, recursive-total, realization-return, admission-return, and final-total
equivalences.  Structural readiness is exactly nonemptiness of the full
certificate.

Selected object or extension requests remain in the separate evaluated
layer.  No selected object existence, control, status, review, or public
umbrella claim is made here.
-/

noncomputable section

open CategoryTheory

universe u

namespace VerificationKernel.Mechanics.Descent

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Indexed
open VerificationKernel.Mechanics.Packet
open CarrierChangingCoverCoverage
open MarkedPacketDescentGates
open TypedLadderGateWitnesses

/-! ## Fixed common-universe raw data -/

set_option linter.checkUnivs false in
/-- Raw formed ladder and all authored semantic boundaries.

The two extension squares, every return witness, packet cross-laws,
Beck--Chevalley, incidence comparison, and coverage proof are absent from
this structure.  In particular, a missing extension square is a gate
failure on an otherwise formed ladder.
-/
structure MarkedPacketRealizationAdmissionDescentData
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    (q : U ⥤ B)
    (F :
      IndexedPacketFamily.{
        u, u, u, u, u, u, u} B)
    {SystemDoctrine : OutcomeDoctrine.{u}}
    (G : GeneratorRoster SystemDoctrine)
    (O :
      ObservationDoctrine.{u, u} SystemDoctrine)
    (c : SystemDoctrine.Color)
    (k : Type u)
    [CommSemiring k] where
  formation :
    FiveRowCoverFormation.{u} q
  packetField :
    FlatPacketField.{
      u, u, u, u, u, u, u,
      u, u, u, u, u, u}
      (G := G) (O := O) F c k
  verticalBoundary :
    VerticalPacketComparisonBoundary
      formation.three packetField.raw
  sharedBoundary :
    SharedPacketCoverAnchor
      formation.three packetField LadderRow LadderRow
  admissionMode :
    AdmissionMode
  admissionPresentation :
    SelectedAdmissionPresentation
      formation admissionMode
  admissionIncidenceDoctrine :
    ∀ i :
        formation.three.GlobalPacket ×
          ConcreteDegreeZero q,
      CarrierChangingAdmissionIncidenceDoctrine
        (sharedBoundary.leftProarrow i)
        (sharedBoundary.rightProarrow i)
        formation.admission.global
        formation.admission.descended
        formation.realization.global
        formation.realization.descended
  globalAdmissionProjection_exact :
    ∀ i admission,
      (admissionIncidenceDoctrine i).globalAdmissionToRealization
          admission =
        formation.admission.globalToParent.obj admission
  descendedAdmissionProjection_exact :
    ∀ i admission,
      (admissionIncidenceDoctrine i).descendedAdmissionToRealization
          admission =
        formation.admission.descendedToParent.obj admission

namespace MarkedPacketRealizationAdmissionDescentData

variable
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, u, u, u, u, u, u} B}
    {SystemDoctrine : OutcomeDoctrine.{u}}
    {G : GeneratorRoster SystemDoctrine}
    {O :
      ObservationDoctrine.{u, u} SystemDoctrine}
    {c : SystemDoctrine.Color}
    {k : Type u}
    [CommSemiring k]
    (D :
      MarkedPacketRealizationAdmissionDescentData
        q F G O c k)

/-- The actual shared semantic component type.  No component is selected
by raw formation.
-/
abbrev Component :=
  D.formation.three.GlobalPacket ×
    ConcreteDegreeZero q

/-- The selected doctrine witness type, with no obligation for the other
admission mode.
-/
abbrev SelectedAdmissionWitness :=
  SelectedAdmissionGateWitness
    D.formation D.admissionMode D.admissionPresentation

/-- Pointwise realization-incidence family on the exact shared boundary.
-/
abbrev RealizationIncidence :=
  SharedPacketCoverRealizationIncidence D.sharedBoundary

/-- Pointwise witness-lifting family on the exact shared boundary.
-/
abbrev WitnessLifting :=
  SharedPacketCoverWitnessLifting D.sharedBoundary

/-- Admission comparison at one shared component, indexed by the exact
realization-incidence family on which it was authored.
-/
abbrev AdmissionIncidenceAt
    (realizationIncidence : D.RealizationIncidence)
    (i : D.Component) :=
  CarrierCoverAdmissionIncidence
    (D.sharedBoundary.leftProarrow i)
    (D.sharedBoundary.rightProarrow i)
    (D.admissionIncidenceDoctrine i)
    (fun admission =>
      D.formation.admission.comparison.obj admission)
    (D.sharedBoundary.coverCellwise i).state
    (D.sharedBoundary.coverCellwise i).literalPaths
    (D.sharedBoundary.coverCellwise i).dispositions
    (D.sharedBoundary.coverCellwise i).provenances
    (D.sharedBoundary.shadow i)
    (realizationIncidence i)

/-- The exact coverage proposition for both shared routes at one ladder
row and every actual component.
-/
def SharedRowCoverage (row : LadderRow) : Prop :=
  ∀ i : D.Component,
    RowCoverage (D.sharedBoundary.leftProarrow i) row ∧
      RowCoverage (D.sharedBoundary.rightProarrow i) row

/-- Proof-only simultaneous coverage of all five rows on both shared
routes.
-/
structure AllRowsCovered : Prop where
  covers : ∀ row : LadderRow, D.SharedRowCoverage row

end MarkedPacketRealizationAdmissionDescentData

/-! ## Exact marking-Fubini witness -/

/-- The exact already proved compatibility between the two canonical
marking-Fubini presentations and selected-cover restriction.
-/
abbrev MarkingFubiniWitness
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    {q : U ⥤ B}
    (T : ThreeRowCoverFormation.{u} q) :=
    (globalChoicesConcreteCechEquivalence
          T.cover T.marking).functor ⋙
        T.descendedMarkedFubiniEquivalence.functor ≅
      T.markedFubiniReturnFunctor

/-! ## Dependent admission-incidence witness -/

/-- Admission incidence retains the realization-incidence family on which
it was authored.  A full certificate later reindexes this comparison to
the canonical realization incidence projected from its single stored
strong packet Beck--Chevalley witness.
-/
structure AdmissionIncidenceWitness
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, u, u, u, u, u, u} B}
    {SystemDoctrine : OutcomeDoctrine.{u}}
    {G : GeneratorRoster SystemDoctrine}
    {O :
      ObservationDoctrine.{u, u} SystemDoctrine}
    {c : SystemDoctrine.Color}
    {k : Type u}
    [CommSemiring k]
    (D :
      MarkedPacketRealizationAdmissionDescentData
        q F G O c k) where
  realizationIncidence :
    D.RealizationIncidence
  admissionIncidence :
    ∀ i : D.Component,
      D.AdmissionIncidenceAt realizationIncidence i

/-! ## Concrete twenty-case witness family -/

/-- Typed witness assigned to each structural gate.

Every branch is lifted to one common universe.  The unselected doctrine
gate has the empty witness type; it is not a failed gate because
`GateApplicable` excludes it.
-/
def StructuralGateWitness
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, u, u, u, u, u, u} B}
    {SystemDoctrine : OutcomeDoctrine.{u}}
    {G : GeneratorRoster SystemDoctrine}
    {O :
      ObservationDoctrine.{u, u} SystemDoctrine}
    {c : SystemDoctrine.Color}
    {k : Type u}
    [CommSemiring k]
    (D :
      MarkedPacketRealizationAdmissionDescentData
        q F G O c k) :
    LadderGate → Type (u + 1)
  | .rowReturnEffectivity .selector =>
      ULift.{u + 1}
        (PLift
          D.formation.three.selectorComparison.IsEquivalence)
  | .rowReturnEffectivity .marked =>
      ULift.{u + 1}
        (PLift
          D.formation.three.markedComparison.IsEquivalence)
  | .rowReturnEffectivity .packet =>
      ULift.{u + 1}
        (PLift
          D.formation.three.packetComparison.IsEquivalence)
  | .rowReturnEffectivity .realization =>
      ULift.{u + 1}
        (PLift
          D.formation.realization.comparison.IsEquivalence)
  | .rowReturnEffectivity .admission =>
      ULift.{u + 1}
        (PLift
          D.formation.admission.comparison.IsEquivalence)
  | .markingCoherenceFubini =>
      ULift.{u + 1}
        (MarkingFubiniWitness D.formation.three)
  | .packetCrossLaws =>
      ULift.{u + 1}
        (VerticalPacketCrossLawCertificate
          D.verticalBoundary)
  | .propositionAdmissionRecognitionReplete =>
      match D.admissionMode with
      | .proposition =>
          ULift.{u + 1} D.SelectedAdmissionWitness
      | .certificate =>
          ULift.{u + 1} Empty
  | .certificateAdmissionEffectivity =>
      match D.admissionMode with
      | .proposition =>
          ULift.{u + 1} Empty
      | .certificate =>
          ULift.{u + 1} D.SelectedAdmissionWitness
  | .extensionPullback .realization =>
      ULift.{u + 1}
        (FixedParentExtensionFormation.ComparisonSquare
          D.formation.realization)
  | .extensionPullback .admission =>
      ULift.{u + 1}
        (FixedParentExtensionFormation.ComparisonSquare
          D.formation.admission)
  | .packetBeckChevalley =>
      ULift.{u + 1}
        (SharedPacketCoverBeckChevalley
          D.sharedBoundary)
  | .incidence .realization =>
      ULift.{u + 1} D.RealizationIncidence
  | .incidence .admission =>
      ULift.{u + 1} (AdmissionIncidenceWitness D)
  | .witnessLifting =>
      ULift.{u + 1} D.WitnessLifting
  | .rowCoverage .selector =>
      ULift.{u + 1}
        (PLift (D.SharedRowCoverage .selector))
  | .rowCoverage .marked =>
      ULift.{u + 1}
        (PLift (D.SharedRowCoverage .marked))
  | .rowCoverage .packet =>
      ULift.{u + 1}
        (PLift (D.SharedRowCoverage .packet))
  | .rowCoverage .realization =>
      ULift.{u + 1}
        (PLift (D.SharedRowCoverage .realization))
  | .rowCoverage .admission =>
      ULift.{u + 1}
        (PLift (D.SharedRowCoverage .admission))

namespace MarkedPacketRealizationAdmissionDescentData

variable
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, u, u, u, u, u, u} B}
    {SystemDoctrine : OutcomeDoctrine.{u}}
    {G : GeneratorRoster SystemDoctrine}
    {O :
      ObservationDoctrine.{u, u} SystemDoctrine}
    {c : SystemDoctrine.Color}
    {k : Type u}
    [CommSemiring k]
    (D :
      MarkedPacketRealizationAdmissionDescentData
        q F G O c k)

/-- Typed interpretation of all twenty witness-family cases.
-/
def structuralTypedInterpretation :
    TypedGateInterpretation where
  admissionMode := D.admissionMode
  Witness := StructuralGateWitness D

/-- Proposition-valued structural interpretation used by
`LadderReady`.
-/
abbrev structuralInterpretation :
    LadderGateInterpretation :=
  D.structuralTypedInterpretation.toGateInterpretation

@[simp]
theorem structuralTypedInterpretation_admissionMode :
    D.structuralTypedInterpretation.admissionMode =
      D.admissionMode :=
  rfl

@[simp]
theorem structuralInterpretation_gateHolds
    (gate : LadderGate) :
    D.structuralInterpretation.gateHolds gate ↔
      Nonempty (StructuralGateWitness D gate) :=
  Iff.rfl

end MarkedPacketRealizationAdmissionDescentData

/-! ## Full successful structural certificate -/

/-- Complete successful certificate for one fixed raw formed ladder.

The strong shared packet-cover certificate occurs once.  The admission
incidence field is indexed directly by the realization incidence projected
from that same value.
-/
structure MarkedPacketRealizationAdmissionDescent
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, u, u, u, u, u, u} B}
    {SystemDoctrine : OutcomeDoctrine.{u}}
    {G : GeneratorRoster SystemDoctrine}
    {O :
      ObservationDoctrine.{u, u} SystemDoctrine}
    {c : SystemDoctrine.Color}
    {k : Type u}
    [CommSemiring k]
    (D :
      MarkedPacketRealizationAdmissionDescentData
        q F G O c k) where
  categoricalReturn :
    FiveRowCoverReturnCertificate D.formation
  packetCrossLaws :
    VerticalPacketCrossLawCertificate D.verticalBoundary
  selectedAdmission :
    D.SelectedAdmissionWitness
  packetBeckChevalley :
    SharedPacketCoverBeckChevalley D.sharedBoundary
  admissionIncidence :
    ∀ i : D.Component,
      D.AdmissionIncidenceAt
        (fun j =>
          packetBeckChevalley.toRealizationIncidence j)
        i
  coverage :
    D.AllRowsCovered

namespace MarkedPacketRealizationAdmissionDescent

variable
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, u, u, u, u, u, u} B}
    {SystemDoctrine : OutcomeDoctrine.{u}}
    {G : GeneratorRoster SystemDoctrine}
    {O :
      ObservationDoctrine.{u, u} SystemDoctrine}
    {c : SystemDoctrine.Color}
    {k : Type u}
    [CommSemiring k]
    {D :
      MarkedPacketRealizationAdmissionDescentData
        q F G O c k}
    (C : MarkedPacketRealizationAdmissionDescent D)

/-! ### Derived categorical return -/

/-- The two extension squares retained by categorical return.
-/
abbrev extensionSquares :
    FiveRowCoverFormation.FiveRowExtensionSquareCertificate
      D.formation :=
  C.categoricalReturn.extensionSquares

/-- The completed five-row comparison data.
-/
abbrev comparisonData :
    FiveRowComparisonData
      D.formation.globalTower
      D.formation.descendedTower :=
  C.categoricalReturn.comparisonData

/-- Canonical selector-row return equivalence.
-/
abbrev selectorRowEquivalence :=
  D.formation.three.selectorReturnEquivalence

/-- Canonical marked-row return equivalence.
-/
abbrev markedRowEquivalence :=
  D.formation.three.markedReturnEquivalence

/-- Canonical packet-row return equivalence.
-/
abbrev packetRowEquivalence :=
  D.formation.three.packetReturnEquivalence

/-- Realization-row return equivalence.
-/
noncomputable def realizationRowEquivalence :=
  C.categoricalReturn.realizationRowEquivalence

/-- Admission-row return equivalence.
-/
noncomputable def admissionRowEquivalence :=
  C.categoricalReturn.admissionRowEquivalence

/-- Generic realization-return package on the exact formed row.
-/
noncomputable def realizationReturn :=
  C.categoricalReturn.realizationReturn

/-- Generic admission-return package on the exact formed row.
-/
noncomputable def admissionReturn :=
  C.categoricalReturn.admissionReturn

/-- Equivalence at the selector recursive total.
-/
noncomputable def selectorTotalEquivalence :=
  C.categoricalReturn.selectorTotalEquivalence

/-- Equivalence through the marked recursive total.
-/
noncomputable def markedTotalEquivalence :=
  C.categoricalReturn.markedTotalEquivalence

/-- Equivalence through the packet recursive total.
-/
noncomputable def packetTotalEquivalence :=
  C.categoricalReturn.packetTotalEquivalence

/-- Equivalence through the realization recursive total.
-/
noncomputable def realizationTotalEquivalence :=
  C.categoricalReturn.realizationTotalEquivalence

/-- Final equivalence of recursively totalized five-row groupoids.
-/
noncomputable def totalEquivalence :
    D.formation.globalTower.Total ≌
      D.formation.descendedTower.Total :=
  C.categoricalReturn.totalEquivalence

/-! ### Derived semantic decoration -/

/-- Realization incidence projected from the one stored strong packet
Beck--Chevalley certificate.
-/
def realizationIncidence :
    D.RealizationIncidence :=
  fun i =>
    C.packetBeckChevalley.toRealizationIncidence i

/-- Witness, receipt, provenance, and seam lifting projected from that same
strong packet Beck--Chevalley certificate.
-/
def witnessLifting :
    D.WitnessLifting :=
  fun i =>
    C.packetBeckChevalley.toWitnessLifting i

end MarkedPacketRealizationAdmissionDescent

/-! ## Readiness is exactly full certificate existence -/

namespace MarkedPacketRealizationAdmissionDescentData

variable
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    {q : U ⥤ B}
    {F :
      IndexedPacketFamily.{
        u, u, u, u, u, u, u} B}
    {SystemDoctrine : OutcomeDoctrine.{u}}
    {G : GeneratorRoster SystemDoctrine}
    {O :
      ObservationDoctrine.{u, u} SystemDoctrine}
    {c : SystemDoctrine.Color}
    {k : Type u}
    [CommSemiring k]
    (D :
      MarkedPacketRealizationAdmissionDescentData
        q F G O c k)

/-- Choose one typed witness from structural readiness.
-/
private noncomputable def witnessOfReady
    (ready : LadderReady D.structuralInterpretation)
    (gate : LadderGate)
    (applicable :
      GateApplicable D.structuralInterpretation gate) :
    StructuralGateWitness D gate :=
  Classical.choice (ready gate applicable)

/-- Extract the unique selected doctrine witness from structural readiness.
-/
private noncomputable def selectedAdmissionOfReady
    (ready : LadderReady D.structuralInterpretation) :
    D.SelectedAdmissionWitness := by
  cases mode : D.admissionMode with
  | proposition =>
      have chosen :=
        D.witnessOfReady ready
          .propositionAdmissionRecognitionReplete
          (by
            change D.admissionMode = .proposition
            exact mode)
      unfold StructuralGateWitness at chosen
      rw [mode] at chosen
      exact chosen.down
  | certificate =>
      have chosen :=
        D.witnessOfReady ready
          .certificateAdmissionEffectivity
          (by
            change D.admissionMode = .certificate
            exact mode)
      unfold StructuralGateWitness at chosen
      rw [mode] at chosen
      exact chosen.down

/-- Extract simultaneous two-route coverage from structural readiness.
-/
private theorem coverageOfReady
    (ready : LadderReady D.structuralInterpretation) :
    D.AllRowsCovered where
  covers row := by
    cases row with
    | selector =>
        exact
          (D.witnessOfReady ready
            (.rowCoverage .selector) trivial).down.down
    | marked =>
        exact
          (D.witnessOfReady ready
            (.rowCoverage .marked) trivial).down.down
    | packet =>
        exact
          (D.witnessOfReady ready
            (.rowCoverage .packet) trivial).down.down
    | realization =>
        exact
          (D.witnessOfReady ready
            (.rowCoverage .realization) trivial).down.down
    | admission =>
        exact
          (D.witnessOfReady ready
            (.rowCoverage .admission) trivial).down.down

/-- Structural readiness constructs the full certificate.

The admission-incidence witness selected by readiness may be indexed by a
different proof term of realization incidence.  It is reindexed, without
rebuilding its mathematical comparison, to the realization incidence
canonically projected from the one packet Beck--Chevalley witness stored in
the result.
-/
noncomputable def certificateOfReady
    (ready : LadderReady D.structuralInterpretation) :
    MarkedPacketRealizationAdmissionDescent D := by
  let realizationReturn :=
    (D.witnessOfReady ready
      (.rowReturnEffectivity .realization) trivial).down.down
  let admissionReturn :=
    (D.witnessOfReady ready
      (.rowReturnEffectivity .admission) trivial).down.down
  let realizationSquare :=
    (D.witnessOfReady ready
      (.extensionPullback .realization) trivial).down
  let admissionSquare :=
    (D.witnessOfReady ready
      (.extensionPullback .admission) trivial).down
  let packetBeckChevalley :=
    (D.witnessOfReady ready
      .packetBeckChevalley trivial).down
  let admissionIncidence :=
    (D.witnessOfReady ready
      (.incidence .admission) trivial).down
  exact
    {
      categoricalReturn :=
        {
          extensionSquares :=
            {
              realizationSquare := realizationSquare
              admissionSquare := admissionSquare
            }
          realizationComparisonIsEquivalence :=
            realizationReturn
          admissionComparisonIsEquivalence :=
            admissionReturn
        }
      packetCrossLaws :=
        (D.witnessOfReady ready
          .packetCrossLaws trivial).down
      selectedAdmission :=
        D.selectedAdmissionOfReady ready
      packetBeckChevalley := packetBeckChevalley
      admissionIncidence := fun i =>
        CarrierCoverAdmissionIncidence.reindexRealizationIncidence
          (route₁ := D.sharedBoundary.leftProarrow i)
          (route₂ := D.sharedBoundary.rightProarrow i)
          (doctrine := D.admissionIncidenceDoctrine i)
          (admissionComparison := fun admission =>
            D.formation.admission.comparison.obj admission)
          (state := (D.sharedBoundary.coverCellwise i).state)
          (literalPath :=
            (D.sharedBoundary.coverCellwise i).literalPaths)
          (disposition :=
            (D.sharedBoundary.coverCellwise i).dispositions)
          (provenance :=
            (D.sharedBoundary.coverCellwise i).provenances)
          (shadow := D.sharedBoundary.shadow i)
          (realizationIncidence :=
            admissionIncidence.realizationIncidence i)
          (certificate :=
            admissionIncidence.admissionIncidence i)
          (packetBeckChevalley.toRealizationIncidence i)
      coverage :=
        D.coverageOfReady ready
    }

/-- A full certificate exposes a witness for every applicable structural
gate.
-/
theorem readyOfCertificate
    (C : MarkedPacketRealizationAdmissionDescent D) :
    LadderReady D.structuralInterpretation := by
  change
    ∀ gate,
      GateApplicable D.structuralInterpretation gate →
        Nonempty (StructuralGateWitness D gate)
  intro gate applicable
  cases gate with
  | rowReturnEffectivity row =>
      cases row with
      | selector =>
          exact
            ⟨ULift.up
              (PLift.up
                D.formation.three.selectorComparison_isEquivalence)⟩
      | marked =>
          exact
            ⟨ULift.up
              (PLift.up
                D.formation.three.markedComparison_isEquivalence)⟩
      | packet =>
          exact
            ⟨ULift.up
              (PLift.up
                D.formation.three.packetComparison_isEquivalence)⟩
      | realization =>
          exact
            ⟨ULift.up
              (PLift.up
                C.categoricalReturn.realizationComparison_isEquivalence)⟩
      | admission =>
          exact
            ⟨ULift.up
              (PLift.up
                C.categoricalReturn.admissionComparison_isEquivalence)⟩
  | markingCoherenceFubini =>
      exact
        ⟨ULift.up
          D.formation.three.markedFubiniReturnComparison⟩
  | packetCrossLaws =>
      exact ⟨ULift.up C.packetCrossLaws⟩
  | propositionAdmissionRecognitionReplete =>
      cases mode : D.admissionMode with
      | proposition =>
          unfold StructuralGateWitness
          rw [mode]
          exact ⟨ULift.up C.selectedAdmission⟩
      | certificate =>
          exfalso
          change D.admissionMode = .proposition at applicable
          rw [mode] at applicable
          contradiction
  | certificateAdmissionEffectivity =>
      cases mode : D.admissionMode with
      | proposition =>
          exfalso
          change D.admissionMode = .certificate at applicable
          rw [mode] at applicable
          contradiction
      | certificate =>
          unfold StructuralGateWitness
          rw [mode]
          exact ⟨ULift.up C.selectedAdmission⟩
  | extensionPullback row =>
      cases row with
      | realization =>
          exact
            ⟨ULift.up
              C.categoricalReturn.extensionSquares.realizationSquare⟩
      | admission =>
          exact
            ⟨ULift.up
              C.categoricalReturn.extensionSquares.admissionSquare⟩
  | packetBeckChevalley =>
      exact ⟨ULift.up C.packetBeckChevalley⟩
  | incidence row =>
      cases row with
      | realization =>
          exact
            ⟨ULift.up
              (fun i =>
                C.packetBeckChevalley.toRealizationIncidence i)⟩
      | admission =>
          exact
            ⟨ULift.up
              {
                realizationIncidence := fun i =>
                  C.packetBeckChevalley.toRealizationIncidence i
                admissionIncidence := C.admissionIncidence
              }⟩
  | witnessLifting =>
      exact
        ⟨ULift.up
          (fun i =>
            C.packetBeckChevalley.toWitnessLifting i)⟩
  | rowCoverage row =>
      cases row with
      | selector =>
          exact
            ⟨ULift.up
              (PLift.up
                (C.coverage.covers .selector))⟩
      | marked =>
          exact
            ⟨ULift.up
              (PLift.up
                (C.coverage.covers .marked))⟩
      | packet =>
          exact
            ⟨ULift.up
              (PLift.up
                (C.coverage.covers .packet))⟩
      | realization =>
          exact
            ⟨ULift.up
              (PLift.up
                (C.coverage.covers .realization))⟩
      | admission =>
          exact
            ⟨ULift.up
              (PLift.up
                (C.coverage.covers .admission))⟩

/-- Structural readiness is exactly nonemptiness of the full successful
certificate.
-/
theorem ladderReady_iff_nonempty_certificate :
    LadderReady D.structuralInterpretation ↔
      Nonempty
        (MarkedPacketRealizationAdmissionDescent D) := by
  constructor
  · intro ready
    exact ⟨D.certificateOfReady ready⟩
  · rintro ⟨certificate⟩
    exact D.readyOfCertificate certificate

end MarkedPacketRealizationAdmissionDescentData

/-!
## Scope boundary

This theorem is structural.  It does not select a global packet component,
a concrete Cech vertex, a selector request, a realization boundary, or an
admission boundary.  It therefore does not prove that any selected object
or extension exists.  Those questions remain in the ladder-indexed
evaluated problem layer.

The categorical extension-square gates are natural isomorphisms.  Thread
Cartesianity is retained only by strong packet Beck--Chevalley and is not
inferred from either square.
-/

end VerificationKernel.Mechanics.Descent

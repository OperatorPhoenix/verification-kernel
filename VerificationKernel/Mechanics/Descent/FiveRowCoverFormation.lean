import VerificationKernel.Mechanics.Descent.AdmissionReturn
import VerificationKernel.Mechanics.Descent.FiveRowTowerTotalization
import VerificationKernel.Mechanics.Descent.ThreeRowCoverFormation

/-!
# Formed five-row cover diagram

This module extends a fixed `ThreeRowCoverFormation` by realization and
admission rows.  Each added row is deliberately square-free diagrammatic
data:

* its global and descended groupoids;
* its projections to the already fixed parent row;
* its global-to-descended comparison functor.

The parent comparison is an index of `FixedParentExtensionFormation`.
The natural isomorphism comparing the two routes to that parent is instead
retained by `FiveRowExtensionSquareCertificate`.  Consequently a missing
extension square is a failed certificate obligation, rather than a failure
to form the raw ladder.

The adapters from `RealizationReturn` and `AdmissionReturn` separately
expose the square-free layer and the comparison square.  When a return
package uses a naturally isomorphic but not definitionally equal parent
comparison, the square constructor requires that compatibility explicitly
and pastes it onto the supplied return square.

The resulting global and descended diagrams are `FiveRowTower`s.  Given a
two-square certificate, their five row comparisons, two canonical
first-three-row squares, and two supplied extension squares form
`FiveRowComparisonData`, so the existing comma-totalization machinery
applies without any further diagram choices.

No row equivalence, marked Fubini theorem, packet cross-law, carrier-cover
Beck--Chevalley certificate, incidence, witness lifting, coverage,
realization/admission effectivity, readiness theorem, selected object, or
control is asserted here.
-/

noncomputable section

open CategoryTheory

universe u

namespace VerificationKernel.Mechanics.Descent

/-! ## One square-free dependent row over a fixed comparison -/

/-- Square-free formation data for one dependent row over a fixed
parent-row comparison.

No field supplies compatibility between the comparison and the two
projections.  That natural isomorphism is a later certificate witness.  No
field says that `comparison` or `parentComparison` is an equivalence.
-/
structure FixedParentExtensionFormation
    (globalParent descendedParent : Grpd.{u, u})
    (parentComparison : globalParent ⥤ descendedParent) where
  global : Grpd.{u, u}
  descended : Grpd.{u, u}
  globalToParent : global ⥤ globalParent
  descendedToParent : descended ⥤ descendedParent
  comparison : global ⥤ descended

namespace FixedParentExtensionFormation

/-- The exact categorical comparison-square type over a formed extension
row.

A later semantic `extensionPullback` gate may strengthen this witness with
an explicit carrier/thread pullback bridge.  Keeping this categorical type
named prevents that semantic strengthening from being hidden in raw
formation.
-/
abbrev ComparisonSquare
    {globalParent descendedParent : Grpd.{u, u}}
    {parentComparison : globalParent ⥤ descendedParent}
    (D :
      FixedParentExtensionFormation
        globalParent descendedParent parentComparison) :=
  D.comparison ⋙ D.descendedToParent ≅
    D.globalToParent ⋙ parentComparison

variable
    {GlobalChild DescendedChild GlobalParent DescendedParent : Type u}
    [Groupoid.{u} GlobalChild]
    [Groupoid.{u} DescendedChild]
    [Groupoid.{u} GlobalParent]
    [Groupoid.{u} DescendedParent]

/-- Forget the equivalence and comparison-square assertions in a
`RealizationReturn`, retaining only its square-free extension layer over
the fixed parent comparison.
-/
def ofRealizationReturn
    (R :
      RealizationReturn
        (GlobalRealization := GlobalChild)
        (DescendedRealization := DescendedChild)
        (GlobalPacket := GlobalParent)
        (DescendedPacket := DescendedParent))
    (parentComparison : GlobalParent ⥤ DescendedParent) :
    FixedParentExtensionFormation
      (Grpd.of GlobalParent)
      (Grpd.of DescendedParent)
      parentComparison where
  global := Grpd.of GlobalChild
  descended := Grpd.of DescendedChild
  globalToParent := R.globalToPacket
  descendedToParent := R.descendedToPacket
  comparison := R.realizationComparison.functor

/-- The comparison square retained by a `RealizationReturn`, retargeted to
the fixed parent comparison.

`parentCompatibility` is the explicit datum needed when the return package
and the already formed upper tower use naturally isomorphic, but not
definitionally equal, parent comparison functors.
-/
def comparisonSquareOfRealizationReturn
    (R :
      RealizationReturn
        (GlobalRealization := GlobalChild)
        (DescendedRealization := DescendedChild)
        (GlobalPacket := GlobalParent)
        (DescendedPacket := DescendedParent))
    (parentComparison : GlobalParent ⥤ DescendedParent)
    (parentCompatibility :
      R.packetComparison.functor ≅ parentComparison) :
    ComparisonSquare
      (ofRealizationReturn R parentComparison) :=
  R.extensionPullback ≪≫
    Functor.isoWhiskerLeft
      R.globalToPacket parentCompatibility

/-- Admission-named square-free version of `ofRealizationReturn`. -/
def ofAdmissionReturn
    (R :
      AdmissionReturn
        (GlobalAdmission := GlobalChild)
        (DescendedAdmission := DescendedChild)
        (GlobalRealization := GlobalParent)
        (DescendedRealization := DescendedParent))
    (parentComparison : GlobalParent ⥤ DescendedParent) :
    FixedParentExtensionFormation
      (Grpd.of GlobalParent)
      (Grpd.of DescendedParent)
      parentComparison where
  global := Grpd.of GlobalChild
  descended := Grpd.of DescendedChild
  globalToParent := AdmissionReturn.globalToRealization R
  descendedToParent :=
    AdmissionReturn.descendedToRealization R
  comparison := (AdmissionReturn.admissionComparison R).functor

/-- The comparison square retained by an `AdmissionReturn`, retargeted to
the realization comparison already fixed by the four-row diagram. -/
def comparisonSquareOfAdmissionReturn
    (R :
      AdmissionReturn
        (GlobalAdmission := GlobalChild)
        (DescendedAdmission := DescendedChild)
        (GlobalRealization := GlobalParent)
        (DescendedRealization := DescendedParent))
    (parentComparison : GlobalParent ⥤ DescendedParent)
    (parentCompatibility :
      (AdmissionReturn.realizationComparison R).functor ≅
        parentComparison) :
    ComparisonSquare
      (ofAdmissionReturn R parentComparison) :=
  AdmissionReturn.extensionPullback R ≪≫
    Functor.isoWhiskerLeft
      (AdmissionReturn.globalToRealization R)
      parentCompatibility

@[simp]
theorem ofRealizationReturn_comparison
    (R :
      RealizationReturn
        (GlobalRealization := GlobalChild)
        (DescendedRealization := DescendedChild)
        (GlobalPacket := GlobalParent)
        (DescendedPacket := DescendedParent))
    (parentComparison : GlobalParent ⥤ DescendedParent) :
    (ofRealizationReturn R parentComparison).comparison =
        R.realizationComparison.functor :=
  rfl

@[simp]
theorem comparisonSquareOfRealizationReturn_eq
    (R :
      RealizationReturn
        (GlobalRealization := GlobalChild)
        (DescendedRealization := DescendedChild)
        (GlobalPacket := GlobalParent)
        (DescendedPacket := DescendedParent))
    (parentComparison : GlobalParent ⥤ DescendedParent)
    (parentCompatibility :
      R.packetComparison.functor ≅ parentComparison) :
    comparisonSquareOfRealizationReturn
        R parentComparison parentCompatibility =
        R.extensionPullback ≪≫
          Functor.isoWhiskerLeft
            R.globalToPacket parentCompatibility :=
  rfl

@[simp]
theorem ofAdmissionReturn_comparison
    (R :
      AdmissionReturn
        (GlobalAdmission := GlobalChild)
        (DescendedAdmission := DescendedChild)
        (GlobalRealization := GlobalParent)
        (DescendedRealization := DescendedParent))
    (parentComparison : GlobalParent ⥤ DescendedParent) :
    (ofAdmissionReturn R parentComparison).comparison =
        (AdmissionReturn.admissionComparison R).functor :=
  rfl

@[simp]
theorem comparisonSquareOfAdmissionReturn_eq
    (R :
      AdmissionReturn
        (GlobalAdmission := GlobalChild)
        (DescendedAdmission := DescendedChild)
        (GlobalRealization := GlobalParent)
        (DescendedRealization := DescendedParent))
    (parentComparison : GlobalParent ⥤ DescendedParent)
    (parentCompatibility :
      (AdmissionReturn.realizationComparison R).functor ≅
        parentComparison) :
    comparisonSquareOfAdmissionReturn
        R parentComparison parentCompatibility =
        AdmissionReturn.extensionPullback R ≪≫
          Functor.isoWhiskerLeft
            (AdmissionReturn.globalToRealization R)
            parentCompatibility :=
  rfl

end FixedParentExtensionFormation

/-! ## Five rows over one selected cover -/

variable
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    (q : U ⥤ B)

/-- Proof-free formation of the complete five-row diagram.

The first three rows share the cover and canonical restriction comparisons
of `three`.  The realization row is indexed by exactly the canonical packet
comparison from `three`; the admission row is indexed by exactly the
realization comparison chosen immediately above it.  The first two
dependency squares are canonical consequences of `three`.  The last two
are not formation fields.
-/
structure FiveRowCoverFormation where
  three :
    ThreeRowCoverFormation.{u, u, u, u, u, u} q
  realization :
    FixedParentExtensionFormation
      (Grpd.of three.GlobalPacket)
      (Grpd.of three.DescendedPacket)
      three.packetComparison
  admission :
    FixedParentExtensionFormation
      realization.global
      realization.descended
      realization.comparison

namespace FiveRowCoverFormation

variable
    {q : U ⥤ B}
    (D : FiveRowCoverFormation q)

/-! ## The two formed towers -/

/-- Global five-row dependency tower. -/
def globalTower :
    FiveRowTower.{u, u} where
  selector := Grpd.of D.three.GlobalSelector
  marked := Grpd.of D.three.GlobalMarked
  packet := Grpd.of D.three.GlobalPacket
  realization := D.realization.global
  admission := D.admission.global
  markedToSelector := D.three.globalMarkedToSelector
  packetToMarked := D.three.globalPacketToMarked
  realizationToPacket := D.realization.globalToParent
  admissionToRealization := D.admission.globalToParent

/-- Descended five-row dependency tower. -/
def descendedTower :
    FiveRowTower.{u, u} where
  selector := Grpd.of D.three.DescendedSelector
  marked := Grpd.of D.three.DescendedMarked
  packet := Grpd.of D.three.DescendedPacket
  realization := D.realization.descended
  admission := D.admission.descended
  markedToSelector := D.three.descendedMarkedToSelector
  packetToMarked := D.three.descendedPacketToMarked
  realizationToPacket := D.realization.descendedToParent
  admissionToRealization := D.admission.descendedToParent

/-! ## The two extension-square witnesses -/

/-- The exact two categorical squares needed to complete a formed ladder.

These witnesses are deliberately separate from `FiveRowCoverFormation`.
Their types are indexed by the already fixed comparison and projection
functors, so neither square can be supplied for a mismatched row.
-/
structure FiveRowExtensionSquareCertificate where
  realizationSquare :
    FixedParentExtensionFormation.ComparisonSquare D.realization
  admissionSquare :
    FixedParentExtensionFormation.ComparisonSquare D.admission

/-! ## Canonical comparison after the two squares are supplied -/

/-- The five row functors and four dependency squares determined by a
formed ladder and its two extension-square witnesses.

The marked and packet squares remain the canonical restriction/projection
squares from `three`; only the realization and admission squares come from
`S`.
-/
def comparisonData
    (S : FiveRowExtensionSquareCertificate D) :
    FiveRowComparisonData D.globalTower D.descendedTower where
  selector := D.three.selectorComparison
  marked := D.three.markedComparison
  packet := D.three.packetComparison
  realization := D.realization.comparison
  admission := D.admission.comparison
  markedSquare := D.three.markedDependencySquare
  packetSquare := D.three.packetDependencySquare
  realizationSquare := S.realizationSquare
  admissionSquare := S.admissionSquare

variable (S : FiveRowExtensionSquareCertificate D)

/-! ## Exact row and square equations -/

@[simp]
theorem comparisonData_selector :
    (D.comparisonData S).selector =
      D.three.selectorComparison :=
  rfl

@[simp]
theorem comparisonData_marked :
    (D.comparisonData S).marked =
      D.three.markedComparison :=
  rfl

@[simp]
theorem comparisonData_packet :
    (D.comparisonData S).packet =
      D.three.packetComparison :=
  rfl

@[simp]
theorem comparisonData_realization :
    (D.comparisonData S).realization =
      D.realization.comparison :=
  rfl

@[simp]
theorem comparisonData_admission :
    (D.comparisonData S).admission =
      D.admission.comparison :=
  rfl

@[simp]
theorem comparisonData_markedSquare :
    (D.comparisonData S).markedSquare =
      D.three.markedDependencySquare :=
  rfl

@[simp]
theorem comparisonData_packetSquare :
    (D.comparisonData S).packetSquare =
      D.three.packetDependencySquare :=
  rfl

@[simp]
theorem comparisonData_realizationSquare :
    (D.comparisonData S).realizationSquare =
      S.realizationSquare :=
  rfl

@[simp]
theorem comparisonData_admissionSquare :
    (D.comparisonData S).admissionSquare =
      S.admissionSquare :=
  rfl

/-! ## Exact totalization projection equations -/

@[simp]
theorem markedTotalComparison_projection :
    (D.comparisonData S).markedTotalComparison ⋙
        D.descendedTower.markedProjection =
      D.globalTower.markedProjection ⋙
        D.three.markedComparison :=
  (D.comparisonData S).markedTotalComparison_projection

@[simp]
theorem packetTotalComparison_projection :
    (D.comparisonData S).packetTotalComparison ⋙
        D.descendedTower.packetProjection =
      D.globalTower.packetProjection ⋙
        D.three.packetComparison :=
  (D.comparisonData S).packetTotalComparison_projection

@[simp]
theorem realizationTotalComparison_projection :
    (D.comparisonData S).realizationTotalComparison ⋙
        D.descendedTower.realizationProjection =
      D.globalTower.realizationProjection ⋙
        D.realization.comparison :=
  (D.comparisonData S).realizationTotalComparison_projection

@[simp]
theorem totalComparison_projection :
    (D.comparisonData S).totalComparison ⋙
        D.descendedTower.admissionProjection =
      D.globalTower.admissionProjection ⋙
        D.admission.comparison :=
  (D.comparisonData S).totalComparison_projection

/-!
## Scope boundary

Only `comparisonData S` forms the complete comparison diagram and enables
the generic nested comma comparison.  Raw formation alone does not.  This
module supplies no `IsEquivalence` instance for any row functor and does
not invoke the total-equivalence theorem.  In particular, the existence of
the two categorical squares is not by itself a descent, realization,
admission, or capstone certificate.
-/

end FiveRowCoverFormation

end VerificationKernel.Mechanics.Descent

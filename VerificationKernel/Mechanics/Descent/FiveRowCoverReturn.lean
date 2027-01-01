import VerificationKernel.Mechanics.Descent.FiveRowCoverFormation
import VerificationKernel.Mechanics.Descent.ThreeRowCoverReturn

/-!
# Categorical return for a formed five-row cover

A `FiveRowCoverFormation` fixes the five row groupoids, their dependency
functors, and their five global-to-descended comparison functors.  It does
not contain the realization or admission comparison squares.

This module adds exactly the categorical data needed for five-row return:

* one explicit `FiveRowExtensionSquareCertificate`; and
* `Functor.IsEquivalence` witnesses for the realization and admission
  comparison functors.

The selector, marked, and packet witnesses are reused canonically from
`ThreeRowCoverReturn`.  The supplied squares complete the canonical
`FiveRowComparisonData`; the generic comma-totalization engine then gives
every recursive comparison equivalence and the final total equivalence.
The same data also gives generic `RealizationReturn` and `AdmissionReturn`
packages whose functors and squares are exactly the formed ones.

This is only categorical return.  Its extension-pullback input is exactly
the categorical comparison square; pullback universality is not inferred
from a 2-cell.  Carrier/thread Cartesianity belongs to the separate strong
packet Beck--Chevalley boundary, not to this certificate.
-/

noncomputable section

open CategoryTheory

universe u

namespace VerificationKernel.Mechanics.Descent

variable
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    {q : U ⥤ B}

/-- The minimal additional certificate for categorical return of a formed
five-row cover.

The first three row-effectivity witnesses are canonical consequences of
`D.three.cover`, so they are not copied into this structure.
-/
structure FiveRowCoverReturnCertificate
    (D : FiveRowCoverFormation q) where
  extensionSquares :
    FiveRowCoverFormation.FiveRowExtensionSquareCertificate D
  realizationComparisonIsEquivalence :
    D.realization.comparison.IsEquivalence
  admissionComparisonIsEquivalence :
    D.admission.comparison.IsEquivalence

namespace FiveRowCoverReturnCertificate

variable
    {D : FiveRowCoverFormation q}
    (C : FiveRowCoverReturnCertificate D)

include C

/-! ## The completed five-row comparison diagram -/

/-- The canonical five-row comparison completed by the two supplied
extension squares. -/
abbrev comparisonData :
    FiveRowComparisonData D.globalTower D.descendedTower :=
  D.comparisonData C.extensionSquares

/-! ## All five row-effectivity witnesses -/

omit C in
/-- Canonical selected-cover effectivity on the selector row. -/
theorem selectorComparison_isEquivalence :
    D.three.selectorComparison.IsEquivalence :=
  D.three.selectorComparison_isEquivalence

omit C in
/-- Canonical selected-cover effectivity on the marked row. -/
theorem markedComparison_isEquivalence :
    D.three.markedComparison.IsEquivalence :=
  D.three.markedComparison_isEquivalence

omit C in
/-- Canonical selected-cover effectivity on the packet row. -/
theorem packetComparison_isEquivalence :
    D.three.packetComparison.IsEquivalence :=
  D.three.packetComparison_isEquivalence

/-- Supplied effectivity on the realization row. -/
theorem realizationComparison_isEquivalence :
    D.realization.comparison.IsEquivalence :=
  C.realizationComparisonIsEquivalence

/-- Supplied effectivity on the admission row. -/
theorem admissionComparison_isEquivalence :
    D.admission.comparison.IsEquivalence :=
  C.admissionComparisonIsEquivalence

/-! ## The five actual row equivalences -/

/-- The canonical selector-row return equivalence. -/
abbrev selectorRowEquivalence :
    D.three.GlobalSelector ≌ D.three.DescendedSelector :=
  D.three.selectorReturnEquivalence

/-- The canonical marked-row return equivalence. -/
abbrev markedRowEquivalence :
    D.three.GlobalMarked ≌ D.three.DescendedMarked :=
  D.three.markedReturnEquivalence

/-- The canonical packet-row return equivalence. -/
abbrev packetRowEquivalence :
    D.three.GlobalPacket ≌ D.three.DescendedPacket :=
  D.three.packetReturnEquivalence

/-- The realization-row equivalence obtained from its supplied
effectivity witness. -/
noncomputable def realizationRowEquivalence :
    D.realization.global ≌ D.realization.descended := by
  letI :
      D.realization.comparison.IsEquivalence :=
    C.realizationComparison_isEquivalence
  exact D.realization.comparison.asEquivalence

/-- The admission-row equivalence obtained from its supplied effectivity
witness. -/
noncomputable def admissionRowEquivalence :
    D.admission.global ≌ D.admission.descended := by
  letI :
      D.admission.comparison.IsEquivalence :=
    C.admissionComparison_isEquivalence
  exact D.admission.comparison.asEquivalence

omit C in
@[simp]
theorem selectorRowEquivalence_functor :
    D.three.selectorReturnEquivalence.functor =
      D.three.selectorComparison :=
  rfl

omit C in
@[simp]
theorem markedRowEquivalence_functor :
    D.three.markedReturnEquivalence.functor =
      D.three.markedComparison :=
  rfl

omit C in
@[simp]
theorem packetRowEquivalence_functor :
    D.three.packetReturnEquivalence.functor =
      D.three.packetComparison :=
  rfl

@[simp]
theorem realizationRowEquivalence_functor :
    C.realizationRowEquivalence.functor =
      D.realization.comparison :=
  rfl

@[simp]
theorem admissionRowEquivalence_functor :
    C.admissionRowEquivalence.functor =
      D.admission.comparison :=
  rfl

/-! ## Recursive comma-total comparison effectivity -/

/-- Effectivity at the selector stage. -/
theorem selectorTotalComparison_isEquivalence :
    C.comparisonData.selectorTotalComparison.IsEquivalence := by
  letI :
      C.comparisonData.selector.IsEquivalence := by
    change D.three.selectorComparison.IsEquivalence
    exact D.three.selectorComparison_isEquivalence
  exact C.comparisonData.selectorTotalComparison_isEquivalence

/-- Effectivity after adjoining the marked row. -/
theorem markedTotalComparison_isEquivalence :
    C.comparisonData.markedTotalComparison.IsEquivalence := by
  letI :
      C.comparisonData.selector.IsEquivalence := by
    change D.three.selectorComparison.IsEquivalence
    exact D.three.selectorComparison_isEquivalence
  letI :
      C.comparisonData.marked.IsEquivalence := by
    change D.three.markedComparison.IsEquivalence
    exact D.three.markedComparison_isEquivalence
  exact C.comparisonData.markedTotalComparison_isEquivalence

/-- Effectivity after adjoining the packet row. -/
theorem packetTotalComparison_isEquivalence :
    C.comparisonData.packetTotalComparison.IsEquivalence := by
  letI :
      C.comparisonData.selector.IsEquivalence := by
    change D.three.selectorComparison.IsEquivalence
    exact D.three.selectorComparison_isEquivalence
  letI :
      C.comparisonData.marked.IsEquivalence := by
    change D.three.markedComparison.IsEquivalence
    exact D.three.markedComparison_isEquivalence
  letI :
      C.comparisonData.packet.IsEquivalence := by
    change D.three.packetComparison.IsEquivalence
    exact D.three.packetComparison_isEquivalence
  exact C.comparisonData.packetTotalComparison_isEquivalence

/-- Effectivity after adjoining the realization row. -/
theorem realizationTotalComparison_isEquivalence :
    C.comparisonData.realizationTotalComparison.IsEquivalence := by
  letI :
      C.comparisonData.selector.IsEquivalence := by
    change D.three.selectorComparison.IsEquivalence
    exact D.three.selectorComparison_isEquivalence
  letI :
      C.comparisonData.marked.IsEquivalence := by
    change D.three.markedComparison.IsEquivalence
    exact D.three.markedComparison_isEquivalence
  letI :
      C.comparisonData.packet.IsEquivalence := by
    change D.three.packetComparison.IsEquivalence
    exact D.three.packetComparison_isEquivalence
  letI :
      C.comparisonData.realization.IsEquivalence := by
    change D.realization.comparison.IsEquivalence
    exact C.realizationComparison_isEquivalence
  exact C.comparisonData.realizationTotalComparison_isEquivalence

/-- Effectivity after adjoining the admission row, hence on the full
five-row total. -/
theorem admissionTotalComparison_isEquivalence :
    C.comparisonData.admissionTotalComparison.IsEquivalence := by
  letI :
      C.comparisonData.selector.IsEquivalence := by
    change D.three.selectorComparison.IsEquivalence
    exact D.three.selectorComparison_isEquivalence
  letI :
      C.comparisonData.marked.IsEquivalence := by
    change D.three.markedComparison.IsEquivalence
    exact D.three.markedComparison_isEquivalence
  letI :
      C.comparisonData.packet.IsEquivalence := by
    change D.three.packetComparison.IsEquivalence
    exact D.three.packetComparison_isEquivalence
  letI :
      C.comparisonData.realization.IsEquivalence := by
    change D.realization.comparison.IsEquivalence
    exact C.realizationComparison_isEquivalence
  letI :
      C.comparisonData.admission.IsEquivalence := by
    change D.admission.comparison.IsEquivalence
    exact C.admissionComparison_isEquivalence
  exact C.comparisonData.admissionTotalComparison_isEquivalence

/-! ## Actual recursive comma-total equivalences -/

/-- Equivalence at the selector total. -/
noncomputable def selectorTotalEquivalence :
    D.globalTower.SelectorTotal ≌
      D.descendedTower.SelectorTotal := by
  letI :
      C.comparisonData.selectorTotalComparison.IsEquivalence :=
    C.selectorTotalComparison_isEquivalence
  exact C.comparisonData.selectorTotalComparison.asEquivalence

/-- Equivalence at the selector/marked total. -/
noncomputable def markedTotalEquivalence :
    D.globalTower.MarkedTotal ≌
      D.descendedTower.MarkedTotal := by
  letI :
      C.comparisonData.markedTotalComparison.IsEquivalence :=
    C.markedTotalComparison_isEquivalence
  exact C.comparisonData.markedTotalComparison.asEquivalence

/-- Equivalence through the packet total. -/
noncomputable def packetTotalEquivalence :
    D.globalTower.PacketTotal ≌
      D.descendedTower.PacketTotal := by
  letI :
      C.comparisonData.packetTotalComparison.IsEquivalence :=
    C.packetTotalComparison_isEquivalence
  exact C.comparisonData.packetTotalComparison.asEquivalence

/-- Equivalence through the realization total. -/
noncomputable def realizationTotalEquivalence :
    D.globalTower.RealizationTotal ≌
      D.descendedTower.RealizationTotal := by
  letI :
      C.comparisonData.realizationTotalComparison.IsEquivalence :=
    C.realizationTotalComparison_isEquivalence
  exact C.comparisonData.realizationTotalComparison.asEquivalence

/-- Equivalence through the admission row, hence on the complete nested
five-row total. -/
noncomputable def totalEquivalence :
    D.globalTower.Total ≌ D.descendedTower.Total := by
  letI :
      C.comparisonData.selector.IsEquivalence := by
    change D.three.selectorComparison.IsEquivalence
    exact D.three.selectorComparison_isEquivalence
  letI :
      C.comparisonData.marked.IsEquivalence := by
    change D.three.markedComparison.IsEquivalence
    exact D.three.markedComparison_isEquivalence
  letI :
      C.comparisonData.packet.IsEquivalence := by
    change D.three.packetComparison.IsEquivalence
    exact D.three.packetComparison_isEquivalence
  letI :
      C.comparisonData.realization.IsEquivalence := by
    change D.realization.comparison.IsEquivalence
    exact C.realizationComparison_isEquivalence
  letI :
      C.comparisonData.admission.IsEquivalence := by
    change D.admission.comparison.IsEquivalence
    exact C.admissionComparison_isEquivalence
  exact C.comparisonData.totalEquivalence

@[simp]
theorem selectorTotalEquivalence_functor :
    C.selectorTotalEquivalence.functor =
      C.comparisonData.selectorTotalComparison :=
  rfl

@[simp]
theorem markedTotalEquivalence_functor :
    C.markedTotalEquivalence.functor =
      C.comparisonData.markedTotalComparison :=
  rfl

@[simp]
theorem packetTotalEquivalence_functor :
    C.packetTotalEquivalence.functor =
      C.comparisonData.packetTotalComparison :=
  rfl

@[simp]
theorem realizationTotalEquivalence_functor :
    C.realizationTotalEquivalence.functor =
      C.comparisonData.realizationTotalComparison :=
  rfl

@[simp]
theorem totalEquivalence_functor :
    C.totalEquivalence.functor =
      C.comparisonData.totalComparison :=
  rfl

/-! ## Generic realization and admission return packages -/

/-- Generic realization return using exactly the formed projections,
comparison functors, and supplied realization square. -/
noncomputable def realizationReturn :
    RealizationReturn
      (GlobalRealization := D.realization.global)
      (DescendedRealization := D.realization.descended)
      (GlobalPacket := D.three.GlobalPacket)
      (DescendedPacket := D.three.DescendedPacket) where
  globalToPacket := D.realization.globalToParent
  descendedToPacket := D.realization.descendedToParent
  realizationComparison := C.realizationRowEquivalence
  packetComparison := D.three.packetReturnEquivalence
  extensionPullback := C.extensionSquares.realizationSquare

/-- Generic admission return using exactly the formed projections,
comparison functors, and supplied admission square. -/
noncomputable def admissionReturn :
    AdmissionReturn
      (GlobalAdmission := D.admission.global)
      (DescendedAdmission := D.admission.descended)
      (GlobalRealization := D.realization.global)
      (DescendedRealization := D.realization.descended) where
  globalToPacket := D.admission.globalToParent
  descendedToPacket := D.admission.descendedToParent
  realizationComparison := C.admissionRowEquivalence
  packetComparison := C.realizationRowEquivalence
  extensionPullback := C.extensionSquares.admissionSquare

/-! ## Exact return equations -/

@[simp]
theorem realizationReturn_globalToPacket :
    C.realizationReturn.globalToPacket =
      D.realization.globalToParent :=
  rfl

@[simp]
theorem realizationReturn_descendedToPacket :
    C.realizationReturn.descendedToPacket =
      D.realization.descendedToParent :=
  rfl

@[simp]
theorem realizationReturn_realizationComparison_functor :
    C.realizationReturn.realizationComparison.functor =
      D.realization.comparison :=
  rfl

@[simp]
theorem realizationReturn_packetComparison_functor :
    C.realizationReturn.packetComparison.functor =
      D.three.packetComparison :=
  rfl

@[simp]
theorem realizationReturn_extensionPullback :
    C.realizationReturn.extensionPullback =
      C.extensionSquares.realizationSquare :=
  rfl

@[simp]
theorem admissionReturn_globalToRealization :
    C.admissionReturn.globalToRealization =
      D.admission.globalToParent :=
  rfl

@[simp]
theorem admissionReturn_descendedToRealization :
    C.admissionReturn.descendedToRealization =
      D.admission.descendedToParent :=
  rfl

@[simp]
theorem admissionReturn_admissionComparison_functor :
    C.admissionReturn.admissionComparison.functor =
      D.admission.comparison :=
  rfl

@[simp]
theorem admissionReturn_realizationComparison_functor :
    C.admissionReturn.realizationComparison.functor =
      D.realization.comparison :=
  rfl

@[simp]
theorem admissionReturn_extensionPullback :
    C.admissionReturn.extensionPullback =
      C.extensionSquares.admissionSquare :=
  rfl

/-!
## Scope boundary

The two supplied squares are categorical natural isomorphisms only.  This
module does not infer pullback universality or thread Cartesianity from
them.  A missing-thread fixture therefore targets the separate strong
packet Beck--Chevalley boundary; the categorical square gate requires its
own genuine no-`NatIso` control.

It also proves no packet semantics, packet cross-law, carrier-cover
Beck--Chevalley theorem, incidence, witness lifting, row coverage,
admission-doctrine recognition, readiness theorem, selected-object
existence, or control result.
-/

end FiveRowCoverReturnCertificate

end VerificationKernel.Mechanics.Descent

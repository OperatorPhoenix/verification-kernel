import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

/-!
# Five-row tower totalization

This module supplies the generic pasting engine for a fixed chain of five
groupoid rows:

```
admission → realization → packet → marked → selector.
```

The total is formed recursively by comma categories.  A comparison of two
towers consists of one functor on every row and four natural isomorphisms
with the downward maps.  The comparison on totals is then the corresponding
recursive `Comma.map`.

When all five row functors are equivalences, every intermediate comparison
and the final total comparison are equivalences by Mathlib's
`Comma.isEquivalenceMap`.  No quasi-inverse is constructed here.

This file contains no Unit 10 gate, cover, packet, marking, incidence,
control, readiness, or capstone data.
-/

noncomputable section

open CategoryTheory

universe v u

namespace VerificationKernel.Mechanics.Descent

set_option linter.checkUnivs false in
/-- A fixed five-row tower of groupoids. -/
structure FiveRowTower where
  selector : Grpd.{v, u}
  marked : Grpd.{v, u}
  packet : Grpd.{v, u}
  realization : Grpd.{v, u}
  admission : Grpd.{v, u}
  markedToSelector : marked ⥤ selector
  packetToMarked : packet ⥤ marked
  realizationToPacket : realization ⥤ packet
  admissionToRealization : admission ⥤ realization

namespace FiveRowTower

variable (T : FiveRowTower.{v, u})

/-! ## Recursive comma totals and their two projections -/

/-- The selector stage before any dependent row is added. -/
abbrev SelectorTotal :=
  T.selector

/-- Projection of the selector stage to its top row. -/
abbrev selectorProjection :
    T.SelectorTotal ⥤ T.selector :=
  𝟭 T.selector

/-- Total of the selector and marked rows. -/
abbrev MarkedTotal :=
  Comma T.markedToSelector T.selectorProjection

/-- Top-row projection of the marked total. -/
abbrev markedProjection :
    T.MarkedTotal ⥤ T.marked :=
  Comma.fst T.markedToSelector T.selectorProjection

/-- Projection of the marked total to the preceding selector total. -/
abbrev markedPreviousProjection :
    T.MarkedTotal ⥤ T.SelectorTotal :=
  Comma.snd T.markedToSelector T.selectorProjection

/-- Total through the packet row. -/
abbrev PacketTotal :=
  Comma T.packetToMarked T.markedProjection

/-- Top-row projection of the packet total. -/
abbrev packetProjection :
    T.PacketTotal ⥤ T.packet :=
  Comma.fst T.packetToMarked T.markedProjection

/-- Projection of the packet total to the preceding marked total. -/
abbrev packetPreviousProjection :
    T.PacketTotal ⥤ T.MarkedTotal :=
  Comma.snd T.packetToMarked T.markedProjection

/-- Total through the realization row. -/
abbrev RealizationTotal :=
  Comma T.realizationToPacket T.packetProjection

/-- Top-row projection of the realization total. -/
abbrev realizationProjection :
    T.RealizationTotal ⥤ T.realization :=
  Comma.fst T.realizationToPacket T.packetProjection

/-- Projection of the realization total to the preceding packet total. -/
abbrev realizationPreviousProjection :
    T.RealizationTotal ⥤ T.PacketTotal :=
  Comma.snd T.realizationToPacket T.packetProjection

/-- Total through the admission row, hence the full five-row total. -/
abbrev AdmissionTotal :=
  Comma T.admissionToRealization T.realizationProjection

/-- Top-row projection of the admission total. -/
abbrev admissionProjection :
    T.AdmissionTotal ⥤ T.admission :=
  Comma.fst T.admissionToRealization T.realizationProjection

/-- Projection of the admission total to the preceding realization total. -/
abbrev admissionPreviousProjection :
    T.AdmissionTotal ⥤ T.RealizationTotal :=
  Comma.snd T.admissionToRealization T.realizationProjection

/-- The full nested five-row total. -/
abbrev Total :=
  T.AdmissionTotal

/-- Every comma stage remains a groupoid when both of its object-coordinate
categories are groupoids. -/
private theorem commaIsGroupoid
    {A : Type*} [Category A] [IsGroupoid A]
    {B : Type*} [Category B] [IsGroupoid B]
    {C : Type*} [Category C]
    (L : A ⥤ C) (R : B ⥤ C) :
    IsGroupoid (Comma L R) where
  all_isIso f := by
    let comparison :=
      Comma.isoMk (asIso f.left) (asIso f.right) f.w
    have comparison_hom : comparison.hom = f := by
      apply Comma.hom_ext <;> rfl
    rw [← comparison_hom]
    infer_instance

noncomputable instance markedTotalIsGroupoid :
    IsGroupoid T.MarkedTotal :=
  commaIsGroupoid T.markedToSelector T.selectorProjection

noncomputable instance packetTotalIsGroupoid :
    IsGroupoid T.PacketTotal :=
  commaIsGroupoid T.packetToMarked T.markedProjection

noncomputable instance realizationTotalIsGroupoid :
    IsGroupoid T.RealizationTotal :=
  commaIsGroupoid T.realizationToPacket T.packetProjection

noncomputable instance admissionTotalIsGroupoid :
    IsGroupoid T.AdmissionTotal :=
  commaIsGroupoid T.admissionToRealization T.realizationProjection

end FiveRowTower

/-! ## Comparison of two fixed towers -/

/-- Row functors and the four invertible squares needed to compare two
five-row towers.

Every square has the base-change orientation

`upperComparison ⋙ targetDown ≅ sourceDown ⋙ lowerComparison`.
-/
structure FiveRowComparisonData
    (source target : FiveRowTower.{v, u}) where
  selector : source.selector ⥤ target.selector
  marked : source.marked ⥤ target.marked
  packet : source.packet ⥤ target.packet
  realization : source.realization ⥤ target.realization
  admission : source.admission ⥤ target.admission
  markedSquare :
    marked ⋙ target.markedToSelector ≅
      source.markedToSelector ⋙ selector
  packetSquare :
    packet ⋙ target.packetToMarked ≅
      source.packetToMarked ⋙ marked
  realizationSquare :
    realization ⋙ target.realizationToPacket ≅
      source.realizationToPacket ⋙ packet
  admissionSquare :
    admission ⋙ target.admissionToRealization ≅
      source.admissionToRealization ⋙ realization

namespace FiveRowComparisonData

variable
    {source target : FiveRowTower.{v, u}}
    (C : FiveRowComparisonData source target)

/-! ## Recursive comparison functors and projection squares -/

/-- Comparison at the selector stage. -/
abbrev selectorTotalComparison :
    source.SelectorTotal ⥤ target.SelectorTotal :=
  C.selector

/-- Exact selector-projection compatibility used to start the comma
recursion. -/
def selectorProjectionIso :
    C.selectorTotalComparison ⋙ target.selectorProjection ≅
      source.selectorProjection ⋙ C.selector :=
  Functor.rightUnitor C.selector ≪≫
    (Functor.leftUnitor C.selector).symm

/-- Comparison of selector/marked totals. -/
def markedTotalComparison :
    source.MarkedTotal ⥤ target.MarkedTotal :=
  Comma.map C.markedSquare.hom C.selectorProjectionIso.inv

/-- Compatibility of the marked-total comparison with its top-row
projection. -/
def markedProjectionIso :
    C.markedTotalComparison ⋙ target.markedProjection ≅
      source.markedProjection ⋙ C.marked :=
  Comma.mapFst C.markedSquare.hom C.selectorProjectionIso.inv

/-- Comparison through the packet total. -/
def packetTotalComparison :
    source.PacketTotal ⥤ target.PacketTotal :=
  Comma.map C.packetSquare.hom C.markedProjectionIso.inv

/-- Compatibility of the packet-total comparison with its top-row
projection. -/
def packetProjectionIso :
    C.packetTotalComparison ⋙ target.packetProjection ≅
      source.packetProjection ⋙ C.packet :=
  Comma.mapFst C.packetSquare.hom C.markedProjectionIso.inv

/-- Comparison through the realization total. -/
def realizationTotalComparison :
    source.RealizationTotal ⥤ target.RealizationTotal :=
  Comma.map C.realizationSquare.hom C.packetProjectionIso.inv

/-- Compatibility of the realization-total comparison with its top-row
projection. -/
def realizationProjectionIso :
    C.realizationTotalComparison ⋙ target.realizationProjection ≅
      source.realizationProjection ⋙ C.realization :=
  Comma.mapFst C.realizationSquare.hom C.packetProjectionIso.inv

/-- Comparison of the full admission/five-row totals. -/
def admissionTotalComparison :
    source.AdmissionTotal ⥤ target.AdmissionTotal :=
  Comma.map C.admissionSquare.hom C.realizationProjectionIso.inv

/-- Compatibility of the final total comparison with the admission-row
projection. -/
def admissionProjectionIso :
    C.admissionTotalComparison ⋙ target.admissionProjection ≅
      source.admissionProjection ⋙ C.admission :=
  Comma.mapFst C.admissionSquare.hom C.realizationProjectionIso.inv

/-- Canonical comparison of the full nested totals. -/
abbrev totalComparison :
    source.Total ⥤ target.Total :=
  C.admissionTotalComparison

@[simp]
theorem markedTotalComparison_projection :
    C.markedTotalComparison ⋙ target.markedProjection =
      source.markedProjection ⋙ C.marked :=
  rfl

@[simp]
theorem packetTotalComparison_projection :
    C.packetTotalComparison ⋙ target.packetProjection =
      source.packetProjection ⋙ C.packet :=
  rfl

@[simp]
theorem realizationTotalComparison_projection :
    C.realizationTotalComparison ⋙ target.realizationProjection =
      source.realizationProjection ⋙ C.realization :=
  rfl

@[simp]
theorem totalComparison_projection :
    C.totalComparison ⋙ target.admissionProjection =
      source.admissionProjection ⋙ C.admission :=
  rfl

/-! ## Stagewise equivalence theorems -/

theorem selectorTotalComparison_isEquivalence
    [C.selector.IsEquivalence] :
    C.selectorTotalComparison.IsEquivalence := by
  infer_instance

theorem markedTotalComparison_isEquivalence
    [C.selector.IsEquivalence]
    [C.marked.IsEquivalence] :
    C.markedTotalComparison.IsEquivalence := by
  dsimp only [markedTotalComparison]
  infer_instance

theorem packetTotalComparison_isEquivalence
    [C.selector.IsEquivalence]
    [C.marked.IsEquivalence]
    [C.packet.IsEquivalence] :
    C.packetTotalComparison.IsEquivalence := by
  letI := C.markedTotalComparison_isEquivalence
  dsimp only [packetTotalComparison]
  infer_instance

theorem realizationTotalComparison_isEquivalence
    [C.selector.IsEquivalence]
    [C.marked.IsEquivalence]
    [C.packet.IsEquivalence]
    [C.realization.IsEquivalence] :
    C.realizationTotalComparison.IsEquivalence := by
  letI := C.packetTotalComparison_isEquivalence
  dsimp only [realizationTotalComparison]
  infer_instance

theorem admissionTotalComparison_isEquivalence
    [C.selector.IsEquivalence]
    [C.marked.IsEquivalence]
    [C.packet.IsEquivalence]
    [C.realization.IsEquivalence]
    [C.admission.IsEquivalence] :
    C.admissionTotalComparison.IsEquivalence := by
  letI := C.realizationTotalComparison_isEquivalence
  dsimp only [admissionTotalComparison]
  infer_instance

/-- The canonical full-total comparison is an equivalence whenever all five
row comparisons are equivalences. -/
theorem totalComparison_isEquivalence
    [C.selector.IsEquivalence]
    [C.marked.IsEquivalence]
    [C.packet.IsEquivalence]
    [C.realization.IsEquivalence]
    [C.admission.IsEquivalence] :
    C.totalComparison.IsEquivalence :=
  C.admissionTotalComparison_isEquivalence

/-- Packaged equivalence of the full nested five-row totals. -/
noncomputable def totalEquivalence
    [C.selector.IsEquivalence]
    [C.marked.IsEquivalence]
    [C.packet.IsEquivalence]
    [C.realization.IsEquivalence]
    [C.admission.IsEquivalence] :
    source.Total ≌ target.Total := by
  letI := C.totalComparison_isEquivalence
  exact C.totalComparison.asEquivalence

@[simp]
theorem totalEquivalence_functor
    [C.selector.IsEquivalence]
    [C.marked.IsEquivalence]
    [C.packet.IsEquivalence]
    [C.realization.IsEquivalence]
    [C.admission.IsEquivalence] :
    C.totalEquivalence.functor =
      C.totalComparison :=
  rfl

/-- The packaged final equivalence retains the exact admission projection
compatibility furnished by the last `Comma.map`. -/
def totalEquivalenceProjectionIso
    [C.selector.IsEquivalence]
    [C.marked.IsEquivalence]
    [C.packet.IsEquivalence]
    [C.realization.IsEquivalence]
    [C.admission.IsEquivalence] :
    C.totalEquivalence.functor ⋙ target.admissionProjection ≅
      source.admissionProjection ⋙ C.admission :=
  C.admissionProjectionIso

end FiveRowComparisonData

end VerificationKernel.Mechanics.Descent

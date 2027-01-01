import VerificationKernel.Mechanics.Descent.ThreeRowCoverFormation
import VerificationKernel.Mechanics.Descent.MarkedSectionCechFubini
import VerificationKernel.Mechanics.Descent.MarkedCechDescentFubini

/-!
# Canonical return for the formed selector, marked, and packet rows

One `ThreeRowCoverFormation` contains an actual selected finite effective
cover and three already formed normalized transports.  The selected-cover
effectivity engine therefore supplies canonical return equivalences for all
three rows.  Their forward functors are exactly the comparison functors fixed
by formation; no replacement comparisons are chosen here.

The marked row additionally carries the two structural
category-of-elements/Fubini equivalences.  This module retains their
canonical projections and the already proved selected-cover compatibility
squares.  In particular, marked Fubini remains structurally distinct from
selected-cover return even though both are available in the same package.

The packet transport and its projection remain exactly the authored data of
formation.  This module does not reconstruct packet semantics or assert
packet Beck--Chevalley, packet cross-laws, realization/admission return,
incidence, witness lifting, coverage, readiness, selected-object existence,
or any control result.
-/

noncomputable section

open CategoryTheory

universe u uSelector vSelector uPacket vPacket uMark

namespace VerificationKernel.Mechanics.Descent

variable
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    {q : U ⥤ B}

namespace ThreeRowCoverFormation

variable
    (D :
      ThreeRowCoverFormation.{
        u, uSelector, vSelector, uPacket, vPacket, uMark} q)

/-! ## Canonical row-return equivalences -/

/-- Canonical selected-cover return for the selector row. -/
noncomputable def selectorReturnEquivalence :
    D.GlobalSelector ≌ D.DescendedSelector :=
  D.cover.concreteCechRestrictionEquivalence D.selectorTransport

/-- Canonical selected-cover return for the marked row. -/
noncomputable def markedReturnEquivalence :
    D.GlobalMarked ≌ D.DescendedMarked :=
  markedFiniteCechReturn D.cover D.marking

/-- Canonical selected-cover return for the packet row. -/
noncomputable def packetReturnEquivalence :
    D.GlobalPacket ≌ D.DescendedPacket :=
  D.cover.concreteCechRestrictionEquivalence D.packetTransport

/-- The selector return uses exactly the comparison fixed by formation. -/
@[simp]
theorem selectorReturnEquivalence_functor :
    D.selectorReturnEquivalence.functor =
      D.selectorComparison :=
  rfl

/-- The marked return uses exactly the comparison fixed by formation. -/
@[simp]
theorem markedReturnEquivalence_functor :
    D.markedReturnEquivalence.functor =
      D.markedComparison :=
  rfl

/-- The packet return uses exactly the comparison fixed by formation. -/
@[simp]
theorem packetReturnEquivalence_functor :
    D.packetReturnEquivalence.functor =
      D.packetComparison :=
  rfl

/-! ## Explicit equivalence witnesses for the fixed comparison functors -/

/-- Selected-cover effectivity for the fixed selector comparison. -/
theorem selectorComparison_isEquivalence :
    D.selectorComparison.IsEquivalence :=
  D.cover.concreteCechRestriction_isEquivalence

/-- Selected-cover effectivity for the fixed marked comparison. -/
theorem markedComparison_isEquivalence :
    D.markedComparison.IsEquivalence :=
  markedConcreteCechRestriction_isEquivalence D.cover D.marking

/-- Selected-cover effectivity for the fixed packet comparison. -/
theorem packetComparison_isEquivalence :
    D.packetComparison.IsEquivalence :=
  D.cover.concreteCechRestriction_isEquivalence

/-! ## The two structural marked Fubini equivalences -/

/-- Global marked sections decompose into a selector section and one
arrowwise coherent global mark. -/
noncomputable def globalMarkedFubiniEquivalence :
    D.GlobalMarked ≌
      (globalSectionMarking D.marking).Elements :=
  globalSectionCategoryOfElementsEquivalence D.marking

/-- Concrete marked descent decomposes into selector descent and one
coherent descended mark. -/
noncomputable def descendedMarkedFubiniEquivalence :
    D.DescendedMarked ≌
      (concreteCechDescendedMarking (q := q) D.marking).Elements :=
  concreteCechCategoryOfElementsEquivalence
    (q := q) D.marking

/-- The inverse of global marked Fubini is the canonical assembly functor. -/
@[simp]
theorem globalMarkedFubiniEquivalence_inverse :
    D.globalMarkedFubiniEquivalence.inverse =
      assembleMarkedCartesianSection D.marking :=
  rfl

/-- The inverse of concrete marked Fubini is the canonical descent assembly
functor. -/
@[simp]
theorem descendedMarkedFubiniEquivalence_inverse :
    D.descendedMarkedFubiniEquivalence.inverse =
      assembleConcreteMarkedDescent (q := q) D.marking :=
  rfl

/-! ## Projection of the two Fubini inverses -/

/-- Objectwise comparison showing that global Fubini assembly lies over the
underlying global selector section. -/
def globalMarkedFubiniInverseProjectionComparison
    (marked :
      (globalSectionMarking D.marking).Elements) :
    ((D.globalMarkedFubiniEquivalence.inverse ⋙
        D.globalMarkedToSelector).obj marked) ⟶
      marked.fst where
  app b :=
    Iso.refl (marked.fst.obj b)
  naturality := by
    intro source target f
    have comparisonValue :
        (((D.globalMarkedToSelector).obj
          (D.globalMarkedFubiniEquivalence.inverse.obj
            marked)).comparison f).hom =
          ((D.globalMarkedFubiniEquivalence.inverse.obj
            marked).comparison f).hom.val :=
      forgetCategoryOfElementsCartesianSections_obj_comparison_hom
        D.marking
        (D.globalMarkedFubiniEquivalence.inverse.obj marked) f
    change
      (D.selectorTransport.transport f).map (𝟙 _) ≫
          (marked.fst.comparison f).hom =
        (((D.globalMarkedToSelector).obj
          (D.globalMarkedFubiniEquivalence.inverse.obj
            marked)).comparison f).hom ≫
          𝟙 _
    rw [comparisonValue]
    simp
    rfl

/-- Global Fubini assembly is canonically over the global selector
projection. -/
def globalMarkedFubiniInverseProjectionIso :
    D.globalMarkedFubiniEquivalence.inverse ⋙
        D.globalMarkedToSelector ≅
      CategoryOfElements.π
        (globalSectionMarking D.marking) :=
  NatIso.ofComponents
    (fun marked =>
      asIso
        (D.globalMarkedFubiniInverseProjectionComparison marked))
    (by
      intro source target η
      apply CartesianSectionGroupoid.Hom.ext
      intro b
      change
        (η.val.app b).hom ≫ 𝟙 _ =
          𝟙 _ ≫ (η.val.app b).hom
      simp)

/-! ## Canonical dependency and projection squares -/

/-- The marked-return projection square, stated using the canonical row
equivalences. -/
def markedReturnProjectionIso :
    D.markedReturnEquivalence.functor ⋙
        D.descendedMarkedToSelector ≅
      D.globalMarkedToSelector ⋙
        D.selectorReturnEquivalence.functor :=
  markedFiniteCechReturnProjectionIso D.marking D.cover

/-- The packet-return projection square, stated using the canonical row
equivalences. -/
def packetReturnProjectionIso :
    D.packetReturnEquivalence.functor ⋙
        D.descendedPacketToMarked ≅
      D.globalPacketToMarked ⋙
        D.markedReturnEquivalence.functor :=
  D.packetDependencySquare

/-- Concrete Fubini assembly is canonically over the descended selector
projection. -/
def descendedMarkedFubiniInverseProjectionIso :
    D.descendedMarkedFubiniEquivalence.inverse ⋙
        D.descendedMarkedToSelector ≅
      CategoryOfElements.π
        (concreteCechDescendedMarking (q := q) D.marking) :=
  concreteCechFubiniInverseProjectionIso D.marking

@[simp]
theorem globalMarkedFubiniInverseProjectionIso_hom_app
    (marked :
      (globalSectionMarking D.marking).Elements) :
    D.globalMarkedFubiniInverseProjectionIso.hom.app marked =
      D.globalMarkedFubiniInverseProjectionComparison marked :=
  rfl

@[simp]
theorem descendedMarkedFubiniInverseProjectionIso_hom_app
    (marked :
      (concreteCechDescendedMarking
        (q := q) D.marking).Elements) :
    D.descendedMarkedFubiniInverseProjectionIso.hom.app marked =
      assembleConcreteMarkedDescentProjectionComparison
        D.marking marked :=
  rfl

/-- The marked-return projection square is literally the canonical
dependency square already fixed by three-row formation. -/
@[simp]
theorem markedReturnProjectionIso_eq_dependencySquare :
    D.markedReturnProjectionIso =
      D.markedDependencySquare :=
  rfl

/-- The packet-return projection square is literally the canonical
dependency square already fixed by three-row formation. -/
@[simp]
theorem packetReturnProjectionIso_eq_dependencySquare :
    D.packetReturnProjectionIso =
      D.packetDependencySquare :=
  rfl

@[simp]
theorem markedReturnProjectionIso_hom_app
    (marked : D.GlobalMarked) :
    D.markedReturnProjectionIso.hom.app marked =
      D.markedToSelector.concreteCechRestrictionProjectionComparison
        q marked :=
  rfl

@[simp]
theorem packetReturnProjectionIso_hom_app
    (packet : D.GlobalPacket) :
    D.packetReturnProjectionIso.hom.app packet =
      D.packetToMarkedProjection.concreteCechRestrictionProjectionComparison
        q packet :=
  rfl

/-! ## Compatibility of selected marked return with both Fubini views -/

/-- The canonical functor from coherent global marks to coherent descended
marks obtained by global assembly, selected-cover marked return, and
concrete Fubini decomposition. -/
abbrev markedFubiniReturnFunctor :
    (globalSectionMarking D.marking).Elements ⥤
      (concreteCechDescendedMarking (q := q) D.marking).Elements :=
  directGlobalChoicesDescendedMarkReturn D.marking D.cover

/-- Exact factorization of marked return between the two Fubini
presentations. -/
@[simp]
theorem markedFubiniReturnFunctor_eq :
    D.markedFubiniReturnFunctor =
      (D.globalMarkedFubiniEquivalence.inverse ⋙
          D.markedReturnEquivalence.functor) ⋙
        D.descendedMarkedFubiniEquivalence.functor :=
  rfl

/-- The previously proved literal-then-concrete route comparison after the
target Fubini decomposition. -/
def markedFubiniReturnComparison :
    (globalChoicesConcreteCechEquivalence
          D.cover D.marking).functor ⋙
        D.descendedMarkedFubiniEquivalence.functor ≅
      D.markedFubiniReturnFunctor :=
  globalChoicesLiteralThenDescendedMarkComparison
    D.marking D.cover

/-!
## Exact boundary

The three row equivalences follow solely because `D.cover` is a selected
finite effective cover and the three transports are already formed.  The
packet projection square is categorical formation data, not a semantic
packet Beck--Chevalley or cross-law certificate.  No later ladder row or
readiness conclusion is present.
-/

end ThreeRowCoverFormation

end VerificationKernel.Mechanics.Descent

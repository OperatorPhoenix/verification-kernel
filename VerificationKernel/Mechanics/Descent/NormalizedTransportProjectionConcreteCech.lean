import VerificationKernel.Mechanics.Descent.NormalizedTransportProjectionCechFaces
import VerificationKernel.Mechanics.Descent.FiniteCechEffectiveDescent

/-!
# Normalized transport projections on concrete Čech descent

This module sends concrete Čech descent data through an authored normalized
transport projection over the same base and the same Čech cover functor.
The degree-zero cartesian section is mapped by the pulled-back projection,
and every overlap isomorphism is mapped by the corresponding fiber functor.

The overlap naturality proof retains the transport square of the normalized
projection.  The diagonal and triple equations are obtained by functoriality
from the corresponding source equations.  Thus the resulting functor uses
the same face, diagonal, and triple routes whose compatibility is established
by `NormalizedTransportProjectionCechFaces`.

Finally, canonical global restriction commutes with this descended projection
up to the canonical natural isomorphism.  The comparison is not stated as
definitional equality: mapping an identity overlap is propositionally equal
to, but need not be definitionally the same as, the target identity overlap.

No arbitrary restriction datum, descent effectivity, equivalence, packet
semantics, carrier-cover certification, capstone, or control result is
asserted here.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uS vS uT vT

namespace NormalizedTransportProjection

variable
  {U B : Type u}
  [Groupoid.{u} U] [Groupoid.{u} B]
variable
  {S : NormalizedGroupoidTransport.{u, u, uS, vS} B}
  {T : NormalizedGroupoidTransport.{u, u, uT, vT} B}
variable
  (P : NormalizedTransportProjection S T)
  (q : U ⥤ B)

/-! ## Projection of concrete descent objects -/

/-- The degree-zero section functor used by concrete Čech projection. -/
abbrev concreteDegreeZeroSectionProjection :
    ConcreteDegreeSection q S 0 ⥤ ConcreteDegreeSection q T 0 :=
  P.mapPullbackCartesianSections
    (ConcreteCechDegree.baseFunctor q 0)

set_option backward.isDefEq.respectTransparency false in
/-- Map one concrete Čech descent object through a normalized transport
projection. -/
def mapConcreteCechDescentObj
    (descent : ConcreteCechDescentGroupoid q S) :
    ConcreteCechDescentGroupoid q T where
  upstairs :=
    (P.concreteDegreeZeroSectionProjection q).obj descent.upstairs
  overlap x :=
    (P.fiberFunctor x.base).mapIso (descent.overlap x)
  overlap_naturality := by
    intro x y f
    dsimp only [
      concreteDegreeZeroSectionProjection,
      mapPullbackCartesianSections,
      mapCartesianSections,
      mapCartesianSectionObj
    ]
    simp only [
      Iso.trans_hom,
      Iso.symm_hom,
      Functor.mapIso_hom,
      ConcreteCechDegree.baseFunctor,
      pullback_fiberFunctor,
      pullback_transportApp
    ]
    rw [P.transportApp_inv_naturality_assoc f.base
      (descent.overlap y).hom]
    rw [← Functor.map_comp]
    rw [descent.overlap_naturality f]
    rw [Functor.map_comp]
    simp only [Category.assoc]
  diagonal_unit := by
    intro x
    change
      (P.fiberFunctor x.base).map
          (descent.overlap ((concreteDiagonal q).obj x)).hom =
        𝟙 _
    rw [descent.diagonal_unit x]
    exact (P.fiberFunctor x.base).map_id _
  triple_cocycle := by
    intro x
    change
      (P.fiberFunctor x.base).map
            (descent.overlap
              ((concreteTripleFace01 q).obj x)).hom ≫
          (P.fiberFunctor x.base).map
            (descent.overlap
              ((concreteTripleFace12 q).obj x)).hom =
        (P.fiberFunctor x.base).map
          (descent.overlap
            ((concreteTripleFace02 q).obj x)).hom
    rw [← (P.fiberFunctor x.base).map_comp]
    exact
      congrArg
        (fun k => (P.fiberFunctor x.base).map k)
        (descent.triple_cocycle x)

@[simp]
theorem mapConcreteCechDescentObj_upstairs
    (descent : ConcreteCechDescentGroupoid q S) :
    (P.mapConcreteCechDescentObj q descent).upstairs =
      (P.concreteDegreeZeroSectionProjection q).obj descent.upstairs :=
  rfl

@[simp]
theorem mapConcreteCechDescentObj_upstairs_obj
    (descent : ConcreteCechDescentGroupoid q S)
    (x : ConcreteDegreeZero q) :
    (P.mapConcreteCechDescentObj q descent).upstairs.obj x =
      (P.fiberFunctor x.base).obj (descent.upstairs.obj x) :=
  rfl

@[simp]
theorem mapConcreteCechDescentObj_overlap
    (descent : ConcreteCechDescentGroupoid q S)
    (x : ConcreteDegreeOne q) :
    (P.mapConcreteCechDescentObj q descent).overlap x =
      (P.fiberFunctor x.base).mapIso (descent.overlap x) :=
  rfl

@[simp]
theorem mapConcreteCechDescentObj_overlap_hom
    (descent : ConcreteCechDescentGroupoid q S)
    (x : ConcreteDegreeOne q) :
    ((P.mapConcreteCechDescentObj q descent).overlap x).hom =
      (P.fiberFunctor x.base).map (descent.overlap x).hom :=
  rfl

/-! ## Projection of concrete descent morphisms -/

/-- Map one compatible concrete descent modification. -/
def mapConcreteCechDescentHom
    {source target : ConcreteCechDescentGroupoid q S}
    (eta : source ⟶ target) :
    P.mapConcreteCechDescentObj q source ⟶
      P.mapConcreteCechDescentObj q target where
  upstairs :=
    (P.concreteDegreeZeroSectionProjection q).mapIso eta.upstairs
  overlap_compatibility := by
    intro x
    change
      (P.fiberFunctor x.base).map
            (eta.upstairs.hom.app
              ((concretePairLeft q).obj x)).hom ≫
          (P.fiberFunctor x.base).map
            (target.overlap x).hom =
        (P.fiberFunctor x.base).map
              (source.overlap x).hom ≫
        (P.fiberFunctor x.base).map
            (eta.upstairs.hom.app
              ((concretePairRight q).obj x)).hom
    rw [← (P.fiberFunctor x.base).map_comp]
    rw [← (P.fiberFunctor x.base).map_comp]
    exact
      congrArg
        (fun k => (P.fiberFunctor x.base).map k)
        (eta.overlap_compatibility x)

@[simp]
theorem mapConcreteCechDescentHom_upstairs_hom
    {source target : ConcreteCechDescentGroupoid q S}
    (eta : source ⟶ target) :
    (P.mapConcreteCechDescentHom q eta).upstairs.hom =
      (P.concreteDegreeZeroSectionProjection q).map
        eta.upstairs.hom :=
  rfl

@[simp]
theorem mapConcreteCechDescentHom_upstairs_hom_app
    {source target : ConcreteCechDescentGroupoid q S}
    (eta : source ⟶ target)
    (x : ConcreteDegreeZero q) :
    (((P.mapConcreteCechDescentHom q eta).upstairs.hom.app x).hom) =
      (P.fiberFunctor x.base).map
        ((eta.upstairs.hom.app x).hom) :=
  rfl

/-- The induced functor on concrete Čech descent groupoids. -/
def mapConcreteCechDescent :
    ConcreteCechDescentGroupoid q S ⥤
      ConcreteCechDescentGroupoid q T where
  obj := P.mapConcreteCechDescentObj q
  map := P.mapConcreteCechDescentHom q
  map_id descent := by
    apply ConcreteCechDescentGroupoid.Hom.ext
    change
      (P.concreteDegreeZeroSectionProjection q).map
          (Iso.refl descent.upstairs).hom =
        (Iso.refl
          ((P.concreteDegreeZeroSectionProjection q).obj
            descent.upstairs)).hom
    simp
  map_comp eta theta := by
    apply ConcreteCechDescentGroupoid.Hom.ext
    change
      (P.concreteDegreeZeroSectionProjection q).map
          (eta.upstairs ≪≫ theta.upstairs).hom =
        ((P.concreteDegreeZeroSectionProjection q).mapIso
            eta.upstairs ≪≫
          (P.concreteDegreeZeroSectionProjection q).mapIso
            theta.upstairs).hom
    simp

@[simp]
theorem mapConcreteCechDescent_obj
    (descent : ConcreteCechDescentGroupoid q S) :
    (P.mapConcreteCechDescent q).obj descent =
      P.mapConcreteCechDescentObj q descent :=
  rfl

@[simp]
theorem mapConcreteCechDescent_map
    {source target : ConcreteCechDescentGroupoid q S}
    (eta : source ⟶ target) :
    (P.mapConcreteCechDescent q).map eta =
      P.mapConcreteCechDescentHom q eta :=
  rfl

/-- Forgetting projected descent data to degree zero is exactly projection
of the original degree-zero section. -/
theorem mapConcreteCechDescent_comp_upstairs :
    P.mapConcreteCechDescent q ⋙
        ConcreteCechDescentGroupoid.upstairsFunctor =
      ConcreteCechDescentGroupoid.upstairsFunctor ⋙
        P.concreteDegreeZeroSectionProjection q :=
  rfl

/-! ## The shared-cover global restriction square -/

/-- Canonical comparison from restriction-then-descent-projection to
section-projection-then-restriction at one global section. -/
def concreteCechRestrictionProjectionComparison
    (sigma : CartesianSectionGroupoid S) :
    (concreteCechRestrictionFunctor (q := q) (E := S) ⋙
          P.mapConcreteCechDescent q).obj sigma ⟶
      (P.mapCartesianSections ⋙
          concreteCechRestrictionFunctor (q := q) (E := T)).obj sigma where
  upstairs := Iso.refl _
  overlap_compatibility := by
    intro x
    change
      𝟙 _ ≫ 𝟙 _ =
        (P.fiberFunctor x.base).map (𝟙 _) ≫ 𝟙 _
    simp

@[simp]
theorem concreteCechRestrictionProjectionComparison_upstairs
    (sigma : CartesianSectionGroupoid S) :
    (P.concreteCechRestrictionProjectionComparison q sigma).upstairs =
      Iso.refl _ :=
  rfl

/-- The canonical shared-`q` Beck--Chevalley comparison.  Its components are
invertible because concrete descent data form a groupoid. -/
def concreteCechRestrictionProjectionIso :
    concreteCechRestrictionFunctor (q := q) (E := S) ⋙
          P.mapConcreteCechDescent q ≅
      P.mapCartesianSections ⋙
        concreteCechRestrictionFunctor (q := q) (E := T) :=
  NatIso.ofComponents
    (fun sigma =>
      asIso
        (P.concreteCechRestrictionProjectionComparison q sigma))
    (by
      intro source target eta
      apply ConcreteCechDescentGroupoid.Hom.ext
      apply CartesianSectionGroupoid.Hom.ext
      intro x
      change
        ((P.mapConcreteCechDescentHom q
              (concreteCechRestrictionFunctor.map eta)).upstairs.hom.app
            x).hom ≫ 𝟙 _ =
          𝟙 _ ≫
            ((concreteCechRestrictionFunctor.map
                (P.mapCartesianSections.map eta)).upstairs.hom.app
              x).hom
      simp only [Category.comp_id, Category.id_comp]
      rfl)

@[simp]
theorem concreteCechRestrictionProjectionIso_hom_app
    (sigma : CartesianSectionGroupoid S) :
    (P.concreteCechRestrictionProjectionIso q).hom.app sigma =
      P.concreteCechRestrictionProjectionComparison q sigma :=
  rfl

end NormalizedTransportProjection

end VerificationKernel.Mechanics.Descent

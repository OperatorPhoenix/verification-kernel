import VerificationKernel.Mechanics.Descent.NormalizedTransportProjectionPullback
import VerificationKernel.Mechanics.Descent.CanonicalCechRestrictionFormation

/-!
# Normalized transport projections across canonical Čech faces

This file lifts a normalized strong transport projection through the
canonical low-degree Čech restriction package.  The construction retains
the literal pullback pseudofunctor cells on both sides: equality of the
augmentation triangle is eliminated only by
`canonicalSectionRestrictionOverOfEq`, while the projection itself is the
normalized pullback projection of
`NormalizedTransportProjectionPullback`.

No descent-effectivity, gluing, or marked-object decomposition theorem is
claimed here.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe uB vB uC vC uD vD uS vS uT vT u

namespace NormalizedTransportProjection

section CanonicalRestriction

variable
  {B : Type uB} [Category.{vB} B]
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]
variable
  {S : NormalizedGroupoidTransport.{uB, vB, uS, vS} B}
  {T : NormalizedGroupoidTransport.{uB, vB, uT, vT} B}
variable
  (P : NormalizedTransportProjection S T)

set_option backward.isDefEq.respectTransparency false in
/--
Canonical restriction along a strictly commuting augmentation triangle is
natural for normalized transport projections.

The proof eliminates the named target augmentation and then reduces to the
literal composite-restriction construction.  Thus the equality retains the
authored pullback unitors, compositors, and `transportIsoOfEq` cells rather
than replacing them by strict endpoints.
-/
theorem canonicalRestrictionFunctorOfEq_projection_naturality
    (sourceAugmentation : C ⥤ B)
    (targetAugmentation : D ⥤ B)
    (baseMap : D ⥤ C)
    (augmentation_eq :
      baseMap ⋙ sourceAugmentation = targetAugmentation) :
    canonicalRestrictionFunctorOfEq
          S sourceAugmentation targetAugmentation baseMap augmentation_eq ⋙
        (P.pullback targetAugmentation).mapCartesianSections =
      (P.pullback sourceAugmentation).mapCartesianSections ⋙
        canonicalRestrictionFunctorOfEq
          T sourceAugmentation targetAugmentation baseMap augmentation_eq := by
  subst targetAugmentation
  rfl

end CanonicalRestriction

section EqualityRouteCell

/-- Two exact projection squares paste to an exact projection square for
the corresponding two-step routes. -/
theorem comp_projection_naturality
    {AS BS CS AT BT CT : Type*}
    [Category AS] [Category BS] [Category CS]
    [Category AT] [Category BT] [Category CT]
    (sourceProjection : AS ⥤ AT)
    (middleProjection : BS ⥤ BT)
    (targetProjection : CS ⥤ CT)
    (firstS : AS ⥤ BS) (secondS : BS ⥤ CS)
    (firstT : AT ⥤ BT) (secondT : BT ⥤ CT)
    (firstSquare :
      firstS ⋙ middleProjection =
        sourceProjection ⋙ firstT)
    (secondSquare :
      secondS ⋙ targetProjection =
        middleProjection ⋙ secondT) :
    (firstS ⋙ secondS) ⋙ targetProjection =
      sourceProjection ⋙ (firstT ⋙ secondT) := by
  calc
    (firstS ⋙ secondS) ⋙ targetProjection =
        firstS ⋙ (secondS ⋙ targetProjection) := rfl
    _ = firstS ⋙ (middleProjection ⋙ secondT) :=
      congrArg (fun F => firstS ⋙ F) secondSquare
    _ = (firstS ⋙ middleProjection) ⋙ secondT := rfl
    _ = (sourceProjection ⋙ firstT) ⋙ secondT :=
      congrArg (fun F => F ⋙ secondT) firstSquare
    _ = sourceProjection ⋙ (firstT ⋙ secondT) := rfl

/--
An equality-authored route cell is automatically compatible with two
equality-authored projection squares.

This is the precise two-dimensional proof-irrelevance principle used below:
the outer route isomorphisms and both comparison squares are retained as
`eqToIso` cells, but there is only one resulting equality path around the
square.  The statement does not apply to an independently supplied natural
isomorphism.
-/
theorem eqToIso_route_projection_compatibility
    {AS CS AT CT : Type*}
    [Category AS] [Category CS] [Category AT] [Category CT]
    (sourceProjection : AS ⥤ AT)
    (targetProjection : CS ⥤ CT)
    {sourceRouteS targetRouteS : AS ⥤ CS}
    {sourceRouteT targetRouteT : AT ⥤ CT}
    (routeS : sourceRouteS = targetRouteS)
    (routeT : sourceRouteT = targetRouteT)
    (sourceSquare :
      sourceRouteS ⋙ targetProjection =
        sourceProjection ⋙ sourceRouteT)
    (targetSquare :
      targetRouteS ⋙ targetProjection =
        sourceProjection ⋙ targetRouteT) :
    (eqToIso sourceSquare).symm ≪≫
          Functor.isoWhiskerRight (eqToIso routeS) targetProjection ≪≫
        eqToIso targetSquare =
      Functor.isoWhiskerLeft sourceProjection (eqToIso routeT) := by
  subst targetRouteS
  subst targetRouteT
  apply Iso.ext
  simp

end EqualityRouteCell

section CechDegrees

variable
  {U B : Type u}
  [Groupoid.{u} U] [Groupoid.{u} B]
variable
  {S : NormalizedGroupoidTransport.{u, u, uS, vS} B}
  {T : NormalizedGroupoidTransport.{u, u, uT, vT} B}
variable
  (P : NormalizedTransportProjection S T)
  (q : U ⥤ B)

/-- The canonical normalized projection on Čech degree `n`. -/
def cechDegreeProjection (n : ℕ) :
    NormalizedTransportProjection
      (DegreeTransport q S n) (DegreeTransport q T n) :=
  P.pullback (degreeAugmentation q n)

/-- The functor on degree-`n` cartesian sections induced by the canonical
degree projection. -/
def cechDegreeSectionProjection (n : ℕ) :
    DegreeSection q S n ⥤ DegreeSection q T n :=
  P.mapPullbackCartesianSections (degreeAugmentation q n)

@[simp]
theorem cechDegreeProjection_mapCartesianSections
    (n : ℕ) :
    (P.cechDegreeProjection q n).mapCartesianSections =
      P.cechDegreeSectionProjection q n :=
  rfl

@[simp]
theorem cechDegreeProjection_fiberFunctor
    (n : ℕ) (x : cechDegree q n) :
    (P.cechDegreeProjection q n).fiberFunctor x =
      P.fiberFunctor ((degreeAugmentation q n).obj x) :=
  rfl

@[simp]
theorem cechDegreeProjection_transportIso
    (n : ℕ) {source target : cechDegree q n}
    (f : source ⟶ target) :
    (P.cechDegreeProjection q n).transportIso f =
      P.transportIso ((degreeAugmentation q n).map f) :=
  rfl

@[simp]
theorem cechDegreeSectionProjection_obj_obj
    (n : ℕ) (sigma : DegreeSection q S n)
    (x : cechDegree q n) :
    ((P.cechDegreeSectionProjection q n).obj sigma).obj x =
      (P.fiberFunctor ((degreeAugmentation q n).obj x)).obj
        (sigma.obj x) :=
  rfl

/-! ### Exact low-degree face squares -/

/-- The left pair face commutes exactly with the canonical degree
projections. -/
theorem canonicalPairLeft_projection_naturality :
    (canonicalPairLeftRestriction q S).functor ⋙
        P.cechDegreeSectionProjection q 1 =
      P.cechDegreeSectionProjection q 0 ⋙
        (canonicalPairLeftRestriction q T).functor :=
  P.canonicalRestrictionFunctorOfEq_projection_naturality
    (degreeAugmentation q 0)
    (degreeAugmentation q 1)
    (pairLeft q).toFunctor
    (pairLeft_comp_degreeAugmentation q)

/-- The right pair face commutes exactly with the canonical degree
projections. -/
theorem canonicalPairRight_projection_naturality :
    (canonicalPairRightRestriction q S).functor ⋙
        P.cechDegreeSectionProjection q 1 =
      P.cechDegreeSectionProjection q 0 ⋙
        (canonicalPairRightRestriction q T).functor :=
  P.canonicalRestrictionFunctorOfEq_projection_naturality
    (degreeAugmentation q 0)
    (degreeAugmentation q 1)
    (pairRight q).toFunctor
    (pairRight_comp_degreeAugmentation q)

/-- The diagonal degeneracy commutes exactly with the canonical degree
projections. -/
theorem canonicalDiagonal_projection_naturality :
    (canonicalDiagonalRestriction q S).functor ⋙
        P.cechDegreeSectionProjection q 0 =
      P.cechDegreeSectionProjection q 1 ⋙
        (canonicalDiagonalRestriction q T).functor :=
  P.canonicalRestrictionFunctorOfEq_projection_naturality
    (degreeAugmentation q 1)
    (degreeAugmentation q 0)
    (diagonal q).toFunctor
    (diagonal_comp_degreeAugmentation q)

/-- The `(1,2)` triple face commutes exactly with the canonical degree
projections. -/
theorem canonicalTripleFace12_projection_naturality :
    (canonicalTripleFace12Restriction q S).functor ⋙
        P.cechDegreeSectionProjection q 2 =
      P.cechDegreeSectionProjection q 1 ⋙
        (canonicalTripleFace12Restriction q T).functor :=
  P.canonicalRestrictionFunctorOfEq_projection_naturality
    (degreeAugmentation q 1)
    (degreeAugmentation q 2)
    (tripleFace12 q).toFunctor
    (tripleFace12_comp_degreeAugmentation q)

/-- The `(0,2)` triple face commutes exactly with the canonical degree
projections. -/
theorem canonicalTripleFace02_projection_naturality :
    (canonicalTripleFace02Restriction q S).functor ⋙
        P.cechDegreeSectionProjection q 2 =
      P.cechDegreeSectionProjection q 1 ⋙
        (canonicalTripleFace02Restriction q T).functor :=
  P.canonicalRestrictionFunctorOfEq_projection_naturality
    (degreeAugmentation q 1)
    (degreeAugmentation q 2)
    (tripleFace02 q).toFunctor
    (tripleFace02_comp_degreeAugmentation q)

/-- The `(0,1)` triple face commutes exactly with the canonical degree
projections. -/
theorem canonicalTripleFace01_projection_naturality :
    (canonicalTripleFace01Restriction q S).functor ⋙
        P.cechDegreeSectionProjection q 2 =
      P.cechDegreeSectionProjection q 1 ⋙
        (canonicalTripleFace01Restriction q T).functor :=
  P.canonicalRestrictionFunctorOfEq_projection_naturality
    (degreeAugmentation q 1)
    (degreeAugmentation q 2)
    (tripleFace01 q).toFunctor
    (tripleFace01_comp_degreeAugmentation q)

/-! ### The selected-cover global square -/

/-- The global-to-degree-zero restriction in the canonical selected-cover
package commutes exactly with the normalized projection. -/
theorem canonicalGlobal_projection_naturality
    (cover : SelectedFiniteEffectiveCover q) :
    (canonicalCechSectionRestrictionData cover S).globalRestriction.functor ⋙
        P.cechDegreeSectionProjection q 0 =
      P.mapCartesianSections ⋙
        (canonicalCechSectionRestrictionData cover T).globalRestriction.functor :=
  P.cartesianSectionRestriction_projection_naturality
    (degreeAugmentation q 0)

/-! ### Projection squares for the five route endpoints -/

/-- The identity route at any Čech degree commutes exactly with its degree
projection. -/
theorem identity_cechDegreeSectionProjection_naturality
    (n : ℕ) :
    𝟭 (DegreeSection q S n) ⋙
        P.cechDegreeSectionProjection q n =
      P.cechDegreeSectionProjection q n ⋙
        𝟭 (DegreeSection q T n) :=
  rfl

/-- Projection square for the left-pair/diagonal composite route. -/
theorem canonicalPairLeftDiagonal_projection_naturality :
    ((canonicalPairLeftRestriction q S).functor ⋙
        (canonicalDiagonalRestriction q S).functor) ⋙
          P.cechDegreeSectionProjection q 0 =
      P.cechDegreeSectionProjection q 0 ⋙
        ((canonicalPairLeftRestriction q T).functor ⋙
          (canonicalDiagonalRestriction q T).functor) :=
  comp_projection_naturality
    (P.cechDegreeSectionProjection q 0)
    (P.cechDegreeSectionProjection q 1)
    (P.cechDegreeSectionProjection q 0)
    (canonicalPairLeftRestriction q S).functor
    (canonicalDiagonalRestriction q S).functor
    (canonicalPairLeftRestriction q T).functor
    (canonicalDiagonalRestriction q T).functor
    (P.canonicalPairLeft_projection_naturality q)
    (P.canonicalDiagonal_projection_naturality q)

/-- Projection square for the right-pair/diagonal composite route. -/
theorem canonicalPairRightDiagonal_projection_naturality :
    ((canonicalPairRightRestriction q S).functor ⋙
        (canonicalDiagonalRestriction q S).functor) ⋙
          P.cechDegreeSectionProjection q 0 =
      P.cechDegreeSectionProjection q 0 ⋙
        ((canonicalPairRightRestriction q T).functor ⋙
          (canonicalDiagonalRestriction q T).functor) :=
  comp_projection_naturality
    (P.cechDegreeSectionProjection q 0)
    (P.cechDegreeSectionProjection q 1)
    (P.cechDegreeSectionProjection q 0)
    (canonicalPairRightRestriction q S).functor
    (canonicalDiagonalRestriction q S).functor
    (canonicalPairRightRestriction q T).functor
    (canonicalDiagonalRestriction q T).functor
    (P.canonicalPairRight_projection_naturality q)
    (P.canonicalDiagonal_projection_naturality q)

/-- Projection square for the left-pair/`(0,2)` triple-face route. -/
theorem canonicalPairLeftTripleFace02_projection_naturality :
    ((canonicalPairLeftRestriction q S).functor ⋙
        (canonicalTripleFace02Restriction q S).functor) ⋙
          P.cechDegreeSectionProjection q 2 =
      P.cechDegreeSectionProjection q 0 ⋙
        ((canonicalPairLeftRestriction q T).functor ⋙
          (canonicalTripleFace02Restriction q T).functor) :=
  comp_projection_naturality
    (P.cechDegreeSectionProjection q 0)
    (P.cechDegreeSectionProjection q 1)
    (P.cechDegreeSectionProjection q 2)
    (canonicalPairLeftRestriction q S).functor
    (canonicalTripleFace02Restriction q S).functor
    (canonicalPairLeftRestriction q T).functor
    (canonicalTripleFace02Restriction q T).functor
    (P.canonicalPairLeft_projection_naturality q)
    (P.canonicalTripleFace02_projection_naturality q)

/-- Projection square for the left-pair/`(0,1)` triple-face route. -/
theorem canonicalPairLeftTripleFace01_projection_naturality :
    ((canonicalPairLeftRestriction q S).functor ⋙
        (canonicalTripleFace01Restriction q S).functor) ⋙
          P.cechDegreeSectionProjection q 2 =
      P.cechDegreeSectionProjection q 0 ⋙
        ((canonicalPairLeftRestriction q T).functor ⋙
          (canonicalTripleFace01Restriction q T).functor) :=
  comp_projection_naturality
    (P.cechDegreeSectionProjection q 0)
    (P.cechDegreeSectionProjection q 1)
    (P.cechDegreeSectionProjection q 2)
    (canonicalPairLeftRestriction q S).functor
    (canonicalTripleFace01Restriction q S).functor
    (canonicalPairLeftRestriction q T).functor
    (canonicalTripleFace01Restriction q T).functor
    (P.canonicalPairLeft_projection_naturality q)
    (P.canonicalTripleFace01_projection_naturality q)

/-- Projection square for the right-pair/`(0,1)` triple-face route. -/
theorem canonicalPairRightTripleFace01_projection_naturality :
    ((canonicalPairRightRestriction q S).functor ⋙
        (canonicalTripleFace01Restriction q S).functor) ⋙
          P.cechDegreeSectionProjection q 2 =
      P.cechDegreeSectionProjection q 0 ⋙
        ((canonicalPairRightRestriction q T).functor ⋙
          (canonicalTripleFace01Restriction q T).functor) :=
  comp_projection_naturality
    (P.cechDegreeSectionProjection q 0)
    (P.cechDegreeSectionProjection q 1)
    (P.cechDegreeSectionProjection q 2)
    (canonicalPairRightRestriction q S).functor
    (canonicalTripleFace01Restriction q S).functor
    (canonicalPairRightRestriction q T).functor
    (canonicalTripleFace01Restriction q T).functor
    (P.canonicalPairRight_projection_naturality q)
    (P.canonicalTripleFace01_projection_naturality q)

/-- Projection square for the left-pair/`(1,2)` triple-face route. -/
theorem canonicalPairLeftTripleFace12_projection_naturality :
    ((canonicalPairLeftRestriction q S).functor ⋙
        (canonicalTripleFace12Restriction q S).functor) ⋙
          P.cechDegreeSectionProjection q 2 =
      P.cechDegreeSectionProjection q 0 ⋙
        ((canonicalPairLeftRestriction q T).functor ⋙
          (canonicalTripleFace12Restriction q T).functor) :=
  comp_projection_naturality
    (P.cechDegreeSectionProjection q 0)
    (P.cechDegreeSectionProjection q 1)
    (P.cechDegreeSectionProjection q 2)
    (canonicalPairLeftRestriction q S).functor
    (canonicalTripleFace12Restriction q S).functor
    (canonicalPairLeftRestriction q T).functor
    (canonicalTripleFace12Restriction q T).functor
    (P.canonicalPairLeft_projection_naturality q)
    (P.canonicalTripleFace12_projection_naturality q)

/-- Projection square for the right-pair/`(1,2)` triple-face route. -/
theorem canonicalPairRightTripleFace12_projection_naturality :
    ((canonicalPairRightRestriction q S).functor ⋙
        (canonicalTripleFace12Restriction q S).functor) ⋙
          P.cechDegreeSectionProjection q 2 =
      P.cechDegreeSectionProjection q 0 ⋙
        ((canonicalPairRightRestriction q T).functor ⋙
          (canonicalTripleFace12Restriction q T).functor) :=
  comp_projection_naturality
    (P.cechDegreeSectionProjection q 0)
    (P.cechDegreeSectionProjection q 1)
    (P.cechDegreeSectionProjection q 2)
    (canonicalPairRightRestriction q S).functor
    (canonicalTripleFace12Restriction q S).functor
    (canonicalPairRightRestriction q T).functor
    (canonicalTripleFace12Restriction q T).functor
    (P.canonicalPairRight_projection_naturality q)
    (P.canonicalTripleFace12_projection_naturality q)

/-- Projection square for the right-pair/`(0,2)` triple-face route. -/
theorem canonicalPairRightTripleFace02_projection_naturality :
    ((canonicalPairRightRestriction q S).functor ⋙
        (canonicalTripleFace02Restriction q S).functor) ⋙
          P.cechDegreeSectionProjection q 2 =
      P.cechDegreeSectionProjection q 0 ⋙
        ((canonicalPairRightRestriction q T).functor ⋙
          (canonicalTripleFace02Restriction q T).functor) :=
  comp_projection_naturality
    (P.cechDegreeSectionProjection q 0)
    (P.cechDegreeSectionProjection q 1)
    (P.cechDegreeSectionProjection q 2)
    (canonicalPairRightRestriction q S).functor
    (canonicalTripleFace02Restriction q S).functor
    (canonicalPairRightRestriction q T).functor
    (canonicalTripleFace02Restriction q T).functor
    (P.canonicalPairRight_projection_naturality q)
    (P.canonicalTripleFace02_projection_naturality q)

/-! ### Compatibility with the two canonical diagonal unitors -/

/-- The authored canonical left diagonal unitor is preserved by the
normalized degree projections, including its equality-transport cell. -/
theorem canonicalPairLeftDiagonalUnitor_projection_compatibility :
    (eqToIso
          (P.canonicalPairLeftDiagonal_projection_naturality q)).symm ≪≫
          Functor.isoWhiskerRight
            (canonicalPairLeftDiagonalUnitor q S)
            (P.cechDegreeSectionProjection q 0) ≪≫
        eqToIso
          (P.identity_cechDegreeSectionProjection_naturality q 0) =
      Functor.isoWhiskerLeft
        (P.cechDegreeSectionProjection q 0)
        (canonicalPairLeftDiagonalUnitor q T) := by
  simpa [canonicalPairLeftDiagonalUnitor] using
    eqToIso_route_projection_compatibility
      (P.cechDegreeSectionProjection q 0)
      (P.cechDegreeSectionProjection q 0)
      (canonicalPairLeft_comp_diagonal_functor_eq q S)
      (canonicalPairLeft_comp_diagonal_functor_eq q T)
      (P.canonicalPairLeftDiagonal_projection_naturality q)
      (P.identity_cechDegreeSectionProjection_naturality q 0)

/-- The authored canonical right diagonal unitor is preserved by the
normalized degree projections, including its equality-transport cell. -/
theorem canonicalPairRightDiagonalUnitor_projection_compatibility :
    (eqToIso
          (P.canonicalPairRightDiagonal_projection_naturality q)).symm ≪≫
          Functor.isoWhiskerRight
            (canonicalPairRightDiagonalUnitor q S)
            (P.cechDegreeSectionProjection q 0) ≪≫
        eqToIso
          (P.identity_cechDegreeSectionProjection_naturality q 0) =
      Functor.isoWhiskerLeft
        (P.cechDegreeSectionProjection q 0)
        (canonicalPairRightDiagonalUnitor q T) := by
  simpa [canonicalPairRightDiagonalUnitor] using
    eqToIso_route_projection_compatibility
      (P.cechDegreeSectionProjection q 0)
      (P.cechDegreeSectionProjection q 0)
      (canonicalPairRight_comp_diagonal_functor_eq q S)
      (canonicalPairRight_comp_diagonal_functor_eq q T)
      (P.canonicalPairRightDiagonal_projection_naturality q)
      (P.identity_cechDegreeSectionProjection_naturality q 0)

/-! ### Compatibility with the three canonical triple compositors -/

/-- The authored source-vertex triple compositor is preserved by the
normalized degree projections. -/
theorem canonicalTripleSourceCompositor_projection_compatibility :
    (eqToIso
          (P.canonicalPairLeftTripleFace02_projection_naturality q)).symm ≪≫
          Functor.isoWhiskerRight
            (canonicalTripleSourceCompositor q S)
            (P.cechDegreeSectionProjection q 2) ≪≫
        eqToIso
          (P.canonicalPairLeftTripleFace01_projection_naturality q) =
      Functor.isoWhiskerLeft
        (P.cechDegreeSectionProjection q 0)
        (canonicalTripleSourceCompositor q T) := by
  simpa [canonicalTripleSourceCompositor] using
    eqToIso_route_projection_compatibility
      (P.cechDegreeSectionProjection q 0)
      (P.cechDegreeSectionProjection q 2)
      (canonicalTriple_source_functor_eq q S)
      (canonicalTriple_source_functor_eq q T)
      (P.canonicalPairLeftTripleFace02_projection_naturality q)
      (P.canonicalPairLeftTripleFace01_projection_naturality q)

/-- The authored middle-vertex triple compositor is preserved by the
normalized degree projections. -/
theorem canonicalTripleMiddleCompositor_projection_compatibility :
    (eqToIso
          (P.canonicalPairRightTripleFace01_projection_naturality q)).symm ≪≫
          Functor.isoWhiskerRight
            (canonicalTripleMiddleCompositor q S)
            (P.cechDegreeSectionProjection q 2) ≪≫
        eqToIso
          (P.canonicalPairLeftTripleFace12_projection_naturality q) =
      Functor.isoWhiskerLeft
        (P.cechDegreeSectionProjection q 0)
        (canonicalTripleMiddleCompositor q T) := by
  simpa [canonicalTripleMiddleCompositor] using
    eqToIso_route_projection_compatibility
      (P.cechDegreeSectionProjection q 0)
      (P.cechDegreeSectionProjection q 2)
      (canonicalTriple_middle_functor_eq q S)
      (canonicalTriple_middle_functor_eq q T)
      (P.canonicalPairRightTripleFace01_projection_naturality q)
      (P.canonicalPairLeftTripleFace12_projection_naturality q)

/-- The authored target-vertex triple compositor is preserved by the
normalized degree projections. -/
theorem canonicalTripleTargetCompositor_projection_compatibility :
    (eqToIso
          (P.canonicalPairRightTripleFace12_projection_naturality q)).symm ≪≫
          Functor.isoWhiskerRight
            (canonicalTripleTargetCompositor q S)
            (P.cechDegreeSectionProjection q 2) ≪≫
        eqToIso
          (P.canonicalPairRightTripleFace02_projection_naturality q) =
      Functor.isoWhiskerLeft
        (P.cechDegreeSectionProjection q 0)
        (canonicalTripleTargetCompositor q T) := by
  simpa [canonicalTripleTargetCompositor] using
    eqToIso_route_projection_compatibility
      (P.cechDegreeSectionProjection q 0)
      (P.cechDegreeSectionProjection q 2)
      (canonicalTriple_target_functor_eq q S)
      (canonicalTriple_target_functor_eq q T)
      (P.canonicalPairRightTripleFace12_projection_naturality q)
      (P.canonicalPairRightTripleFace02_projection_naturality q)

end CechDegrees

end NormalizedTransportProjection

end VerificationKernel.Mechanics.Descent

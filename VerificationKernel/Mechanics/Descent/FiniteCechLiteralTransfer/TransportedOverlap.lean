import VerificationKernel.Mechanics.Descent.FiniteCechLiteralTransfer.DegreeSectionEquivalences

noncomputable section

open CategoryTheory CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uF vF

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B] {q : U ⥤ B}

/-! ## Transported overlap and its three route evaluations -/

/-- The literal overlap transported to an isomorphism between the two
concrete degree-one restrictions.  The endpoint conjugations are forced
by the two pair-face squares above. -/
def literalToConcreteOverlapSection
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E)) :
    (concretePairLeftSectionRestriction q E).obj
          ((literalToConcreteDegreeRestriction q E 0).obj
            descent.upstairs) ≅
      (concretePairRightSectionRestriction q E).obj
          ((literalToConcreteDegreeRestriction q E 0).obj
            descent.upstairs) :=
  ((eqToIso (literalToConcrete_pairLeft q E)).app
      descent.upstairs) ≪≫
    (literalToConcreteDegreeRestriction q E 1).mapIso
      descent.overlap ≪≫
    ((eqToIso (literalToConcrete_pairRight q E)).app
      descent.upstairs).symm

/-- The transported overlap at one explicit common-base pair. -/
def literalToConcreteOverlap
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E))
    (x : ConcreteDegreeOne q) :
    ((literalToConcreteDegreeRestriction q E 0).obj
        descent.upstairs).obj ((concretePairLeft q).obj x) ≅
      ((literalToConcreteDegreeRestriction q E 0).obj
        descent.upstairs).obj ((concretePairRight q).obj x) :=
  (literalToConcreteOverlapSection cover E descent).hom.app x

set_option backward.isDefEq.respectTransparency false in
private theorem literalToConcreteOverlapSection_face
    (cover : SelectedFiniteEffectiveCover q) (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent : CechDescentGroupoid (canonicalCechSectionRestrictionData cover E))
    {targetDeg : ℕ}
    (concreteFace : ConcreteDegreeSection q E 1 ⥤ ConcreteDegreeSection q E targetDeg)
    (literalFace : DegreeSection q E 1 ⥤ DegreeSection q E targetDeg)
    (faceSquare :
      literalToConcreteDegreeRestriction q E 1 ⋙ concreteFace =
        literalFace ⋙ literalToConcreteDegreeRestriction q E targetDeg) :
    concreteFace.map (literalToConcreteOverlapSection cover E descent).hom =
      concreteFace.map (((eqToIso (literalToConcrete_pairLeft q E)).app descent.upstairs).hom) ≫
        ((eqToIso faceSquare).app
          ((canonicalPairLeftRestriction q E).functor.obj descent.upstairs)).hom ≫
        (literalToConcreteDegreeRestriction q E targetDeg).map
          (literalFace.map descent.overlap.hom) ≫
        ((eqToIso faceSquare).app
          ((canonicalPairRightRestriction q E).functor.obj descent.upstairs)).inv ≫
        concreteFace.map (((eqToIso (literalToConcrete_pairRight q E)).app descent.upstairs).inv) := by
  unfold literalToConcreteOverlapSection
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp]
  have hnat :
      concreteFace.map ((literalToConcreteDegreeRestriction q E 1).map descent.overlap.hom) ≫
          ((eqToIso faceSquare).app
            ((canonicalPairRightRestriction q E).functor.obj descent.upstairs)).hom =
        ((eqToIso faceSquare).app
          ((canonicalPairLeftRestriction q E).functor.obj descent.upstairs)).hom ≫
          (literalToConcreteDegreeRestriction q E targetDeg).map
            (literalFace.map descent.overlap.hom) :=
    (eqToIso faceSquare).hom.naturality descent.overlap.hom
  have hmid : concreteFace.map ((literalToConcreteDegreeRestriction q E 1).map descent.overlap.hom) =
      ((eqToIso faceSquare).app
        ((canonicalPairLeftRestriction q E).functor.obj descent.upstairs)).hom ≫
        (literalToConcreteDegreeRestriction q E targetDeg).map (literalFace.map descent.overlap.hom) ≫
        ((eqToIso faceSquare).app
          ((canonicalPairRightRestriction q E).functor.obj descent.upstairs)).inv := by
    rw [← Category.assoc, ← hnat]; simp
  simp only [hmid, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the transported overlap along any concrete triple face exposes the matching
literal face between the forced endpoint conjugations. -/
theorem literalToConcreteOverlapSection_tripleFace
    (cover : SelectedFiniteEffectiveCover q) (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent : CechDescentGroupoid (canonicalCechSectionRestrictionData cover E))
    (concreteFace : ConcreteDegreeSection q E 1 ⥤ ConcreteDegreeSection q E 2)
    (literalFace : DegreeSection q E 1 ⥤ DegreeSection q E 2)
    (faceSquare :
      literalToConcreteDegreeRestriction q E 1 ⋙ concreteFace =
        literalFace ⋙ literalToConcreteDegreeRestriction q E 2) :
    concreteFace.map (literalToConcreteOverlapSection cover E descent).hom =
      concreteFace.map (((eqToIso (literalToConcrete_pairLeft q E)).app descent.upstairs).hom) ≫
        ((eqToIso faceSquare).app
          ((canonicalPairLeftRestriction q E).functor.obj descent.upstairs)).hom ≫
        (literalToConcreteDegreeRestriction q E 2).map (literalFace.map descent.overlap.hom) ≫
        ((eqToIso faceSquare).app
          ((canonicalPairRightRestriction q E).functor.obj descent.upstairs)).inv ≫
        concreteFace.map (((eqToIso (literalToConcrete_pairRight q E)).app descent.upstairs).inv) :=
  literalToConcreteOverlapSection_face cover E descent concreteFace literalFace faceSquare

/-- The forced comparison from the concrete source endpoint of a triple
route to the translated literal source endpoint. -/
def literalToConcreteTripleLeftEndpoint
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E)) :
    (concreteTripleFace02SectionRestriction q E).obj
        ((concretePairLeftSectionRestriction q E).obj
          ((literalToConcreteDegreeRestriction q E 0).obj
            descent.upstairs)) ≅
      (literalToConcreteDegreeRestriction q E 2).obj
        ((canonicalTripleFace02Restriction q E).functor.obj
          ((canonicalPairLeftRestriction q E).functor.obj
            descent.upstairs)) :=
  (concreteTripleFace02SectionRestriction q E).mapIso
      ((eqToIso (literalToConcrete_pairLeft q E)).app
        descent.upstairs) ≪≫
    (eqToIso (literalToConcrete_tripleFace02 q E)).app
      ((canonicalPairLeftRestriction q E).functor.obj
        descent.upstairs)

/-- The forced comparison from the concrete target endpoint of a triple
route to the translated literal target endpoint. -/
def literalToConcreteTripleRightEndpoint
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E)) :
    (concreteTripleFace02SectionRestriction q E).obj
        ((concretePairRightSectionRestriction q E).obj
          ((literalToConcreteDegreeRestriction q E 0).obj
            descent.upstairs)) ≅
      (literalToConcreteDegreeRestriction q E 2).obj
        ((canonicalTripleFace02Restriction q E).functor.obj
          ((canonicalPairRightRestriction q E).functor.obj
            descent.upstairs)) :=
  (concreteTripleFace02SectionRestriction q E).mapIso
      ((eqToIso (literalToConcrete_pairRight q E)).app
        descent.upstairs) ≪≫
    (eqToIso (literalToConcrete_tripleFace02 q E)).app
      ((canonicalPairRightRestriction q E).functor.obj
        descent.upstairs)

set_option backward.isDefEq.respectTransparency false in
/-- The direct concrete `(0,2)` overlap route is the translated literal
direct route between the shared forced endpoints. -/
theorem literalToConcreteOverlapSection_tripleDirect
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E)) :
    (concreteTripleFace02SectionRestriction q E).map
        (literalToConcreteOverlapSection cover E descent).hom =
      (literalToConcreteTripleLeftEndpoint
          cover E descent).hom ≫
        (literalToConcreteDegreeRestriction q E 2).map
          ((canonicalCechSectionRestrictionData cover E).tripleDirectPath
            descent.upstairs descent.overlap) ≫
        (literalToConcreteTripleRightEndpoint
          cover E descent).inv := by
  rw [literalToConcreteOverlapSection_tripleFace
    cover E descent
    (concreteTripleFace02SectionRestriction q E)
    (canonicalTripleFace02Restriction q E).functor
    (literalToConcrete_tripleFace02 q E)]
  simp [
    literalToConcreteTripleLeftEndpoint,
    literalToConcreteTripleRightEndpoint,
    CechSectionRestrictionData.tripleDirectPath,
    canonicalCechSectionRestrictionData,
    Iso.trans_hom,
    Iso.trans_inv
  ]

set_option backward.isDefEq.respectTransparency false in
/-- Component form of the translated direct triple route. -/
theorem literalToConcreteOverlap_tripleDirect
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E))
    (x : ConcreteDegreeTwo q) :
    (literalToConcreteOverlap cover E descent
      ((concreteTripleFace02 q).obj x)).hom =
      (((literalToConcreteTripleLeftEndpoint
          cover E descent).hom ≫
        (literalToConcreteDegreeRestriction q E 2).map
          ((canonicalCechSectionRestrictionData cover E).tripleDirectPath
            descent.upstairs descent.overlap) ≫
        (literalToConcreteTripleRightEndpoint
          cover E descent).inv).app x).hom := by
  change
    ((((concreteTripleFace02SectionRestriction q E).map
      (literalToConcreteOverlapSection cover E descent).hom).app x).hom) =
      _
  rw [literalToConcreteOverlapSection_tripleDirect
    cover E descent]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two-arrow concrete triple route is the translated compositor-
normalized literal route between the same forced endpoints as the direct
route. -/
theorem literalToConcreteOverlapSection_tripleComposite
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E)) :
    (concreteTripleFace01SectionRestriction q E).map
          (literalToConcreteOverlapSection cover E descent).hom ≫
        (concreteTripleFace12SectionRestriction q E).map
          (literalToConcreteOverlapSection cover E descent).hom =
      (literalToConcreteTripleLeftEndpoint
          cover E descent).hom ≫
        (literalToConcreteDegreeRestriction q E 2).map
          ((canonicalCechSectionRestrictionData cover E).tripleCompositePath
            descent.upstairs descent.overlap) ≫
        (literalToConcreteTripleRightEndpoint
          cover E descent).inv := by
  rw [
    literalToConcreteOverlapSection_tripleFace
      cover E descent
      (concreteTripleFace01SectionRestriction q E)
      (canonicalTripleFace01Restriction q E).functor
      (literalToConcrete_tripleFace01 q E),
    literalToConcreteOverlapSection_tripleFace
      cover E descent
      (concreteTripleFace12SectionRestriction q E)
      (canonicalTripleFace12Restriction q E).functor
      (literalToConcrete_tripleFace12 q E)
  ]
  simp [
    literalToConcreteTripleLeftEndpoint,
    literalToConcreteTripleRightEndpoint,
    CechSectionRestrictionData.tripleCompositePath,
    canonicalCechSectionRestrictionData,
    canonicalTripleSourceCompositor,
    canonicalTripleMiddleCompositor,
    canonicalTripleTargetCompositor,
    Functor.map_comp,
    eqToHom_map,
    eqToHom_trans,
    Category.assoc
  ]

set_option backward.isDefEq.respectTransparency false in
/-- Component form of the translated two-arrow triple route. -/
theorem literalToConcreteOverlap_tripleComposite
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E))
    (x : ConcreteDegreeTwo q) :
    (literalToConcreteOverlap cover E descent
        ((concreteTripleFace01 q).obj x)).hom ≫
      (literalToConcreteOverlap cover E descent
        ((concreteTripleFace12 q).obj x)).hom =
      (((literalToConcreteTripleLeftEndpoint
          cover E descent).hom ≫
        (literalToConcreteDegreeRestriction q E 2).map
          ((canonicalCechSectionRestrictionData cover E).tripleCompositePath
            descent.upstairs descent.overlap) ≫
        (literalToConcreteTripleRightEndpoint
          cover E descent).inv).app x).hom := by
  change
    (((concreteTripleFace01SectionRestriction q E).map
          (literalToConcreteOverlapSection cover E descent).hom ≫
        (concreteTripleFace12SectionRestriction q E).map
          (literalToConcreteOverlapSection cover E descent).hom).app x).hom =
      _
  rw [literalToConcreteOverlapSection_tripleComposite
    cover E descent]

set_option backward.isDefEq.respectTransparency false in
/-- The transported overlap satisfies the concrete triple cocycle because
both concrete routes translate through the same endpoint comparisons. -/
theorem literalToConcreteOverlapSection_triple_cocycle
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E)) :
    (concreteTripleFace01SectionRestriction q E).map
          (literalToConcreteOverlapSection cover E descent).hom ≫
        (concreteTripleFace12SectionRestriction q E).map
          (literalToConcreteOverlapSection cover E descent).hom =
      (concreteTripleFace02SectionRestriction q E).map
        (literalToConcreteOverlapSection cover E descent).hom := by
  rw [
    literalToConcreteOverlapSection_tripleComposite
      cover E descent,
    literalToConcreteOverlapSection_tripleDirect
      cover E descent,
    descent.triple_cocycle
  ]

set_option backward.isDefEq.respectTransparency false in
/-- Component form of the transported concrete triple cocycle. -/
theorem literalToConcreteOverlap_triple_cocycle
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E))
    (x : ConcreteDegreeTwo q) :
    (literalToConcreteOverlap cover E descent
        ((concreteTripleFace01 q).obj x)).hom ≫
      (literalToConcreteOverlap cover E descent
        ((concreteTripleFace12 q).obj x)).hom =
      (literalToConcreteOverlap cover E descent
        ((concreteTripleFace02 q).obj x)).hom := by
  have cocycleAt :=
    congrArg
      (fun k => (k.app x).hom)
      (literalToConcreteOverlapSection_triple_cocycle
        cover E descent)
  exact cocycleAt

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the transported overlap to the concrete diagonal exposes the literal diagonal
restriction between the two forced endpoint conjugations. -/
theorem literalToConcreteOverlapSection_diagonal
    (cover : SelectedFiniteEffectiveCover q) (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent : CechDescentGroupoid (canonicalCechSectionRestrictionData cover E)) :
    (concreteDiagonalSectionRestriction q E).map
        (literalToConcreteOverlapSection cover E descent).hom =
      (concreteDiagonalSectionRestriction q E).map
          (((eqToIso (literalToConcrete_pairLeft q E)).app descent.upstairs).hom) ≫
        ((eqToIso (literalToConcrete_diagonal q E)).app
          ((canonicalPairLeftRestriction q E).functor.obj descent.upstairs)).hom ≫
        (literalToConcreteDegreeRestriction q E 0).map
          ((canonicalDiagonalRestriction q E).functor.map descent.overlap.hom) ≫
        ((eqToIso (literalToConcrete_diagonal q E)).app
          ((canonicalPairRightRestriction q E).functor.obj descent.upstairs)).inv ≫
        (concreteDiagonalSectionRestriction q E).map
          (((eqToIso (literalToConcrete_pairRight q E)).app descent.upstairs).inv) :=
  literalToConcreteOverlapSection_face cover E descent
    (concreteDiagonalSectionRestriction q E) (canonicalDiagonalRestriction q E).functor
    (literalToConcrete_diagonal q E)

set_option backward.isDefEq.respectTransparency false in
/-- The complete concrete diagonal route is the translated literal
diagonal path, conjugated only by its forced endpoint equalities. -/
theorem literalToConcreteOverlapSection_diagonal_route
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E)) :
    (concreteDiagonalSectionRestriction q E).map
        (literalToConcreteOverlapSection cover E descent).hom =
      ((eqToIso (literalToConcrete_pairLeft_diagonal q E)).app
          descent.upstairs).hom ≫
        (literalToConcreteDegreeRestriction q E 0).map
          ((canonicalCechSectionRestrictionData cover E).diagonalPath
            descent.upstairs descent.overlap) ≫
        ((eqToIso (literalToConcrete_pairRight_diagonal q E)).app
          descent.upstairs).inv := by
  rw [literalToConcreteOverlapSection_diagonal cover E descent]
  simp [
    CechSectionRestrictionData.diagonalPath,
    canonicalCechSectionRestrictionData,
    canonicalPairLeftDiagonalUnitor,
    canonicalPairRightDiagonalUnitor,
    Functor.map_comp,
    eqToHom_map,
    eqToHom_trans
  ]

set_option backward.isDefEq.respectTransparency false in
/-- The transported overlap restricted to the concrete diagonal is the
identity modification. -/
theorem literalToConcreteOverlapSection_diagonal_unit
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E)) :
    (concreteDiagonalSectionRestriction q E).map
        (literalToConcreteOverlapSection cover E descent).hom =
      𝟙 ((concreteDiagonalSectionRestriction q E).obj
        ((concretePairLeftSectionRestriction q E).obj
          ((literalToConcreteDegreeRestriction q E 0).obj
            descent.upstairs))) := by
  rw [literalToConcreteOverlapSection_diagonal_route
    cover E descent]
  have mappedUnit :
      (literalToConcreteDegreeRestriction q E 0).map
          ((canonicalCechSectionRestrictionData cover E).diagonalPath
            descent.upstairs descent.overlap) =
        𝟙 ((literalToConcreteDegreeRestriction q E 0).obj
          descent.upstairs) := by
    rw [descent.diagonal_unit]
    exact (literalToConcreteDegreeRestriction q E 0).map_id
      descent.upstairs
  rw [mappedUnit]
  simp [eqToHom_trans]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The component form of transported diagonal normalization. -/
theorem literalToConcreteOverlap_diagonal
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (descent :
      CechDescentGroupoid
        (canonicalCechSectionRestrictionData cover E))
    (x : ConcreteDegreeZero q) :
    (literalToConcreteOverlap cover E descent
      ((concreteDiagonal q).obj x)).hom =
      𝟙 _ := by
  have unitAt :=
    congrArg
      (fun k => (k.app x).hom)
      (literalToConcreteOverlapSection_diagonal_unit
        cover E descent)
  rw [concreteDiagonalSectionRestriction_map_app] at unitAt
  change
    (literalToConcreteOverlap cover E descent
      ((concreteDiagonal q).obj x)).hom = 𝟙 _ at unitAt
  exact unitAt

end VerificationKernel.Mechanics.Descent

end

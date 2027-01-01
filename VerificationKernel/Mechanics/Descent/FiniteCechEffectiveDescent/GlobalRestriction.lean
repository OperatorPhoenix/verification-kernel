import VerificationKernel.Mechanics.Descent.FiniteCechEffectiveDescent.ConcreteDescentGroupoid

/-!
# Canonical global-to-Čech restriction

Defines canonical restriction from global cartesian sections to `ConcreteCechDescentGroupoid`
(`concreteCechRestrictionFunctor`), the forgetful functor on literal `CechDescentGroupoid`, the
forced ambient overlap component (`canonicalGlobalOverlapComponent`), and
`CanonicalCechRestrictionData`.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uF vF

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B]
  {q : U ⥤ B} {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}

/-- The concrete descent object obtained from one global cartesian section (canonical overlap is
`Iso.refl` since both pair projections share the literal common base). -/
def concreteCechRestrictionObject (sigma : CartesianSectionGroupoid E) :
    ConcreteCechDescentGroupoid q E where
  upstairs := (cartesianSectionRestriction E (ConcreteCechDegree.baseFunctor q 0)).obj sigma
  overlap := fun _ => Iso.refl _
  overlap_naturality f := by
    change (E.transport f.base).map (𝟙 _) ≫ (sigma.comparison f.base).hom =
      (sigma.comparison f.base).hom ≫ 𝟙 _
    simp
  diagonal_unit _ := rfl
  triple_cocycle x := by change (𝟙 (sigma.obj x.base)) ≫ 𝟙 _ = 𝟙 _; simp

/-- Canonical restriction from global cartesian sections to strict common-base descent data. -/
def concreteCechRestrictionFunctor :
    CartesianSectionGroupoid E ⥤ ConcreteCechDescentGroupoid q E where
  obj := concreteCechRestrictionObject
  map eta :=
    { upstairs := asIso ((cartesianSectionRestriction E (ConcreteCechDegree.baseFunctor q 0)).map eta)
      overlap_compatibility x := by
        change (eta.app x.base).hom ≫ 𝟙 _ = 𝟙 _ ≫ (eta.app x.base).hom; simp }
  map_id sigma := ConcreteCechDescentGroupoid.Hom.ext _ _ <| by
    change (cartesianSectionRestriction E (ConcreteCechDegree.baseFunctor q 0)).map (𝟙 sigma) =
      (Iso.refl _).hom
    rw [(cartesianSectionRestriction E (ConcreteCechDegree.baseFunctor q 0)).map_id]; rfl
  map_comp eta theta := ConcreteCechDescentGroupoid.Hom.ext _ _ <| by
    change (cartesianSectionRestriction E (ConcreteCechDegree.baseFunctor q 0)).map (eta ≫ theta) =
      (asIso ((cartesianSectionRestriction E (ConcreteCechDegree.baseFunctor q 0)).map eta) ≪≫
        asIso ((cartesianSectionRestriction E (ConcreteCechDegree.baseFunctor q 0)).map theta)).hom
    rw [(cartesianSectionRestriction E (ConcreteCechDegree.baseFunctor q 0)).map_comp]
    simp only [Iso.trans_hom, asIso_hom]

@[simp]
theorem concreteCechRestriction_comp_upstairs :
    concreteCechRestrictionFunctor (q := q) (E := E) ⋙
        ConcreteCechDescentGroupoid.upstairsFunctor =
      cartesianSectionRestriction E (ConcreteCechDegree.baseFunctor q 0) := rfl

/-- Forget the overlap, unit, and cocycle while retaining the literal degree-zero section. -/
def CechDescentGroupoid.upstairsFunctor (R : CechSectionRestrictionData q E) :
    CechDescentGroupoid R ⥤ R.Upstairs where
  obj descent := descent.upstairs
  map eta := eta.upstairs.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Compare one face-restricted global section with the ambient global section via the two
evaluation isomorphisms and the face augmentation square. -/
def faceRestrictedGlobalToAmbient {n : ℕ} (R : CechSectionRestrictionData q E)
    (baseMap : cechDegree q n ⥤ cechDegree q 0) (face : DegreeFaceRestriction q E 0 n baseMap)
    (sigma : CartesianSectionGroupoid E) (x : cechDegree q n) :
    (face.functor.obj (R.globalRestriction.functor.obj sigma)).obj x ≅
      sigma.obj ((degreeAugmentation q n).obj x) :=
  (face.evaluationIso x).app (R.globalRestriction.functor.obj sigma) ≪≫
    (E.transport (face.augmentationIso.inv.app x)).mapIso
      ((R.globalRestriction.evaluationIso (baseMap.obj x)).app sigma) ≪≫
    sigma.comparison (face.augmentationIso.inv.app x)

/-- The canonical overlap isomorphism at a degree-one Čech object forced by a global section. -/
def canonicalGlobalOverlapComponent (R : CechSectionRestrictionData q E)
    (sigma : CartesianSectionGroupoid E) (x : degreeOne q) :
    (R.pairLeftRestriction.functor.obj (R.globalRestriction.functor.obj sigma)).obj x ≅
      (R.pairRightRestriction.functor.obj (R.globalRestriction.functor.obj sigma)).obj x :=
  faceRestrictedGlobalToAmbient R (pairLeft q).toFunctor R.pairLeftRestriction sigma x ≪≫
    (faceRestrictedGlobalToAmbient R (pairRight q).toFunctor R.pairRightRestriction sigma x).symm

/-- Noncircular coherence witness that a formation-level restriction diagram carries the canonical
global overlap satisfying diagonal unit and triple cocycle laws. -/
structure CanonicalCechRestrictionData (R : CechSectionRestrictionData q E) where
  globalPairComparison :
    R.globalRestriction.functor ⋙ R.pairLeftRestriction.functor ≅
      R.globalRestriction.functor ⋙ R.pairRightRestriction.functor
  globalPairComparison_component :
    ∀ (sigma : CartesianSectionGroupoid E) (x : degreeOne q),
      (globalPairComparison.app sigma).hom.app x = canonicalGlobalOverlapComponent R sigma x
  diagonal_unit :
    ∀ sigma : CartesianSectionGroupoid E,
      R.diagonalPath (R.globalRestriction.functor.obj sigma) (globalPairComparison.app sigma) =
        𝟙 (R.globalRestriction.functor.obj sigma)
  triple_cocycle :
    ∀ sigma : CartesianSectionGroupoid E,
      R.tripleCompositePath (R.globalRestriction.functor.obj sigma)
          (globalPairComparison.app sigma) =
        R.tripleDirectPath (R.globalRestriction.functor.obj sigma) (globalPairComparison.app sigma)

namespace CanonicalCechRestrictionData

variable {R : CechSectionRestrictionData q E} (C : CanonicalCechRestrictionData R)

/-- The canonical descent object associated to a global cartesian section. -/
def descentObject (sigma : CartesianSectionGroupoid E) : CechDescentGroupoid R where
  upstairs := R.globalRestriction.functor.obj sigma
  overlap := C.globalPairComparison.app sigma
  diagonal_unit := C.diagonal_unit sigma
  triple_cocycle := C.triple_cocycle sigma

/-- The canonical global-to-Čech-descent functor. -/
def restrictionFunctor : CartesianSectionGroupoid E ⥤ CechDescentGroupoid R where
  obj := C.descentObject
  map eta :=
    { upstairs := asIso (R.globalRestriction.functor.map eta)
      overlap_compatibility := C.globalPairComparison.hom.naturality eta }
  map_id sigma := CechDescentGroupoid.Hom.ext _ _ <| by
    change R.globalRestriction.functor.map (𝟙 sigma) = (Iso.refl _).hom
    rw [R.globalRestriction.functor.map_id]; rfl
  map_comp eta theta := CechDescentGroupoid.Hom.ext _ _ <| by
    change R.globalRestriction.functor.map (eta ≫ theta) =
      (asIso (R.globalRestriction.functor.map eta) ≪≫
        asIso (R.globalRestriction.functor.map theta)).hom
    rw [R.globalRestriction.functor.map_comp]
    simp only [Iso.trans_hom, asIso_hom]

/-- Forgetting descent data after canonical restriction recovers global restriction literally. -/
theorem restrictionFunctor_comp_upstairs :
    C.restrictionFunctor ⋙ CechDescentGroupoid.upstairsFunctor R =
      R.globalRestriction.functor := rfl

/-- Every concrete pair component of canonical restriction is the forced ambient comparison. -/
theorem restrictionFunctor_overlapComponent (sigma : CartesianSectionGroupoid E)
    (x : degreeOne q) :
    (C.restrictionFunctor.obj sigma).overlapComponent x =
      canonicalGlobalOverlapComponent R sigma x :=
  C.globalPairComparison_component sigma x

end CanonicalCechRestrictionData

end VerificationKernel.Mechanics.Descent

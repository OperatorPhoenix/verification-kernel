import VerificationKernel.Mechanics.Descent.CanonicalCechRestrictionFormation.EqualityTransportAndCechFaces

/-!
# Canonical Čech restriction formation: literal low-degree routes and formation datum

The six literal low-degree restrictions, the five simplicial route identities,
the canonical unitor and associator cells, and the complete
`canonicalCechSectionRestrictionData` formation datum.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category
open scoped Simplicial

namespace VerificationKernel.Mechanics.Descent

universe uB vB uD vD uF vF u

/-! ## Canonical literal low-degree restrictions -/

/--
The retained degree-zero equivalence commutes with the cover augmentation
on the nose.

This is not a new choice: its forward functor is the retained unique
degree-zero projection, and the displayed equality is the wide-pullback
cone equation for that projection.
-/
theorem literalDegreeZeroEquivalence_comp_cover
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B) :
    degreeAugmentation q 0 =
      (ConcreteCechDegree.literalDegreeZeroEquivalence q).functor ⋙ q := by
  rw [ConcreteCechDegree.literalDegreeZeroEquivalence_functor]
  exact
    (ConcreteCechDegree.literalCoordinate_comp_cover
      q 0 (0 : Fin 1)).symm

/-- Canonical restriction along the left pair face. -/
def canonicalPairLeftRestriction
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    DegreeFaceRestriction q E 0 1 (pairLeft q).toFunctor :=
  canonicalSectionRestrictionOverOfEq
    E
    (degreeAugmentation q 0)
    (degreeAugmentation q 1)
    (pairLeft q).toFunctor
    (pairLeft_comp_degreeAugmentation q)

/-- Canonical restriction along the right pair face. -/
def canonicalPairRightRestriction
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    DegreeFaceRestriction q E 0 1 (pairRight q).toFunctor :=
  canonicalSectionRestrictionOverOfEq
    E
    (degreeAugmentation q 0)
    (degreeAugmentation q 1)
    (pairRight q).toFunctor
    (pairRight_comp_degreeAugmentation q)

/-- Canonical restriction along the diagonal degeneracy. -/
def canonicalDiagonalRestriction
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    DegreeFaceRestriction q E 1 0 (diagonal q).toFunctor :=
  canonicalSectionRestrictionOverOfEq
    E
    (degreeAugmentation q 1)
    (degreeAugmentation q 0)
    (diagonal q).toFunctor
    (diagonal_comp_degreeAugmentation q)

/-- Canonical restriction along the `(1,2)` triple face. -/
def canonicalTripleFace12Restriction
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    DegreeFaceRestriction q E 1 2 (tripleFace12 q).toFunctor :=
  canonicalSectionRestrictionOverOfEq
    E
    (degreeAugmentation q 1)
    (degreeAugmentation q 2)
    (tripleFace12 q).toFunctor
    (tripleFace12_comp_degreeAugmentation q)

/-- Canonical restriction along the `(0,2)` triple face. -/
def canonicalTripleFace02Restriction
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    DegreeFaceRestriction q E 1 2 (tripleFace02 q).toFunctor :=
  canonicalSectionRestrictionOverOfEq
    E
    (degreeAugmentation q 1)
    (degreeAugmentation q 2)
    (tripleFace02 q).toFunctor
    (tripleFace02_comp_degreeAugmentation q)

/-- Canonical restriction along the `(0,1)` triple face. -/
def canonicalTripleFace01Restriction
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    DegreeFaceRestriction q E 1 2 (tripleFace01 q).toFunctor :=
  canonicalSectionRestrictionOverOfEq
    E
    (degreeAugmentation q 1)
    (degreeAugmentation q 2)
    (tripleFace01 q).toFunctor
    (tripleFace01_comp_degreeAugmentation q)

/-! ## The five literal route identities -/

/-- The diagonal followed by the left endpoint is the identity. -/
theorem diagonal_comp_pairLeft
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B) :
    (diagonal q).toFunctor ⋙ (pairLeft q).toFunctor =
      𝟭 (degreeZero q) := by
  have h :=
    (cechNerve q).δ_comp_σ_succ (i := (0 : Fin 1))
  exact congrArg Cat.Hom.toFunctor h

/-- The diagonal followed by the right endpoint is the identity. -/
theorem diagonal_comp_pairRight
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B) :
    (diagonal q).toFunctor ⋙ (pairRight q).toFunctor =
      𝟭 (degreeZero q) := by
  have h :=
    (cechNerve q).δ_comp_σ_self (i := (0 : Fin 1))
  exact congrArg Cat.Hom.toFunctor h

/-- The two source-vertex routes out of degree two agree. -/
theorem tripleFace02_comp_pairLeft_eq_tripleFace01_comp_pairLeft
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B) :
    (tripleFace02 q).toFunctor ⋙ (pairLeft q).toFunctor =
      (tripleFace01 q).toFunctor ⋙ (pairLeft q).toFunctor := by
  have h :=
    (cechNerve q).δ_comp_δ
      (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  exact congrArg Cat.Hom.toFunctor h.symm

/-- The two middle-vertex routes out of degree two agree. -/
theorem tripleFace01_comp_pairRight_eq_tripleFace12_comp_pairLeft
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B) :
    (tripleFace01 q).toFunctor ⋙ (pairRight q).toFunctor =
      (tripleFace12 q).toFunctor ⋙ (pairLeft q).toFunctor := by
  have h :=
    (cechNerve q).δ_comp_δ
      (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  exact congrArg Cat.Hom.toFunctor h

/-- The two target-vertex routes out of degree two agree. -/
theorem tripleFace12_comp_pairRight_eq_tripleFace02_comp_pairRight
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B) :
    (tripleFace12 q).toFunctor ⋙ (pairRight q).toFunctor =
      (tripleFace02 q).toFunctor ⋙ (pairRight q).toFunctor := by
  have h :=
    (cechNerve q).δ_comp_δ_self (i := (0 : Fin 2))
  exact congrArg Cat.Hom.toFunctor h

set_option backward.isDefEq.respectTransparency false in
/-- The canonical left-pair/diagonal route is the identity functor. -/
theorem canonicalPairLeft_comp_diagonal_functor_eq
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    (canonicalPairLeftRestriction q E).functor ⋙
        (canonicalDiagonalRestriction q E).functor =
      𝟭 (DegreeSection q E 0) :=
  canonicalRestrictionFunctorOfEq_twoStep_id
    E
    (degreeAugmentation q 0)
    (degreeAugmentation q 1)
    (pairLeft q).toFunctor
    (diagonal q).toFunctor
    (pairLeft_comp_degreeAugmentation q)
    (diagonal_comp_degreeAugmentation q)
    (diagonal_comp_pairLeft q)

/-- The canonical right-pair/diagonal route is the identity functor. -/
theorem canonicalPairRight_comp_diagonal_functor_eq
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    (canonicalPairRightRestriction q E).functor ⋙
        (canonicalDiagonalRestriction q E).functor =
      𝟭 (DegreeSection q E 0) :=
  canonicalRestrictionFunctorOfEq_twoStep_id
    E
    (degreeAugmentation q 0)
    (degreeAugmentation q 1)
    (pairRight q).toFunctor
    (diagonal q).toFunctor
    (pairRight_comp_degreeAugmentation q)
    (diagonal_comp_degreeAugmentation q)
    (diagonal_comp_pairRight q)

/-- The two canonical source-vertex restriction routes agree. -/
theorem canonicalTriple_source_functor_eq
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    (canonicalPairLeftRestriction q E).functor ⋙
        (canonicalTripleFace02Restriction q E).functor =
      (canonicalPairLeftRestriction q E).functor ⋙
        (canonicalTripleFace01Restriction q E).functor :=
  canonicalRestrictionFunctorOfEq_twoStep_congr
    E
    (degreeAugmentation q 0)
    (degreeAugmentation q 1)
    (degreeAugmentation q 2)
    (pairLeft q).toFunctor
    (pairLeft q).toFunctor
    (tripleFace02 q).toFunctor
    (tripleFace01 q).toFunctor
    (pairLeft_comp_degreeAugmentation q)
    (pairLeft_comp_degreeAugmentation q)
    (tripleFace02_comp_degreeAugmentation q)
    (tripleFace01_comp_degreeAugmentation q)
    (tripleFace02_comp_pairLeft_eq_tripleFace01_comp_pairLeft q)

/-- The two canonical middle-vertex restriction routes agree. -/
theorem canonicalTriple_middle_functor_eq
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    (canonicalPairRightRestriction q E).functor ⋙
        (canonicalTripleFace01Restriction q E).functor =
      (canonicalPairLeftRestriction q E).functor ⋙
        (canonicalTripleFace12Restriction q E).functor :=
  canonicalRestrictionFunctorOfEq_twoStep_congr
    E
    (degreeAugmentation q 0)
    (degreeAugmentation q 1)
    (degreeAugmentation q 2)
    (pairRight q).toFunctor
    (pairLeft q).toFunctor
    (tripleFace01 q).toFunctor
    (tripleFace12 q).toFunctor
    (pairRight_comp_degreeAugmentation q)
    (pairLeft_comp_degreeAugmentation q)
    (tripleFace01_comp_degreeAugmentation q)
    (tripleFace12_comp_degreeAugmentation q)
    (tripleFace01_comp_pairRight_eq_tripleFace12_comp_pairLeft q)

/-- The two canonical target-vertex restriction routes agree. -/
theorem canonicalTriple_target_functor_eq
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    (canonicalPairRightRestriction q E).functor ⋙
        (canonicalTripleFace12Restriction q E).functor =
      (canonicalPairRightRestriction q E).functor ⋙
        (canonicalTripleFace02Restriction q E).functor :=
  canonicalRestrictionFunctorOfEq_twoStep_congr
    E
    (degreeAugmentation q 0)
    (degreeAugmentation q 1)
    (degreeAugmentation q 2)
    (pairRight q).toFunctor
    (pairRight q).toFunctor
    (tripleFace12 q).toFunctor
    (tripleFace02 q).toFunctor
    (pairRight_comp_degreeAugmentation q)
    (pairRight_comp_degreeAugmentation q)
    (tripleFace12_comp_degreeAugmentation q)
    (tripleFace02_comp_degreeAugmentation q)
    (tripleFace12_comp_pairRight_eq_tripleFace02_comp_pairRight q)

/-! ## Canonical route cells and the complete formation datum -/

/-- Canonical left-pair/diagonal unitor. -/
def canonicalPairLeftDiagonalUnitor
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    (canonicalPairLeftRestriction q E).functor ⋙
        (canonicalDiagonalRestriction q E).functor ≅
      𝟭 (DegreeSection q E 0) :=
  eqToIso (canonicalPairLeft_comp_diagonal_functor_eq q E)

/-- Canonical right-pair/diagonal unitor. -/
def canonicalPairRightDiagonalUnitor
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    (canonicalPairRightRestriction q E).functor ⋙
        (canonicalDiagonalRestriction q E).functor ≅
      𝟭 (DegreeSection q E 0) :=
  eqToIso (canonicalPairRight_comp_diagonal_functor_eq q E)

/-- Canonical source-vertex triple compositor. -/
def canonicalTripleSourceCompositor
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    (canonicalPairLeftRestriction q E).functor ⋙
        (canonicalTripleFace02Restriction q E).functor ≅
      (canonicalPairLeftRestriction q E).functor ⋙
        (canonicalTripleFace01Restriction q E).functor :=
  eqToIso (canonicalTriple_source_functor_eq q E)

/-- Canonical middle-vertex triple compositor. -/
def canonicalTripleMiddleCompositor
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    (canonicalPairRightRestriction q E).functor ⋙
        (canonicalTripleFace01Restriction q E).functor ≅
      (canonicalPairLeftRestriction q E).functor ⋙
        (canonicalTripleFace12Restriction q E).functor :=
  eqToIso (canonicalTriple_middle_functor_eq q E)

/-- Canonical target-vertex triple compositor. -/
def canonicalTripleTargetCompositor
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport B) :
    (canonicalPairRightRestriction q E).functor ⋙
        (canonicalTripleFace12Restriction q E).functor ≅
      (canonicalPairRightRestriction q E).functor ⋙
        (canonicalTripleFace02Restriction q E).functor :=
  eqToIso (canonicalTriple_target_functor_eq q E)

/--
The canonical literal low-degree Čech restriction datum.

Every field is determined by the retained augmented Čech nerve, the
selected cover witness, and the authored normalized transport law.  In
particular, none of the five route cells is supplied independently.
This is a formation theorem only: it asserts neither descent effectivity
nor the existence of a gluing inverse.
-/
def canonicalCechSectionRestrictionData
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    (cover : SelectedFiniteEffectiveCover q)
    (E : NormalizedGroupoidTransport B) :
    CechSectionRestrictionData q E where
  cover := cover
  degreeZeroEquivalence :=
    ConcreteCechDegree.literalDegreeZeroEquivalence q
  degreeZeroEquivalence_functor :=
    ConcreteCechDegree.literalDegreeZeroEquivalence_functor q
  degreeZeroAugmentation_compatibility :=
    literalDegreeZeroEquivalence_comp_cover q
  globalRestriction :=
    canonicalAmbientSectionRestriction E (degreeAugmentation q 0)
  pairLeftRestriction := canonicalPairLeftRestriction q E
  pairRightRestriction := canonicalPairRightRestriction q E
  diagonalRestriction := canonicalDiagonalRestriction q E
  tripleFace12Restriction := canonicalTripleFace12Restriction q E
  tripleFace02Restriction := canonicalTripleFace02Restriction q E
  tripleFace01Restriction := canonicalTripleFace01Restriction q E
  pairLeft_diagonal_unitor :=
    canonicalPairLeftDiagonalUnitor q E
  pairRight_diagonal_unitor :=
    canonicalPairRightDiagonalUnitor q E
  triple_source_compositor :=
    canonicalTripleSourceCompositor q E
  triple_middle_compositor :=
    canonicalTripleMiddleCompositor q E
  triple_target_compositor :=
    canonicalTripleTargetCompositor q E

end VerificationKernel.Mechanics.Descent

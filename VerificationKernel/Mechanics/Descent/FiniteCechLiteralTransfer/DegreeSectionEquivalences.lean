import VerificationKernel.Mechanics.Descent.CanonicalCechRestriction
import VerificationKernel.Mechanics.Descent.FiniteCechLiteralEquivalence

/-!
# Transfer from literal to concrete finite Čech descent

This file transports the canonical literal low-degree Čech datum across
the proved equivalence between Mathlib's wide-pullback degrees and the
explicit common-base degrees.

The construction is deliberately one-way at the descent level.  It proves
the canonical literal-to-concrete functor, its full faithfulness, and its
comparison with canonical global restriction.  Essential surjectivity and
the resulting literal effectivity theorem are left to the next layer.
-/

noncomputable section

open CategoryTheory CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uF vF

variable {U B : Type u} [Groupoid.{u} U] [Groupoid.{u} B] {q : U ⥤ B}

/-! ## Degreewise section equivalences -/

/-- Restrict a literal degree section along the universal concrete-to-
literal degree map. -/
abbrev literalToConcreteDegreeRestriction
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (n : ℕ) :
    DegreeSection q E n ⥤ ConcreteDegreeSection q E n :=
  canonicalRestrictionFunctorOfEq
    E
    (degreeAugmentation q n)
    (ConcreteCechDegree.baseFunctor q n)
    (ConcreteCechDegree.toLiteralFunctor q n)
    (ConcreteCechDegree.toLiteral_comp_literalAugmentation q n)

/-- Restrict a concrete degree section along the inverse literal-to-
concrete degree map. -/
abbrev concreteToLiteralDegreeRestriction
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (n : ℕ) :
    ConcreteDegreeSection q E n ⥤ DegreeSection q E n :=
  canonicalRestrictionFunctorOfEq
    E
    (ConcreteCechDegree.baseFunctor q n)
    (degreeAugmentation q n)
    (ConcreteCechDegree.fromLiteralFunctor q n)
    (by rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Literal-to-concrete and concrete-to-literal section restriction cancel
on literal degree sections. -/
theorem literalToConcrete_comp_concreteToLiteral
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (n : ℕ) :
    literalToConcreteDegreeRestriction q E n ⋙
        concreteToLiteralDegreeRestriction q E n =
      𝟭 (DegreeSection q E n) :=
  canonicalRestrictionFunctorOfEq_twoStep_id
    E
    (degreeAugmentation q n)
    (ConcreteCechDegree.baseFunctor q n)
    (ConcreteCechDegree.toLiteralFunctor q n)
    (ConcreteCechDegree.fromLiteralFunctor q n)
    (ConcreteCechDegree.toLiteral_comp_literalAugmentation q n)
    (by rfl)
    (ConcreteCechDegree.fromLiteral_comp_toLiteral q n)

set_option backward.isDefEq.respectTransparency false in
/-- Concrete-to-literal and literal-to-concrete section restriction cancel
on concrete degree sections. -/
theorem concreteToLiteral_comp_literalToConcrete
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (n : ℕ) :
    concreteToLiteralDegreeRestriction q E n ⋙
        literalToConcreteDegreeRestriction q E n =
      𝟭 (ConcreteDegreeSection q E n) :=
  canonicalRestrictionFunctorOfEq_twoStep_id
    E
    (ConcreteCechDegree.baseFunctor q n)
    (degreeAugmentation q n)
    (ConcreteCechDegree.fromLiteralFunctor q n)
    (ConcreteCechDegree.toLiteralFunctor q n)
    (by rfl)
    (ConcreteCechDegree.toLiteral_comp_literalAugmentation q n)
    (ConcreteCechDegree.toLiteral_comp_fromLiteral q n)

/-- The literal and concrete cartesian-section groupoids at every finite
Čech degree are canonically equivalent. -/
def literalConcreteDegreeSectionEquivalence
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (n : ℕ) :
    DegreeSection q E n ≌ ConcreteDegreeSection q E n :=
  CategoryTheory.Equivalence.mk
    (literalToConcreteDegreeRestriction q E n)
    (concreteToLiteralDegreeRestriction q E n)
    (eqToIso
      (literalToConcrete_comp_concreteToLiteral q E n).symm)
    (eqToIso
      (concreteToLiteral_comp_literalToConcrete q E n))

/-! ## Compatibility with the six retained faces -/

/-- Canonical section restriction along a map between concrete degrees. -/
abbrev concreteDegreeSectionRestriction
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    {sourceDegree targetDegree : ℕ}
    (baseMap :
      ConcreteCechDegree q targetDegree ⥤
        ConcreteCechDegree q sourceDegree)
    (augmentation_eq :
      baseMap ⋙ ConcreteCechDegree.baseFunctor q sourceDegree =
        ConcreteCechDegree.baseFunctor q targetDegree) :
    ConcreteDegreeSection q E sourceDegree ⥤
      ConcreteDegreeSection q E targetDegree :=
  canonicalRestrictionFunctorOfEq
    E
    (ConcreteCechDegree.baseFunctor q sourceDegree)
    (ConcreteCechDegree.baseFunctor q targetDegree)
    baseMap
    augmentation_eq

set_option backward.isDefEq.respectTransparency false in
/-- Degreewise literal-to-concrete restriction commutes with any retained
face whose concrete and literal base maps form an exact square. -/
theorem literalToConcreteDegreeRestriction_square
    (q : U ⥤ B) (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    {sourceDegree targetDegree : ℕ}
    (concreteMap : ConcreteCechDegree q targetDegree ⥤ ConcreteCechDegree q sourceDegree)
    (literalMap : cechDegree q targetDegree ⥤ cechDegree q sourceDegree)
    (concreteAugmentation_eq :
      concreteMap ⋙ ConcreteCechDegree.baseFunctor q sourceDegree =
        ConcreteCechDegree.baseFunctor q targetDegree)
    (literalAugmentation_eq :
      literalMap ⋙ degreeAugmentation q sourceDegree = degreeAugmentation q targetDegree)
    (square_eq :
      concreteMap ⋙ ConcreteCechDegree.toLiteralFunctor q sourceDegree =
        ConcreteCechDegree.toLiteralFunctor q targetDegree ⋙ literalMap) :
    literalToConcreteDegreeRestriction q E sourceDegree ⋙
        concreteDegreeSectionRestriction q E concreteMap concreteAugmentation_eq =
      canonicalRestrictionFunctorOfEq E (degreeAugmentation q sourceDegree)
          (degreeAugmentation q targetDegree) literalMap literalAugmentation_eq ⋙
        literalToConcreteDegreeRestriction q E targetDegree :=
  (canonicalRestrictionFunctorOfEq_comp E (degreeAugmentation q sourceDegree)
    (ConcreteCechDegree.baseFunctor q sourceDegree)
    (ConcreteCechDegree.baseFunctor q targetDegree)
    (ConcreteCechDegree.toLiteralFunctor q sourceDegree) concreteMap
    (ConcreteCechDegree.toLiteral_comp_literalAugmentation q sourceDegree)
    concreteAugmentation_eq).trans
    ((canonicalRestrictionFunctorOfEq_congr E (degreeAugmentation q sourceDegree)
      (ConcreteCechDegree.baseFunctor q targetDegree)
      (concreteMap ⋙ ConcreteCechDegree.toLiteralFunctor q sourceDegree)
      (ConcreteCechDegree.toLiteralFunctor q targetDegree ⋙ literalMap)
      _ _ square_eq).trans
      (canonicalRestrictionFunctorOfEq_comp E (degreeAugmentation q sourceDegree)
        (degreeAugmentation q targetDegree)
        (ConcreteCechDegree.baseFunctor q targetDegree)
        literalMap (ConcreteCechDegree.toLiteralFunctor q targetDegree)
        literalAugmentation_eq
        (ConcreteCechDegree.toLiteral_comp_literalAugmentation q targetDegree)).symm)

/-- Concrete restriction along the left pair projection. -/
abbrev concretePairLeftSectionRestriction
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    ConcreteDegreeSection q E 0 ⥤ ConcreteDegreeSection q E 1 :=
  concreteDegreeSectionRestriction
    q E (concretePairLeft q) concretePairLeft_comp_base

/-- Concrete restriction along the right pair projection. -/
abbrev concretePairRightSectionRestriction
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    ConcreteDegreeSection q E 0 ⥤ ConcreteDegreeSection q E 1 :=
  concreteDegreeSectionRestriction
    q E (concretePairRight q) concretePairRight_comp_base

/-- Concrete restriction along the diagonal degeneracy. -/
abbrev concreteDiagonalSectionRestriction
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    ConcreteDegreeSection q E 1 ⥤ ConcreteDegreeSection q E 0 :=
  concreteDegreeSectionRestriction
    q E (concreteDiagonal q) concreteDiagonal_comp_base

set_option backward.isDefEq.respectTransparency false in
/-- Concrete diagonal restriction evaluates a modification at the
explicit repeated-coordinate object. -/
theorem concreteDiagonalSectionRestriction_map_app
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    {source target : ConcreteDegreeSection q E 1}
    (eta : source ⟶ target)
    (x : ConcreteDegreeZero q) :
    (((concreteDiagonalSectionRestriction q E).map eta).app x).hom =
      (eta.app ((concreteDiagonal q).obj x)).hom := by
  rfl

/-- Concrete restriction along the `(0,1)` triple face. -/
abbrev concreteTripleFace01SectionRestriction
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    ConcreteDegreeSection q E 1 ⥤ ConcreteDegreeSection q E 2 :=
  concreteDegreeSectionRestriction
    q E (concreteTripleFace01 q) concreteTripleFace01_comp_base

/-- Concrete restriction along the `(1,2)` triple face. -/
abbrev concreteTripleFace12SectionRestriction
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    ConcreteDegreeSection q E 1 ⥤ ConcreteDegreeSection q E 2 :=
  concreteDegreeSectionRestriction
    q E (concreteTripleFace12 q) concreteTripleFace12_comp_base

/-- Concrete restriction along the `(0,2)` triple face. -/
abbrev concreteTripleFace02SectionRestriction
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    ConcreteDegreeSection q E 1 ⥤ ConcreteDegreeSection q E 2 :=
  concreteDegreeSectionRestriction
    q E (concreteTripleFace02 q) concreteTripleFace02_comp_base

theorem literalToConcrete_pairLeft
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    literalToConcreteDegreeRestriction q E 0 ⋙
        concretePairLeftSectionRestriction q E =
      (canonicalPairLeftRestriction q E).functor ⋙
        literalToConcreteDegreeRestriction q E 1 :=
  literalToConcreteDegreeRestriction_square
    q E
    (concretePairLeft q)
    (pairLeft q).toFunctor
    concretePairLeft_comp_base
    (pairLeft_comp_degreeAugmentation q)
    (concretePairLeft_toLiteral q)

theorem literalToConcrete_pairRight
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    literalToConcreteDegreeRestriction q E 0 ⋙
        concretePairRightSectionRestriction q E =
      (canonicalPairRightRestriction q E).functor ⋙
        literalToConcreteDegreeRestriction q E 1 :=
  literalToConcreteDegreeRestriction_square
    q E
    (concretePairRight q)
    (pairRight q).toFunctor
    concretePairRight_comp_base
    (pairRight_comp_degreeAugmentation q)
    (concretePairRight_toLiteral q)

theorem literalToConcrete_diagonal
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    literalToConcreteDegreeRestriction q E 1 ⋙
        concreteDiagonalSectionRestriction q E =
      (canonicalDiagonalRestriction q E).functor ⋙
        literalToConcreteDegreeRestriction q E 0 :=
  literalToConcreteDegreeRestriction_square
    q E
    (concreteDiagonal q)
    (diagonal q).toFunctor
    concreteDiagonal_comp_base
    (diagonal_comp_degreeAugmentation q)
    (concreteDiagonal_toLiteral q)

theorem literalToConcrete_tripleFace01
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    literalToConcreteDegreeRestriction q E 1 ⋙
        concreteTripleFace01SectionRestriction q E =
      (canonicalTripleFace01Restriction q E).functor ⋙
        literalToConcreteDegreeRestriction q E 2 :=
  literalToConcreteDegreeRestriction_square
    q E
    (concreteTripleFace01 q)
    (tripleFace01 q).toFunctor
    concreteTripleFace01_comp_base
    (tripleFace01_comp_degreeAugmentation q)
    (concreteTripleFace01_toLiteral q)

theorem literalToConcrete_tripleFace12
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    literalToConcreteDegreeRestriction q E 1 ⋙
        concreteTripleFace12SectionRestriction q E =
      (canonicalTripleFace12Restriction q E).functor ⋙
        literalToConcreteDegreeRestriction q E 2 :=
  literalToConcreteDegreeRestriction_square
    q E
    (concreteTripleFace12 q)
    (tripleFace12 q).toFunctor
    concreteTripleFace12_comp_base
    (tripleFace12_comp_degreeAugmentation q)
    (concreteTripleFace12_toLiteral q)

theorem literalToConcrete_tripleFace02
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    literalToConcreteDegreeRestriction q E 1 ⋙
        concreteTripleFace02SectionRestriction q E =
      (canonicalTripleFace02Restriction q E).functor ⋙
        literalToConcreteDegreeRestriction q E 2 :=
  literalToConcreteDegreeRestriction_square
    q E
    (concreteTripleFace02 q)
    (tripleFace02 q).toFunctor
    concreteTripleFace02_comp_base
    (tripleFace02_comp_degreeAugmentation q)
    (concreteTripleFace02_toLiteral q)

set_option backward.isDefEq.respectTransparency false in
/-- The translated concrete left-pair/diagonal route returns to translated degree zero. -/
theorem literalToConcrete_pairLeft_diagonal (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    literalToConcreteDegreeRestriction q E 0 ⋙
          concretePairLeftSectionRestriction q E ⋙
        concreteDiagonalSectionRestriction q E =
      literalToConcreteDegreeRestriction q E 0 := by
  have h1 := congrArg (· ⋙ concreteDiagonalSectionRestriction q E) (literalToConcrete_pairLeft q E)
  have h2 := congrArg ((canonicalPairLeftRestriction q E).functor ⋙ ·) (literalToConcrete_diagonal q E)
  have h3 := congrArg (· ⋙ literalToConcreteDegreeRestriction q E 0)
    (canonicalPairLeft_comp_diagonal_functor_eq q E)
  exact h1.trans (h2.trans h3)

set_option backward.isDefEq.respectTransparency false in
/-- The translated concrete right-pair/diagonal route returns to translated degree zero. -/
theorem literalToConcrete_pairRight_diagonal (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    literalToConcreteDegreeRestriction q E 0 ⋙
          concretePairRightSectionRestriction q E ⋙
        concreteDiagonalSectionRestriction q E =
      literalToConcreteDegreeRestriction q E 0 := by
  have h1 := congrArg (· ⋙ concreteDiagonalSectionRestriction q E) (literalToConcrete_pairRight q E)
  have h2 := congrArg ((canonicalPairRightRestriction q E).functor ⋙ ·) (literalToConcrete_diagonal q E)
  have h3 := congrArg (· ⋙ literalToConcreteDegreeRestriction q E 0)
    (canonicalPairRight_comp_diagonal_functor_eq q E)
  exact h1.trans (h2.trans h3)

set_option backward.isDefEq.respectTransparency false in
/-- The source endpoint of the concrete triple route is the translated literal `(0,2)` source endpoint. -/
theorem literalToConcrete_tripleSourceEndpoint (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    literalToConcreteDegreeRestriction q E 0 ⋙
          concretePairLeftSectionRestriction q E ⋙
        concreteTripleFace02SectionRestriction q E =
      ((canonicalPairLeftRestriction q E).functor ⋙
          (canonicalTripleFace02Restriction q E).functor) ⋙
        literalToConcreteDegreeRestriction q E 2 :=
  (congrArg (· ⋙ concreteTripleFace02SectionRestriction q E) (literalToConcrete_pairLeft q E)).trans
    (congrArg ((canonicalPairLeftRestriction q E).functor ⋙ ·) (literalToConcrete_tripleFace02 q E))

set_option backward.isDefEq.respectTransparency false in
/-- The target endpoint of the concrete triple route is the translated literal `(0,2)` target endpoint. -/
theorem literalToConcrete_tripleTargetEndpoint (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) :
    literalToConcreteDegreeRestriction q E 0 ⋙
          concretePairRightSectionRestriction q E ⋙
        concreteTripleFace02SectionRestriction q E =
      ((canonicalPairRightRestriction q E).functor ⋙
          (canonicalTripleFace02Restriction q E).functor) ⋙
        literalToConcreteDegreeRestriction q E 2 :=
  (congrArg (· ⋙ concreteTripleFace02SectionRestriction q E) (literalToConcrete_pairRight q E)).trans
    (congrArg ((canonicalPairRightRestriction q E).functor ⋙ ·) (literalToConcrete_tripleFace02 q E))

end VerificationKernel.Mechanics.Descent

end

import VerificationKernel.Mechanics.Obstruction.FixedAbelianBandGaugeInvariance

/-!
# Fixed-band invariance under change of representatives

This file closes the representative-level boundary left by fixed-comparison
gauge invariance.  Two presentations of the same compatible component are
compared in two exact stages:

1. objectwise isomorphisms transport the first presentation to the
   representatives of the second;
2. a fixed-representative comparison gauge changes the transported
   comparisons into the comparisons of the second.

The fixed commutative band is transported by conjugation along the declared
objectwise isomorphisms.  Consequently the band-valued factor cocycle is
literally unchanged in the common coefficient system, and the remaining
comparison change is the already-proved coboundary gauge law.

There is no canonical equality between unrelated coefficient systems here.
Every class comparison below uses the same declared coefficient functor,
transported together with its automorphism identifications.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Obstruction

universe u v uF vF w

open VerificationKernel.Mechanics.Descent
open VerificationKernel.Mechanics.Groupoid

variable {B : Type u} [Category.{v} B]
variable {E : NormalizedGroupoidTransport.{u, v, uF, vF} B}
variable {component : CompatibleComponent E}

namespace ComponentPresentation

variable
  (sourceP targetP : ComponentPresentation E component)

/-- A declared objectwise identification between the representatives in two
presentations of the same compatible component. -/
abbrev RepresentativeChange :=
  ∀ b : B, sourceP.representative b ≅ targetP.representative b

/-- Any two presentations of the same compatible component possess an
objectwise representative change.  This is a classical choice of
isomorphisms inside the already equal connected components; it is not
canonical data. -/
noncomputable def someRepresentativeChange :
    sourceP.RepresentativeChange targetP :=
  fun b =>
    asIso
      (connectedComponents_mk_eq_iff_nonempty_hom.mp
        ((sourceP.represents b).trans (targetP.represents b).symm)).some

/-- Transport the comparisons of `source` to the representatives selected
by `target`.

For `f : a ⟶ b`, the comparison is exactly

`mapIso (k b).symm ≪≫ source.comparison f ≪≫ k a`.
-/
def changeRepresentatives
    (change : sourceP.RepresentativeChange targetP) :
    ComponentPresentation E component where
  representative := targetP.representative
  represents := targetP.represents
  comparison := fun {source target} f =>
    (E.transport f).mapIso (change target).symm ≪≫
      sourceP.comparison f ≪≫ change source

@[simp]
theorem changeRepresentatives_representative
    (change : sourceP.RepresentativeChange targetP)
    (b : B) :
    (sourceP.changeRepresentatives targetP change).representative b =
      targetP.representative b :=
  rfl

@[simp]
theorem changeRepresentatives_comparison
    (change : sourceP.RepresentativeChange targetP)
    {a b : B} (f : a ⟶ b) :
    (sourceP.changeRepresentatives targetP change).comparison f =
      (E.transport f).mapIso (change b).symm ≪≫
        sourceP.comparison f ≪≫ change a :=
  rfl

/-- The direct composite comparison is conjugated only at its endpoints
under a representative change. -/
theorem changeRepresentatives_directComparison_hom
    (change : sourceP.RepresentativeChange targetP)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ((sourceP.changeRepresentatives targetP change).directComparison
        f g).hom =
      (E.transport (f ≫ g)).map (change c).inv ≫
        (sourceP.directComparison f g).hom ≫
          (change a).hom :=
  rfl

/-- Inverse form of the direct-comparison endpoint conjugation. -/
theorem changeRepresentatives_directComparison_inv
    (change : sourceP.RepresentativeChange targetP)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ((sourceP.changeRepresentatives targetP change).directComparison
        f g).symm.hom =
      (change a).inv ≫
        (sourceP.directComparison f g).inv ≫
          (E.transport (f ≫ g)).map (change c).hom := by
  simp [directComparison, changeRepresentatives]

/-- The iterated comparison has the same endpoint-conjugation law.  The
only non-definitional step is naturality of the authored compositor. -/
theorem changeRepresentatives_iteratedComparison_hom
    (change : sourceP.RepresentativeChange targetP)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ((sourceP.changeRepresentatives targetP change).iteratedComparison
        f g).hom =
      (E.transport (f ≫ g)).map (change c).inv ≫
        (sourceP.iteratedComparison f g).hom ≫
          (change a).hom := by
  have compositorIsoNaturality :
      (E.compositor f g).app (targetP.representative c) ≪≫
          (E.transport f).mapIso
            ((E.transport g).mapIso (change c).symm) =
        (E.transport (f ≫ g)).mapIso (change c).symm ≪≫
          (E.compositor f g).app
            (sourceP.representative c) := by
    apply Iso.ext
    exact ((E.compositor f g).hom.naturality (change c).inv).symm
  have comparisonIsoCancellation :
      (E.transport f).mapIso
            ((E.transport g).mapIso (change c).symm ≪≫
              sourceP.comparison g ≪≫ change b) ≪≫
          (E.transport f).mapIso (change b).symm ≪≫
            sourceP.comparison f ≪≫ change a =
        (E.transport f).mapIso
              ((E.transport g).mapIso (change c).symm) ≪≫
          (E.transport f).mapIso (sourceP.comparison g) ≪≫
            sourceP.comparison f ≪≫ change a := by
    simp only [Functor.mapIso_trans, Functor.mapIso_symm,
      Iso.trans_assoc, Iso.self_symm_id_assoc]
  have prefixedComparisonIsoCancellation :
      (E.compositor f g).app (targetP.representative c) ≪≫
          ((E.transport f).mapIso
                ((E.transport g).mapIso (change c).symm ≪≫
                  sourceP.comparison g ≪≫ change b) ≪≫
            (E.transport f).mapIso (change b).symm ≪≫
              sourceP.comparison f ≪≫ change a) =
        (E.compositor f g).app (targetP.representative c) ≪≫
          ((E.transport f).mapIso
                ((E.transport g).mapIso (change c).symm) ≪≫
            (E.transport f).mapIso (sourceP.comparison g) ≪≫
              sourceP.comparison f ≪≫ change a) :=
    congrArg
      (fun route =>
        (E.compositor f g).app
            (targetP.representative c) ≪≫ route)
      comparisonIsoCancellation
  have routeIso :
      (sourceP.changeRepresentatives targetP change).iteratedComparison
          f g =
        (E.transport (f ≫ g)).mapIso (change c).symm ≪≫
          (E.compositor f g).app
              (sourceP.representative c) ≪≫
            (E.transport f).mapIso
                (sourceP.comparison g) ≪≫
              sourceP.comparison f ≪≫ change a := by
    unfold iteratedComparison
    dsimp only [changeRepresentatives]
    rw [prefixedComparisonIsoCancellation]
    rw [← Iso.trans_assoc]
    rw [compositorIsoNaturality]
    exact
      Iso.trans_assoc
        ((E.transport (f ≫ g)).mapIso (change c).symm)
        ((E.compositor f g).app (sourceP.representative c))
        ((E.transport f).mapIso (sourceP.comparison g) ≪≫
          sourceP.comparison f ≪≫ change a)
  simpa only [iteratedComparison, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Category.assoc] using
    congrArg Iso.hom routeIso

/-- Exact categorical representative-change law for the factor set.

The new factor is the conjugate of the old factor by the objectwise
isomorphism at the source vertex. -/
theorem factorSet_changeRepresentatives
    (change : sourceP.RepresentativeChange targetP)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (sourceP.changeRepresentatives targetP change).factorSet f g =
      (change a).conjAut (sourceP.factorSet f g) := by
  apply Aut.ext
  rw [Iso.conjAut_hom]
  simp only [factorSet, Iso.trans_hom, Iso.conj_apply]
  rw [changeRepresentatives_directComparison_inv,
    changeRepresentatives_iteratedComparison_hom]
  simp [Category.assoc]

/-- Automorphism transport is equivariant under an objectwise representative
change.  The source and target automorphism groups are compared by the
declared endpoint conjugations. -/
theorem automorphismBandMap_changeRepresentatives
    (change : sourceP.RepresentativeChange targetP)
    {source target : B} (f : source ⟶ target)
    (automorphism : Aut (targetP.representative target)) :
    (change source).symm.conjAut
        ((sourceP.changeRepresentatives targetP change).automorphismBandMap
          f automorphism) =
      sourceP.automorphismBandMap f
        ((change target).symm.conjAut automorphism) := by
  change
    (change source).symm.conjAut
        (((E.transport f).mapIso (change target).symm ≪≫
              sourceP.comparison f ≪≫ change source).conjAut
          ((E.transport f).mapIso automorphism)) =
      (sourceP.comparison f).conjAut
        ((E.transport f).mapIso
          ((change target).symm.conjAut automorphism))
  calc
    _ =
        (((E.transport f).mapIso (change target).symm ≪≫
              sourceP.comparison f ≪≫ change source) ≪≫
            (change source).symm).conjAut
          ((E.transport f).mapIso automorphism) :=
      (Iso.trans_conjAut
        ((E.transport f).mapIso (change target).symm ≪≫
          sourceP.comparison f ≪≫ change source)
        (change source).symm
        ((E.transport f).mapIso automorphism)).symm
    _ =
        ((E.transport f).mapIso (change target).symm ≪≫
          sourceP.comparison f).conjAut
            ((E.transport f).mapIso automorphism) := by
      congr 1
      simp [Iso.trans_assoc]
    _ =
        (sourceP.comparison f).conjAut
          (((E.transport f).mapIso
              (change target).symm).conjAut
            ((E.transport f).mapIso automorphism)) :=
      Iso.trans_conjAut
        ((E.transport f).mapIso (change target).symm)
        (sourceP.comparison f)
        ((E.transport f).mapIso automorphism)
    _ = _ := by
      rw [← Functor.map_conjAut]

/-- The fixed-representative gauge that changes the transported comparisons
into the comparisons selected by `targetP`. -/
def comparisonGaugeTo
    (change : sourceP.RepresentativeChange targetP) :
    (sourceP.changeRepresentatives targetP change).ComparisonGauge :=
  fun f =>
    ((sourceP.changeRepresentatives targetP change).comparison f).symm ≪≫
      targetP.comparison f

@[simp]
theorem comparisonGaugeTo_gauged_comparison
    (change : sourceP.RepresentativeChange targetP)
    {source target : B} (f : source ⟶ target) :
    ((sourceP.changeRepresentatives targetP change).gauged
        (sourceP.comparisonGaugeTo targetP change)).comparison f =
      targetP.comparison f := by
  simp [comparisonGaugeTo, gauged, Iso.trans_assoc]

/-- Two component presentations are equal when their representative
functions agree and their dependent comparison families agree.  The
component-membership fields are propositions and therefore proof
irrelevant. -/
theorem eq_of_representative_and_comparison
    (left right : ComponentPresentation E component)
    (representative :
      left.representative = right.representative)
    (comparison :
      ∀ {source target : B} (f : source ⟶ target),
        HEq (left.comparison f) (right.comparison f)) :
    left = right := by
  cases left with
  | mk leftRepresentative leftRepresents leftComparison =>
      cases right with
      | mk rightRepresentative rightRepresents rightComparison =>
          dsimp at representative comparison ⊢
          cases representative
          have comparisonEquality :
              @leftComparison = @rightComparison := by
            funext source target f
            exact eq_of_heq (@comparison source target f)
          cases comparisonEquality
          rfl

/-- The transported presentation followed by the canonical
fixed-representative comparison gauge is literally the target
presentation. -/
theorem changeRepresentatives_gauged_eq
    (change : sourceP.RepresentativeChange targetP) :
    (sourceP.changeRepresentatives targetP change).gauged
        (sourceP.comparisonGaugeTo targetP change) =
      targetP := by
  apply eq_of_representative_and_comparison
  · rfl
  · intro source target f
    exact heq_of_eq
      (sourceP.comparisonGaugeTo_gauged_comparison
        targetP change f)

end ComponentPresentation

namespace FixedAbelianBand

variable
  {sourceP targetP : ComponentPresentation E component}

/-- Transport a declared fixed commutative band along an objectwise change
of representatives.

The coefficient functor is retained literally.  Only the fiberwise
identification is precomposed with conjugation from the new representative
back to the old one.
-/
def changeRepresentatives
    (band : FixedAbelianBand sourceP)
    (targetP : ComponentPresentation E component)
    (change : sourceP.RepresentativeChange targetP) :
    FixedAbelianBand (sourceP.changeRepresentatives targetP change) where
  coefficients := band.coefficients
  identification := fun b =>
    (change b).symm.conjAut.trans (band.identification b)
  pullback_compatibility := by
    intro source target f automorphism
    change
      band.identification source
          ((change source).symm.conjAut
            ((sourceP.changeRepresentatives targetP change).automorphismBandMap
              f automorphism)) =
        LocalCoefficientH2.pullback band.coefficients f
          (band.identification target
            ((change target).symm.conjAut automorphism))
    rw [sourceP.automorphismBandMap_changeRepresentatives
      targetP change f automorphism]
    exact
      band.pullback_compatibility f
        ((change target).symm.conjAut automorphism)

/-- Transporting the band and the presentation together leaves the
coefficient-valued factor two-cochain literally unchanged. -/
theorem factorSetTwoCochain_changeRepresentatives
    (band : FixedAbelianBand sourceP)
    (targetP : ComponentPresentation E component)
    (change : sourceP.RepresentativeChange targetP) :
    ((band.changeRepresentatives targetP change).factorSetTwoCochain :
        LocalCoefficientH2.TwoCochain band.coefficients) =
      (band.factorSetTwoCochain :
        LocalCoefficientH2.TwoCochain band.coefficients) := by
  funext a b c f g
  change
    band.identification a
        ((change a).symm.conjAut
          ((sourceP.changeRepresentatives targetP change).factorSet
            f g)) =
      band.identification a (sourceP.factorSet f g)
  rw [sourceP.factorSet_changeRepresentatives targetP change f g]
  rw [← Iso.trans_conjAut]
  congr 1
  apply Aut.ext
  simp [Iso.conjAut_hom, Iso.conj_apply]

/-- Cocycle-subgroup form of literal representative-change invariance. -/
theorem factorSetTwoCocycle_changeRepresentatives
    (band : FixedAbelianBand sourceP)
    (targetP : ComponentPresentation E component)
    (change : sourceP.RepresentativeChange targetP) :
    (band.changeRepresentatives targetP change).factorSetTwoCocycle =
      band.factorSetTwoCocycle := by
  apply Subtype.ext
  exact band.factorSetTwoCochain_changeRepresentatives targetP change

end FixedAbelianBand

/-- Changing representatives and transporting the declared band by
conjugation leaves the selected-nerve obstruction class unchanged in the
same coefficient quotient. -/
theorem fixedAbelianBandClass_changeRepresentatives
    {sourceP targetP : ComponentPresentation E component}
    (band : FixedAbelianBand sourceP)
    (change : sourceP.RepresentativeChange targetP) :
    fixedAbelianBandClass
        (band.changeRepresentatives targetP change) =
      fixedAbelianBandClass band := by
  change
    LocalCoefficientH2.selectedNerveH2Class band.coefficients
        (band.changeRepresentatives targetP change).factorSetTwoCocycle =
      LocalCoefficientH2.selectedNerveH2Class band.coefficients
        band.factorSetTwoCocycle
  rw [band.factorSetTwoCocycle_changeRepresentatives targetP change]

/-- Full presentation-independence theorem for a declared transported band.

The target band is not arbitrary: it is the source band transported through
the supplied representative isomorphisms and the exact comparison gauge
determined by the target presentation.  Under that declared identification,
the obstruction class is independent of both representatives and
comparisons.
-/
theorem fixedAbelianBandClass_changePresentation
    {sourceP targetP : ComponentPresentation E component}
    (band : FixedAbelianBand sourceP)
    (change : sourceP.RepresentativeChange targetP) :
    fixedAbelianBandClass
        ((band.changeRepresentatives targetP change).gauged
          (sourceP.comparisonGaugeTo targetP change)) =
      fixedAbelianBandClass band := by
  rw [fixedAbelianBandClass_gauged]
  exact fixedAbelianBandClass_changeRepresentatives band change

/-- A neutral categorical factor set has trivial fixed-band class.  Identity
normalization is not needed for this one-way implication. -/
theorem fixedAbelianBandClass_eq_one_of_isNeutral
    {presentation : ComponentPresentation E component}
    (band : FixedAbelianBand presentation)
    (neutral : presentation.IsNeutral) :
    fixedAbelianBandClass band = 1 := by
  apply
    (fixedAbelianBandClass_eq_one_iff_exists_primitive band).2
  refine ⟨1, ?_⟩
  funext a b c f g
  have factorIsOne :
      presentation.factorSet f g = 1 := by
    apply Aut.ext
    exact neutral f g
  simp [LocalCoefficientH2.coboundary₁,
    FixedAbelianBand.factorSetTwoCochain, factorIsOne]

/-- Component-level form of the fixed-band obstruction theorem.

For an identity-normalized starting presentation carrying a declared fixed
commutative band, the selected-nerve class vanishes exactly when the
underlying compatible component is not gauge-obstructed.

The reverse direction chooses objectwise isomorphisms to an arbitrary
identity-normalized neutral witness, transports the band by conjugation,
and then uses the exact comparison gauge determined by that witness.
No coefficient system is compared without this declared transport.
-/
theorem fixedAbelianBandClass_eq_one_iff_component_unobstructed
    {presentation : ComponentPresentation E component}
    (band : FixedAbelianBand presentation)
    (identityNormalized : presentation.IdentityNormalized) :
    fixedAbelianBandClass band = 1 ↔
      ¬ ComponentGaugeObstruction E component := by
  constructor
  · intro classVanishing
    obtain ⟨gauge, gaugedIdentity, gaugedNeutral⟩ :=
      (fixedAbelianBandClass_eq_one_iff_exists_normalized_neutralGauge
        band identityNormalized).1 classVanishing
    exact
      not_not_intro
        ⟨presentation.gauged gauge, gaugedIdentity, gaugedNeutral⟩
  · intro componentUnobstructed
    have neutralWitnessExists :
        ∃ targetP : ComponentPresentation E component,
          targetP.IdentityNormalized ∧ targetP.IsNeutral :=
      Classical.not_not.mp componentUnobstructed
    obtain ⟨targetP, _targetIdentity, targetNeutral⟩ :=
      neutralWitnessExists
    let change : presentation.RepresentativeChange targetP :=
      presentation.someRepresentativeChange targetP
    let transportedBand :
        FixedAbelianBand
          (presentation.changeRepresentatives targetP change) :=
      band.changeRepresentatives targetP change
    let gauge :
        (presentation.changeRepresentatives targetP change).ComparisonGauge :=
      presentation.comparisonGaugeTo targetP change
    let finalBand :
        FixedAbelianBand
          ((presentation.changeRepresentatives targetP change).gauged
            gauge) :=
      transportedBand.gauged gauge
    have finalPresentationEq :
        (presentation.changeRepresentatives targetP change).gauged
            gauge =
          targetP := by
      exact presentation.changeRepresentatives_gauged_eq targetP change
    have finalNeutral :
        ((presentation.changeRepresentatives targetP change).gauged
          gauge).IsNeutral := by
      rw [finalPresentationEq]
      exact targetNeutral
    have finalClassVanishing :
        fixedAbelianBandClass finalBand = 1 :=
      fixedAbelianBandClass_eq_one_of_isNeutral finalBand finalNeutral
    calc
      fixedAbelianBandClass band =
          fixedAbelianBandClass finalBand := by
            symm
            exact
              fixedAbelianBandClass_changePresentation band change
      _ = 1 := finalClassVanishing

end VerificationKernel.Mechanics.Obstruction

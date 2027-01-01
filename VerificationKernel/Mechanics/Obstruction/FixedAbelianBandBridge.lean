import VerificationKernel.Mechanics.Obstruction.ComponentGaugeObstruction
import VerificationKernel.Mechanics.Obstruction.FactorSetCoherence
import VerificationKernel.Mechanics.Obstruction.LocalCoefficientH2

/-!
# The categorical fixed-abelian-band bridge

This file connects the categorical factor set of one chosen compatible
component presentation to the explicit selected-nerve degree-two quotient.

A `FixedAbelianBand` is declared data:

* a contravariant functor `Bᵒᵖ ⥤ CommGrpCat`;
* a multiplicative identification of every representative automorphism
  group with the corresponding coefficient group; and
* the exact square saying that categorical `automorphismBandMap` agrees with
  coefficient pullback under those identifications.

No cocycle hypothesis is supplied.  The coefficient-valued factor set is a
two-cocycle because `ComponentPresentation.factorSet_cocycle` has already
proved the noncommutative categorical identity.  Applying the declared
multiplicative identifications and their transport square produces the
twisted abelian cocycle equation.

The reserved top-level `fixedAbelianBandClass` is then literally the image of
that derived cocycle in

`SelectedNerveH2 = Z² / B²`.

Its identity criterion says exactly that the factor cocycle has a literal
band-valued degree-one primitive `c` with `δc = ω`.  It does **not** identify
that primitive with a neutralizing comparison gauge.  With the gauge
orientation used by the categorical calculus, neutralization satisfies
`δb * ω = 1`, so a primitive `δc = ω` corresponds to the inverse gauge
`b = c⁻¹`.  This file does not prove that gauge-change bridge.

No comparison-choice independence, cover independence, sheaf cohomology,
nonabelian cohomology, gerbe, higher-descent, or general cohomology claim is
made.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Obstruction

universe u v uF vF w

open VerificationKernel.Mechanics.Descent

variable {B : Type u} [Category.{v} B]
variable {E : NormalizedGroupoidTransport.{u, v, uF, vF} B}
variable {component : CompatibleComponent E}

/-- A fixed transported abelian band for one representative-level component
presentation.

The automorphism groups are not assumed commutative before this declaration.
Their fiberwise multiplicative equivalences to objects of `CommGrpCat` are
the explicit fixed-band hypothesis.
-/
structure FixedAbelianBand
    (presentation : ComponentPresentation E component) where
  coefficients : Bᵒᵖ ⥤ CommGrpCat.{w}
  identification :
    ∀ b : B,
      Aut (presentation.representative b) ≃*
        coefficients.obj (Opposite.op b)
  pullback_compatibility :
    ∀ {source target : B} (f : source ⟶ target)
      (automorphism :
        Aut (presentation.representative target)),
      identification source
          (presentation.automorphismBandMap f automorphism) =
        LocalCoefficientH2.pullback coefficients f
          (identification target automorphism)

namespace FixedAbelianBand

variable {presentation : ComponentPresentation E component}

/-- A fixed-band identification preserves the explicitly typed categorical
automorphism product. -/
theorem identification_automorphismProduct
    (band : FixedAbelianBand presentation)
    (b : B)
    (first second : Aut (presentation.representative b)) :
    band.identification b
        (ComponentPresentation.automorphismProduct first second) =
      band.identification b first *
        band.identification b second := by
  change
    band.identification b (first * second) =
      band.identification b first *
        band.identification b second
  exact map_mul (band.identification b) first second

/-- The categorical factor set, transported into the declared abelian band.
-/
def factorSetTwoCochain
    (band : FixedAbelianBand presentation) :
    LocalCoefficientH2.TwoCochain band.coefficients :=
  fun f g =>
    band.identification _
      (presentation.factorSet f g)

/-- The band-valued factor set satisfies the twisted two-cocycle equation.

This theorem derives the equation from categorical factor-set coherence; it
does not accept a supplied cocycle proof.
-/
theorem factorSetTwoCochain_isTwoCocycle
    (band : FixedAbelianBand presentation) :
    LocalCoefficientH2.IsTwoCocycle band.coefficients
      (band.factorSetTwoCochain) := by
  intro a b c d f g h
  change
    band.identification a (presentation.factorSet f g) *
          band.identification a
            (presentation.factorSet (f ≫ g) h) =
      LocalCoefficientH2.pullback band.coefficients f
            (band.identification b
              (presentation.factorSet g h)) *
        band.identification a
          (presentation.factorSet f (g ≫ h))
  calc
    _ =
        band.identification a
          (ComponentPresentation.automorphismProduct
            (presentation.factorSet f g)
            (presentation.factorSet (f ≫ g) h)) := by
          symm
          exact
            band.identification_automorphismProduct a
              (presentation.factorSet f g)
              (presentation.factorSet (f ≫ g) h)
    _ =
        band.identification a
          (ComponentPresentation.automorphismProduct
            (presentation.automorphismBandMap f
              (presentation.factorSet g h))
            (presentation.factorSet f (g ≫ h))) := by
          rw [presentation.factorSet_cocycle f g h]
    _ =
        band.identification a
            (presentation.automorphismBandMap f
              (presentation.factorSet g h)) *
          band.identification a
            (presentation.factorSet f (g ≫ h)) := by
          exact
            band.identification_automorphismProduct a
              (presentation.automorphismBandMap f
                (presentation.factorSet g h))
              (presentation.factorSet f (g ≫ h))
    _ = _ := by
          rw [band.pullback_compatibility f
            (presentation.factorSet g h)]

/-- The derived factor set as an element of the selected-nerve cocycle
subgroup `Z²`. -/
def factorSetTwoCocycle
    (band : FixedAbelianBand presentation) :
    LocalCoefficientH2.TwoCocycles band.coefficients :=
  ⟨band.factorSetTwoCochain,
    band.factorSetTwoCochain_isTwoCocycle⟩

end FixedAbelianBand

/-- The fixed-abelian-band obstruction class of one chosen categorical
component presentation.

This is the reserved top-level class.  It is relative to the declared band
and the chosen presentation; no comparison-choice invariance is asserted.
-/
def fixedAbelianBandClass
    {presentation : ComponentPresentation E component}
    (band : FixedAbelianBand presentation) :
    LocalCoefficientH2.SelectedNerveH2 band.coefficients :=
  LocalCoefficientH2.selectedNerveH2Class band.coefficients
    band.factorSetTwoCocycle

/-- The fixed-band class is the identity exactly when the derived factor set
has a literal band-valued degree-one primitive.

This is a statement about `δc = ω`.  It is intentionally not labeled a full
neutralization theorem; under the categorical gauge convention, the
corresponding neutralizing gauge is the inverse cochain.
-/
theorem fixedAbelianBandClass_eq_one_iff_exists_primitive
    {presentation : ComponentPresentation E component}
    (band : FixedAbelianBand presentation) :
    fixedAbelianBandClass band = 1 ↔
      ∃ primitive : LocalCoefficientH2.OneCochain band.coefficients,
        (LocalCoefficientH2.coboundary₁ band.coefficients primitive :
            LocalCoefficientH2.TwoCochain band.coefficients) =
          (band.factorSetTwoCochain :
            LocalCoefficientH2.TwoCochain band.coefficients) := by
  exact
    LocalCoefficientH2.selectedNerveH2Class_eq_one_iff_exists_coboundary₁
      band.coefficients band.factorSetTwoCocycle

end VerificationKernel.Mechanics.Obstruction

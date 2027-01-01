import VerificationKernel.Mechanics.Obstruction.FixedAbelianBandBridge
import VerificationKernel.Mechanics.Obstruction.GaugeChangeNeutralization
import VerificationKernel.Mechanics.Obstruction.NormalizedFixedBandPrimitive

/-!
# Fixed-band gauge invariance and scoped neutralization

Fix one compatible component, one representative in every fiber, and one
declared transported commutative band.  Changing only the comparison
isomorphisms by

```
β'_f = β_f ≪≫ b_f
```

changes the band-valued factor cocycle by

```
ω' = δb * ω.
```

The multiplier `δb` is a literal selected-nerve coboundary, so the
fixed-band degree-two class is unchanged.

The orientation agrees with the categorical neutralization theorem:
`b` neutralizes exactly when `δb * ω = 1`.  Thus a class-vanishing witness
`δc = ω` produces the inverse gauge `c⁻¹`.  When the starting presentation
is identity-normalized, the separately proved factor degeneracy theorem
forces `c_(𝟙)=1`; hence the inverse gauge preserves identity normalization.

All results are relative to the same representatives and the transported
fixed band constructed below.  No independence under a change of
representatives, cover independence, `H¹` torsor classification, sheaf
cohomology, or nonabelian cohomology claim is made.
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
variable {presentation : ComponentPresentation E component}

namespace ComponentPresentation

/-- Changing comparisons conjugates the old automorphism-band transport by
the gauge value at the source. -/
theorem gauged_automorphismBandMap
    (presentation : ComponentPresentation E component)
    (gauge : presentation.ComparisonGauge)
    {source target : B} (f : source ⟶ target)
    (automorphism : Aut (presentation.representative target)) :
    (presentation.gauged gauge).automorphismBandMap f automorphism =
      (gauge f).conjAut
        (presentation.automorphismBandMap f automorphism) := by
  change
    (presentation.comparison f ≪≫ gauge f).conjAut
        ((E.transport f).mapIso automorphism) =
      (gauge f).conjAut
        ((presentation.comparison f).conjAut
          ((E.transport f).mapIso automorphism))
  exact
    Iso.trans_conjAut
      (presentation.comparison f)
      (gauge f)
      ((E.transport f).mapIso automorphism)

end ComponentPresentation

namespace FixedAbelianBand

/-- Inner conjugation disappears after passage through a declared
commutative-band identification. -/
theorem identification_conjAut
    (band : FixedAbelianBand presentation)
    (b : B)
    (conjugator automorphism :
      Aut (presentation.representative b)) :
    band.identification b
        (conjugator.conjAut automorphism) =
      band.identification b automorphism := by
  have conjugationFormula :
      conjugator.conjAut automorphism =
        ComponentPresentation.automorphismProduct
          (ComponentPresentation.automorphismProduct
            conjugator automorphism)
          conjugator⁻¹ := by
    simp only [ComponentPresentation.automorphismProduct_eq_trans]
    rw [show conjugator⁻¹ = conjugator.symm from rfl]
    apply Aut.ext
    simp [Iso.conjAut_hom, Iso.conj_apply]
  rw [conjugationFormula]
  rw [band.identification_automorphismProduct,
    band.identification_automorphismProduct, map_inv]
  simp [mul_assoc]

/-- Transport the same fixed commutative band across a fixed-representative
change of comparison isomorphisms. -/
def gauged
    (band : FixedAbelianBand presentation)
    (gauge : presentation.ComparisonGauge) :
    FixedAbelianBand (presentation.gauged gauge) where
  coefficients := band.coefficients
  identification := fun b =>
    { toFun := fun automorphism =>
        band.identification b automorphism
      invFun := fun coefficient =>
        (band.identification b).symm coefficient
      left_inv := fun automorphism =>
        (band.identification b).symm_apply_apply automorphism
      right_inv := fun coefficient =>
        (band.identification b).apply_symm_apply coefficient
      map_mul' := by
        intro first second
        exact map_mul (band.identification b) first second }
  pullback_compatibility := by
    intro source target f automorphism
    change
      band.identification source
          ((presentation.gauged gauge).automorphismBandMap f
            automorphism) =
        LocalCoefficientH2.pullback band.coefficients f
          (band.identification target automorphism)
    rw [presentation.gauged_automorphismBandMap gauge f automorphism]
    exact
      (band.identification_conjAut source
        (gauge f)
        (presentation.automorphismBandMap f automorphism)).trans
          (band.pullback_compatibility f automorphism)

/-- Map a comparison gauge into the declared coefficient band. -/
def gaugeOneCochain
    (band : FixedAbelianBand presentation)
    (gauge : presentation.ComparisonGauge) :
    LocalCoefficientH2.OneCochain band.coefficients :=
  fun f => band.identification _ (gauge f)

/-- Lift a band-valued degree-one cochain back to a comparison gauge. -/
def comparisonGaugeOfOneCochain
    (band : FixedAbelianBand presentation)
    (cochain : LocalCoefficientH2.OneCochain band.coefficients) :
    presentation.ComparisonGauge :=
  fun f => (band.identification _).symm (cochain f)

@[simp]
theorem gaugeOneCochain_comparisonGaugeOfOneCochain_apply
    (band : FixedAbelianBand presentation)
    (cochain : LocalCoefficientH2.OneCochain band.coefficients)
    {source target : B} (f : source ⟶ target) :
    band.gaugeOneCochain
        (band.comparisonGaugeOfOneCochain cochain) f =
      cochain f := by
  exact (band.identification source).apply_symm_apply (cochain f)

@[simp]
theorem comparisonGaugeOfOneCochain_gaugeOneCochain_apply
    (band : FixedAbelianBand presentation)
    (gauge : presentation.ComparisonGauge)
    {source target : B} (f : source ⟶ target) :
    band.comparisonGaugeOfOneCochain
        (band.gaugeOneCochain gauge) f =
      gauge f := by
  exact (band.identification source).symm_apply_apply (gauge f)

/-- Pointwise inverse of a comparison gauge. -/
def inverseGauge
    (gauge : presentation.ComparisonGauge) :
    presentation.ComparisonGauge :=
  fun f => (gauge f)⁻¹

@[simp]
theorem gaugeOneCochain_inverseGauge_apply
    (band : FixedAbelianBand presentation)
    (gauge : presentation.ComparisonGauge)
    {source target : B} (f : source ⟶ target) :
    band.gaugeOneCochain (inverseGauge gauge) f =
      (band.gaugeOneCochain gauge f)⁻¹ := by
  exact map_inv (band.identification source) (gauge f)

/-- The comparison gauge associated to the inverse of a band-valued
degree-one cochain.  This is the gauge with the orientation required to
neutralize a factor cocycle represented by `δc`. -/
def neutralizingGaugeOfOneCochain
    (band : FixedAbelianBand presentation)
    (cochain : LocalCoefficientH2.OneCochain band.coefficients) :
    presentation.ComparisonGauge :=
  inverseGauge (band.comparisonGaugeOfOneCochain cochain)

@[simp]
theorem gaugeOneCochain_neutralizingGaugeOfOneCochain_apply
    (band : FixedAbelianBand presentation)
    (cochain : LocalCoefficientH2.OneCochain band.coefficients)
    {source target : B} (f : source ⟶ target) :
    band.gaugeOneCochain
        (band.neutralizingGaugeOfOneCochain cochain) f =
      (cochain f)⁻¹ := by
  simp [neutralizingGaugeOfOneCochain, inverseGauge,
    gaugeOneCochain, comparisonGaugeOfOneCochain]

/-- Exact fixed-band gauge law:

`ω' = δb * ω`.
-/
theorem factorSetTwoCochain_gauged_apply
    (band : FixedAbelianBand presentation)
    (gauge : presentation.ComparisonGauge)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (band.gauged gauge).factorSetTwoCochain f g =
      LocalCoefficientH2.coboundary₁ band.coefficients
          (band.gaugeOneCochain gauge) f g *
        band.factorSetTwoCochain f g := by
  change
    band.identification a
        ((presentation.gauged gauge).factorSet f g) =
      (band.identification a (gauge f) *
          LocalCoefficientH2.pullback band.coefficients f
            (band.identification b (gauge g)) *
          (band.identification a (gauge (f ≫ g)))⁻¹) *
        band.identification a (presentation.factorSet f g)
  rw [presentation.factorSet_gauged gauge f g]
  rw [band.identification_automorphismProduct,
    band.identification_automorphismProduct,
    band.identification_automorphismProduct,
    map_inv]
  rw [band.pullback_compatibility f (gauge g)]
  ac_rfl

/-- Cocycle-subgroup form of the exact fixed-band gauge law. -/
theorem factorSetTwoCocycle_gauged
    (band : FixedAbelianBand presentation)
    (gauge : presentation.ComparisonGauge) :
    (band.gauged gauge).factorSetTwoCocycle =
      LocalCoefficientH2.coboundaryIntoTwoCocycles band.coefficients
          (band.gaugeOneCochain gauge) *
        band.factorSetTwoCocycle := by
  apply Subtype.ext
  funext a b c f g
  exact band.factorSetTwoCochain_gauged_apply gauge f g

/-- A literal primitive `δc = ω` neutralizes the categorical factor set
after lifting the inverse cochain to a comparison gauge. -/
theorem neutralizingGaugeOfPrimitive_isNeutral
    (band : FixedAbelianBand presentation)
    (cochain : LocalCoefficientH2.OneCochain band.coefficients)
    (primitive :
      (LocalCoefficientH2.coboundary₁ band.coefficients cochain :
          LocalCoefficientH2.TwoCochain band.coefficients) =
        (band.factorSetTwoCochain :
          LocalCoefficientH2.TwoCochain band.coefficients)) :
    (presentation.gauged
      (band.neutralizingGaugeOfOneCochain cochain)).IsNeutral := by
  intro a b c f g
  have primitiveEntry :
      LocalCoefficientH2.coboundary₁ band.coefficients cochain f g =
        band.factorSetTwoCochain f g :=
    congrArg
      (fun ω : LocalCoefficientH2.TwoCochain band.coefficients =>
        ω f g)
      primitive
  have mappedFactorIsOne :
      (band.gauged
          (band.neutralizingGaugeOfOneCochain cochain)).factorSetTwoCochain
            f g =
        1 := by
    rw [band.factorSetTwoCochain_gauged_apply
      (band.neutralizingGaugeOfOneCochain cochain) f g]
    rw [← primitiveEntry]
    simp [LocalCoefficientH2.coboundary₁,
      LocalCoefficientH2.pullback, map_inv,
      mul_comm, mul_left_comm, mul_assoc]
    rfl
  have factorIsOne :
      (presentation.gauged
          (band.neutralizingGaugeOfOneCochain cochain)).factorSet f g =
        1 := by
    apply
      ((band.gauged
        (band.neutralizingGaugeOfOneCochain cochain)).identification a).injective
    change
      (band.gauged
          (band.neutralizingGaugeOfOneCochain cochain)).factorSetTwoCochain
            f g =
        (band.gauged
          (band.neutralizingGaugeOfOneCochain cochain)).identification a 1
    rw [mappedFactorIsOne]
    exact
      (map_one
        ((band.gauged
          (band.neutralizingGaugeOfOneCochain cochain)).identification a)).symm
  rw [factorIsOne]
  rfl

end FixedAbelianBand

/-- Fixed-representative comparison gauges do not change the class in a
declared transported commutative band. -/
theorem fixedAbelianBandClass_gauged
    (band : FixedAbelianBand presentation)
    (gauge : presentation.ComparisonGauge) :
    fixedAbelianBandClass (band.gauged gauge) =
      fixedAbelianBandClass band := by
  have coboundaryClass :
      LocalCoefficientH2.selectedNerveH2Class band.coefficients
          (LocalCoefficientH2.coboundaryIntoTwoCocycles
            band.coefficients (band.gaugeOneCochain gauge)) =
        1 :=
    (LocalCoefficientH2.selectedNerveH2Class_eq_one_iff
      band.coefficients
      (LocalCoefficientH2.coboundaryIntoTwoCocycles
        band.coefficients (band.gaugeOneCochain gauge))).2
      ⟨band.gaugeOneCochain gauge, rfl⟩
  change
    LocalCoefficientH2.selectedNerveH2Class band.coefficients
        (band.gauged gauge).factorSetTwoCocycle =
      LocalCoefficientH2.selectedNerveH2Class band.coefficients
        band.factorSetTwoCocycle
  rw [band.factorSetTwoCocycle_gauged gauge]
  change
    QuotientGroup.mk' (LocalCoefficientH2.TwoCoboundaries band.coefficients)
        (LocalCoefficientH2.coboundaryIntoTwoCocycles
            band.coefficients (band.gaugeOneCochain gauge) *
          band.factorSetTwoCocycle) =
      QuotientGroup.mk' (LocalCoefficientH2.TwoCoboundaries band.coefficients)
        band.factorSetTwoCocycle
  rw [map_mul]
  change
    LocalCoefficientH2.selectedNerveH2Class band.coefficients
          (LocalCoefficientH2.coboundaryIntoTwoCocycles
            band.coefficients (band.gaugeOneCochain gauge)) *
        LocalCoefficientH2.selectedNerveH2Class band.coefficients
          band.factorSetTwoCocycle =
      LocalCoefficientH2.selectedNerveH2Class band.coefficients
        band.factorSetTwoCocycle
  rw [coboundaryClass, one_mul]

/-- For an identity-normalized presentation, vanishing of the declared
fixed-band class is exactly the existence of a fixed-representative
comparison gauge producing an identity-normalized neutral presentation.

The forward direction uses the inverse of a literal primitive.  The reverse
direction uses gauge invariance and the unit degree-one cochain.  This is
relative to the declared band and the fixed representatives.
-/
theorem fixedAbelianBandClass_eq_one_iff_exists_normalized_neutralGauge
    (band : FixedAbelianBand presentation)
    (identityNormalized : presentation.IdentityNormalized) :
    fixedAbelianBandClass band = 1 ↔
      ∃ gauge : presentation.ComparisonGauge,
        (presentation.gauged gauge).IdentityNormalized ∧
          (presentation.gauged gauge).IsNeutral := by
  constructor
  · intro classVanishing
    obtain ⟨primitive, primitiveEquation⟩ :=
      (fixedAbelianBandClass_eq_one_iff_exists_primitive band).1
        classVanishing
    let gauge : presentation.ComparisonGauge :=
      band.neutralizingGaugeOfOneCochain primitive
    refine ⟨gauge, ?_, ?_⟩
    · apply
        (presentation.gauged_identityNormalized_iff gauge).2
      apply
        (presentation.isIdentityNormalizing_iff_identity_one
          identityNormalized gauge).2
      intro b
      have primitiveIdentity :
          primitive (𝟙 b) = 1 :=
        band.primitive_identity_eq_one
          identityNormalized primitive primitiveEquation b
      simp [gauge, FixedAbelianBand.neutralizingGaugeOfOneCochain,
        FixedAbelianBand.inverseGauge,
        FixedAbelianBand.comparisonGaugeOfOneCochain,
        primitiveIdentity]
    · exact
        band.neutralizingGaugeOfPrimitive_isNeutral
          primitive primitiveEquation
  · rintro ⟨gauge, _identityNormalized, neutral⟩
    rw [← fixedAbelianBandClass_gauged band gauge]
    apply
      (fixedAbelianBandClass_eq_one_iff_exists_primitive
        (band.gauged gauge)).2
    refine ⟨1, ?_⟩
    funext a b c f g
    have factorIsOne :
        (presentation.gauged gauge).factorSet f g = 1 := by
      apply Aut.ext
      exact neutral f g
    simp [LocalCoefficientH2.coboundary₁,
      FixedAbelianBand.factorSetTwoCochain, factorIsOne]
    exact
      (map_one ((band.gauged gauge).identification a)).symm

end VerificationKernel.Mechanics.Obstruction

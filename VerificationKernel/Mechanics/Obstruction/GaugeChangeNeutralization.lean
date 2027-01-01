import VerificationKernel.Mechanics.Obstruction.FactorSetCoherence

/-!
# Comparison gauges and exact factor-set neutralization

Fix a representative-level presentation of one compatible component.  A
comparison gauge changes only the chosen arrow comparison:

```
β'_f = β_f ≪≫ b_f,
```

where `b_f` is an automorphism of the representative over the source of
`f`.  The representatives, their component equations, and the authored
pseudofunctor cells are unchanged.

With Mathlib's function-composition convention for categorical
automorphisms, the transformed factor set is

```
ω'(f,g) =
  b_f * α_f(b_g) * ω(f,g) * b_(f ≫ g)⁻¹.
```

This is a noncommutative identity.  No commutativity, fixed band, or
cohomology quotient is used.  The final bridge in this file is therefore
the literal degree-one primitive statement: a comparison gauge supplies
an identity-normalized neutral presentation exactly when its displayed
factor-system expression is trivial and its identity comparison is the
authored unitor.

For later comparison with the selected abelian-band complex, orientation
matters once more.  That complex uses
`δb(f,g) = b_f * α_f(b_g) * b_(f ≫ g)⁻¹`; consequently a comparison gauge
neutralizes `ω` when `δb = ω⁻¹`.  A witness `δc = ω` therefore supplies the
inverse comparison gauge `c⁻¹`, not `c` itself.

This file does not claim independence under a change of representatives,
identify the nonabelian gauge orbit with an `H²`, or compare a selected
abelian-band class with arbitrary groupoid, cover, or sheaf cohomology.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Obstruction

universe u v uF vF

open VerificationKernel.Mechanics.Descent

variable {B : Type u} [Category.{v} B]
variable {E : NormalizedGroupoidTransport.{u, v, uF, vF} B}
variable {component : CompatibleComponent E}

namespace ComponentPresentation

/-- An arrow-indexed change of comparison for fixed representatives.

For `f : source ⟶ target`, the gauge value is an automorphism of the
representative over `source`, so it can be postcomposed with the original
comparison.
-/
abbrev ComparisonGauge
    (presentation : ComponentPresentation E component) :=
  ∀ {source target : B} (_f : source ⟶ target),
    Aut (presentation.representative source)

/-- Change only the selected comparison isomorphisms by a comparison
gauge. -/
def gauged
    (presentation : ComponentPresentation E component)
    (gauge : presentation.ComparisonGauge) :
    ComponentPresentation E component where
  representative := presentation.representative
  represents := presentation.represents
  comparison := fun f => presentation.comparison f ≪≫ gauge f

@[simp]
theorem gauged_representative
    (presentation : ComponentPresentation E component)
    (gauge : presentation.ComparisonGauge)
    (b : B) :
    (presentation.gauged gauge).representative b =
      presentation.representative b :=
  rfl

@[simp]
theorem gauged_comparison
    (presentation : ComponentPresentation E component)
    (gauge : presentation.ComparisonGauge)
    {source target : B} (f : source ⟶ target) :
    (presentation.gauged gauge).comparison f =
      presentation.comparison f ≪≫ gauge f :=
  rfl

/-- Exact noncommutative change-of-comparisons law.

The order is not cosmetic.  Mathlib has
`(first * second).hom = second.hom ≫ first.hom`, so the right side traces
the categorical path

```
b_(f ≫ g)⁻¹ ; ω(f,g) ; α_f(b_g) ; b_f.
```
-/
theorem factorSet_gauged
    (presentation : ComponentPresentation E component)
    (gauge : presentation.ComparisonGauge)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (presentation.gauged gauge).factorSet f g =
      automorphismProduct
        (automorphismProduct
          (automorphismProduct
            (gauge f)
            (presentation.automorphismBandMap f (gauge g)))
          (presentation.factorSet f g))
        ((gauge (f ≫ g))⁻¹) := by
  simp only [automorphismProduct_eq_trans]
  rw [show (gauge (f ≫ g))⁻¹ = (gauge (f ≫ g)).symm from rfl]
  apply Aut.ext
  simp [gauged, factorSet, directComparison, iteratedComparison,
    automorphismBandMap, Iso.conjAut_hom, Iso.conj_apply,
    Category.assoc]
  exact Category.assoc _ _ _

/-- The literal condition that the gauged identity comparisons are the
authored pseudofunctor unitors. -/
def ComparisonGauge.IsIdentityNormalizing
    (presentation : ComponentPresentation E component)
    (gauge : presentation.ComparisonGauge) :
    Prop :=
  ∀ b : B,
    ((presentation.comparison (𝟙 b) ≪≫ gauge (𝟙 b)).hom) =
      (E.unitor b).hom.app (presentation.representative b)

/-- The unique identity-arrow gauge value which turns the selected
comparison into the authored unitor. -/
def requiredIdentityGauge
    (presentation : ComponentPresentation E component)
    (b : B) :
    Aut (presentation.representative b) :=
  (presentation.comparison (𝟙 b)).symm ≪≫
    (E.unitor b).app (presentation.representative b)

/-- Identity normalization is an exact boundary condition on the
degree-one gauge: its value on every identity arrow is uniquely forced. -/
theorem isIdentityNormalizing_iff_identity_values
    (presentation : ComponentPresentation E component)
    (gauge : presentation.ComparisonGauge) :
    gauge.IsIdentityNormalizing ↔
      ∀ b : B, gauge (𝟙 b) = presentation.requiredIdentityGauge b := by
  constructor
  · intro normalized b
    apply Aut.ext
    apply (cancel_epi (presentation.comparison (𝟙 b)).hom).1
    simpa [requiredIdentityGauge, Category.assoc] using normalized b
  · intro values b
    rw [values b]
    simp [requiredIdentityGauge]

/-- If the original presentation is already identity-normalized, the
forced identity-arrow gauge is the trivial automorphism. -/
theorem requiredIdentityGauge_eq_one
    (presentation : ComponentPresentation E component)
    (identityNormalized : presentation.IdentityNormalized)
    (b : B) :
    presentation.requiredIdentityGauge b = 1 := by
  apply Aut.ext
  change
    (presentation.comparison (𝟙 b)).inv ≫
        (E.unitor b).hom.app (presentation.representative b) =
      𝟙 (presentation.representative b)
  rw [← identityNormalized b]
  simp

/-- For an identity-normalized starting presentation, preserving identity
normalization is exactly the normalized-cochain condition `b_(𝟙)=1`.

This is the precise identity-degeneracy statement needed before comparing
the noncommutative gauge equation with a normalized abelian cochain
complex.
-/
theorem isIdentityNormalizing_iff_identity_one
    (presentation : ComponentPresentation E component)
    (identityNormalized : presentation.IdentityNormalized)
    (gauge : presentation.ComparisonGauge) :
    gauge.IsIdentityNormalizing ↔
      ∀ b : B, gauge (𝟙 b) = 1 := by
  rw [presentation.isIdentityNormalizing_iff_identity_values gauge]
  constructor
  · intro values b
    simpa [presentation.requiredIdentityGauge_eq_one identityNormalized b]
      using values b
  · intro values b
    rw [presentation.requiredIdentityGauge_eq_one identityNormalized b]
    exact values b

/-- The literal noncommutative degree-one primitive equation for the
factor system.

This is deliberately not called a coboundary or an `H²` class: without a
declared fixed abelian band, it is exactly an arrow-indexed gauge equation
and nothing stronger.  Under the later commutative-band convention it says
that the coboundary of this gauge is the inverse factor set.
-/
def ComparisonGauge.IsFactorPrimitive
    (presentation : ComponentPresentation E component)
    (gauge : presentation.ComparisonGauge) :
    Prop :=
  ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
    (automorphismProduct
      (automorphismProduct
        (automorphismProduct
          (gauge f)
          (presentation.automorphismBandMap f (gauge g)))
        (presentation.factorSet f g))
      ((gauge (f ≫ g))⁻¹)).hom =
      𝟙 (presentation.representative a)

/-- A normalized literal primitive: the gauge is trivial on identity
arrows and solves the full noncommutative factor equation. -/
def ComparisonGauge.IsNormalizedFactorPrimitive
    (presentation : ComponentPresentation E component)
    (gauge : presentation.ComparisonGauge) :
    Prop :=
  (∀ b : B, gauge (𝟙 b) = 1) ∧ gauge.IsFactorPrimitive

/-- Identity normalization of the gauged presentation is exactly the
identity part of the gauge equation. -/
theorem gauged_identityNormalized_iff
    (presentation : ComponentPresentation E component)
    (gauge : presentation.ComparisonGauge) :
    (presentation.gauged gauge).IdentityNormalized ↔
      gauge.IsIdentityNormalizing := by
  rfl

/-- Factor-set neutrality of the gauged presentation is exactly the
literal degree-one primitive equation. -/
theorem gauged_isNeutral_iff
    (presentation : ComponentPresentation E component)
    (gauge : presentation.ComparisonGauge) :
    (presentation.gauged gauge).IsNeutral ↔
      gauge.IsFactorPrimitive := by
  constructor
  · intro neutral a b c f g
    rw [← presentation.factorSet_gauged gauge f g]
    exact neutral f g
  · intro primitive a b c f g
    rw [presentation.factorSet_gauged gauge f g]
    exact primitive f g

/-- Exact scoped neutralization bridge for fixed representatives.

It records both degree-zero normalization and degree-one factor
neutralization.  No abelian coefficient system or quotient-class
interpretation is required.
-/
theorem gauge_yields_normalized_neutral_iff
    (presentation : ComponentPresentation E component)
    (gauge : presentation.ComparisonGauge) :
    (presentation.gauged gauge).IdentityNormalized ∧
        (presentation.gauged gauge).IsNeutral ↔
      gauge.IsIdentityNormalizing ∧ gauge.IsFactorPrimitive := by
  rw [presentation.gauged_identityNormalized_iff gauge,
    presentation.gauged_isNeutral_iff gauge]

/-- For an already identity-normalized presentation, normalized literal
degree-one primitives are exactly the gauges producing
identity-normalized neutral presentations. -/
theorem normalizedFactorPrimitive_iff_gauged_normalized_neutral
    (presentation : ComponentPresentation E component)
    (identityNormalized : presentation.IdentityNormalized)
    (gauge : presentation.ComparisonGauge) :
    gauge.IsNormalizedFactorPrimitive ↔
      (presentation.gauged gauge).IdentityNormalized ∧
        (presentation.gauged gauge).IsNeutral := by
  rw [presentation.gauge_yields_normalized_neutral_iff gauge]
  exact
    and_congr
      (presentation.isIdentityNormalizing_iff_identity_one
        identityNormalized gauge).symm
      Iff.rfl

end ComponentPresentation

end VerificationKernel.Mechanics.Obstruction

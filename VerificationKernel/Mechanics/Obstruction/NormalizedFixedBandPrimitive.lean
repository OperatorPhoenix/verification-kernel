import VerificationKernel.Mechanics.Obstruction.IdentityNormalizedFactorSet
import VerificationKernel.Mechanics.Obstruction.FixedAbelianBandBridge

/-!
# Normalization forced by a fixed-band primitive

For an identity-normalized component presentation, both degenerate entries
of the categorical factor set are identities.  Consequently, a literal
fixed-band primitive

`coboundary₁ c = factorSetTwoCochain`

is automatically normalized on identity arrows.  This is derived by
evaluating the primitive equation on the doubly degenerate pair; it is not
an additional cochain hypothesis.

The file also records the coefficient-level inversion law needed to pass
from a primitive of the factor cochain to a primitive of its pointwise
inverse.  No comparison-gauge construction or gauge-invariance result is
included here.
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

namespace FixedAbelianBand

/-- Pointwise inversion commutes with the multiplicative degree-one
coboundary for a commutative local coefficient system. -/
theorem coboundary₁_pointwiseInverse
    (band : FixedAbelianBand presentation)
    (cochain : LocalCoefficientH2.OneCochain band.coefficients) :
    (LocalCoefficientH2.coboundary₁ band.coefficients
        (fun f => (cochain f)⁻¹) :
      LocalCoefficientH2.TwoCochain band.coefficients) =
      fun {source middle target : B}
          (f : source ⟶ middle) (g : middle ⟶ target) =>
        (LocalCoefficientH2.coboundary₁ band.coefficients
          cochain f g)⁻¹ := by
  funext a b c f g
  simp only [LocalCoefficientH2.coboundary₁, map_inv,
    mul_inv_rev, inv_inv]
  simp [mul_comm]

/-- A literal primitive of the inverse factor cochain is obtained by
pointwise inversion. -/
theorem coboundary₁_pointwiseInverse_eq_factorSetTwoCochain_inverse
    (band : FixedAbelianBand presentation)
    (primitive : LocalCoefficientH2.OneCochain band.coefficients)
    (primitiveEquation :
      (LocalCoefficientH2.coboundary₁ band.coefficients primitive :
          LocalCoefficientH2.TwoCochain band.coefficients) =
        (band.factorSetTwoCochain :
          LocalCoefficientH2.TwoCochain band.coefficients)) :
    (LocalCoefficientH2.coboundary₁ band.coefficients
        (fun f => (primitive f)⁻¹) :
      LocalCoefficientH2.TwoCochain band.coefficients) =
      fun {source middle target : B}
          (f : source ⟶ middle) (g : middle ⟶ target) =>
        (band.factorSetTwoCochain f g)⁻¹ := by
  rw [band.coboundary₁_pointwiseInverse primitive]
  exact
    congrArg
      (fun twoCochain :
          LocalCoefficientH2.TwoCochain band.coefficients =>
        fun {source middle target : B}
            (f : source ⟶ middle) (g : middle ⟶ target) =>
          (twoCochain f g)⁻¹)
      primitiveEquation

/-- Identity normalization of the presentation forces every literal
fixed-band primitive to be normalized on identity arrows. -/
theorem primitive_identity_eq_one
    (band : FixedAbelianBand presentation)
    (identityNormalized : presentation.IdentityNormalized)
    (primitive : LocalCoefficientH2.OneCochain band.coefficients)
    (primitiveEquation :
      (LocalCoefficientH2.coboundary₁ band.coefficients primitive :
          LocalCoefficientH2.TwoCochain band.coefficients) =
        (band.factorSetTwoCochain :
          LocalCoefficientH2.TwoCochain band.coefficients))
    (b : B) :
    primitive (𝟙 b) = 1 := by
  have identityEquation :=
    congrArg
      (fun cochain : LocalCoefficientH2.TwoCochain band.coefficients =>
        cochain (𝟙 b) (𝟙 b))
      primitiveEquation
  simpa [LocalCoefficientH2.coboundary₁,
    LocalCoefficientH2.pullback,
    factorSetTwoCochain,
    presentation.factorSet_id_left identityNormalized (𝟙 b),
    mul_assoc] using identityEquation

end FixedAbelianBand

end VerificationKernel.Mechanics.Obstruction

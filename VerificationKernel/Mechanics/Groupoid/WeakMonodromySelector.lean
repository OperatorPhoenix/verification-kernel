import VerificationKernel.Mechanics.Descent.CartesianSectionRestriction
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.CategoryTheory.SingleObj

/-!
# Weak monodromy selectors

This file is a deliberately thin normalization layer over the already proved
cartesian-section construction.  A weak monodromy selector is not a new
descent object: it is exactly the groupoid of cartesian sections of an authored
normalized groupoid transport law.

For a one-object base `SingleObj G`, transport is contravariant.  We therefore
freeze the covariant-coordinate convention

`rho_g := E.transport (g⁻¹)`.

With that convention, the selector is the homotopy-fixed-point groupoid of the
weak `G`-action encoded by `E`.  Its morphism equation is inherited literally
from the cartesian-section naturality equation.

This unit does **not** construct quotient actions, choose quotient
representatives, iterate selectors, add controls, or specialize the generic
construction to any application.  Presentation invariance is also left at its
proper generic seam: the current descent API provides restriction along a base
functor, but not yet the theorem that restriction along a base equivalence is
an equivalence of cartesian-section groupoids.
-/

noncomputable section

open CategoryTheory

namespace VerificationKernel.Mechanics.Groupoid

open VerificationKernel.Mechanics.Descent

universe uB vB uF vF uG

/-- The weak monodromy selector of a normalized groupoid transport law.

This is definitionally the already established cartesian-section groupoid.
-/
abbrev WeakMonodromySelector
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B) :=
  CartesianSectionGroupoid E

/-- Homotopy fixed points of the weak action encoded by normalized transport
over the one-object category of `G`.

The terminology changes; the underlying groupoid does not.
-/
abbrev HomotopyFixedPoints
    (G : Type uG) [Group G]
    (E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G)) :=
  WeakMonodromySelector E

/-- The covariant-coordinate action functor.

Since `E.transport` is contravariant, the covariant coordinate attached to
`g : G` is exactly `rho_g := E.transport (g⁻¹)`.
-/
def covariantActionFunctor
    {G : Type uG} [Group G]
    (E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G))
    (g : G) :
    E.Fiber (SingleObj.star G) ⥤ E.Fiber (SingleObj.star G) :=
  E.transport
    (show SingleObj.star G ⟶ SingleObj.star G from g⁻¹)

/-- The authored weak unit cell in covariant coordinates. -/
def covariantActionUnitor
    {G : Type uG} [Group G]
    (E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G)) :
    covariantActionFunctor E 1 ≅ 𝟭 (E.Fiber (SingleObj.star G)) := by
  simpa [covariantActionFunctor, SingleObj.id_as_one] using
    E.unitor (SingleObj.star G)

/-- The authored weak multiplication cell in covariant coordinates.

The order on the right is forced by functor composition:
`rho_(g * h) ≅ rho_h ⋙ rho_g`.
-/
def covariantActionCompositor
    {G : Type uG} [Group G]
    (E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G))
    (g h : G) :
    covariantActionFunctor E (g * h) ≅
      covariantActionFunctor E h ⋙ covariantActionFunctor E g := by
  simpa [covariantActionFunctor, SingleObj.comp_as_mul] using
    E.compositor
      (show SingleObj.star G ⟶ SingleObj.star G from g⁻¹)
      (show SingleObj.star G ⟶ SingleObj.star G from h⁻¹)

/-- The equivariance comparison carried by one homotopy fixed point, written
in the frozen covariant coordinate `rho_g = E.transport (g⁻¹)`.
-/
def covariantComparison
    {G : Type uG} [Group G]
    {E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G)}
    (sigma : HomotopyFixedPoints G E)
    (g : G) :
    (covariantActionFunctor E g).obj (sigma.obj (SingleObj.star G)) ≅
      sigma.obj (SingleObj.star G) :=
  sigma.comparison
    (show SingleObj.star G ⟶ SingleObj.star G from g⁻¹)

/-- Cartesian sections and one-object homotopy fixed points are the same
groupoid, hence are related by the reflexive equivalence.
-/
def cartesianSections_equiv_homotopyFixedPoints
    {G : Type uG} [Group G]
    (E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G)) :
    CartesianSectionGroupoid E ≌ HomotopyFixedPoints G E :=
  CategoryTheory.Equivalence.refl

@[simp]
theorem cartesianSections_equiv_homotopyFixedPoints_functor
    {G : Type uG} [Group G]
    (E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G)) :
    (cartesianSections_equiv_homotopyFixedPoints E).functor = 𝟭 _ :=
  rfl

@[simp]
theorem cartesianSections_equiv_homotopyFixedPoints_obj
    {G : Type uG} [Group G]
    (E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G))
    (sigma : CartesianSectionGroupoid E) :
    (cartesianSections_equiv_homotopyFixedPoints E).functor.obj sigma = sigma :=
  rfl

@[simp]
theorem cartesianSections_equiv_homotopyFixedPoints_map
    {G : Type uG} [Group G]
    (E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G))
    {source target : CartesianSectionGroupoid E}
    (eta : source ⟶ target) :
    (cartesianSections_equiv_homotopyFixedPoints E).functor.map eta = eta :=
  rfl

/-- The single-object base functor induced by inclusion of a subgroup. -/
def subgroupBaseInclusion
    {G : Type uG} [Group G]
    (H : Subgroup G) :
    SingleObj H ⥤ SingleObj G :=
  H.subtype.toFunctor

/-- Restrict a weak action from `G` to a subgroup `H`. -/
abbrev subgroupRestrictedTransport
    {G : Type uG} [Group G]
    (E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G))
    (H : Subgroup G) :
    NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj H) :=
  E.pullback (subgroupBaseInclusion H)

/-- Base-change restriction of homotopy fixed points along a subgroup
inclusion.  This is exactly the existing cartesian-section restriction
functor.
-/
def homotopyFixedPointRestriction
    {G : Type uG} [Group G]
    (E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G))
    (H : Subgroup G) :
    HomotopyFixedPoints G E ⥤
      HomotopyFixedPoints H (subgroupRestrictedTransport E H) :=
  cartesianSectionRestriction E (subgroupBaseInclusion H)

@[simp]
theorem homotopyFixedPointRestriction_obj
    {G : Type uG} [Group G]
    (E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G))
    (H : Subgroup G)
    (sigma : HomotopyFixedPoints G E) :
    (homotopyFixedPointRestriction E H).obj sigma =
      cartesianSectionRestrictionObj E (subgroupBaseInclusion H) sigma :=
  rfl

@[simp]
theorem homotopyFixedPointRestriction_map
    {G : Type uG} [Group G]
    (E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G))
    (H : Subgroup G)
    {source target : HomotopyFixedPoints G E}
    (eta : source ⟶ target) :
    (homotopyFixedPointRestriction E H).map eta =
      cartesianSectionRestrictionMap E (subgroupBaseInclusion H) eta :=
  rfl

/-- Exact intertwining equation for a morphism of homotopy fixed points.

This is not an additional assumption: it is the section-morphism naturality
equation evaluated at the base arrow `g⁻¹`.
-/
theorem homotopyFixedPointHom_intertwines
    {G : Type uG} [Group G]
    {E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G)}
    {source target : HomotopyFixedPoints G E}
    (eta : source ⟶ target)
    (g : G) :
    (covariantActionFunctor E g).map
          ((eta.app (SingleObj.star G)).hom) ≫
        (covariantComparison target g).hom =
      (covariantComparison source g).hom ≫
        (eta.app (SingleObj.star G)).hom :=
  eta.naturality
    (show SingleObj.star G ⟶ SingleObj.star G from g⁻¹)

/-- Automorphism specialization of the exact intertwining equation. -/
theorem homotopyFixedPointAutomorphism_intertwines
    {G : Type uG} [Group G]
    {E : NormalizedGroupoidTransport.{0, uG, uF, vF} (SingleObj G)}
    (sigma : HomotopyFixedPoints G E)
    (eta : sigma ⟶ sigma)
    (g : G) :
    (covariantActionFunctor E g).map
          ((eta.app (SingleObj.star G)).hom) ≫
        (covariantComparison sigma g).hom =
      (covariantComparison sigma g).hom ≫
        (eta.app (SingleObj.star G)).hom :=
  homotopyFixedPointHom_intertwines eta g

end VerificationKernel.Mechanics.Groupoid

import VerificationKernel.Mechanics.Descent.CechDescentGroupoid

/-!
# Restriction and evaluation of cartesian sections

This file constructs the canonical pullback functor on cartesian sections.
For a functor `q : U ⥤ B` between base categories and an authored
groupoid-valued transport law `E` on `B`, a section of `E` restricts to a
section of the literal composite pseudofunctor `E.pullback q`.

The identity and composition proofs below use the `mapId` and `mapComp`
cells of that composite pseudofunctor.  In particular, this is not a
strictification of `E.pullback q`.

The file also exposes evaluation at one base object and the exact
restriction--evaluation equation.  It makes no effectivity, gluing, site,
or hyperdescent claim.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe uB vB uU vU uF vF

variable
    {B : Type uB} [Category.{vB} B]
    {U : Type uU} [Category.{vU} U]

/-- The fiber selected by the composite pseudofunctor is the original
fiber at the image object.  This equality is stated at the bundled
`Cat` level so its category structure, not merely its carrier type, is
retained. -/
theorem pullbackFiberCat_eq
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    (q : U ⥤ B)
    (u : U) :
    (E.pullback q).pseudofunctor.obj
        (CategoryTheory.LocallyDiscrete.mk (Opposite.op u)) =
      E.pseudofunctor.obj
        (CategoryTheory.LocallyDiscrete.mk (Opposite.op (q.obj u))) := by
  rfl

/-- Transport along equal base arrows is canonically isomorphic. -/
def transportIsoOfEq
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {source target : B}
    {f g : source ⟶ target}
    (h : f = g) :
    E.transport f ≅ E.transport g := by
  simpa [
    NormalizedGroupoidTransport.transport,
    NormalizedGroupoidTransport.baseArrow
  ] using
    Cat.Hom.toNatIso
      (E.pseudofunctor.map₂Iso
        (eqToIso
          (congrArg
            (fun k => NormalizedGroupoidTransport.baseArrow k)
            h)))

/-- A section comparison respects equality of its base arrow, with the
induced transport isomorphism made explicit. -/
theorem CartesianSectionGroupoid.comparison_hom_eq_of_eq
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    (sigma : CartesianSectionGroupoid E)
    {source target : B}
    {f g : source ⟶ target}
    (h : f = g) :
    (sigma.comparison f).hom =
      (transportIsoOfEq E h).hom.app (sigma.obj target) ≫
        (sigma.comparison g).hom := by
  subst g
  simp [transportIsoOfEq]
  exact (Category.id_comp _).symm

/-- The pullback unitor is the equality-transport cell for `q.map_id`
followed by the original authored unitor. -/
theorem pullback_unitor_eq
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    (q : U ⥤ B)
    (u : U) :
    (E.pullback q).unitor u =
      transportIsoOfEq E (q.map_id u) ≪≫
        E.unitor (q.obj u) := by
  ext x
  simp [
    transportIsoOfEq,
    NormalizedGroupoidTransport.pullback,
    NormalizedGroupoidTransport.unitor,
    NormalizedGroupoidTransport.transport,
    NormalizedGroupoidTransport.baseArrow,
    Pseudofunctor.comp,
    Pseudofunctor.mapId',
    PrelaxFunctor.comp,
    PrelaxFunctor.map₂Iso_eqToIso,
    PrelaxFunctorStruct.comp,
    Prefunctor.comp,
    Functor.toPseudofunctor,
    Functor.op,
    pseudofunctorOfIsLocallyDiscrete
  ]
  change (𝟙 _ ≫ _ ≫ _) = (_ ≫ 𝟙 _ ≫ _)
  simp only [Category.id_comp, Cat.eqToHom_app]
  rfl

/-- The pullback compositor is the equality-transport cell for
`q.map_comp` followed by the original authored compositor. -/
theorem pullback_compositor_eq
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    (q : U ⥤ B)
    {a b c : U}
    (f : a ⟶ b)
    (g : b ⟶ c) :
    (E.pullback q).compositor f g =
      transportIsoOfEq E (q.map_comp f g) ≪≫
        E.compositor (q.map f) (q.map g) := by
  ext x
  simp [
    transportIsoOfEq,
    NormalizedGroupoidTransport.pullback,
    NormalizedGroupoidTransport.compositor,
    NormalizedGroupoidTransport.transport,
    NormalizedGroupoidTransport.baseArrow,
    Pseudofunctor.comp,
    Pseudofunctor.mapComp',
    PrelaxFunctor.comp,
    PrelaxFunctor.map₂Iso_eqToIso,
    PrelaxFunctorStruct.comp,
    Prefunctor.comp,
    Functor.toPseudofunctor,
    Functor.op,
    pseudofunctorOfIsLocallyDiscrete
  ]
  change (𝟙 _ ≫ _ ≫ _) = (_ ≫ 𝟙 _ ≫ _)
  simp only [Category.id_comp, Cat.eqToHom_app]
  rfl

/-- Pull one cartesian section back along a functor of base categories.

The comparison over `f` is the original comparison over `q.map f`.
The proof obligations are discharged against the literal unit and
composition cells of `q.op.toPseudofunctor.comp E.pseudofunctor`.
-/
def cartesianSectionRestrictionObj
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    (q : U ⥤ B)
    (sigma : CartesianSectionGroupoid E) :
    CartesianSectionGroupoid (E.pullback q) := by
  refine
    { obj := fun u => sigma.obj (q.obj u)
      comparison := fun {source target} f => ?_
      identity := ?_
      composition := ?_ }
  · change
      (E.transport (q.map f)).obj (sigma.obj (q.obj target)) ≅
        sigma.obj (q.obj source)
    exact sigma.comparison (q.map f)
  · intro u
    change
      (sigma.comparison (q.map (𝟙 u))).hom =
        ((E.pullback q).unitor u).hom.app
          (sigma.obj (q.obj u))
    rw [
      CartesianSectionGroupoid.comparison_hom_eq_of_eq
        E sigma (q.map_id u),
      sigma.identity,
      pullback_unitor_eq E q u
    ]
    rfl
  · intro a b c f g
    change
      (sigma.comparison (q.map (f ≫ g))).hom =
        ((E.pullback q).compositor f g).hom.app
            (sigma.obj (q.obj c)) ≫
          (E.transport (q.map f)).map
              (sigma.comparison (q.map g)).hom ≫
            (sigma.comparison (q.map f)).hom
    rw [
      CartesianSectionGroupoid.comparison_hom_eq_of_eq
        E sigma (q.map_comp f g),
      sigma.composition,
      pullback_compositor_eq E q f g
    ]
    simp only [Iso.trans_hom, NatTrans.comp_app]
    exact (Category.assoc _ _ (_ ≫ _)).symm

/-- Pull one invertible modification back pointwise along the base
functor. -/
def cartesianSectionRestrictionMap
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    (q : U ⥤ B)
    {source target : CartesianSectionGroupoid E}
    (eta : source ⟶ target) :
    cartesianSectionRestrictionObj E q source ⟶
      cartesianSectionRestrictionObj E q target where
  app := fun u => eta.app (q.obj u)
  naturality := by
    intro a b f
    change
      (E.transport (q.map f)).map (eta.app (q.obj b)).hom ≫
          (target.comparison (q.map f)).hom =
        (source.comparison (q.map f)).hom ≫
          (eta.app (q.obj a)).hom
    exact eta.naturality (q.map f)

/-- Canonical restriction of cartesian sections along a functor of base
categories. -/
def cartesianSectionRestriction
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    (q : U ⥤ B) :
    CartesianSectionGroupoid E ⥤
      CartesianSectionGroupoid (E.pullback q) where
  obj := cartesianSectionRestrictionObj E q
  map := cartesianSectionRestrictionMap E q
  map_id := by
    intro sigma
    apply CartesianSectionGroupoid.Hom.ext
    intro u
    rfl
  map_comp := by
    intro first second third eta theta
    apply CartesianSectionGroupoid.Hom.ext
    intro u
    rfl

/-- Evaluation of a cartesian section at one base object. -/
def cartesianSectionEvaluation
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    (b : B) :
    CartesianSectionGroupoid E ⥤ E.Fiber b where
  obj := fun sigma => sigma.obj b
  map := fun eta => (eta.app b).hom
  map_id := by
    intro sigma
    rfl
  map_comp := by
    intro first second third eta theta
    rfl

/-- Restriction followed by evaluation upstairs is exactly evaluation
downstairs at the image base object. -/
theorem cartesianSectionRestriction_comp_evaluation
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    (q : U ⥤ B)
    (u : U) :
    cartesianSectionRestriction E q ⋙
        cartesianSectionEvaluation (E.pullback q) u =
      cartesianSectionEvaluation E (q.obj u) := by
  rfl

end VerificationKernel.Mechanics.Descent

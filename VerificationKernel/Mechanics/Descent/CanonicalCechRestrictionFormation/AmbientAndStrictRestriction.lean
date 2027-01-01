import VerificationKernel.Mechanics.Descent.CartesianSectionRestriction
import VerificationKernel.Mechanics.Descent.FiniteCechDegreeEquivalence

/-!
# Canonical Čech restriction formation: ambient and strict restriction

Canonical ambient pullback transport, direct-versus-iterated pullback
compositors, and canonical restriction along a strictly commuting augmentation
square.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category
open scoped Simplicial

namespace VerificationKernel.Mechanics.Descent

universe uB vB uD vD uF vF u

/-! ## Canonical ambient restriction -/

/-- The transport in a literal pullback is equal to the original
transport along the mapped base arrow.
-/
abbrev pullbackTransport_eq
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {D : Type uD} [Category.{vD} D]
    (augmentation : D ⥤ B)
    {source target : D}
    (f : source ⟶ target) :
    (E.pullback augmentation).transport f =
      E.transport (augmentation.map f) := by
  change
    E.transport (augmentation.map f) =
      E.transport (augmentation.map f)
  rfl

/-- Isomorphism form of `pullbackTransport_eq`, with the equality
transport retained in the component types.
-/
def pullbackTransportIso
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {D : Type uD} [Category.{vD} D]
    (augmentation : D ⥤ B)
    {source target : D}
    (f : source ⟶ target) :
    (E.pullback augmentation).transport f ≅
      E.transport (augmentation.map f) :=
  eqToIso (pullbackTransport_eq E augmentation f)

/-- Restriction followed by evaluation is the original evaluation at the
image base object.
-/
abbrev canonicalAmbientEvaluation_eq
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {D : Type uD} [Category.{vD} D]
    (augmentation : D ⥤ B)
    (d : D) :
    cartesianSectionRestriction E augmentation ⋙
        CartesianSectionGroupoid.evaluation
          (E := E.pullback augmentation) d =
      CartesianSectionGroupoid.evaluation
        (E := E) (augmentation.obj d) := by
  rfl

/-- Isomorphism form of `canonicalAmbientEvaluation_eq`. -/
def canonicalAmbientEvaluationIso
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {D : Type uD} [Category.{vD} D]
    (augmentation : D ⥤ B)
    (d : D) :
    cartesianSectionRestriction E augmentation ⋙
        CartesianSectionGroupoid.evaluation
          (E := E.pullback augmentation) d ≅
      CartesianSectionGroupoid.evaluation
        (E := E) (augmentation.obj d) :=
  eqToIso (canonicalAmbientEvaluation_eq E augmentation d)

set_option backward.isDefEq.respectTransparency false in
/-- The provenance package carried by literal restriction of cartesian
sections along one augmentation.

All three provenance cells are the canonical ones already built by
`cartesianSectionRestriction`; no unrelated functor is supplied.
-/
def canonicalAmbientSectionRestriction
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {D : Type uD} [Category.{vD} D]
    (augmentation : D ⥤ B) :
    AmbientSectionRestriction E augmentation where
  functor := cartesianSectionRestriction E augmentation
  evaluationIso := fun d =>
    eqToIso (canonicalAmbientEvaluation_eq E augmentation d)
  transportIso := fun f =>
    eqToIso (pullbackTransport_eq E augmentation f)
  comparison_value := by
    intro sigma source target f
    dsimp [
      cartesianSectionRestriction,
      cartesianSectionRestrictionObj,
      CartesianSectionGroupoid.evaluation,
      canonicalAmbientEvaluation_eq,
      pullbackTransport_eq
    ]
    simp
    exact (Category.comp_id _).symm

@[simp]
theorem canonicalAmbientSectionRestriction_functor
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {D : Type uD} [Category.{vD} D]
    (augmentation : D ⥤ B) :
    (canonicalAmbientSectionRestriction E augmentation).functor =
      cartesianSectionRestriction E augmentation :=
  rfl

/-! ## The direct-versus-iterated pullback boundary -/

/-- Iterated and direct pullback select the same fiber category. -/
theorem pullback_pullback_fiber_eq
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (baseMap : D ⥤ C)
    (d : D) :
    ((E.pullback sourceAugmentation).pullback baseMap).Fiber d =
      (E.pullback (baseMap ⋙ sourceAugmentation)).Fiber d := by
  rfl

/-- Iterated and direct pullback have the same transport functor on every
base arrow. -/
theorem pullback_pullback_transport_eq
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (baseMap : D ⥤ C)
    {source target : D}
    (f : source ⟶ target) :
    ((E.pullback sourceAugmentation).pullback baseMap).transport f =
      (E.pullback (baseMap ⋙ sourceAugmentation)).transport f := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The unitor of iterated pullback agrees with the unitor of direct
pullback along the composite base functor.

This is a pseudofunctor coherence statement, not definitional equality.
-/
theorem pullback_pullback_unitor_eq
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (baseMap : D ⥤ C)
    (d : D) :
    ((E.pullback sourceAugmentation).pullback baseMap).unitor d =
      (E.pullback (baseMap ⋙ sourceAugmentation)).unitor d := by
  rw [
    pullback_unitor_eq (E.pullback sourceAugmentation) baseMap d,
    pullback_unitor_eq E sourceAugmentation (baseMap.obj d),
    pullback_unitor_eq E (baseMap ⋙ sourceAugmentation) d
  ]
  ext x
  simp [
    transportIsoOfEq,
    NormalizedGroupoidTransport.transport,
    NormalizedGroupoidTransport.baseArrow,
    PrelaxFunctor.map₂Iso_eqToIso,
    eqToIso.hom
  ]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The compositor of iterated pullback agrees with the compositor of
direct pullback along the composite base functor.

This is the second exact coherence cell needed by face restriction.
-/
theorem pullback_pullback_compositor_eq
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (baseMap : D ⥤ C)
    {a b c : D}
    (f : a ⟶ b)
    (g : b ⟶ c) :
    ((E.pullback sourceAugmentation).pullback baseMap).compositor f g =
      (E.pullback (baseMap ⋙ sourceAugmentation)).compositor f g := by
  rw [
    pullback_compositor_eq
      (E.pullback sourceAugmentation) baseMap f g,
    pullback_compositor_eq E sourceAugmentation
      (baseMap.map f) (baseMap.map g),
    pullback_compositor_eq E
      (baseMap ⋙ sourceAugmentation) f g
  ]
  ext x
  simp [
    transportIsoOfEq,
    NormalizedGroupoidTransport.transport,
    NormalizedGroupoidTransport.baseArrow,
    PrelaxFunctor.map₂Iso_eqToIso,
    eqToIso.hom
  ]

/-! ## Canonical restriction along a strictly commuting augmentation -/

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a section along `baseMap`, landing in the direct pullback
along the composite augmentation.

The object and arrow transports are literally the ordinary restriction.
Only the identity and composition laws require the two coherence lemmas
above.
-/
def cartesianSectionRestrictionCompositeObj
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (baseMap : D ⥤ C)
    (sigma :
      CartesianSectionGroupoid
        (E.pullback sourceAugmentation)) :
    CartesianSectionGroupoid
      (E.pullback (baseMap ⋙ sourceAugmentation)) := by
  let restricted :=
    cartesianSectionRestrictionObj
      (E.pullback sourceAugmentation) baseMap sigma
  refine
    { obj := restricted.obj
      comparison := restricted.comparison
      identity := ?_
      composition := ?_ }
  · intro d
    rw [← pullback_pullback_unitor_eq
      E sourceAugmentation baseMap d]
    exact restricted.identity d
  · intro a b c f g
    rw [← pullback_pullback_compositor_eq
      E sourceAugmentation baseMap f g]
    exact restricted.composition f g

/-- Restrict one invertible modification along a strictly commuting
augmentation.
-/
def cartesianSectionRestrictionCompositeMap
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (baseMap : D ⥤ C)
    {source target :
      CartesianSectionGroupoid
        (E.pullback sourceAugmentation)}
    (eta : source ⟶ target) :
    cartesianSectionRestrictionCompositeObj
        E sourceAugmentation baseMap source ⟶
      cartesianSectionRestrictionCompositeObj
        E sourceAugmentation baseMap target where
  app := fun d => eta.app (baseMap.obj d)
  naturality := by
    intro a b f
    exact eta.naturality (baseMap.map f)

/-- Canonical section restriction from one augmented base to the direct
pullback along a composite augmentation.
-/
def cartesianSectionRestrictionComposite
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    (sourceAugmentation : C ⥤ B)
    (baseMap : D ⥤ C) :
    CartesianSectionGroupoid (E.pullback sourceAugmentation) ⥤
      CartesianSectionGroupoid
        (E.pullback (baseMap ⋙ sourceAugmentation)) where
  obj :=
    cartesianSectionRestrictionCompositeObj
      E sourceAugmentation baseMap
  map :=
    cartesianSectionRestrictionCompositeMap
      E sourceAugmentation baseMap
  map_id := by
    intro sigma
    apply CartesianSectionGroupoid.Hom.ext
    intro d
    rfl
  map_comp := by
    intro first second third eta theta
    apply CartesianSectionGroupoid.Hom.ext
    intro d
    rfl

set_option backward.isDefEq.respectTransparency false in
/--
Canonical restriction is strictly compositional at the section-functor
level once both codomains are written using direct composite pullback.

The non-strict pseudofunctor coherence has already been paid for in
`cartesianSectionRestrictionCompositeObj`; no additional comparison choice
is introduced here.
-/
theorem cartesianSectionRestrictionComposite_comp
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    {D : Type*} [Category D]
    {F : Type*} [Category F]
    (augmentation : C ⥤ B)
    (first : D ⥤ C)
    (second : F ⥤ D) :
    cartesianSectionRestrictionComposite E augmentation first ⋙
        cartesianSectionRestrictionComposite
          E (first ⋙ augmentation) second =
      cartesianSectionRestrictionComposite
        E augmentation (second ⋙ first) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along the identity base functor is the identity section
functor once the direct composite pullback is reduced. -/
theorem cartesianSectionRestrictionComposite_id
    {B : Type uB} [Category.{vB} B]
    (E : NormalizedGroupoidTransport.{uB, vB, uF, vF} B)
    {C : Type*} [Category C]
    (augmentation : C ⥤ B) :
    cartesianSectionRestrictionComposite E augmentation (𝟭 C) =
      𝟭 (CartesianSectionGroupoid (E.pullback augmentation)) := by
  rfl

end VerificationKernel.Mechanics.Descent

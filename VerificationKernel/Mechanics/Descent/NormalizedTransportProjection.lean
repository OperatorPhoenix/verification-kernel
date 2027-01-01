import VerificationKernel.Mechanics.Descent.MarkedGrothendieckDescent

/-!
# Normalized transport projections

This file introduces the minimal covariant morphism between two
`NormalizedGroupoidTransport`s over the same base.  A
`NormalizedTransportProjection S T` consists of:

* a functor `S.Fiber b ⥤ T.Fiber b` in every fiber;
* an invertible square comparing that functor with contravariant transport;
* compatibility of the square with the authored transport unitors; and
* compatibility of the squares with the authored transport compositors.

The squares are natural isomorphisms, not objectwise equalities, and the two
coherence laws retain the authored pseudofunctor cells.  They are exactly
the data needed to send a cartesian section of `S` to a cartesian section of
`T`.

The category-of-elements transport of a coherent marking has such a
projection to its underlying transport.  Its fiber functors are literally
`CategoryOfElements.π`; its transport squares are identity isomorphisms
because the underlying object and arrow of marking reindexing are
definitionally the original transport.  The nontrivial normalized coherence
is proved from `forget_mapId` and `forget_mapComp`.

No strictification, Čech descent object, selected-cover effectivity, or
local-to-global return theorem is constructed here.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u v uS vS uT vT uM

section ProjectionInterface

variable {B : Type u} [Category.{v} B]
variable
  (S : NormalizedGroupoidTransport.{u, v, uS, vS} B)
  (T : NormalizedGroupoidTransport.{u, v, uT, vT} B)

/-- The authored compositor component with its composite-functor object
expanded to the nested transport object. -/
def normalizedTransportCompositorApp
    (E : NormalizedGroupoidTransport.{u, v, uS, vS} B)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (x : E.Fiber c) :
    (E.transport (f ≫ g)).obj x ≅
      (E.transport f).obj ((E.transport g).obj x) :=
  (E.compositor f g).app x

/-- A normalized pseudonatural projection between contravariant
groupoid-valued transports on the same base.

For `f : a ⟶ b`, `transportIso f` has source

```
S.transport f ⋙ fiberFunctor a
```

and target

```
fiberFunctor b ⋙ T.transport f.
```

This is the normalized form of the usual strong-transformation square.  Its
inverse turns the target-transport of a projected object into the projection
of the source-transported object.  The two equations are the identity and
composition axioms for the displayed orientation.
-/
structure NormalizedTransportProjection where
  fiberFunctor :
    ∀ b : B, S.Fiber b ⥤ T.Fiber b
  transportIso :
    ∀ {source target : B} (f : source ⟶ target),
      S.transport f ⋙ fiberFunctor source ≅
        fiberFunctor target ⋙ T.transport f
  unitor_hom :
    ∀ (b : B) (x : S.Fiber b),
      (fiberFunctor b).map ((S.unitor b).hom.app x) =
        (transportIso (𝟙 b)).hom.app x ≫
          (T.unitor b).hom.app ((fiberFunctor b).obj x)
  compositor_hom :
    ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
      (x : S.Fiber c),
      (transportIso (f ≫ g)).hom.app x ≫
          (T.compositor f g).hom.app
            ((fiberFunctor c).obj x) =
        (fiberFunctor a).map
            ((S.compositor f g).hom.app x) ≫
          (transportIso f).hom.app
              ((S.transport g).obj x) ≫
            (T.transport f).map
              ((transportIso g).hom.app x)

namespace NormalizedTransportProjection

variable {S T}
variable (P : NormalizedTransportProjection S T)

/-- One component of the invertible transport square, with both composite
functor objects expanded. -/
def transportApp
    {source target : B} (f : source ⟶ target)
    (x : S.Fiber target) :
    (P.fiberFunctor source).obj ((S.transport f).obj x) ≅
      (T.transport f).obj ((P.fiberFunctor target).obj x) :=
  (P.transportIso f).app x

/-- Naturality of the transport square in fully expanded fiber notation. -/
theorem transportApp_hom_naturality
    {source target : B} (f : source ⟶ target)
    {x y : S.Fiber target} (k : x ⟶ y) :
    (P.fiberFunctor source).map ((S.transport f).map k) ≫
        (P.transportApp f y).hom =
      (P.transportApp f x).hom ≫
        (T.transport f).map
          ((P.fiberFunctor target).map k) := by
  exact (P.transportIso f).hom.naturality k

/-- Naturality of the inverse transport square in fully expanded fiber
notation. -/
@[reassoc]
theorem transportApp_inv_naturality
    {source target : B} (f : source ⟶ target)
    {x y : S.Fiber target} (k : x ⟶ y) :
    (T.transport f).map
          ((P.fiberFunctor target).map k) ≫
        (P.transportApp f y).inv =
      (P.transportApp f x).inv ≫
        (P.fiberFunctor source).map
          ((S.transport f).map k) := by
  exact (P.transportIso f).inv.naturality k

/-- The stored compositor coherence with all composite-functor objects
expanded. -/
theorem compositor_hom_expanded
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (x : S.Fiber c) :
    (P.transportApp (f ≫ g) x).hom ≫
        (normalizedTransportCompositorApp T f g
          ((P.fiberFunctor c).obj x)).hom =
      (P.fiberFunctor a).map
            (normalizedTransportCompositorApp S f g x).hom ≫
        (P.transportApp f ((S.transport g).obj x)).hom ≫
          (T.transport f).map
            (P.transportApp g x).hom := by
  exact P.compositor_hom f g x

/-- The inverse identity coherence used when projecting a cartesian
comparison. -/
theorem unitor_inv_hom
    (b : B) (x : S.Fiber b) :
    (P.transportApp (𝟙 b) x).inv ≫
        (P.fiberFunctor b).map ((S.unitor b).hom.app x) =
      (T.unitor b).hom.app ((P.fiberFunctor b).obj x) := by
  rw [P.unitor_hom b x]
  change
    (P.transportApp (𝟙 b) x).inv ≫
          (P.transportApp (𝟙 b) x).hom ≫
        (T.unitor b).hom.app ((P.fiberFunctor b).obj x) =
      (T.unitor b).hom.app ((P.fiberFunctor b).obj x)
  simp

/-- The inverse compositor coherence used when projecting a cartesian
comparison.  It is derived from, rather than substituted for, the
strong-transformation orientation stored in the interface. -/
theorem compositor_inv_hom
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (x : S.Fiber c) :
    (P.transportApp (f ≫ g) x).inv ≫
        (P.fiberFunctor a).map
          (normalizedTransportCompositorApp S f g x).hom =
      (normalizedTransportCompositorApp T f g
            ((P.fiberFunctor c).obj x)).hom ≫
        (T.transport f).map
            (P.transportApp g x).inv ≫
          (P.transportApp f ((S.transport g).obj x)).inv := by
  apply
    (cancel_epi (P.transportApp (f ≫ g) x).hom).1
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← Category.assoc]
  rw [P.compositor_hom_expanded f g x]
  simp

/-- The section composition equation with the authored compositor's
composite-functor object expanded. -/
theorem cartesianSection_composition_expanded
    (sigma : CartesianSectionGroupoid S)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (sigma.comparison (f ≫ g)).hom =
      (normalizedTransportCompositorApp S f g
            (sigma.obj c)).hom ≫
        (S.transport f).map (sigma.comparison g).hom ≫
          (sigma.comparison f).hom :=
  sigma.composition f g

/-- Apply a normalized projection to one cartesian section. -/
def mapCartesianSectionObj
    (sigma : CartesianSectionGroupoid S) :
    CartesianSectionGroupoid T where
  obj b :=
    (P.fiberFunctor b).obj (sigma.obj b)
  comparison f :=
    (P.transportApp f (sigma.obj _)).symm ≪≫
      (P.fiberFunctor _).mapIso (sigma.comparison f)
  identity b := by
    change
      (P.transportApp (𝟙 b) (sigma.obj b)).inv ≫
          (P.fiberFunctor b).map
            (sigma.comparison (𝟙 b)).hom =
        (T.unitor b).hom.app
          ((P.fiberFunctor b).obj (sigma.obj b))
    rw [sigma.identity b]
    exact P.unitor_inv_hom b (sigma.obj b)
  composition f g := by
    change
      (P.transportApp (f ≫ g) (sigma.obj _)).inv ≫
          (P.fiberFunctor _).map
            (sigma.comparison (f ≫ g)).hom =
        (normalizedTransportCompositorApp T f g
              ((P.fiberFunctor _).obj (sigma.obj _))).hom ≫
          (T.transport f).map
              ((P.transportApp g (sigma.obj _)).inv ≫
                (P.fiberFunctor _).map
                  (sigma.comparison g).hom) ≫
            (P.transportApp f (sigma.obj _)).inv ≫
              (P.fiberFunctor _).map
                (sigma.comparison f).hom
    rw [cartesianSection_composition_expanded sigma f g]
    rw [Functor.map_comp, Functor.map_comp]
    rw [← Category.assoc]
    rw [P.compositor_inv_hom f g (sigma.obj _)]
    simp only [Category.assoc]
    rw [
      ← P.transportApp_inv_naturality_assoc f
        (sigma.comparison g).hom
    ]
    rw [Functor.map_comp]
    rw [Category.assoc]

/-- Apply a normalized projection pointwise to an invertible modification
of cartesian sections. -/
def mapCartesianSectionMap
    {source target : CartesianSectionGroupoid S}
    (eta : source ⟶ target) :
    P.mapCartesianSectionObj source ⟶
      P.mapCartesianSectionObj target where
  app b :=
    (P.fiberFunctor b).mapIso (eta.app b)
  naturality f := by
    simp only [
      mapCartesianSectionObj,
      Functor.mapIso_hom,
      Iso.trans_hom,
      Iso.symm_hom
    ]
    rw [P.transportApp_inv_naturality_assoc f]
    rw [← Functor.map_comp]
    rw [eta.naturality f]
    rw [Functor.map_comp]
    rw [Category.assoc]

/-- A normalized transport projection induces a functor on cartesian
section groupoids. -/
def mapCartesianSections :
    CartesianSectionGroupoid S ⥤ CartesianSectionGroupoid T where
  obj :=
    P.mapCartesianSectionObj
  map :=
    P.mapCartesianSectionMap
  map_id := by
    intro sigma
    apply CartesianSectionGroupoid.Hom.ext
    intro b
    change
      (P.fiberFunctor b).map (𝟙 _) =
        𝟙 _
    exact (P.fiberFunctor b).map_id _
  map_comp := by
    intro first second third eta theta
    apply CartesianSectionGroupoid.Hom.ext
    intro b
    change
      (P.fiberFunctor b).map
          ((eta.app b).hom ≫ (theta.app b).hom) =
        (P.fiberFunctor b).map (eta.app b).hom ≫
          (P.fiberFunctor b).map (theta.app b).hom
    exact (P.fiberFunctor b).map_comp _ _

/-- The induced section functor evaluates to the declared fiber functor
on the nose. -/
theorem mapCartesianSections_comp_evaluation
    (b : B) :
    P.mapCartesianSections ⋙
        CartesianSectionGroupoid.evaluation (E := T) b =
      CartesianSectionGroupoid.evaluation (E := S) b ⋙
        P.fiberFunctor b :=
  rfl

/-- The comparison arrow of the projected section is exactly the transport
square followed by the image of the original comparison. -/
@[simp]
theorem mapCartesianSectionObj_comparison_hom
    (sigma : CartesianSectionGroupoid S)
    {source target : B} (f : source ⟶ target) :
    ((P.mapCartesianSectionObj sigma).comparison f).hom =
      (P.transportApp f (sigma.obj target)).inv ≫
        (P.fiberFunctor source).map
          (sigma.comparison f).hom :=
  rfl

end NormalizedTransportProjection

end ProjectionInterface

section CategoryOfElementsProjection

variable {B : Type u} [Category.{v} B]
variable {E : NormalizedGroupoidTransport.{u, v, uS, vS} B}
variable
  (M : CoherentTypeValuedMarking.{u, v, uS, vS, uM} E)

abbrev MarkedTotalProjectionSource :=
  CoherentTypeValuedMarking.categoryOfElementsTransport (E := E) M

/-- Forgetting the total authored unitor gives the underlying authored
unitor.  This is the projection's normalized identity coherence. -/
theorem categoryOfElementsProjection_unitor
    (b : B)
    (p : (M.fiberMarking b).Elements) :
    ((((MarkedTotalProjectionSource M).unitor b).hom.app p).val) =
      (E.unitor b).hom.app p.fst := by
  change
    ((𝟙 _ ≫ (M.mapId (Opposite.op b)).hom).toNatTrans.app p).val =
      (E.unitor b).hom.app p.fst
  rw [Category.id_comp]
  exact M.forget_mapId (Opposite.op b) p

/-- Forgetting the total authored compositor gives the underlying authored
compositor.  This is the projection's normalized composition coherence. -/
theorem categoryOfElementsProjection_compositor
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (p : (M.fiberMarking c).Elements) :
    ((((MarkedTotalProjectionSource M).compositor f g).hom.app p).val) =
      (E.compositor f g).hom.app p.fst := by
  change
    ((𝟙 _ ≫
        (M.mapComp
          (x := Opposite.op c)
          (y := Opposite.op b)
          (z := Opposite.op a)
          g.op f.op).hom).toNatTrans.app p).val =
      (E.compositor f g).hom.app p.fst
  rw [Category.id_comp]
  exact
    M.forget_mapComp
      (x := Opposite.op c)
      (y := Opposite.op b)
      (z := Opposite.op a)
      g.op f.op p

/-- The normalized projection from the category-of-elements transport to
its underlying transport.

The transport squares are identity natural isomorphisms because marking
reindexing forgets definitionally to the original transport functor.  The
unitor and compositor fields are nevertheless proved against the authored
cells through `forget_mapId` and `forget_mapComp`.
-/
def categoryOfElementsProjection :
    NormalizedTransportProjection
      (MarkedTotalProjectionSource M) E where
  fiberFunctor b :=
    CategoryOfElements.π (M.fiberMarking b)
  transportIso f :=
    Iso.refl _
  unitor_hom b p := by
    change
      (((MarkedTotalProjectionSource M).unitor b).hom.app p).val =
        𝟙 _ ≫ (E.unitor b).hom.app p.fst
    rw [Category.id_comp]
    exact categoryOfElementsProjection_unitor M b p
  compositor_hom f g p := by
    change
      𝟙 _ ≫ (E.compositor f g).hom.app p.fst =
        (((MarkedTotalProjectionSource M).compositor f g).hom.app p).val ≫
          𝟙 _ ≫ (E.transport f).map (𝟙 _)
    rw [
      Category.id_comp,
      categoryOfElementsProjection_compositor M f g p
    ]
    simp
    exact
      (Category.comp_id
        ((E.compositor f g).hom.app p.fst)).symm

/-- The fiber component of the category-of-elements projection is
literally the canonical forgetful functor. -/
@[simp]
theorem categoryOfElementsProjection_fiberFunctor
    (b : B) :
    (categoryOfElementsProjection M).fiberFunctor b =
      CategoryOfElements.π (M.fiberMarking b) :=
  rfl

/-- Every transport-square component of the category-of-elements
projection is the identity of the underlying transported object. -/
@[simp]
theorem categoryOfElementsProjection_transportIso_hom_app
    {source target : B} (f : source ⟶ target)
    (p : (M.fiberMarking target).Elements) :
    ((categoryOfElementsProjection M).transportIso f).hom.app p =
      𝟙 ((E.transport f).obj p.fst) :=
  rfl

/-- The induced section functor is the canonical coherent forgetful map,
constructed from the normalized projection rather than from an unrelated
pointwise family of functors. -/
def forgetCategoryOfElementsCartesianSections :
    CartesianSectionGroupoid (MarkedTotalProjectionSource M) ⥤
      CartesianSectionGroupoid E :=
  (categoryOfElementsProjection M).mapCartesianSections

@[simp]
theorem forgetCategoryOfElementsCartesianSections_obj_obj
    (sigma :
      CartesianSectionGroupoid (MarkedTotalProjectionSource M))
    (b : B) :
    ((forgetCategoryOfElementsCartesianSections M).obj sigma).obj b =
      (sigma.obj b).fst :=
  rfl

@[simp]
theorem forgetCategoryOfElementsCartesianSections_obj_comparison_hom
    (sigma :
      CartesianSectionGroupoid (MarkedTotalProjectionSource M))
    {source target : B} (f : source ⟶ target) :
    (((forgetCategoryOfElementsCartesianSections M).obj sigma).comparison f).hom =
      (sigma.comparison f).hom.val := by
  change
    𝟙 _ ≫
        (CategoryOfElements.π (M.fiberMarking source)).map
          (sigma.comparison f).hom =
      (sigma.comparison f).hom.val
  simp

end CategoryOfElementsProjection

end VerificationKernel.Mechanics.Descent

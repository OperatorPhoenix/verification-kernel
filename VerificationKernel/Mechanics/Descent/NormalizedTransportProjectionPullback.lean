import VerificationKernel.Mechanics.Descent.NormalizedTransportProjection
import VerificationKernel.Mechanics.Descent.CartesianSectionRestriction

/-!
# Pullback of normalized transport projections

This file proves that a normalized strong transport projection pulls back
canonically along a functor of bases.  For

```
P : NormalizedTransportProjection S T
q : U ⥤ B
```

the pulled-back projection has fiber functor `P.fiberFunctor (q.obj u)` and
transport square `P.transportIso (q.map f)`.  Its normalized identity and
composition laws are not asserted by strict endpoint equality.  They are
derived from the literal authored unitors and compositors of
`S.pullback q` and `T.pullback q`, including the equality-transport cells
for `q.map_id` and `q.map_comp`.

The resulting projection induces the expected functor on cartesian-section
groupoids and exact evaluation formulas.  The final section specializes the
construction to the category-of-elements projection of a coherent marking.

No degree, pair, triple, face, degeneracy, Čech-path, or effectivity theorem
is claimed here.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe uB vB uU vU uS vS uT vT uM

namespace NormalizedTransportProjection

section Pullback

variable
  {B : Type uB} [Category.{vB} B]
  {U : Type uU} [Category.{vU} U]
variable
  {S : NormalizedGroupoidTransport.{uB, vB, uS, vS} B}
  {T : NormalizedGroupoidTransport.{uB, vB, uT, vT} B}
variable
  (P : NormalizedTransportProjection S T)
  (q : U ⥤ B)

/-- A normalized transport square is compatible with transport along an
equality of base arrows.  This is propositional functoriality of the stored
square family, not strict endpoint equality. -/
@[reassoc]
theorem transportApp_hom_naturality_of_eq
    {source target : B}
    {f g : source ⟶ target} (h : f = g)
    (x : S.Fiber target) :
    (P.fiberFunctor source).map
          ((transportIsoOfEq S h).hom.app x) ≫
        (P.transportApp g x).hom =
      (P.transportApp f x).hom ≫
        (transportIsoOfEq T h).hom.app
          ((P.fiberFunctor target).obj x) := by
  subst g
  simp [transportIsoOfEq, transportApp]
  change
    (P.fiberFunctor source).map
          (𝟙 ((S.transport f).obj x)) ≫
        (P.transportApp f x).hom =
      (P.transportApp f x).hom ≫
        𝟙 ((T.transport f).obj
          ((P.fiberFunctor target).obj x))
  simp

/-- The stored normalized identity law with its transport-square component
expanded. -/
theorem unitor_hom_expanded
    (b : B) (x : S.Fiber b) :
    (P.fiberFunctor b).map ((S.unitor b).hom.app x) =
      (P.transportApp (𝟙 b) x).hom ≫
        (T.unitor b).hom.app
          ((P.fiberFunctor b).obj x) :=
  P.unitor_hom b x

/-- Expanded pulled-back identity coherence before repackaging the authored
pullback unitor. -/
theorem pullback_unitor_hom_expanded
    (u : U) (x : S.Fiber (q.obj u)) :
    (P.fiberFunctor (q.obj u)).map
          ((transportIsoOfEq S (q.map_id u)).hom.app x ≫
            (S.unitor (q.obj u)).hom.app x) =
      (P.transportApp (q.map (𝟙 u)) x).hom ≫
        (transportIsoOfEq T (q.map_id u)).hom.app
              ((P.fiberFunctor (q.obj u)).obj x) ≫
          (T.unitor (q.obj u)).hom.app
            ((P.fiberFunctor (q.obj u)).obj x) := by
  rw [Functor.map_comp]
  rw [P.unitor_hom_expanded (q.obj u) x]
  exact
    P.transportApp_hom_naturality_of_eq_assoc
      (q.map_id u) x
      ((T.unitor (q.obj u)).hom.app
        ((P.fiberFunctor (q.obj u)).obj x))

/-- The pulled-back identity equation.  Rewriting both pullback unitors
exposes the `q.map_id` equality-transport cells; after their canonical
reconciliation this is exactly the original normalized identity law. -/
theorem pullback_unitor_hom
    (u : U) (x : S.Fiber (q.obj u)) :
    (P.fiberFunctor (q.obj u)).map
          (((S.pullback q).unitor u).hom.app x) =
      (P.transportIso (q.map (𝟙 u))).hom.app x ≫
        ((T.pullback q).unitor u).hom.app
          ((P.fiberFunctor (q.obj u)).obj x) := by
  have sourceUnitor :
      ((S.pullback q).unitor u).hom.app x =
        (transportIsoOfEq S (q.map_id u)).hom.app x ≫
          (S.unitor (q.obj u)).hom.app x := by
    rw [pullback_unitor_eq S q u]
    rfl
  have targetUnitor :
      ((T.pullback q).unitor u).hom.app
          ((P.fiberFunctor (q.obj u)).obj x) =
        (transportIsoOfEq T (q.map_id u)).hom.app
              ((P.fiberFunctor (q.obj u)).obj x) ≫
          (T.unitor (q.obj u)).hom.app
            ((P.fiberFunctor (q.obj u)).obj x) := by
    rw [pullback_unitor_eq T q u]
    rfl
  rw [sourceUnitor, targetUnitor]
  exact P.pullback_unitor_hom_expanded q u x

/-- Expanded pulled-back composition coherence before repackaging the
authored pullback compositor. -/
theorem pullback_compositor_hom_expanded
    {a b c : U} (f : a ⟶ b) (g : b ⟶ c)
    (x : S.Fiber (q.obj c)) :
    (P.transportApp (q.map (f ≫ g)) x).hom ≫
        (transportIsoOfEq T (q.map_comp f g)).hom.app
              ((P.fiberFunctor (q.obj c)).obj x) ≫
          (normalizedTransportCompositorApp T
            (q.map f) (q.map g)
            ((P.fiberFunctor (q.obj c)).obj x)).hom =
      (P.fiberFunctor (q.obj a)).map
            ((transportIsoOfEq S (q.map_comp f g)).hom.app x ≫
              (normalizedTransportCompositorApp S
                (q.map f) (q.map g) x).hom) ≫
        (P.transportApp (q.map f)
              ((S.transport (q.map g)).obj x)).hom ≫
          (T.transport (q.map f)).map
            (P.transportApp (q.map g) x).hom := by
  have equalityNaturality :=
    P.transportApp_hom_naturality_of_eq_assoc
      (q.map_comp f g) x
      (normalizedTransportCompositorApp T
        (q.map f) (q.map g)
        ((P.fiberFunctor (q.obj c)).obj x)).hom
  have originalCompositor :=
    P.compositor_hom_expanded
      (q.map f) (q.map g) x
  have prefixedCompositor :=
    congrArg
      (fun k =>
        (P.fiberFunctor (q.obj a)).map
            ((transportIsoOfEq S
              (q.map_comp f g)).hom.app x) ≫ k)
      originalCompositor
  have separateResult :
      (P.transportApp (q.map (f ≫ g)) x).hom ≫
            (transportIsoOfEq T (q.map_comp f g)).hom.app
                ((P.fiberFunctor (q.obj c)).obj x) ≫
          (normalizedTransportCompositorApp T
            (q.map f) (q.map g)
            ((P.fiberFunctor (q.obj c)).obj x)).hom =
        (P.fiberFunctor (q.obj a)).map
              ((transportIsoOfEq S
                (q.map_comp f g)).hom.app x) ≫
          (P.fiberFunctor (q.obj a)).map
                (normalizedTransportCompositorApp S
                  (q.map f) (q.map g) x).hom ≫
            (P.transportApp (q.map f)
                  ((S.transport (q.map g)).obj x)).hom ≫
              (T.transport (q.map f)).map
                (P.transportApp (q.map g) x).hom := by
    simpa only [Category.assoc] using
      equalityNaturality.symm.trans prefixedCompositor
  have mapTogether :
      (P.fiberFunctor (q.obj a)).map
              ((transportIsoOfEq S
                (q.map_comp f g)).hom.app x) ≫
          (P.fiberFunctor (q.obj a)).map
                (normalizedTransportCompositorApp S
                  (q.map f) (q.map g) x).hom ≫
            (P.transportApp (q.map f)
                  ((S.transport (q.map g)).obj x)).hom ≫
              (T.transport (q.map f)).map
                (P.transportApp (q.map g) x).hom =
        (P.fiberFunctor (q.obj a)).map
              ((transportIsoOfEq S
                    (q.map_comp f g)).hom.app x ≫
                (normalizedTransportCompositorApp S
                  (q.map f) (q.map g) x).hom) ≫
          (P.transportApp (q.map f)
                ((S.transport (q.map g)).obj x)).hom ≫
            (T.transport (q.map f)).map
              (P.transportApp (q.map g) x).hom := by
    have mappedComposition :=
      ((P.fiberFunctor (q.obj a)).map_comp
        ((transportIsoOfEq S
          (q.map_comp f g)).hom.app x)
        (normalizedTransportCompositorApp S
          (q.map f) (q.map g) x).hom).symm
    have mappedCompositionAssoc :=
      congrArg
        (fun k =>
          k ≫
            (P.transportApp (q.map f)
              ((S.transport (q.map g)).obj x)).hom ≫
              (T.transport (q.map f)).map
                (P.transportApp (q.map g) x).hom)
        mappedComposition
    simpa only [Category.assoc] using mappedCompositionAssoc
  exact separateResult.trans mapTogether

/-- The pulled-back composition equation.  Rewriting both pullback
compositors exposes the `q.map_comp` equality-transport cells; after their
canonical reconciliation this is exactly the original normalized
composition law at `q.map f` and `q.map g`. -/
theorem pullback_compositor_hom
    {a b c : U} (f : a ⟶ b) (g : b ⟶ c)
    (x : S.Fiber (q.obj c)) :
    (P.transportIso (q.map (f ≫ g))).hom.app x ≫
        ((T.pullback q).compositor f g).hom.app
          ((P.fiberFunctor (q.obj c)).obj x) =
      (P.fiberFunctor (q.obj a)).map
            (((S.pullback q).compositor f g).hom.app x) ≫
        (P.transportIso (q.map f)).hom.app
              (((S.pullback q).transport g).obj x) ≫
          ((T.pullback q).transport f).map
            ((P.transportIso (q.map g)).hom.app x) := by
  have sourceCompositor :
      ((S.pullback q).compositor f g).hom.app x =
        (transportIsoOfEq S (q.map_comp f g)).hom.app x ≫
          (normalizedTransportCompositorApp S
            (q.map f) (q.map g) x).hom := by
    rw [pullback_compositor_eq S q f g]
    rfl
  have targetCompositor :
      ((T.pullback q).compositor f g).hom.app
          ((P.fiberFunctor (q.obj c)).obj x) =
        (transportIsoOfEq T (q.map_comp f g)).hom.app
              ((P.fiberFunctor (q.obj c)).obj x) ≫
          (normalizedTransportCompositorApp T
            (q.map f) (q.map g)
            ((P.fiberFunctor (q.obj c)).obj x)).hom := by
    rw [pullback_compositor_eq T q f g]
    rfl
  rw [sourceCompositor, targetCompositor]
  exact P.pullback_compositor_hom_expanded q f g x

/-- Canonical pullback of a normalized strong transport projection.

The fiber functors and transport squares are inherited at the image under
`q`; the two normalized coherence fields are the preceding theorems about
the literal pullback pseudofunctor cells.
-/
def pullback :
    NormalizedTransportProjection
      (S.pullback q) (T.pullback q) where
  fiberFunctor u :=
    P.fiberFunctor (q.obj u)
  transportIso f :=
    P.transportIso (q.map f)
  unitor_hom u x :=
    P.pullback_unitor_hom q u x
  compositor_hom f g x :=
    P.pullback_compositor_hom q f g x

/-- The fiber functor of the pulled-back projection is the original fiber
functor at the image base object. -/
@[simp]
theorem pullback_fiberFunctor
    (u : U) :
    (P.pullback q).fiberFunctor u =
      P.fiberFunctor (q.obj u) :=
  rfl

/-- The pulled-back transport square is exactly the original square at the
mapped base arrow. -/
@[simp]
theorem pullback_transportIso
    {source target : U} (f : source ⟶ target) :
    (P.pullback q).transportIso f =
      P.transportIso (q.map f) :=
  rfl

/-- Exact component formula for the pulled-back transport square. -/
@[simp]
theorem pullback_transportApp
    {source target : U} (f : source ⟶ target)
    (x : (S.pullback q).Fiber target) :
    (P.pullback q).transportApp f x =
      P.transportApp (q.map f) x :=
  rfl

/-- The functor on cartesian sections induced by the pulled-back normalized
projection. -/
def mapPullbackCartesianSections :
    CartesianSectionGroupoid (S.pullback q) ⥤
      CartesianSectionGroupoid (T.pullback q) :=
  (P.pullback q).mapCartesianSections

/-- The projected section object is obtained by applying the original
fiber functor at the image base object. -/
@[simp]
theorem mapPullbackCartesianSections_obj_obj
    (sigma : CartesianSectionGroupoid (S.pullback q))
    (u : U) :
    ((P.mapPullbackCartesianSections q).obj sigma).obj u =
      (P.fiberFunctor (q.obj u)).obj (sigma.obj u) :=
  rfl

/-- Exact comparison-arrow formula for the projected pullback section. -/
@[simp]
theorem mapPullbackCartesianSections_obj_comparison_hom
    (sigma : CartesianSectionGroupoid (S.pullback q))
    {source target : U} (f : source ⟶ target) :
    (((P.mapPullbackCartesianSections q).obj sigma).comparison f).hom =
      (P.transportApp (q.map f) (sigma.obj target)).inv ≫
        (P.fiberFunctor (q.obj source)).map
          (sigma.comparison f).hom :=
  rfl

/-- Pullback-section projection commutes exactly with evaluation at each
object of the pulled-back base. -/
theorem mapPullbackCartesianSections_comp_evaluation
    (u : U) :
    P.mapPullbackCartesianSections q ⋙
        CartesianSectionGroupoid.evaluation
          (E := T.pullback q) u =
      CartesianSectionGroupoid.evaluation
          (E := S.pullback q) u ⋙
        P.fiberFunctor (q.obj u) :=
  rfl

/-- Restricting a global section and then applying the pulled-back
projection is exactly the same functor as projecting first and then
restricting.  This is the base-change square later degree-restriction
constructions may reuse; it is not yet a Čech face theorem. -/
theorem cartesianSectionRestriction_projection_naturality :
    cartesianSectionRestriction S q ⋙
        P.mapPullbackCartesianSections q =
      P.mapCartesianSections ⋙
        cartesianSectionRestriction T q :=
  rfl

end Pullback

section CategoryOfElementsPullback

variable
  {B : Type uB} [Category.{vB} B]
  {U : Type uU} [Category.{vU} U]
variable
  {E : NormalizedGroupoidTransport.{uB, vB, uS, vS} B}
variable
  (M : CoherentTypeValuedMarking.{uB, vB, uS, vS, uM} E)
  (q : U ⥤ B)

/-- The pullback of the canonical category-of-elements projection. -/
def categoryOfElementsProjectionPullback :
    NormalizedTransportProjection
      ((MarkedTotalProjectionSource M).pullback q)
      (E.pullback q) :=
  (categoryOfElementsProjection M).pullback q

/-- Its fiber functor is literally the canonical forgetful functor in the
fiber over `q.obj u`. -/
@[simp]
theorem categoryOfElementsProjectionPullback_fiberFunctor
    (u : U) :
    (categoryOfElementsProjectionPullback M q).fiberFunctor u =
      CategoryOfElements.π (M.fiberMarking (q.obj u)) :=
  rfl

/-- Every pulled-back category-of-elements transport-square component is
the identity of the underlying transported object. -/
@[simp]
theorem categoryOfElementsProjectionPullback_transportIso_hom_app
    {source target : U} (f : source ⟶ target)
    (p : (M.fiberMarking (q.obj target)).Elements) :
    ((categoryOfElementsProjectionPullback M q).transportIso f).hom.app p =
      𝟙 ((E.transport (q.map f)).obj p.fst) :=
  rfl

/-- The induced coherent forgetful functor on cartesian sections of the
two pulled-back transports. -/
def forgetCategoryOfElementsPullbackCartesianSections :
    CartesianSectionGroupoid
        ((MarkedTotalProjectionSource M).pullback q) ⥤
      CartesianSectionGroupoid (E.pullback q) :=
  (categoryOfElementsProjectionPullback M q).mapCartesianSections

@[simp]
theorem forgetCategoryOfElementsPullbackCartesianSections_obj_obj
    (sigma :
      CartesianSectionGroupoid
        ((MarkedTotalProjectionSource M).pullback q))
    (u : U) :
    ((forgetCategoryOfElementsPullbackCartesianSections M q).obj
        sigma).obj u =
      (sigma.obj u).fst :=
  rfl

@[simp]
theorem forgetCategoryOfElementsPullbackCartesianSections_obj_comparison_hom
    (sigma :
      CartesianSectionGroupoid
        ((MarkedTotalProjectionSource M).pullback q))
    {source target : U} (f : source ⟶ target) :
    (((forgetCategoryOfElementsPullbackCartesianSections M q).obj
        sigma).comparison f).hom =
      (sigma.comparison f).hom.val := by
  change
    𝟙 _ ≫
        (CategoryOfElements.π
          (M.fiberMarking (q.obj source))).map
          (sigma.comparison f).hom =
      (sigma.comparison f).hom.val
  simp

/-- The pulled-back category-of-elements forgetful functor commutes exactly
with evaluation. -/
theorem forgetCategoryOfElementsPullbackCartesianSections_comp_evaluation
    (u : U) :
    forgetCategoryOfElementsPullbackCartesianSections M q ⋙
        CartesianSectionGroupoid.evaluation
          (E := E.pullback q) u =
      CartesianSectionGroupoid.evaluation
          (E := (MarkedTotalProjectionSource M).pullback q) u ⋙
        CategoryOfElements.π (M.fiberMarking (q.obj u)) :=
  rfl

end CategoryOfElementsPullback

end NormalizedTransportProjection

end VerificationKernel.Mechanics.Descent

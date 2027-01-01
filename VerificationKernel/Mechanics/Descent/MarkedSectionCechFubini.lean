import VerificationKernel.Mechanics.Descent.MarkedGrothendieckDescent

/-!
# Marked section and Čech Fubini

This file closes the first structural Fubini obligation in F4 Unit 10.
For a coherent type-valued marking `M` on a normalized groupoid transport
`E`, `GlobalSectionMarkChoice M s` is the type of marking choices over a
cartesian section `s`.  Its `naturality` field is the marking equation along
every arrow of the base:

```
M_a(s.comparison f)
  (M.pullbackIso f (m_b)) = m_a.
```

Thus the fiber is not the pointwise product of the marking types.  The
functor `globalSectionMarking` transports such coherent choices along
invertible section modifications.  The theorem
`globalSectionCategoryOfElementsEquivalence` proves the exact decomposition

```
Sec_B(∫ M) ≌ ∫ (GlobalSectionMarkChoice M).
```

The analogous Čech decomposition additionally needs functoriality of the
canonical low-degree restriction package under the forgetful morphism
`∫ M ⟶ E`: induced forgetful functors in degrees zero, one, and two,
commuting squares for all face and degeneracy restrictions, and preservation
of the authored diagonal and triple paths.  The current
`NormalizedGroupoidTransport` API has no morphism/pseudonatural-transformation
interface, and `canonicalCechSectionRestrictionData` is not yet functorial in
the transport.  Without that interface there is no well-typed way to turn a
Čech descent object for `∫ M` into its underlying Čech descent object for
`E`.  Consequently this file does not manufacture a weaker pointwise
`DescMark`, assume an unrelated forgetful functor, or claim the second
equivalence.

No selected-cover effectivity, local-to-global return, packet, realization,
admission, or carrier-changing result is proved here.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u v uF vF uM

section GlobalSectionFubini

variable {B : Type u} [Category.{v} B]
variable {E : NormalizedGroupoidTransport.{u, v, uF, vF} B}
variable
  (M : CoherentTypeValuedMarking.{u, v, uF, vF, uM} E)

abbrev MarkedTotalTransport :=
  CoherentTypeValuedMarking.categoryOfElementsTransport (E := E) M

/-- A coherent family of marks over one cartesian section.

`naturality` is imposed for every arrow of the base.  It is the exact
condition saying that the section comparison lifts to the category of
elements. -/
structure GlobalSectionMarkChoice
    (sigma : CartesianSectionGroupoid E) where
  mark :
    ∀ b : B,
      (M.fiberMarking b).obj (sigma.obj b)
  naturality :
    ∀ {source target : B} (f : source ⟶ target),
      (M.fiberMarking source).map (sigma.comparison f).hom
          ((M.pullbackIso f).hom.app (sigma.obj target)
            (mark target)) =
        mark source

namespace GlobalSectionMarkChoice

variable {M}
variable {sigma : CartesianSectionGroupoid E}

@[ext]
theorem ext
    (first second : GlobalSectionMarkChoice M sigma)
    (h : ∀ b : B, first.mark b = second.mark b) :
    first = second := by
  cases first with
  | mk firstMark firstNaturality =>
      cases second with
      | mk secondMark secondNaturality =>
          have markEq : firstMark = secondMark := by
            funext b
            exact h b
          subst secondMark
          rfl

/-- Push a coherent marking choice across an invertible section
modification. -/
def map
    {source target : CartesianSectionGroupoid E}
    (η : source ⟶ target)
    (choice : GlobalSectionMarkChoice M source) :
    GlobalSectionMarkChoice M target where
  mark b :=
    (M.fiberMarking b).map (η.app b).hom (choice.mark b)
  naturality := by
    intro sourceObject targetObject f
    rw [NatTrans.naturality_apply]
    change
      (M.fiberMarking sourceObject).map
          (target.comparison f).hom
          ((M.fiberMarking sourceObject).map
            ((E.transport f).map (η.app targetObject).hom)
            ((M.pullbackIso f).hom.app
              (source.obj targetObject) (choice.mark targetObject))) =
        (M.fiberMarking sourceObject).map
          (η.app sourceObject).hom (choice.mark sourceObject)
    rw [← Functor.map_comp_apply]
    rw [η.naturality f]
    rw [Functor.map_comp_apply]
    rw [choice.naturality f]

end GlobalSectionMarkChoice

/-- Transport coherent marking choices along an invertible modification of
cartesian sections. -/
def globalSectionMarking :
    CartesianSectionGroupoid E ⥤ Type (max u uM) where
  obj sigma :=
    GlobalSectionMarkChoice M sigma
  map η :=
    ↾(GlobalSectionMarkChoice.map (M := M) η)
  map_id := by
    intro sigma
    apply ConcreteCategory.hom_ext
    intro choice
    apply GlobalSectionMarkChoice.ext
    intro b
    change
      (M.fiberMarking b).map (𝟙 _) (choice.mark b) =
        choice.mark b
    simp
  map_comp := by
    intro first second third η θ
    apply ConcreteCategory.hom_ext
    intro choice
    apply GlobalSectionMarkChoice.ext
    intro b
    change
      (M.fiberMarking b).map
          ((η.app b).hom ≫ (θ.app b).hom) (choice.mark b) =
        (M.fiberMarking b).map (θ.app b).hom
          ((M.fiberMarking b).map
            (η.app b).hom (choice.mark b))
    simp

/-- Forgetting a total transport unitor recovers the authored unitor of the
underlying transport. -/
theorem markedTotal_unitor_val
    (b : B)
    (p : (M.fiberMarking b).Elements) :
    (((MarkedTotalTransport M).unitor b).hom.app p).val =
      (E.unitor b).hom.app p.fst := by
  change
    ((𝟙 _ ≫ (M.mapId (Opposite.op b)).hom).toNatTrans.app p).val =
      (E.unitor b).hom.app p.fst
  rw [Category.id_comp]
  exact M.forget_mapId (Opposite.op b) p

/-- Forgetting a total transport compositor recovers the authored
compositor of the underlying transport. -/
theorem markedTotal_compositor_val
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c)
    (p : (M.fiberMarking c).Elements) :
    (((MarkedTotalTransport M).compositor f g).hom.app p).val =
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

@[simp]
theorem markedTotal_transport_map_val
    {source target : B} (f : source ⟶ target)
    {x y : (M.fiberMarking target).Elements}
    (k : x ⟶ y) :
    (((MarkedTotalTransport M).transport f).map k).val =
      (E.transport f).map k.val :=
  rfl

/-- Forget the marks of a cartesian section of the total
category-of-elements transport. -/
def forgetMarkedCartesianSection
    (marked :
      CartesianSectionGroupoid (MarkedTotalTransport M)) :
    CartesianSectionGroupoid E where
  obj b :=
    (marked.obj b).fst
  comparison f :=
    CategoryOfElements.π (M.fiberMarking _) |>.mapIso
      (marked.comparison f)
  identity b := by
    change
      (marked.comparison (𝟙 b)).hom.val =
        (E.unitor b).hom.app (marked.obj b).fst
    rw [congrArg (fun k => k.val) (marked.identity b)]
    exact markedTotal_unitor_val M b (marked.obj b)
  composition f g := by
    change
      (marked.comparison (f ≫ g)).hom.val =
        (E.compositor f g).hom.app (marked.obj _).fst ≫
          (E.transport f).map (marked.comparison g).hom.val ≫
            (marked.comparison f).hom.val
    rw [congrArg (fun k => k.val) (marked.composition f g)]
    change
      (((MarkedTotalTransport M).compositor f g).hom.app
            (marked.obj _)).val ≫
          (((MarkedTotalTransport M).transport f).map
            (marked.comparison g).hom).val ≫
            (marked.comparison f).hom.val =
        (E.compositor f g).hom.app (marked.obj _).fst ≫
          (E.transport f).map (marked.comparison g).hom.val ≫
            (marked.comparison f).hom.val
    rw [markedTotal_compositor_val M f g]
    rfl

/-- Extract the coherent family of marks from a marked cartesian section. -/
def marksOfMarkedCartesianSection
    (marked :
      CartesianSectionGroupoid (MarkedTotalTransport M)) :
    GlobalSectionMarkChoice M
      (forgetMarkedCartesianSection M marked) where
  mark b :=
    (marked.obj b).snd
  naturality f :=
    (marked.comparison f).hom.property

/-- Assemble a coherent base section and an arrowwise coherent marking
choice into a cartesian section of the total category-of-elements
transport. -/
def assembleMarkedCartesianSectionObject
    (marked :
      (globalSectionMarking M).Elements) :
    CartesianSectionGroupoid (MarkedTotalTransport M) where
  obj b :=
    (M.fiberMarking b).elementsMk
      (marked.fst.obj b) (marked.snd.mark b)
  comparison f :=
    CategoryOfElements.isoMk _ _
      (marked.fst.comparison f)
      (marked.snd.naturality f)
  identity b := by
    apply CategoryOfElements.ext
    change
      (marked.fst.comparison (𝟙 b)).hom =
        (((MarkedTotalTransport M).unitor b).hom.app
          ((M.fiberMarking b).elementsMk
            (marked.fst.obj b) (marked.snd.mark b))).val
    rw [marked.fst.identity b]
    exact
      (markedTotal_unitor_val M b
        ((M.fiberMarking b).elementsMk
          (marked.fst.obj b) (marked.snd.mark b))).symm
  composition f g := by
    apply CategoryOfElements.ext
    change
      (marked.fst.comparison (f ≫ g)).hom =
        (((MarkedTotalTransport M).compositor f g).hom.app
          ((M.fiberMarking _).elementsMk
            (marked.fst.obj _) (marked.snd.mark _))).val ≫
          (E.transport f).map (marked.fst.comparison g).hom ≫
            (marked.fst.comparison f).hom
    rw [marked.fst.composition f g]
    rw [markedTotal_compositor_val M f g]
    rfl

/-- The assembly functor from the Grothendieck construction of coherent
global marks to marked cartesian sections. -/
def assembleMarkedCartesianSection :
    (globalSectionMarking M).Elements ⥤
      CartesianSectionGroupoid (MarkedTotalTransport M) where
  obj :=
    assembleMarkedCartesianSectionObject M
  map {source target} η :=
    { app := fun b =>
        CategoryOfElements.isoMk _ _
          (η.val.app b)
          (congrArg (fun choice => choice.mark b) η.property)
      naturality := by
        intro sourceObject targetObject f
        apply CategoryOfElements.ext
        exact η.val.naturality f }
  map_id := by
    intro marked
    apply CartesianSectionGroupoid.Hom.ext
    intro b
    apply CategoryOfElements.ext
    rfl
  map_comp := by
    intro first second third η θ
    apply CartesianSectionGroupoid.Hom.ext
    intro b
    apply CategoryOfElements.ext
    rfl

instance assembleMarkedCartesianSection_faithful :
    (assembleMarkedCartesianSection M).Faithful where
  map_injective {source target} first second h := by
    apply CategoryOfElements.ext
    apply CartesianSectionGroupoid.Hom.ext
    intro b
    exact
      congrArg
        (fun η => (η.app b).hom.val) h

instance assembleMarkedCartesianSection_full :
    (assembleMarkedCartesianSection M).Full where
  map_surjective {source target} η := by
    let base :
        source.fst ⟶ target.fst :=
      { app := fun b =>
          (CategoryOfElements.π (M.fiberMarking b)).mapIso
            (η.app b)
        naturality := by
          intro sourceObject targetObject f
          exact
            congrArg (fun k => k.val) (η.naturality f) }
    have markCompatibility :
        (globalSectionMarking M).map base source.snd =
          target.snd := by
      apply GlobalSectionMarkChoice.ext
      intro b
      exact (η.app b).hom.property
    let lift : source ⟶ target :=
      CategoryOfElements.homMk source target
        base markCompatibility
    refine ⟨lift, ?_⟩
    apply CartesianSectionGroupoid.Hom.ext
    intro b
    apply CategoryOfElements.ext
    rfl

noncomputable instance assembleMarkedCartesianSection_essSurj :
    (assembleMarkedCartesianSection M).EssSurj where
  mem_essImage marked := by
    let source :
        (globalSectionMarking M).Elements :=
      (globalSectionMarking M).elementsMk
        (forgetMarkedCartesianSection M marked)
        (marksOfMarkedCartesianSection M marked)
    let comparison :
        (assembleMarkedCartesianSection M).obj source ⟶ marked :=
      { app := fun b =>
          CategoryOfElements.isoMk _ _
            (Iso.refl (marked.obj b).fst) (by
              change
                (M.fiberMarking b).map (𝟙 _) (marked.obj b).snd =
                  (marked.obj b).snd
              simp)
        naturality := by
          intro sourceObject targetObject f
          apply CategoryOfElements.ext
          change
            (E.transport f).map (𝟙 _) ≫
                (marked.comparison f).hom.val =
              (marked.comparison f).hom.val ≫ 𝟙 _
          simp }
    refine ⟨source, ⟨asIso comparison⟩⟩

/-- Exact global-section Fubini: marked cartesian sections are the
Grothendieck construction of arrowwise coherent global marking choices. -/
noncomputable def globalSectionCategoryOfElementsEquivalence :
    CartesianSectionGroupoid (MarkedTotalTransport M) ≌
      (globalSectionMarking M).Elements := by
  letI : (assembleMarkedCartesianSection M).IsEquivalence :=
    Functor.IsEquivalence.mk
  exact (assembleMarkedCartesianSection M).asEquivalence.symm

end GlobalSectionFubini

/-! ## Exact open Čech interface

The second Fubini equivalence requires a functor

```
CechDescentGroupoid R_total ⥤ CechDescentGroupoid R_base
```

whose upstairs component is induced by the fiberwise forgetful functors and
whose overlap equation is the image of the marked overlap equation.  To
construct it rather than assume it, the formal API must provide:

1. a morphism of normalized transports from `categoryOfElementsTransport M`
   to `E`, with fiber component `CategoryOfElements.π`;
2. induced functors on cartesian sections after every pullback;
3. natural commuting isomorphisms with the degree-zero, pair-left,
   pair-right, diagonal, and three triple-face restriction functors; and
4. proofs that those isomorphisms preserve `diagonalPath`,
   `tripleCompositePath`, and `tripleDirectPath`.

These data are absent from the present transport and canonical-restriction
interfaces.  They are precisely what is needed to define an honest
`DescMark` fiber containing upstairs-arrow, overlap, diagonal, and triple
coherence and then repeat the full/faithful/essentially-surjective proof
above.  Merely postulating an arbitrary functor between the two descent
groupoids would hide rather than discharge this obligation.
-/

end VerificationKernel.Mechanics.Descent

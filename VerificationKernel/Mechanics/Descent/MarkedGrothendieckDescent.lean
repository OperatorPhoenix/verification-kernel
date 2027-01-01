import VerificationKernel.Mechanics.Descent.CechDescentGroupoid
import Mathlib.CategoryTheory.Elements

/-!
# Marked Grothendieck descent

This file supplies the structural marking layer for F4 Unit 10.

A `CoherentTypeValuedMarking` on a contravariant
`NormalizedGroupoidTransport` consists of:

* a type-valued functor on every groupoid fiber;
* an invertible reindexing comparison for every base arrow;
* authored identity and composition cells on the resulting categories of
  elements;
* the three pseudofunctor coherence equations; and
* equations saying that forgetting the mark sends the authored total cells
  to the original transport's authored unitor and compositor.

Consequently `categoryOfElementsTransport` is an actual
`NormalizedGroupoidTransport`; its fibers are definitionally Mathlib
categories of elements, not pointwise products.

The second half isolates the structural Fubini operation.  A natural
isomorphism

```
M ≅ F ⋙ N
```

lifts a base equivalence `F` to an equivalence of categories of elements.
The cartesian-section/Čech specialization is called
`markedGrothendieckDescent`.

No selected cover occurs in this file.  In particular, this file does not
prove that a Čech restriction functor is an equivalence, does not construct
local-to-global return, and does not touch packet, realization, admission, or
carrier-changing rows.  A later Unit 10 theorem must supply the selected-cover
base equivalence before applying the structural result here.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category
open CategoryTheory.Bicategory

namespace VerificationKernel.Mechanics.Descent

universe u v uF vF uM uC vC uD vD

section FiberwiseMarking

variable {B : Type u} [Category.{v} B]
variable (E : NormalizedGroupoidTransport.{u, v, uF, vF} B)

/-- Reindex a category of marked objects along one base arrow.

The natural isomorphism first changes the mark along the authored comparison
`M_b ≅ f* ⋙ M_a`; `Elements.precomp` then changes the underlying object by
the original transport functor. -/
def markingReindex
    (fiberMarking : ∀ b : B, E.Fiber b ⥤ Type uM)
    (pullbackIso :
      ∀ {source target : B} (f : source ⟶ target),
        fiberMarking target ≅ E.transport f ⋙ fiberMarking source)
    {source target : B} (f : source ⟶ target) :
    (fiberMarking target).Elements ⥤
      (fiberMarking source).Elements :=
  (pullbackIso f).hom.mapElements ⋙
    Functor.Elements.precomp (E.transport f) (fiberMarking source)

/-- The same reindexing functor, regarded as a 1-cell of `Cat`. -/
def markingReindexCat
    (fiberMarking : ∀ b : B, E.Fiber b ⥤ Type uM)
    (pullbackIso :
      ∀ {source target : B} (f : source ⟶ target),
        fiberMarking target ≅ E.transport f ⋙ fiberMarking source)
    {x y : Bᵒᵖ} (f : x ⟶ y) :
    Cat.of (fiberMarking x.unop).Elements ⟶
      Cat.of (fiberMarking y.unop).Elements :=
  (markingReindex E fiberMarking pullbackIso f.unop).toCatHom

/-- A coherent type-valued marking on an authored groupoid-valued transport.

The identity, composition, and three coherence fields are exactly the data
needed by `LocallyDiscrete.mkPseudofunctor`.  Storing them here makes the
coherence obligation explicit without strictifying the original transport.
The two `forget_*` equations pin the total cells to the original authored
unitor and compositor. -/
structure CoherentTypeValuedMarking where
  fiberMarking : ∀ b : B, E.Fiber b ⥤ Type uM
  pullbackIso :
    ∀ {source target : B} (f : source ⟶ target),
      fiberMarking target ≅ E.transport f ⋙ fiberMarking source
  mapId :
    ∀ x : Bᵒᵖ,
      markingReindexCat E fiberMarking pullbackIso (𝟙 x) ≅
        𝟙 (Cat.of (fiberMarking x.unop).Elements)
  mapComp :
    ∀ {x y z : Bᵒᵖ} (f : x ⟶ y) (g : y ⟶ z),
      markingReindexCat E fiberMarking pullbackIso (f ≫ g) ≅
        markingReindexCat E fiberMarking pullbackIso f ≫
          markingReindexCat E fiberMarking pullbackIso g
  map₂_associator :
    ∀ {x₀ x₁ x₂ x₃ : Bᵒᵖ}
      (f : x₀ ⟶ x₁) (g : x₁ ⟶ x₂) (h : x₂ ⟶ x₃),
      (mapComp (f ≫ g) h).hom ≫
          ((mapComp f g).hom ▷
            markingReindexCat E fiberMarking pullbackIso h) ≫
          (α_
            (markingReindexCat E fiberMarking pullbackIso f)
            (markingReindexCat E fiberMarking pullbackIso g)
            (markingReindexCat E fiberMarking pullbackIso h)).hom ≫
          (markingReindexCat E fiberMarking pullbackIso f ◁
            (mapComp g h).inv) ≫
          (mapComp f (g ≫ h)).inv =
        eqToHom (by simp)
  map₂_left_unitor :
    ∀ {x y : Bᵒᵖ} (f : x ⟶ y),
      (mapComp (𝟙 x) f).hom ≫
          ((mapId x).hom ▷
            markingReindexCat E fiberMarking pullbackIso f) ≫
          (λ_ (markingReindexCat E fiberMarking pullbackIso f)).hom =
        eqToHom (by simp)
  map₂_right_unitor :
    ∀ {x y : Bᵒᵖ} (f : x ⟶ y),
      (mapComp f (𝟙 y)).hom ≫
          (markingReindexCat E fiberMarking pullbackIso f ◁
            (mapId y).hom) ≫
          (ρ_ (markingReindexCat E fiberMarking pullbackIso f)).hom =
        eqToHom (by simp)
  forget_mapId :
    ∀ (x : Bᵒᵖ) (p : (fiberMarking x.unop).Elements),
      ((Cat.Hom.toNatIso (mapId x)).hom.app p).val =
        (E.unitor x.unop).hom.app p.fst
  forget_mapComp :
    ∀ {x y z : Bᵒᵖ} (f : x ⟶ y) (g : y ⟶ z)
      (p : (fiberMarking x.unop).Elements),
      ((Cat.Hom.toNatIso (mapComp f g)).hom.app p).val =
        (E.compositor g.unop f.unop).hom.app p.fst

namespace CoherentTypeValuedMarking

variable {E : NormalizedGroupoidTransport.{u, v, uF, vF} B}
variable (M : CoherentTypeValuedMarking E)

/-- The total normalized transport obtained by taking the category of
elements in every fiber.

Its pseudofunctor cells are the marking's authored cells.  The original
transport's authored cells are retained by `forget_mapId` and
`forget_mapComp`; no strict replacement is made. -/
def categoryOfElementsTransport :
    NormalizedGroupoidTransport.{u, v, max uF uM, vF} B where
  pseudofunctor :=
    LocallyDiscrete.mkPseudofunctor
      (fun x : Bᵒᵖ =>
        Cat.of (M.fiberMarking x.unop).Elements)
      (fun {x y : Bᵒᵖ} f =>
        markingReindexCat E M.fiberMarking M.pullbackIso f)
      M.mapId
      M.mapComp
      M.map₂_associator
      M.map₂_left_unitor
      M.map₂_right_unitor
  fiberIsGroupoid := by
    intro b
    letI : Groupoid (E.Fiber b) :=
      Groupoid.ofIsGroupoid
    letI : Groupoid (M.fiberMarking b).Elements :=
      CategoryTheory.groupoidOfElements (M.fiberMarking b)
    change IsGroupoid (M.fiberMarking b).Elements
    infer_instance

/-- The total fiber is definitionally the category of elements of the
fiberwise marking. -/
theorem categoryOfElementsTransport_fiber
    (b : B) :
    (categoryOfElementsTransport (E := E) M).Fiber b =
      (M.fiberMarking b).Elements :=
  rfl

/-- Reindexing in the total transport is definitionally the reindexing
induced from the marking comparison. -/
theorem categoryOfElementsTransport_transport
    {source target : B} (f : source ⟶ target) :
    (categoryOfElementsTransport (E := E) M).transport f =
      markingReindex E M.fiberMarking M.pullbackIso f :=
  rfl

end CoherentTypeValuedMarking

end FiberwiseMarking

/-! ## Structural category-of-elements Fubini -/

section ElementsFubini

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

/-- A natural isomorphism of type-valued markings induces a functor between
their categories of elements. -/
def elementsMapIsoFunctor
    {M N : C ⥤ Type uM} (e : M ≅ N) :
    M.Elements ⥤ N.Elements :=
  e.hom.mapElements

@[simp]
theorem elementsMapIsoFunctor_obj_fst
    {M N : C ⥤ Type uM} (e : M ≅ N) (X : M.Elements) :
    ((elementsMapIsoFunctor e).obj X).fst = X.fst :=
  rfl

@[simp]
theorem elementsMapIsoFunctor_obj_snd
    {M N : C ⥤ Type uM} (e : M ≅ N) (X : M.Elements) :
    ((elementsMapIsoFunctor e).obj X).snd =
      e.hom.app X.fst X.snd :=
  rfl

instance elementsMapIsoFunctor_faithful
    {M N : C ⥤ Type uM} (e : M ≅ N) :
    (elementsMapIsoFunctor e).Faithful where
  map_injective {X Y} f g h := by
    rcases X with ⟨X, x⟩
    rcases Y with ⟨Y, y⟩
    apply CategoryOfElements.ext
    exact congrArg (fun k => k.val) h

instance elementsMapIsoFunctor_full
    {M N : C ⥤ Type uM} (e : M ≅ N) :
    (elementsMapIsoFunctor e).Full where
  map_surjective {X Y} f := by
    rcases X with ⟨X, x⟩
    rcases Y with ⟨Y, y⟩
    change
      N.elementsMk X (e.hom.app X x) ⟶
        N.elementsMk Y (e.hom.app Y y) at f
    rcases f with ⟨f, hf⟩
    have hmark :
        N.map f (e.hom.app X x) =
          e.hom.app Y y := by
      simpa only
        [elementsMapIsoFunctor_obj_fst,
          elementsMapIsoFunctor_obj_snd] using hf
    let g : M.elementsMk X x ⟶ M.elementsMk Y y :=
      CategoryOfElements.homMk
        (M.elementsMk X x) (M.elementsMk Y y) f (by
        apply
          (ConcreteCategory.bijective_of_isIso
            (e.hom.app Y)).1
        simpa only [NatTrans.naturality_apply] using hmark)
    refine ⟨g, ?_⟩
    apply CategoryOfElements.ext
    rfl

noncomputable instance elementsMapIsoFunctor_essSurj
    {M N : C ⥤ Type uM} (e : M ≅ N) :
    (elementsMapIsoFunctor e).EssSurj where
  mem_essImage Y := by
    let X : M.Elements :=
      M.elementsMk Y.fst (e.inv.app Y.fst Y.snd)
    refine ⟨X, ⟨CategoryOfElements.isoMk _ _ (Iso.refl _) ?_⟩⟩
    change
      N.map (𝟙 Y.fst)
          (e.hom.app Y.fst (e.inv.app Y.fst Y.snd)) =
        Y.snd
    rw [Functor.map_id_apply]
    exact Iso.inv_hom_id_apply (e.app Y.fst) Y.snd

/-- An isomorphism of type-valued markings gives an equivalence of their
categories of elements. -/
noncomputable def elementsEquivalenceOfNatIso
    {M N : C ⥤ Type uM} (e : M ≅ N) :
    M.Elements ≌ N.Elements := by
  letI : (elementsMapIsoFunctor e).IsEquivalence :=
    Functor.IsEquivalence.mk
  exact (elementsMapIsoFunctor e).asEquivalence

/-- Flatten the category of elements after pulling a marking back along a
base functor. -/
def elementsPrecompFunctor
    (F : C ⥤ D) (N : D ⥤ Type uM) :
    (F ⋙ N).Elements ⥤ N.Elements :=
  Functor.Elements.precomp F N

instance elementsPrecompFunctor_faithful
    (F : C ⥤ D) (N : D ⥤ Type uM) [F.Faithful] :
    (elementsPrecompFunctor F N).Faithful where
  map_injective {X Y} f g h := by
    rcases X with ⟨X, x⟩
    rcases Y with ⟨Y, y⟩
    apply CategoryOfElements.ext
    apply F.map_injective
    exact congrArg (fun k => k.val) h

instance elementsPrecompFunctor_full
    (F : C ⥤ D) (N : D ⥤ Type uM) [F.Full] :
    (elementsPrecompFunctor F N).Full where
  map_surjective {X Y} f := by
    rcases X with ⟨X, x⟩
    rcases Y with ⟨Y, y⟩
    obtain ⟨g, hg⟩ := F.map_surjective f.val
    let source : (F ⋙ N).Elements :=
      (F ⋙ N).elementsMk X x
    let target : (F ⋙ N).Elements :=
      (F ⋙ N).elementsMk Y y
    let lift : source ⟶ target :=
      CategoryOfElements.homMk source target g (by
        change N.map (F.map g) x = y
        rw [hg]
        exact f.property)
    refine ⟨lift, ?_⟩
    apply CategoryOfElements.ext
    exact hg

noncomputable instance elementsPrecompFunctor_essSurj
    (F : C ⥤ D) (N : D ⥤ Type uM) [F.EssSurj] :
    (elementsPrecompFunctor F N).EssSurj where
  mem_essImage Y := by
    obtain ⟨X, ⟨e⟩⟩ :=
      Functor.EssSurj.mem_essImage (F := F) Y.fst
    let source : (F ⋙ N).Elements :=
      (F ⋙ N).elementsMk X (N.map e.inv Y.snd)
    refine ⟨source, ⟨CategoryOfElements.isoMk _ _ e ?_⟩⟩
    change N.map e.hom (N.map e.inv Y.snd) = Y.snd
    rw [← Functor.map_comp_apply]
    simp

/-- Fubini for a type-valued marking along an equivalence of bases. -/
noncomputable def elementsPrecompEquivalence
    (F : C ≌ D) (N : D ⥤ Type uM) :
    (F.functor ⋙ N).Elements ≌ N.Elements := by
  letI : (elementsPrecompFunctor F.functor N).IsEquivalence :=
    Functor.IsEquivalence.mk
  exact (elementsPrecompFunctor F.functor N).asEquivalence

/-- Raw data for lifting a base equivalence through a type-valued marking.

`comparison` is the exact descent of the marking: its component at `X`
identifies the global marking over `X` with the descended marking over
`base.functor.obj X`. -/
structure MarkedFubiniData (base : C ≌ D) where
  globalMarking : C ⥤ Type uM
  descendedMarking : D ⥤ Type uM
  comparison :
    globalMarking ≅ base.functor ⋙ descendedMarking

namespace MarkedFubiniData

variable {base : C ≌ D}

/-- The structural category-of-elements equivalence.  This is the composite
of changing marks by `comparison` and flattening the pulled-back category of
elements along the base equivalence. -/
noncomputable def fubini
    (data : MarkedFubiniData base) :
    data.globalMarking.Elements ≌ data.descendedMarking.Elements :=
  (elementsEquivalenceOfNatIso data.comparison).trans
    (elementsPrecompEquivalence base data.descendedMarking)

end MarkedFubiniData

end ElementsFubini

/-! ## Cartesian-section/Čech specialization -/

section CartesianCech

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    {R : CechSectionRestrictionData q E}

/-- A type-valued marking on global cartesian sections. -/
abbrev CartesianSectionMarking :=
  CartesianSectionGroupoid E ⥤ Type uM

/-- A type-valued marking on Čech descent objects. -/
abbrev CechDescentMarking :=
  CechDescentGroupoid R ⥤ Type uM

/-- The data needed for structural marked Grothendieck descent once an
equivalence between global cartesian sections and Čech descent objects has
already been supplied. -/
abbrev MarkedGrothendieckDescentData
    (base :
      CartesianSectionGroupoid E ≌
        CechDescentGroupoid R) :=
  MarkedFubiniData base

/-- Structural marked Grothendieck descent.

This theorem lifts an already supplied selector/descent equivalence through
compatible type-valued markings.  It does not establish selected-cover
effectivity; applying Unit 8 to a category-of-elements transport is the
separate return step. -/
noncomputable def markedGrothendieckDescent
    {base :
      CartesianSectionGroupoid E ≌
        CechDescentGroupoid R}
    (data :
      MarkedGrothendieckDescentData (R := R) base) :
    data.globalMarking.Elements ≌
      data.descendedMarking.Elements :=
  data.fubini

end CartesianCech

end VerificationKernel.Mechanics.Descent

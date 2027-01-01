import VerificationKernel.Mechanics.Descent.FiniteCechNerve
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Cartesian sections and the Čech descent groupoid

This file supplies the groupoid-valued formation layer for F4 Unit 8.
The coefficient system is an actual contravariant Mathlib pseudofunctor

```
LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat
```

whose fibers are groupoids.  Its authored `mapId` and `mapComp` isomorphisms,
together with Mathlib's pseudofunctor associator and unitor laws, are retained
literally.  No strictification is performed.

`CartesianSectionGroupoid` contains cartesian sections and invertible
modifications.  `CechSectionRestrictionData` retains a selected finite
effective cover and therefore its full all-degree Čech nerve, while exposing
the exact degree-zero/one/two restriction groupoids and the unit/compositor
isomorphisms needed by the 2-truncated groupoid-valued descent formula.
The truncation is an interface to the retained full nerve, not a replacement
for it.

`CechDescentGroupoid` contains an upstairs cartesian section, an invertible
overlap comparison, the diagonal unit equation, the compositor-aware triple
cocycle, and compatible invertible modifications.

This file does not construct the restriction diagram from arbitrary atlas
data, prove restriction effective, build a gluing functor, or assert descent
on arbitrary sites.  In particular, the five retained route isomorphisms
are formation data.  No effectivity theorem may quantify over an arbitrary
`CechSectionRestrictionData`; a later theorem must use the canonical
restriction construction, or assume equations identifying those route cells
with its canonical simplicial/pseudofunctor composites.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category
open scoped Simplicial

namespace VerificationKernel.Mechanics.Descent

universe u v uF vF uC vC uD vD w

/-! ## Authored groupoid-valued pseudofunctor -/

-- `Cat.{vF,uF}` necessarily combines its object and morphism universes in
-- the structure's resulting universe, although both remain semantically
-- independent in every fiber declaration below.
set_option linter.checkUnivs false in
/-- A contravariant groupoid-valued pseudofunctor on a base category.

The `Pseudofunctor` field retains authored identity and composition
isomorphisms and their triangle/pentagon coherence.  `fiberIsGroupoid`
records that every category-valued fiber is actually a groupoid.
-/
structure NormalizedGroupoidTransport
    (B : Type u) [Category.{v} B] where
  pseudofunctor :
    Pseudofunctor
      (CategoryTheory.LocallyDiscrete Bᵒᵖ)
      CategoryTheory.Cat.{vF, uF}
  fiberIsGroupoid :
    ∀ b : B,
      IsGroupoid
        (pseudofunctor.obj
          (CategoryTheory.LocallyDiscrete.mk (Opposite.op b)))

namespace NormalizedGroupoidTransport

variable {B : Type u} [Category.{v} B]
variable (E : NormalizedGroupoidTransport.{u, v, uF, vF} B)

/-- The groupoid fiber over one base object. -/
abbrev Fiber (b : B) : Type uF :=
  E.pseudofunctor.obj
    (CategoryTheory.LocallyDiscrete.mk (Opposite.op b))

/-- Every selected fiber is a groupoid with respect to the category
structure already carried by the corresponding `Cat` object.

Only the propositional `IsGroupoid` witness is installed.  Installing a
fresh bundled `Groupoid` here would introduce a competing category instance
and destroy definitional compatibility across pseudofunctor pullback.
-/
instance fiberIsGroupoidInstance (b : B) :
    IsGroupoid (E.Fiber b) :=
  E.fiberIsGroupoid b

/-- The locally-discrete opposite arrow used by contravariant transport. -/
def baseArrow
    {source target : B} (f : source ⟶ target) :
    CategoryTheory.LocallyDiscrete.mk (Opposite.op target) ⟶
      CategoryTheory.LocallyDiscrete.mk (Opposite.op source) :=
  Discrete.mk f.op

/-- Contravariant transport along one base arrow. -/
def transport
    {source target : B} (f : source ⟶ target) :
    E.Fiber target ⥤ E.Fiber source :=
  (E.pseudofunctor.map (baseArrow f)).toFunctor

/-- The authored pseudofunctor identity isomorphism at one fiber. -/
def unitor (b : B) :
    E.transport (𝟙 b) ≅ 𝟭 (E.Fiber b) := by
  simpa [transport, baseArrow] using
    Cat.Hom.toNatIso
      (E.pseudofunctor.mapId'
        (baseArrow (𝟙 b)) (by rfl))

/-- The authored contravariant composition isomorphism.

For `f : a ⟶ b` and `g : b ⟶ c`, the composite transport has direction
`E(c) ⥤ E(a)` and compares with transport by `g` followed by transport by
`f`.
-/
def compositor
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    E.transport (f ≫ g) ≅ E.transport g ⋙ E.transport f := by
  simpa [transport, baseArrow] using
    Cat.Hom.toNatIso
      (E.pseudofunctor.mapComp'
        (baseArrow g) (baseArrow f) (baseArrow (f ≫ g)) (by rfl))

/-- Pull back the whole authored pseudofunctor along a functor of base
categories.  Pseudofunctor composition retains both layers of unitors and
compositors; it is not a strict rewrite of the object family.
-/
def pullback
    {U : Type*} [Category U]
    (q : U ⥤ B) :
    NormalizedGroupoidTransport.{_, _, uF, vF} U where
  pseudofunctor :=
    q.op.toPseudofunctor.comp E.pseudofunctor
  fiberIsGroupoid := by
    intro x
    exact E.fiberIsGroupoid (q.obj x)

end NormalizedGroupoidTransport

/-! ## Cartesian sections and invertible modifications -/

/-- A cartesian section of an authored groupoid-valued transport law.

The identity and composition equations use the pseudofunctor's literal
`mapId` and `mapComp` cells through `unitor` and `compositor`.
-/
structure CartesianSectionGroupoid
    {B : Type u} [Category.{v} B]
    (E : NormalizedGroupoidTransport.{u, v, uF, vF} B) where
  obj : ∀ b : B, E.Fiber b
  comparison :
    ∀ {source target : B} (f : source ⟶ target),
      (E.transport f).obj (obj target) ≅ obj source
  identity :
    ∀ b : B,
      (comparison (𝟙 b)).hom =
        (E.unitor b).hom.app (obj b)
  composition :
    ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      (comparison (f ≫ g)).hom =
        (E.compositor f g).hom.app (obj c) ≫
          (E.transport f).map (comparison g).hom ≫
            (comparison f).hom

namespace CartesianSectionGroupoid

variable {B : Type u} [Category.{v} B]
variable {E : NormalizedGroupoidTransport.{u, v, uF, vF} B}

/-- An invertible modification between cartesian sections. -/
structure Hom
    (source target : CartesianSectionGroupoid E) where
  app : ∀ b : B, source.obj b ≅ target.obj b
  naturality :
    ∀ {a b : B} (f : a ⟶ b),
      (E.transport f).map (app b).hom ≫
          (target.comparison f).hom =
        (source.comparison f).hom ≫ (app a).hom

@[ext]
theorem Hom.ext
    {source target : CartesianSectionGroupoid E}
    (first second : Hom source target)
    (h : ∀ b : B, (first.app b).hom = (second.app b).hom) :
    first = second := by
  cases first with
  | mk firstApp firstNaturality =>
      cases second with
      | mk secondApp secondNaturality =>
          have appEq : firstApp = secondApp := by
            funext b
            exact Iso.ext (h b)
          subst secondApp
          rfl

/-- Identity invertible modification. -/
def id (sigma : CartesianSectionGroupoid E) :
    Hom sigma sigma where
  app := fun _ => Iso.refl _
  naturality := by
    intro a b f
    simp

/-- Vertical composition of invertible modifications. -/
def comp
    {first second third : CartesianSectionGroupoid E}
    (η : Hom first second)
    (θ : Hom second third) :
    Hom first third where
  app := fun b => η.app b ≪≫ θ.app b
  naturality := by
    intro a b f
    simp only [Iso.trans_hom, Functor.map_comp, Category.assoc]
    rw [θ.naturality f]
    rw [← Category.assoc, η.naturality f, Category.assoc]

/-- Inverse of an invertible modification. -/
def inv
    {source target : CartesianSectionGroupoid E}
    (η : Hom source target) :
    Hom target source where
  app := fun b => (η.app b).symm
  naturality := by
    intro a b f
    apply (cancel_mono (η.app a).hom).1
    simp only [Category.assoc]
    rw [← η.naturality f]
    simp

instance category :
    Category (CartesianSectionGroupoid E) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := by
    intro X Y f
    apply Hom.ext
    intro b
    simp [id, comp]
  comp_id := by
    intro X Y f
    apply Hom.ext
    intro b
    simp [id, comp]
  assoc := by
    intro W X Y Z f g h
    apply Hom.ext
    intro b
    simp [comp]

instance groupoid :
    Groupoid (CartesianSectionGroupoid E) where
  inv := inv
  inv_comp := by
    intro X Y f
    apply Hom.ext
    intro b
    change (f.app b).inv ≫ (f.app b).hom = 𝟙 _
    simp
  comp_inv := by
    intro X Y f
    apply Hom.ext
    intro b
    change (f.app b).hom ≫ (f.app b).inv = 𝟙 _
    simp

/-- Evaluate a cartesian section at one base object. -/
def evaluation (b : B) :
    CartesianSectionGroupoid E ⥤ E.Fiber b where
  obj sigma := sigma.obj b
  map η := (η.app b).hom
  map_id := by
    intro sigma
    rfl
  map_comp := by
    intro sigma tau upsilon η θ
    rfl

/-- The authored comparison of cartesian-section evaluations along one
base arrow. -/
def comparisonIso
    {source target : B} (f : source ⟶ target) :
    evaluation (E := E) target ⋙ E.transport f ≅
      evaluation (E := E) source :=
  NatIso.ofComponents
    (fun sigma => sigma.comparison f)
    (by
      intro sigma tau η
      exact η.naturality f)

end CartesianSectionGroupoid

/-! ## Provenance-bearing restriction functors -/

/-- Restriction of global cartesian sections along a literal base functor.

The evaluation isomorphisms prohibit an unrelated functor with the same
source and target.  The transport cells and `comparison_value` additionally
pin the cartesian comparison of every restricted section to the comparison
of the source section, including the authored pseudofunctor cells retained
by `pullback`.
-/
structure AmbientSectionRestriction
    {B : Type u} [Category.{v} B]
    (E : NormalizedGroupoidTransport.{u, v, uF, vF} B)
    {D : Type uD} [Category.{vD} D]
    (augmentation : D ⥤ B) where
  functor :
    CartesianSectionGroupoid E ⥤
      CartesianSectionGroupoid (E.pullback augmentation)
  evaluationIso :
    ∀ d : D,
      functor ⋙
          CartesianSectionGroupoid.evaluation
            (E := E.pullback augmentation) d ≅
        CartesianSectionGroupoid.evaluation
          (E := E) (augmentation.obj d)
  transportIso :
    ∀ {source target : D} (f : source ⟶ target),
      (E.pullback augmentation).transport f ≅
        E.transport (augmentation.map f)
  comparison_value :
    ∀ (sigma : CartesianSectionGroupoid E)
      {source target : D} (f : source ⟶ target),
      ((functor.obj sigma).comparison f).hom =
        ((E.pullback augmentation).transport f).map
            ((evaluationIso target).hom.app sigma) ≫
          (transportIso f).hom.app (sigma.obj (augmentation.obj target)) ≫
            (sigma.comparison (augmentation.map f)).hom ≫
              (evaluationIso source).inv.app sigma

/-- Restriction between section groupoids over two literal augmented base
objects.

`augmentationIso` is the exact commuting augmentation square.  The
pointwise evaluation isomorphism, the pseudofunctor transport square, and
`comparison_value` jointly retain the object, morphism, and cartesian-cell
provenance of the restriction functor.
-/
structure CartesianSectionRestrictionOver
    {B : Type u} [Category.{v} B]
    (E : NormalizedGroupoidTransport.{u, v, uF, vF} B)
    {C : Type uC} [Category.{vC} C]
    {D : Type uD} [Category.{vD} D]
    (sourceAugmentation : C ⥤ B)
    (targetAugmentation : D ⥤ B)
    (baseMap : D ⥤ C) where
  augmentationIso :
    baseMap ⋙ sourceAugmentation ≅ targetAugmentation
  functor :
    CartesianSectionGroupoid (E.pullback sourceAugmentation) ⥤
      CartesianSectionGroupoid (E.pullback targetAugmentation)
  evaluationIso :
    ∀ d : D,
      functor ⋙
          CartesianSectionGroupoid.evaluation
            (E := E.pullback targetAugmentation) d ≅
        CartesianSectionGroupoid.evaluation
            (E := E.pullback sourceAugmentation) (baseMap.obj d) ⋙
          E.transport ((augmentationIso.inv.app d))
  transportIso :
    ∀ {source target : D} (f : source ⟶ target),
      E.transport (augmentationIso.inv.app target) ⋙
          (E.pullback targetAugmentation).transport f ≅
        (E.pullback sourceAugmentation).transport (baseMap.map f) ⋙
          E.transport (augmentationIso.inv.app source)
  comparison_value :
    ∀ (sigma :
        CartesianSectionGroupoid (E.pullback sourceAugmentation))
      {source target : D} (f : source ⟶ target),
      ((functor.obj sigma).comparison f).hom =
        ((E.pullback targetAugmentation).transport f).map
            ((evaluationIso target).hom.app sigma) ≫
          (transportIso f).hom.app
              (sigma.obj (baseMap.obj target)) ≫
            (E.transport (augmentationIso.inv.app source)).map
                ((sigma.comparison (baseMap.map f)).hom) ≫
              (evaluationIso source).inv.app sigma

/-! ## Exact low-degree restriction formation -/

/-- The literal augmentation from degree `n` of the retained full Čech
nerve to the base groupoid. -/
def degreeAugmentation
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B) (n : ℕ) :
    cechDegree q n ⥤ B :=
  Cat.Hom.toFunctor
    ((augmentedCechNerve q).hom.app (Opposite.op ⦋n⦌))

/-- The literal groupoid-valued transport law on Čech degree `n`.

No groupoid structure on the degree itself is needed: cartesian sections
use the degree's existing category structure, while invertibility lives in
the coefficient fibers and section modifications.
-/
abbrev DegreeTransport
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (n : ℕ) :=
  E.pullback (degreeAugmentation q n)

/-- Cartesian sections of the literal degree-`n` pullback transport. -/
abbrev DegreeSection
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (n : ℕ) :=
  CartesianSectionGroupoid
    (E.pullback (degreeAugmentation q n))

/-- Provenance-locked restriction from global sections to one literal Čech
degree. -/
abbrev DegreeAmbientRestriction
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (n : ℕ) :=
  AmbientSectionRestriction E (degreeAugmentation q n)

/-- Provenance-locked restriction between two literal Čech degrees. -/
abbrev DegreeFaceRestriction
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B)
    (sourceDegree targetDegree : ℕ)
    (baseMap :
      cechDegree q targetDegree ⥤ cechDegree q sourceDegree) :=
  CartesianSectionRestrictionOver E
    (degreeAugmentation q sourceDegree)
    (degreeAugmentation q targetDegree)
    baseMap

/-- Exact restriction formation on the first three literal degrees of the
retained full Čech nerve.

There are no supplied overlap or triple groupoids: they are definitionally
`DegreeSection q E 1` and `DegreeSection q E 2`.  Every restriction field
is indexed by its literal face or degeneracy map and carries augmentation,
evaluation, transport, and cartesian-comparison provenance through
`AmbientSectionRestriction` or `CartesianSectionRestrictionOver`.

`degreeZeroEquivalence` is explicit because Mathlib's chosen degree zero is
canonically equivalent to `U`, not definitionally equal to it.  The route
isomorphisms retain the used face/degeneracy identities at the section
level.  No field asserts effectivity or that global restriction is an
equivalence.
-/
structure CechSectionRestrictionData
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    (q : U ⥤ B)
    (E : NormalizedGroupoidTransport.{u, u, uF, vF} B) where
  cover : SelectedFiniteEffectiveCover q
  degreeZeroEquivalence : degreeZero q ≌ U
  degreeZeroEquivalence_functor :
    degreeZeroEquivalence.functor =
      (degreeProjection q 0 (0 : Fin 1)).toFunctor
  degreeZeroAugmentation_compatibility :
    degreeAugmentation q 0 =
      degreeZeroEquivalence.functor ⋙ q
  globalRestriction :
    DegreeAmbientRestriction q E 0
  pairLeftRestriction :
    DegreeFaceRestriction q E 0 1 (pairLeft q).toFunctor
  pairRightRestriction :
    DegreeFaceRestriction q E 0 1 (pairRight q).toFunctor
  diagonalRestriction :
    DegreeFaceRestriction q E 1 0 (diagonal q).toFunctor
  tripleFace12Restriction :
    DegreeFaceRestriction q E 1 2 (tripleFace12 q).toFunctor
  tripleFace02Restriction :
    DegreeFaceRestriction q E 1 2 (tripleFace02 q).toFunctor
  tripleFace01Restriction :
    DegreeFaceRestriction q E 1 2 (tripleFace01 q).toFunctor
  pairLeft_diagonal_unitor :
    pairLeftRestriction.functor ⋙ diagonalRestriction.functor ≅
      𝟭 (DegreeSection q E 0)
  pairRight_diagonal_unitor :
    pairRightRestriction.functor ⋙ diagonalRestriction.functor ≅
      𝟭 (DegreeSection q E 0)
  triple_source_compositor :
    pairLeftRestriction.functor ⋙ tripleFace02Restriction.functor ≅
      pairLeftRestriction.functor ⋙ tripleFace01Restriction.functor
  triple_middle_compositor :
    pairRightRestriction.functor ⋙ tripleFace01Restriction.functor ≅
      pairLeftRestriction.functor ⋙ tripleFace12Restriction.functor
  triple_target_compositor :
    pairRightRestriction.functor ⋙ tripleFace12Restriction.functor ≅
      pairRightRestriction.functor ⋙ tripleFace02Restriction.functor

namespace CechSectionRestrictionData

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (R : CechSectionRestrictionData q E)

/-- The retained full all-degree Čech nerve behind the low-degree
restriction interface. -/
abbrev fullNerve
    (_R : CechSectionRestrictionData q E) :=
  cechNerve q

/-- The literal degree-zero cartesian-section groupoid. -/
abbrev Upstairs
    (_R : CechSectionRestrictionData q E) :=
  DegreeSection q E 0

/-- The literal pair-overlap cartesian-section groupoid. -/
abbrev Overlap
    (_R : CechSectionRestrictionData q E) :=
  DegreeSection q E 1

/-- The literal triple-overlap cartesian-section groupoid. -/
abbrev Triple
    (_R : CechSectionRestrictionData q E) :=
  DegreeSection q E 2

/-- The provenance-locked global restriction functor. -/
abbrev globalRestrictionFunctor :=
  R.globalRestriction.functor

/-- The diagonal loop determined by one overlap comparison, normalized by
the two authored degeneracy unitors. -/
def diagonalPath
    (sigma : R.Upstairs)
    (overlap :
      R.pairLeftRestriction.functor.obj sigma ≅
        R.pairRightRestriction.functor.obj sigma) :
    sigma ⟶ sigma :=
  (R.pairLeft_diagonal_unitor.inv.app sigma) ≫
    R.diagonalRestriction.functor.map overlap.hom ≫
      R.pairRight_diagonal_unitor.hom.app sigma

/-- The two-arrow triple-overlap route with all three authored compositor
comparisons inserted.
-/
def tripleCompositePath
    (sigma : R.Upstairs)
    (overlap :
      R.pairLeftRestriction.functor.obj sigma ≅
        R.pairRightRestriction.functor.obj sigma) :
    (R.pairLeftRestriction.functor ⋙
        R.tripleFace02Restriction.functor).obj sigma ⟶
      (R.pairRightRestriction.functor ⋙
        R.tripleFace02Restriction.functor).obj sigma :=
  R.triple_source_compositor.hom.app sigma ≫
    R.tripleFace01Restriction.functor.map overlap.hom ≫
      R.triple_middle_compositor.hom.app sigma ≫
        R.tripleFace12Restriction.functor.map overlap.hom ≫
          R.triple_target_compositor.hom.app sigma

/-- The direct `(0,2)` triple-overlap route. -/
def tripleDirectPath
    (sigma : R.Upstairs)
    (overlap :
      R.pairLeftRestriction.functor.obj sigma ≅
        R.pairRightRestriction.functor.obj sigma) :
    (R.pairLeftRestriction.functor ⋙
        R.tripleFace02Restriction.functor).obj sigma ⟶
      (R.pairRightRestriction.functor ⋙
        R.tripleFace02Restriction.functor).obj sigma :=
  R.tripleFace02Restriction.functor.map overlap.hom

end CechSectionRestrictionData

/-! ## The descent groupoid -/

/-- An object of the Čech descent groupoid.

`diagonal_unit` distinguishes normalization from mere pairwise
isomorphism.  `triple_cocycle` compares the compositor-normalized two-arrow
route with the direct `(0,2)` route.
-/
structure CechDescentGroupoid
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    (R : CechSectionRestrictionData q E) where
  upstairs : R.Upstairs
  overlap :
    R.pairLeftRestriction.functor.obj upstairs ≅
      R.pairRightRestriction.functor.obj upstairs
  diagonal_unit :
    R.diagonalPath upstairs overlap = 𝟙 upstairs
  triple_cocycle :
    R.tripleCompositePath upstairs overlap =
      R.tripleDirectPath upstairs overlap

namespace CechDescentGroupoid

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
    {R : CechSectionRestrictionData q E}

/-- A compatible invertible modification of Čech descent data. -/
structure Hom
    (source target : CechDescentGroupoid R) where
  upstairs : source.upstairs ≅ target.upstairs
  overlap_compatibility :
    R.pairLeftRestriction.functor.map upstairs.hom ≫
        target.overlap.hom =
      source.overlap.hom ≫
        R.pairRightRestriction.functor.map upstairs.hom

@[ext]
theorem Hom.ext
    {source target : CechDescentGroupoid R}
    (first second : Hom source target)
    (h : first.upstairs.hom = second.upstairs.hom) :
    first = second := by
  cases first with
  | mk firstUpstairs firstCompatibility =>
      cases second with
      | mk secondUpstairs secondCompatibility =>
          have upstairsEq : firstUpstairs = secondUpstairs :=
            Iso.ext h
          subst secondUpstairs
          rfl

/-- Identity compatible modification. -/
def id (descent : CechDescentGroupoid R) :
    Hom descent descent where
  upstairs := Iso.refl _
  overlap_compatibility := by
    simp

/-- Composition of compatible invertible modifications. -/
def comp
    {first second third : CechDescentGroupoid R}
    (η : Hom first second)
    (θ : Hom second third) :
    Hom first third where
  upstairs := η.upstairs ≪≫ θ.upstairs
  overlap_compatibility := by
    simp only [Iso.trans_hom, Functor.map_comp, Category.assoc]
    rw [θ.overlap_compatibility]
    rw [← Category.assoc, η.overlap_compatibility, Category.assoc]

/-- Inverse compatible modification. -/
def inv
    {source target : CechDescentGroupoid R}
    (η : Hom source target) :
    Hom target source where
  upstairs := η.upstairs.symm
  overlap_compatibility := by
    apply
      (cancel_mono
        (R.pairRightRestriction.functor.map η.upstairs.hom)).1
    simp only [Category.assoc]
    rw [← η.overlap_compatibility]
    simp

instance category :
    Category (CechDescentGroupoid R) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := by
    intro X Y f
    apply Hom.ext
    simp [id, comp]
  comp_id := by
    intro X Y f
    apply Hom.ext
    simp [id, comp]
  assoc := by
    intro W X Y Z f g h
    apply Hom.ext
    simp [comp]

instance groupoid :
    Groupoid (CechDescentGroupoid R) where
  inv := inv
  inv_comp := by
    intro X Y f
    apply Hom.ext
    change f.upstairs.inv ≫ f.upstairs.hom = 𝟙 _
    simp
  comp_inv := by
    intro X Y f
    apply Hom.ext
    change f.upstairs.hom ≫ f.upstairs.inv = 𝟙 _
    simp

/-- The concrete component of the overlap comparison at one literal
degree-one Čech object. -/
def overlapComponent
    (descent : CechDescentGroupoid R)
    (x : degreeOne q) :
    (R.pairLeftRestriction.functor.obj descent.upstairs).obj x ≅
      (R.pairRightRestriction.functor.obj descent.upstairs).obj x :=
  descent.overlap.hom.app x

/-- The diagonal-unit equation evaluated at one literal degree-zero Čech
object. -/
theorem diagonal_unit_app
    (descent : CechDescentGroupoid R)
    (x : degreeZero q) :
    ((R.diagonalPath descent.upstairs descent.overlap).app x).hom =
      (((𝟙 descent.upstairs :
          descent.upstairs ⟶ descent.upstairs)).app x).hom :=
  congrArg (fun η => (η.app x).hom) descent.diagonal_unit

/-- The compositor-aware cocycle equation evaluated at one literal
degree-two Čech object. -/
theorem triple_cocycle_app
    (descent : CechDescentGroupoid R)
    (x : degreeTwo q) :
    ((R.tripleCompositePath descent.upstairs descent.overlap).app x).hom =
      ((R.tripleDirectPath descent.upstairs descent.overlap).app x).hom :=
  congrArg (fun η => (η.app x).hom) descent.triple_cocycle

end CechDescentGroupoid

end VerificationKernel.Mechanics.Descent

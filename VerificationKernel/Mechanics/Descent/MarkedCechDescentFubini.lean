import VerificationKernel.Mechanics.Descent.MarkedGlobalChoiceReturn
import VerificationKernel.Mechanics.Descent.NormalizedTransportProjectionCechFaces
import VerificationKernel.Mechanics.Descent.NormalizedTransportProjectionConcreteCech

/-!
# Marked concrete Čech descent Fubini

For a coherent type-valued marking `M`, this file identifies concrete Čech
descent for the total category-of-elements transport with the
Grothendieck construction of coherent descended marks over concrete Čech
descent for the underlying transport.

The marking fiber over a base descent object is not a pointwise product.
It retains:

* marking choices on every degree-zero object;
* marking naturality along every degree-zero arrow; and
* compatibility with every overlap isomorphism.

The diagonal and triple laws of the assembled marked descent object are
then proved from the corresponding base laws by category-of-elements
extensionality.  Thus those path laws are discharged rather than assumed
or strictified.

Only the canonical selected-cover package is compared with marked return.
No statement is made for arbitrary independently authored
`CechSectionRestrictionData`, and no packet, realization, admission,
carrier-changing, capstone, or control result is claimed.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

universe u uF vF uM

section DescendedMark

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
variable
    (M : CoherentTypeValuedMarking.{u, u, uF, vF, uM} E)

/-- Pullback transport in the total category of elements forgets
definitionally to pullback transport in the base. -/
@[simp]
theorem markedTotal_pullback_transport_obj_fst
    {C : Type*} [Category C]
    (r : C ⥤ B)
    {source target : C} (f : source ⟶ target)
    (p :
      ((MarkedTotalTransport M).pullback r).Fiber target) :
    ((((MarkedTotalTransport M).pullback r).transport f).obj p).fst =
      ((E.pullback r).transport f).obj p.fst :=
  rfl

/-- Pullback transport in the total category of elements carries the mark
by the authored marking pullback isomorphism. -/
@[simp]
theorem markedTotal_pullback_transport_obj_snd
    {C : Type*} [Category C]
    (r : C ⥤ B)
    {source target : C} (f : source ⟶ target)
    (p :
      ((MarkedTotalTransport M).pullback r).Fiber target) :
    ((((MarkedTotalTransport M).pullback r).transport f).obj p).snd =
      (M.pullbackIso (r.map f)).hom.app p.fst p.snd :=
  rfl

/-- Equality-transport cells in the category-of-elements transport forget
to the corresponding equality-transport cells in the base. -/
theorem markedTotal_transportIsoOfEq_val
    {source target : B}
    {f g : source ⟶ target} (h : f = g)
    (p : (MarkedTotalTransport M).Fiber target) :
    ((transportIsoOfEq (MarkedTotalTransport M) h).hom.app p).val =
      (transportIsoOfEq E h).hom.app p.fst := by
  have comparison :=
    (categoryOfElementsProjection M)
      |>.transportApp_hom_naturality_of_eq h p
  change
    ((transportIsoOfEq
          (MarkedTotalTransport M) h).hom.app p).val ≫
        𝟙 _ =
      𝟙 _ ≫ (transportIsoOfEq E h).hom.app p.fst at comparison
  simpa using comparison

/-- The fiberwise marking on one object of concrete degree zero, with its
domain stated in the pulled-back transport rather than silently
strictified to the base fiber. -/
abbrev concreteDegreeZeroFiberMarking
    (x : ConcreteDegreeZero q) :
    (ConcreteDegreeTransport q E 0).Fiber x ⥤ Type uM :=
  M.fiberMarking
    ((ConcreteCechDegree.baseFunctor q 0).obj x)

/--
A coherent descended marking over one actual concrete Čech descent object.

`naturality` is the marking equation along every arrow of the degree-zero
cartesian section.  `overlap_compatibility` says that each authored base
overlap lifts to an arrow in the appropriate category of elements.
-/
structure ConcreteCechDescendedMarkChoice
    (descent : ConcreteCechDescentGroupoid q E) where
  mark :
    ∀ x : ConcreteDegreeZero q,
      (concreteDegreeZeroFiberMarking M x).obj
        (descent.upstairs.obj x)
  naturality :
    ∀ {source target : ConcreteDegreeZero q} (f : source ⟶ target),
      (concreteDegreeZeroFiberMarking M source).map
          (descent.upstairs.comparison f).hom
          ((M.pullbackIso
              ((ConcreteCechDegree.baseFunctor q 0).map f)).hom.app
            (descent.upstairs.obj target) (mark target)) =
        mark source
  overlap_compatibility :
    ∀ x : ConcreteDegreeOne q,
      (concreteDegreeZeroFiberMarking M
        ((concretePairLeft q).obj x)).map
          (descent.overlap x).hom
          (mark ((concretePairLeft q).obj x)) =
        mark ((concretePairRight q).obj x)

namespace ConcreteCechDescendedMarkChoice

variable {M}
variable {descent : ConcreteCechDescentGroupoid q E}

@[ext]
theorem ext
    (first second : ConcreteCechDescendedMarkChoice M descent)
    (h : ∀ x : ConcreteDegreeZero q,
      first.mark x = second.mark x) :
    first = second := by
  cases first with
  | mk firstMark firstNaturality firstOverlap =>
      cases second with
      | mk secondMark secondNaturality secondOverlap =>
          have markEq : firstMark = secondMark := by
            funext x
            exact h x
          subst secondMark
          rfl

set_option backward.isDefEq.respectTransparency false in
/-- Push a coherent descended marking across an invertible concrete descent
modification. -/
def map
    {source target : ConcreteCechDescentGroupoid q E}
    (η : source ⟶ target)
    (choice : ConcreteCechDescendedMarkChoice M source) :
    ConcreteCechDescendedMarkChoice M target where
  mark x :=
    (concreteDegreeZeroFiberMarking M x).map
      (η.upstairs.hom.app x).hom (choice.mark x)
  naturality := by
    intro sourceObject targetObject f
    rw [NatTrans.naturality_apply]
    change
      (concreteDegreeZeroFiberMarking M sourceObject).map
          (target.upstairs.comparison f).hom
          ((concreteDegreeZeroFiberMarking M sourceObject).map
            (((E.pullback
              (ConcreteCechDegree.baseFunctor q 0)).transport f).map
                (η.upstairs.hom.app targetObject).hom)
            ((M.pullbackIso
              ((ConcreteCechDegree.baseFunctor q 0).map f)).hom.app
                (source.upstairs.obj targetObject)
                (choice.mark targetObject))) =
        (concreteDegreeZeroFiberMarking M sourceObject).map
          (η.upstairs.hom.app sourceObject).hom
          (choice.mark sourceObject)
    rw [← Functor.map_comp_apply]
    rw [η.upstairs.hom.naturality f]
    rw [Functor.map_comp_apply]
    rw [choice.naturality f]
  overlap_compatibility := by
    intro x
    change
      (concreteDegreeZeroFiberMarking M
          ((concretePairLeft q).obj x)).map
          (target.overlap x).hom
          ((concreteDegreeZeroFiberMarking M
            ((concretePairLeft q).obj x)).map
              (η.upstairs.hom.app
                ((concretePairLeft q).obj x)).hom
              (choice.mark ((concretePairLeft q).obj x))) =
        (concreteDegreeZeroFiberMarking M
          ((concretePairLeft q).obj x)).map
          (η.upstairs.hom.app
            ((concretePairRight q).obj x)).hom
          (choice.mark ((concretePairRight q).obj x))
    rw [← Functor.map_comp_apply]
    rw [η.overlap_compatibility x]
    rw [Functor.map_comp_apply]
    rw [choice.overlap_compatibility x]

end ConcreteCechDescendedMarkChoice

/-- Transport coherent descended marks along invertible concrete descent
modifications. -/
def concreteCechDescendedMarking :
    ConcreteCechDescentGroupoid q E ⥤ Type (max u uM) where
  obj descent :=
    ConcreteCechDescendedMarkChoice M descent
  map η :=
    ↾(ConcreteCechDescendedMarkChoice.map (M := M) η)
  map_id := by
    intro descent
    apply ConcreteCategory.hom_ext
    intro choice
    apply ConcreteCechDescendedMarkChoice.ext
    intro x
    change
      (concreteDegreeZeroFiberMarking M x).map
          (𝟙 _) (choice.mark x) =
        choice.mark x
    simp
  map_comp := by
    intro first second third η θ
    apply ConcreteCategory.hom_ext
    intro choice
    apply ConcreteCechDescendedMarkChoice.ext
    intro x
    change
      (concreteDegreeZeroFiberMarking M x).map
          ((η.upstairs.hom.app x).hom ≫
            (θ.upstairs.hom.app x).hom)
          (choice.mark x) =
        (concreteDegreeZeroFiberMarking M x).map
          (θ.upstairs.hom.app x).hom
          ((concreteDegreeZeroFiberMarking M x).map
            (η.upstairs.hom.app x).hom
            (choice.mark x))
    simp

end DescendedMark

section PullbackCellValues

variable {B : Type u} [Category.{u} B]
variable {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
variable
    (M : CoherentTypeValuedMarking.{u, u, uF, vF, uM} E)

/-- Forgetting the authored unitor after pullback gives the authored
unitor of the pulled-back base transport. -/
theorem markedTotal_pullback_unitor_val
    {C : Type*} [Category C]
    (r : C ⥤ B) (c : C)
    (p :
      ((MarkedTotalTransport M).pullback r).Fiber c) :
    ((((MarkedTotalTransport M).pullback r).unitor c).hom.app p).val =
      ((E.pullback r).unitor c).hom.app p.fst := by
  have h :=
    (categoryOfElementsProjection M).pullback_unitor_hom r c p
  change
    ((((MarkedTotalTransport M).pullback r).unitor c).hom.app p).val =
      𝟙 _ ≫ ((E.pullback r).unitor c).hom.app p.fst at h
  simpa using h

end PullbackCellValues

section ConcreteCechAssembly

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {E : NormalizedGroupoidTransport.{u, u, uF, vF} B}
variable
    (M : CoherentTypeValuedMarking.{u, u, uF, vF, uM} E)

/-- The marked degree-zero object determined by a base descent object and
one coherent descended-mark choice. -/
def assembleConcreteMarkedObject
    (marked :
      (concreteCechDescendedMarking (q := q) M).Elements)
    (x : ConcreteDegreeZero q) :
    (ConcreteDegreeTransport q (MarkedTotalTransport M) 0).Fiber x :=
  (concreteDegreeZeroFiberMarking M x).elementsMk
    (marked.fst.upstairs.obj x) (marked.snd.mark x)

set_option backward.isDefEq.respectTransparency false in
/-- Assemble a base concrete Čech descent object and one coherent
descended mark into concrete Čech descent for the total
category-of-elements transport. -/
def assembleConcreteMarkedDescentObject
    (marked :
      (concreteCechDescendedMarking (q := q) M).Elements) :
    ConcreteCechDescentGroupoid q (MarkedTotalTransport M) where
  upstairs :=
    { obj := assembleConcreteMarkedObject M marked
      comparison := fun f =>
        CategoryOfElements.isoMk _ _
          (marked.fst.upstairs.comparison f)
          (marked.snd.naturality f)
      identity := by
        intro x
        apply CategoryOfElements.ext
        change
          (marked.fst.upstairs.comparison (𝟙 x)).hom =
            ((((MarkedTotalTransport M).pullback
              (ConcreteCechDegree.baseFunctor q 0)).unitor x).hom.app
                (assembleConcreteMarkedObject M marked x)).val
        rw [marked.fst.upstairs.identity x]
        exact
          (markedTotal_pullback_unitor_val M
            (ConcreteCechDegree.baseFunctor q 0) x
            (assembleConcreteMarkedObject M marked x)).symm
      composition := by
        intro a b c f g
        apply CategoryOfElements.ext
        change
          (marked.fst.upstairs.comparison (f ≫ g)).hom =
            ((((MarkedTotalTransport M).pullback
              (ConcreteCechDegree.baseFunctor q 0)).compositor f g).hom.app
                (assembleConcreteMarkedObject M marked c)).val ≫
              ((E.pullback
                (ConcreteCechDegree.baseFunctor q 0)).transport f).map
                  (marked.fst.upstairs.comparison g).hom ≫
                (marked.fst.upstairs.comparison f).hom
        rw [marked.fst.upstairs.composition f g]
        have projectionCompositor :=
          (categoryOfElementsProjection M).pullback_compositor_hom
            (ConcreteCechDegree.baseFunctor q 0) f g
            (assembleConcreteMarkedObject M marked c)
        change
          𝟙 _ ≫
              ((E.pullback
                (ConcreteCechDegree.baseFunctor q 0)).compositor
                  f g).hom.app (marked.fst.upstairs.obj c) =
            ((((MarkedTotalTransport M).pullback
              (ConcreteCechDegree.baseFunctor q 0)).compositor f g).hom.app
                (assembleConcreteMarkedObject M marked c)).val ≫
              𝟙
                (((E.pullback
                    (ConcreteCechDegree.baseFunctor q 0)).transport f).obj
                  (((E.pullback
                    (ConcreteCechDegree.baseFunctor q 0)).transport g).obj
                    (marked.fst.upstairs.obj c))) ≫
                ((E.pullback
                  (ConcreteCechDegree.baseFunctor q 0)).transport f).map
                    (𝟙
                      (((E.pullback
                        (ConcreteCechDegree.baseFunctor q 0)).transport g).obj
                        (marked.fst.upstairs.obj c))) at projectionCompositor
        rw [
          ((E.pullback
            (ConcreteCechDegree.baseFunctor q 0)).transport f).map_id
        ] at projectionCompositor
        rw [Category.id_comp] at projectionCompositor
        simp only [Category.comp_id] at projectionCompositor
        rw [projectionCompositor]
        change
          (_ ≫ 𝟙 _) ≫
                ((E.pullback
                  (ConcreteCechDegree.baseFunctor q 0)).transport f).map
                    (marked.fst.upstairs.comparison g).hom ≫
              (marked.fst.upstairs.comparison f).hom =
            _ ≫
                ((E.pullback
                  (ConcreteCechDegree.baseFunctor q 0)).transport f).map
                    (marked.fst.upstairs.comparison g).hom ≫
              (marked.fst.upstairs.comparison f).hom
        rw [Category.comp_id] }
  overlap x :=
    CategoryOfElements.isoMk _ _
      (marked.fst.overlap x)
      (marked.snd.overlap_compatibility x)
  overlap_naturality := by
    intro x y f
    apply CategoryOfElements.ext
    exact marked.fst.overlap_naturality f
  diagonal_unit := by
    intro x
    apply CategoryOfElements.ext
    exact marked.fst.diagonal_unit x
  triple_cocycle := by
    intro x
    apply CategoryOfElements.ext
    exact marked.fst.triple_cocycle x

/-- The canonical projection which forgets proof-relevant marks from
concrete Čech descent in the total category-of-elements transport. -/
abbrev forgetConcreteMarkedCechDescent :
    ConcreteCechDescentGroupoid q (MarkedTotalTransport M) ⥤
      ConcreteCechDescentGroupoid q E :=
  (categoryOfElementsProjection M).mapConcreteCechDescent q

/-- Extract the coherent descended marking carried by one concrete marked
descent object. -/
def marksOfConcreteMarkedDescent
    (marked :
      ConcreteCechDescentGroupoid q (MarkedTotalTransport M)) :
    ConcreteCechDescendedMarkChoice M
      ((forgetConcreteMarkedCechDescent M).obj marked) where
  mark x :=
    (marked.upstairs.obj x).snd
  naturality := by
    intro sourceObject targetObject f
    have comparisonValue :
        (((forgetConcreteMarkedCechDescent M).obj
          marked).upstairs.comparison f).hom =
          (marked.upstairs.comparison f).hom.val :=
      NormalizedTransportProjection.forgetCategoryOfElementsPullbackCartesianSections_obj_comparison_hom
        M (ConcreteCechDegree.baseFunctor q 0) marked.upstairs f
    rw [comparisonValue]
    exact (marked.upstairs.comparison f).hom.property
  overlap_compatibility x := by
    change
      (M.fiberMarking x.base).map
          (marked.overlap x).hom.val
          (marked.upstairs.obj ((concretePairLeft q).obj x)).snd =
        (marked.upstairs.obj ((concretePairRight q).obj x)).snd
    exact (marked.overlap x).hom.property

/-- Assemble coherent base concrete descent and its descended marking into
concrete descent for the total category-of-elements transport. -/
def assembleConcreteMarkedDescent :
    (concreteCechDescendedMarking (q := q) M).Elements ⥤
      ConcreteCechDescentGroupoid q (MarkedTotalTransport M) where
  obj :=
    assembleConcreteMarkedDescentObject M
  map {source target} η :=
    { upstairs :=
        asIso
          { app := fun x =>
              CategoryOfElements.isoMk _ _
                (η.val.upstairs.hom.app x)
                (congrArg (fun choice => choice.mark x) η.property)
            naturality := by
              intro sourceObject targetObject f
              apply CategoryOfElements.ext
              exact η.val.upstairs.hom.naturality f }
      overlap_compatibility := by
        intro x
        apply CategoryOfElements.ext
        exact η.val.overlap_compatibility x }
  map_id := by
    intro marked
    apply ConcreteCechDescentGroupoid.Hom.ext
    apply CartesianSectionGroupoid.Hom.ext
    intro x
    apply CategoryOfElements.ext
    rfl
  map_comp := by
    intro first second third η θ
    apply ConcreteCechDescentGroupoid.Hom.ext
    apply CartesianSectionGroupoid.Hom.ext
    intro x
    apply CategoryOfElements.ext
    rfl

instance assembleConcreteMarkedDescent_faithful :
    (assembleConcreteMarkedDescent (q := q) M).Faithful where
  map_injective {source target} first second h := by
    apply CategoryOfElements.ext
    apply ConcreteCechDescentGroupoid.Hom.ext
    apply CartesianSectionGroupoid.Hom.ext
    intro x
    exact
      congrArg
        (fun η => (η.upstairs.hom.app x).hom.val) h

instance assembleConcreteMarkedDescent_full :
    (assembleConcreteMarkedDescent (q := q) M).Full where
  map_surjective {source target} η := by
    let base :
        source.fst ⟶ target.fst :=
      { upstairs :=
          asIso
            { app := fun x =>
                (CategoryOfElements.π
                  (concreteDegreeZeroFiberMarking M x)).mapIso
                    (η.upstairs.hom.app x)
              naturality := by
                intro sourceObject targetObject f
                exact
                  congrArg (fun k => k.val)
                    (η.upstairs.hom.naturality f) }
        overlap_compatibility := by
          intro x
          exact
            congrArg (fun k => k.val)
              (η.overlap_compatibility x) }
    have markCompatibility :
        (concreteCechDescendedMarking (q := q) M).map base source.snd =
          target.snd := by
      apply ConcreteCechDescendedMarkChoice.ext
      intro x
      exact (η.upstairs.hom.app x).hom.property
    let lift : source ⟶ target :=
      CategoryOfElements.homMk source target
        base markCompatibility
    refine ⟨lift, ?_⟩
    apply ConcreteCechDescentGroupoid.Hom.ext
    apply CartesianSectionGroupoid.Hom.ext
    intro x
    apply CategoryOfElements.ext
    rfl

noncomputable instance assembleConcreteMarkedDescent_essSurj :
    (assembleConcreteMarkedDescent (q := q) M).EssSurj where
  mem_essImage marked := by
    let source :
        (concreteCechDescendedMarking (q := q) M).Elements :=
      (concreteCechDescendedMarking (q := q) M).elementsMk
        ((forgetConcreteMarkedCechDescent M).obj marked)
        (marksOfConcreteMarkedDescent M marked)
    let comparison :
        (assembleConcreteMarkedDescent (q := q) M).obj source ⟶
          marked :=
      { upstairs :=
          asIso
            { app := fun x =>
                CategoryOfElements.isoMk _ _
                  (Iso.refl (marked.upstairs.obj x).fst) (by
                    change
                      (concreteDegreeZeroFiberMarking M x).map
                          (𝟙 _) (marked.upstairs.obj x).snd =
                        (marked.upstairs.obj x).snd
                    simp)
              naturality := by
                intro sourceObject targetObject f
                apply CategoryOfElements.ext
                have comparisonValue :
                    (((forgetConcreteMarkedCechDescent M).obj
                      marked).upstairs.comparison f).hom =
                      (marked.upstairs.comparison f).hom.val :=
                  NormalizedTransportProjection.forgetCategoryOfElementsPullbackCartesianSections_obj_comparison_hom
                    M (ConcreteCechDegree.baseFunctor q 0)
                    marked.upstairs f
                change
                  ((E.pullback
                    (ConcreteCechDegree.baseFunctor q 0)).transport f).map
                        (𝟙 _) ≫
                      (marked.upstairs.comparison f).hom.val =
                    (((forgetConcreteMarkedCechDescent M).obj
                      marked).upstairs.comparison f).hom ≫
                      𝟙 _
                rw [comparisonValue]
                simp }
        overlap_compatibility := by
          intro x
          apply CategoryOfElements.ext
          change
            𝟙 _ ≫ (marked.overlap x).hom.val =
              (marked.overlap x).hom.val ≫ 𝟙 _
          simp }
    refine ⟨source, ⟨asIso comparison⟩⟩

/-- Exact concrete Čech Fubini: marked descent is the Grothendieck
construction of coherent descended marks over unmarked descent. -/
noncomputable def concreteCechCategoryOfElementsEquivalence :
    ConcreteCechDescentGroupoid q (MarkedTotalTransport M) ≌
      (concreteCechDescendedMarking (q := q) M).Elements := by
  letI :
      (assembleConcreteMarkedDescent (q := q) M).IsEquivalence :=
    Functor.IsEquivalence.mk
  exact
    (assembleConcreteMarkedDescent (q := q) M).asEquivalence.symm

/-- Objectwise comparison showing that assembly followed by forgetting is
the base projection of the descended-mark Grothendieck construction. -/
def assembleConcreteMarkedDescentProjectionComparison
    (marked :
      (concreteCechDescendedMarking (q := q) M).Elements) :
    ((assembleConcreteMarkedDescent (q := q) M ⋙
        forgetConcreteMarkedCechDescent M).obj marked) ⟶
      marked.fst where
  upstairs :=
    asIso
      { app := fun x =>
          Iso.refl (marked.fst.upstairs.obj x)
        naturality := by
          intro sourceObject targetObject f
          have comparisonValue :
              (((forgetConcreteMarkedCechDescent M).obj
                ((assembleConcreteMarkedDescent
                  (q := q) M).obj marked)).upstairs.comparison f).hom =
                (((assembleConcreteMarkedDescent
                  (q := q) M).obj marked).upstairs.comparison f).hom.val :=
            NormalizedTransportProjection.forgetCategoryOfElementsPullbackCartesianSections_obj_comparison_hom
              M (ConcreteCechDegree.baseFunctor q 0)
              ((assembleConcreteMarkedDescent
                (q := q) M).obj marked).upstairs f
          change
            ((E.pullback
              (ConcreteCechDegree.baseFunctor q 0)).transport f).map
                  (𝟙 _) ≫
                (marked.fst.upstairs.comparison f).hom =
              (((forgetConcreteMarkedCechDescent M).obj
                ((assembleConcreteMarkedDescent
                  (q := q) M).obj marked)).upstairs.comparison f).hom ≫
                𝟙 _
          rw [comparisonValue]
          simp
          rfl }
  overlap_compatibility := by
    intro x
    change
      𝟙 _ ≫ (marked.fst.overlap x).hom =
        (marked.fst.overlap x).hom ≫ 𝟙 _
    simp

/-- Assembly is over the base concrete descent groupoid: its canonical
forgetful projection is naturally isomorphic to the category-of-elements
projection. -/
def assembleConcreteMarkedDescentProjectionIso :
    assembleConcreteMarkedDescent (q := q) M ⋙
        forgetConcreteMarkedCechDescent M ≅
      CategoryOfElements.π
        (concreteCechDescendedMarking (q := q) M) :=
  NatIso.ofComponents
    (fun marked =>
      asIso
        (assembleConcreteMarkedDescentProjectionComparison M marked))
    (by
      intro source target η
      apply ConcreteCechDescentGroupoid.Hom.ext
      apply CartesianSectionGroupoid.Hom.ext
      intro x
      change
        (η.val.upstairs.hom.app x).hom ≫ 𝟙 _ =
          𝟙 _ ≫ (η.val.upstairs.hom.app x).hom
      simp)

/-- The inverse side of the target Fubini equivalence is exactly assembly
over the base descended-mark projection. -/
noncomputable def concreteCechFubiniInverseProjectionIso :
    (concreteCechCategoryOfElementsEquivalence
          (q := q) M).inverse ⋙
        forgetConcreteMarkedCechDescent M ≅
      CategoryOfElements.π
        (concreteCechDescendedMarking (q := q) M) := by
  exact assembleConcreteMarkedDescentProjectionIso M

/-- Canonical selected-cover restriction commutes with forgetting marks.
This is the category-of-elements specialization of the already proved
concrete Čech projection square. -/
def concreteMarkedRestrictionProjectionIso :
    concreteCechRestrictionFunctor
          (q := q) (E := MarkedTotalTransport M) ⋙
        forgetConcreteMarkedCechDescent M ≅
      forgetCategoryOfElementsCartesianSections M ⋙
        concreteCechRestrictionFunctor (q := q) (E := E) :=
  (categoryOfElementsProjection M)
    |>.concreteCechRestrictionProjectionIso q

/-- The existing selected finite marked-return equivalence has exactly the
same projection square to the unmarked selected-cover restriction. -/
noncomputable def markedFiniteCechReturnProjectionIso
    (cover : SelectedFiniteEffectiveCover q) :
    (markedFiniteCechReturn cover M).functor ⋙
        forgetConcreteMarkedCechDescent M ≅
      forgetCategoryOfElementsCartesianSections M ⋙
        concreteCechRestrictionFunctor (q := q) (E := E) := by
  simpa only [markedFiniteCechReturn_functor] using
    (concreteMarkedRestrictionProjectionIso (q := q) M)

/-- After source-side Fubini assembly, the previously defined direct marked
return route still projects to assembly-forget followed by unmarked
restriction. -/
noncomputable def directGlobalChoicesProjectionIso
    (cover : SelectedFiniteEffectiveCover q) :
    directGlobalChoicesConcreteRestriction cover M ⋙
        forgetConcreteMarkedCechDescent M ≅
      (globalSectionCategoryOfElementsEquivalence M).inverse ⋙
        forgetCategoryOfElementsCartesianSections M ⋙
          concreteCechRestrictionFunctor (q := q) (E := E) := by
  simpa only [
    directGlobalChoicesConcreteRestriction,
    Functor.assoc
  ] using
    Functor.isoWhiskerLeft
      (globalSectionCategoryOfElementsEquivalence M).inverse
      (markedFiniteCechReturnProjectionIso M cover)

/-- The canonical lower route between the two Fubini presentations:
assemble a coherent global mark, apply the selected marked return, and then
decompose the resulting marked descent into base descent and its descended
mark. -/
noncomputable def directGlobalChoicesDescendedMarkReturn
    (cover : SelectedFiniteEffectiveCover q) :
    (globalSectionMarking M).Elements ⥤
      (concreteCechDescendedMarking (q := q) M).Elements :=
  directGlobalChoicesConcreteRestriction cover M ⋙
    (concreteCechCategoryOfElementsEquivalence
      (q := q) M).functor

/-- The pre-existing literal-then-concrete marked-return comparison remains
valid after the target Fubini decomposition.  This is the exact
compatibility witness; no literal/concrete endpoint equality is asserted. -/
noncomputable def globalChoicesLiteralThenDescendedMarkComparison
    (cover : SelectedFiniteEffectiveCover q) :
    (globalChoicesConcreteCechEquivalence cover M).functor ⋙
        (concreteCechCategoryOfElementsEquivalence
          (q := q) M).functor ≅
      directGlobalChoicesDescendedMarkReturn M cover :=
  Functor.isoWhiskerRight
    (globalChoicesLiteralThenConcreteComparison cover M)
    (concreteCechCategoryOfElementsEquivalence
      (q := q) M).functor

end ConcreteCechAssembly

end VerificationKernel.Mechanics.Descent

import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# Proposition-valued admitted full subgroupoids

F4 Unit 10, generic proposition-valued admission layer.  An admission
doctrine is an object predicate together with an explicit proof that it is
replete under isomorphism.  Its admitted objects form the corresponding full
subcategory (and hence a subgroupoid whenever the ambient category is a
groupoid).

Restriction along a functor uses a separately supplied pullback-stability
hypothesis.  Local recognition is stronger data: it also reflects admission,
so it identifies the source predicate with the literal inverse image of the
target predicate.  A base equivalence whose admission predicate is locally
recognized therefore restricts to an equivalence of admitted full
subcategories.

This file treats admission witnesses as proof-irrelevant propositions.  It
does not construct or descend proof-relevant certificate objects, prove local
recognition for an unspecified cover, or establish any Unit 10 row,
readiness, effectivity, or capstone theorem.
-/

noncomputable section

open CategoryTheory

universe vC vD uC uD

namespace VerificationKernel.Mechanics.Descent

/-- A proposition-valued admission predicate with explicit repleteness under
ambient isomorphism. -/
structure PropositionAdmission (C : Type uC) [Category.{vC} C] where
  predicate : ObjectProperty C
  replete : predicate.IsClosedUnderIsomorphisms

namespace PropositionAdmission

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

/-- Expose the authored repleteness proof to the object-property API. -/
instance isClosedUnderIsomorphisms (A : PropositionAdmission C) :
    A.predicate.IsClosedUnderIsomorphisms :=
  A.replete

/-- The full subcategory of admitted objects. -/
abbrev Admitted (A : PropositionAdmission C) :=
  A.predicate.FullSubcategory

/-- The full inclusion of admitted objects into the ambient category. -/
def inclusion (A : PropositionAdmission C) : A.Admitted ⥤ C :=
  A.predicate.ι

instance inclusionFull (A : PropositionAdmission C) :
    A.inclusion.Full := by
  change A.predicate.ι.Full
  infer_instance

instance inclusionFaithful (A : PropositionAdmission C) :
    A.inclusion.Faithful := by
  change A.predicate.ι.Faithful
  infer_instance

/-- A full admitted subcategory of a groupoid is again a groupoid. -/
instance admittedIsGroupoid [IsGroupoid C] (A : PropositionAdmission C) :
    IsGroupoid A.Admitted :=
  isGroupoid_of_reflects_iso A.inclusion

/-- Repleteness gives the exact two-way transport of admission across an
ambient isomorphism. -/
theorem predicate_iff_of_iso (A : PropositionAdmission C)
    {X Y : C} (e : X ≅ Y) :
    A.predicate X ↔ A.predicate Y :=
  A.predicate.prop_iff_of_iso e

/-! ## Literal pullback and explicit restriction hypotheses -/

/-- Pull back a proposition-valued admission doctrine along a functor.  The
predicate is literally the inverse image, and repleteness is inherited from
the target doctrine. -/
def pullback (B : PropositionAdmission D) (F : C ⥤ D) :
    PropositionAdmission C where
  predicate := B.predicate.inverseImage F
  replete := inferInstance

@[simp]
theorem pullback_predicate_iff
    (B : PropositionAdmission D) (F : C ⥤ D) (X : C) :
    (B.pullback F).predicate X ↔ B.predicate (F.obj X) :=
  Iff.rfl

/-- Pullback stability is the one-way hypothesis needed to restrict a
functor to admitted objects.  It is deliberately data, not an automatic
claim about an arbitrary cover restriction. -/
structure PullbackStable
    (A : PropositionAdmission C) (B : PropositionAdmission D)
    (F : C ⥤ D) : Prop where
  map_admitted : ∀ ⦃X : C⦄, A.predicate X → B.predicate (F.obj X)

/-- Local recognition adds the converse implication.  Thus it records exact
predicate compatibility rather than merely preservation. -/
structure LocallyRecognized
    (A : PropositionAdmission C) (B : PropositionAdmission D)
    (F : C ⥤ D) : Prop extends PullbackStable A B F where
  of_map_admitted : ∀ ⦃X : C⦄, B.predicate (F.obj X) → A.predicate X

namespace PullbackStable

/-- Restrict a functor to the full admitted subcategories using an explicit
pullback-stability proof. -/
def restrictionFunctor
    {A : PropositionAdmission C} {B : PropositionAdmission D}
    {F : C ⥤ D} (h : PullbackStable A B F) :
    A.Admitted ⥤ B.Admitted :=
  B.predicate.lift (A.inclusion ⋙ F)
    (fun X => h.map_admitted X.property)

@[simp]
theorem restrictionFunctor_obj
    {A : PropositionAdmission C} {B : PropositionAdmission D}
    {F : C ⥤ D} (h : PullbackStable A B F)
    (X : A.Admitted) :
    (h.restrictionFunctor.obj X).obj = F.obj X.obj :=
  rfl

@[simp]
theorem restrictionFunctor_map_hom
    {A : PropositionAdmission C} {B : PropositionAdmission D}
    {F : C ⥤ D} (h : PullbackStable A B F)
    {X Y : A.Admitted} (f : X ⟶ Y) :
    (h.restrictionFunctor.map f).hom = F.map f.hom :=
  rfl

/-- The literal pullback doctrine is automatically stable along its defining
functor. -/
theorem literalPullback (B : PropositionAdmission D) (F : C ⥤ D) :
    PullbackStable (B.pullback F) B F where
  map_admitted := fun {_} h => h

/-- The canonical restriction from the literal pullback admitted
subcategory to the target admitted subcategory. -/
def literalRestrictionFunctor (B : PropositionAdmission D) (F : C ⥤ D) :
    (B.pullback F).Admitted ⥤ B.Admitted :=
  (literalPullback B F).restrictionFunctor

end PullbackStable

namespace LocallyRecognized

/-- Local recognition is exact predicate compatibility on every object. -/
theorem predicate_iff
    {A : PropositionAdmission C} {B : PropositionAdmission D}
    {F : C ⥤ D} (h : LocallyRecognized A B F) (X : C) :
    A.predicate X ↔ B.predicate (F.obj X) :=
  ⟨h.map_admitted (X := X), h.of_map_admitted (X := X)⟩

/-- Exact recognition identifies the source predicate with the inverse image
of the target predicate.  This equality is the input expected by Mathlib's
full-subcategory equivalence theorem. -/
theorem inverseImage_eq
    {A : PropositionAdmission C} {B : PropositionAdmission D}
    {F : C ⥤ D} (h : LocallyRecognized A B F) :
    B.predicate.inverseImage F = A.predicate := by
  funext X
  exact propext (h.predicate_iff X).symm

/-- The literal pullback doctrine is locally recognized along its defining
functor, by construction rather than by a cover-effectivity theorem. -/
theorem literalPullback (B : PropositionAdmission D) (F : C ⥤ D) :
    LocallyRecognized (B.pullback F) B F where
  map_admitted := fun {_} h => h
  of_map_admitted := fun {_} h => h

/-- A base equivalence restricts to an equivalence of admitted full
subcategories exactly when admission is recognized in both directions. -/
def admittedEquivalence
    {A : PropositionAdmission C} {B : PropositionAdmission D}
    (e : C ≌ D) (h : LocallyRecognized A B e.functor) :
    A.Admitted ≌ B.Admitted :=
  e.congrFullSubcategory h.inverseImage_eq

@[simp]
theorem admittedEquivalence_functor_obj
    {A : PropositionAdmission C} {B : PropositionAdmission D}
    (e : C ≌ D) (h : LocallyRecognized A B e.functor)
    (X : A.Admitted) :
    ((h.admittedEquivalence e).functor.obj X).obj =
      e.functor.obj X.obj :=
  rfl

@[simp]
theorem admittedEquivalence_functor_map_hom
    {A : PropositionAdmission C} {B : PropositionAdmission D}
    (e : C ≌ D) (h : LocallyRecognized A B e.functor)
    {X Y : A.Admitted} (f : X ⟶ Y) :
    ((h.admittedEquivalence e).functor.map f).hom =
      e.functor.map f.hom :=
  rfl

end LocallyRecognized

end PropositionAdmission

end VerificationKernel.Mechanics.Descent

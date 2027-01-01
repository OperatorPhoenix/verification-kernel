import VerificationKernel.Mechanics.Descent.FiniteCechNerve
import Mathlib.CategoryTheory.Action

/-!
# Selected effective action covers

This file supplies the selected finite-cover structure carried by the
projection from a finite action groupoid to its one-object base groupoid.
The lift is the elementary action-groupoid arrow with the prescribed group
label; uniqueness follows because the projection remembers that label.

No descent datum, effectivity-of-descent theorem, deck-group presentation,
or regularity/transitivity assumption is introduced here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Category

namespace VerificationKernel.Mechanics.Descent

section

variable
    (G X : Type)
    [Group G] [MulAction G X]

private theorem singleObj_eqToHom_eq_one
    {source target : SingleObj G}
    (h : source = target) :
    (eqToHom h : source ⟶ target) = (1 : G) := by
  subst target
  rfl

/-- The action projection repacked against the `Category` parents of the
available groupoid instances.

Mathlib also exposes independently inferred category instances on both
`ActionCategory` and `SingleObj`.  The object and arrow maps here are
literally the usual action projection; only the instance presentation is
aligned with the `Groupoid` hypotheses consumed by
`SelectedFiniteEffectiveCover`. -/
def selectedActionProjection :
    @Functor
      (ActionCategory G X)
      (ActionCategory.instGroupoid (G := G) (X := X)).toCategory
      (SingleObj G)
      (SingleObj.groupoid G).toCategory where
  obj _ := SingleObj.star G
  map f := f.val
  map_id := by
    intro x
    rfl
  map_comp := by
    intro x y z f g
    rfl

@[simp]
theorem selectedActionProjection_obj
    (x : ActionCategory G X) :
    (selectedActionProjection G X).obj x =
      SingleObj.star G :=
  rfl

@[simp]
theorem selectedActionProjection_map
    {source target : ActionCategory G X}
    (f : source ⟶ target) :
    (selectedActionProjection G X).map f = f.val :=
  rfl

/-- Repacking does not change the object map of Mathlib's action
projection. -/
theorem selectedActionProjection_obj_eq_standard
    (x : ActionCategory G X) :
    (selectedActionProjection G X).obj x =
      (ActionCategory.π G X).obj x :=
  Quiver.SingleObj.ext

/-- Repacking does not change the arrow-label map of Mathlib's action
projection. -/
theorem selectedActionProjection_map_eq_standard
    {source target : ActionCategory G X}
    (f : source ⟶ target) :
    (selectedActionProjection G X).map f =
      (ActionCategory.π G X).map f :=
  rfl

/-- The outgoing lift of a base label in an action groupoid. -/
def actionOutgoingLift
    (source : ActionCategory G X)
    (target : SingleObj G)
    (f : (selectedActionProjection G X).obj source ⟶ target) :
    OutgoingLift (selectedActionProjection G X) f where
  target := (f • source.back : X)
  target_eq := Quiver.SingleObj.ext
  hom :=
    ⟨f, by
      change f • source.back = f • source.back
      rfl⟩
  map_hom := by
    rw [singleObj_eqToHom_eq_one]
    rw [SingleObj.comp_as_mul]
    simp [selectedActionProjection]

/-- The incoming lift of a base label in an action groupoid. -/
def actionIncomingLift
    (target : ActionCategory G X)
    (source : SingleObj G)
    (f : source ⟶ (selectedActionProjection G X).obj target) :
    IncomingLift (selectedActionProjection G X) f where
  source := (f⁻¹ • target.back : X)
  source_eq := Quiver.SingleObj.ext
  hom :=
    ⟨f, by
      change f • (f⁻¹ • target.back) = target.back
      exact smul_inv_smul f target.back⟩
  map_hom := by
    rw [singleObj_eqToHom_eq_one]
    rw [SingleObj.comp_as_mul]
    simp [selectedActionProjection]

/-- The projection equation forces the label of every outgoing lift. -/
theorem actionOutgoingLift_hom_val
    (source : ActionCategory G X)
    (target : SingleObj G)
    (f : (selectedActionProjection G X).obj source ⟶ target)
    (lift : OutgoingLift (selectedActionProjection G X) f) :
    lift.hom.val = f := by
  have h := lift.map_hom
  rw [singleObj_eqToHom_eq_one,
    SingleObj.comp_as_mul] at h
  simpa [selectedActionProjection] using h

/-- The projection equation forces the label of every incoming lift. -/
theorem actionIncomingLift_hom_val
    (target : ActionCategory G X)
    (source : SingleObj G)
    (f : source ⟶ (selectedActionProjection G X).obj target)
    (lift : IncomingLift (selectedActionProjection G X) f) :
    lift.hom.val = f := by
  have h := lift.map_hom
  rw [singleObj_eqToHom_eq_one,
    SingleObj.comp_as_mul] at h
  simpa [selectedActionProjection] using h.symm

/-- Every outgoing lift is the elementary action lift with the prescribed
label. -/
theorem actionOutgoingLift_unique
    (source : ActionCategory G X)
    (target : SingleObj G)
    (f : (selectedActionProjection G X).obj source ⟶ target)
    (lift : OutgoingLift (selectedActionProjection G X) f) :
    lift = actionOutgoingLift G X source target f := by
  have hom_val :
      lift.hom.val = f :=
    actionOutgoingLift_hom_val G X source target f lift
  have target_eq :
      lift.target = (f • source.back : X) := by
    apply (ActionCategory.objEquiv G X).symm.injective
    change lift.target.back = f • source.back
    have property := lift.hom.property
    change
      lift.hom.val • source.back = lift.target.back
      at property
    calc
      lift.target.back =
          lift.hom.val • source.back := property.symm
      _ = f • source.back :=
        congrArg (fun g : G => g • source.back) hom_val
  cases lift with
  | mk liftTarget liftTargetEq liftHom liftMapHom =>
      dsimp at target_eq hom_val
      subst liftTarget
      have hom_eq :
          liftHom =
            (actionOutgoingLift G X source target f).hom := by
        apply Subtype.ext
        exact hom_val
      subst liftHom
      rfl

/-- Every incoming lift is the elementary inverse-action source with the
prescribed label. -/
theorem actionIncomingLift_unique
    (target : ActionCategory G X)
    (source : SingleObj G)
    (f : source ⟶ (selectedActionProjection G X).obj target)
    (lift : IncomingLift (selectedActionProjection G X) f) :
    lift = actionIncomingLift G X target source f := by
  have hom_val :
      lift.hom.val = f :=
    actionIncomingLift_hom_val G X target source f lift
  have source_eq :
      lift.source = (f⁻¹ • target.back : X) := by
    apply (ActionCategory.objEquiv G X).symm.injective
    change lift.source.back = f⁻¹ • target.back
    apply eq_inv_smul_iff.mpr
    have property := lift.hom.property
    change
      lift.hom.val • lift.source.back = target.back
      at property
    calc
      f • lift.source.back =
          lift.hom.val • lift.source.back :=
        congrArg (fun g : G => g • lift.source.back) hom_val.symm
      _ = target.back := property
  cases lift with
  | mk liftSource liftSourceEq liftHom liftMapHom =>
      dsimp at source_eq hom_val
      subst liftSource
      have hom_eq :
          liftHom =
            (actionIncomingLift G X target source f).hom := by
        apply Subtype.ext
        exact hom_val
      subst liftHom
      rfl

section Finite

variable
    [Finite G] [Finite X]

/-- The action-category object roster transported from the finite acted-on
set. -/
@[reducible]
def actionCategoryFintype :
    Fintype (ActionCategory G X) := by
  letI : Fintype X := Fintype.ofFinite X
  exact
    Fintype.ofEquiv X (ActionCategory.objEquiv G X)

/-- A finite action projection with a selected source object is a selected
finite effective cover.

The selected object is needed exactly for object surjectivity: an action
of a finite group on the empty type has an empty action groupoid and cannot
cover the one-object base.  No transitivity or freeness is required.
-/
def selectedFiniteActionCover
    (basepoint : X) :
    SelectedFiniteEffectiveCover
      (selectedActionProjection G X) := by
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype X := Fintype.ofFinite X
  exact
    { sourceObjectFintype := actionCategoryFintype G X
      targetObjectFintype := inferInstance
      sourceHomFintype := by
        intro source target
        letI : DecidableEq X := Classical.decEq X
        change Fintype
          { g : G // g • source.back = target.back }
        infer_instance
      targetHomFintype := by
        intro source target
        change Fintype G
        infer_instance
      objectSurjective := by
        intro target
        exact
          ⟨(basepoint : ActionCategory G X),
            Quiver.SingleObj.ext⟩
      outgoingLift := by
        intro source target f
        exact
          { default :=
              actionOutgoingLift G X source target f
            uniq := fun lift =>
              actionOutgoingLift_unique
                G X source target f lift }
      incomingLift := by
        intro target source f
        exact
          { default :=
              actionIncomingLift G X target source f
            uniq := fun lift =>
              actionIncomingLift_unique
                G X target source f lift } }

end Finite

end

end VerificationKernel.Mechanics.Descent

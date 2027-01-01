import VerificationKernel.Mechanics.Descent.PropositionAdmissionSubgroupoid
import VerificationKernel.Mechanics.Groupoid.ExtensionHomotopyFiberReturn

/-!
# Return of proposition-valued admission

F4 Unit 10 treats proposition-valued admission as a full replete subgroupoid
of realizations.  Exact local recognition restricts an ambient realization
equivalence to the admitted subgroupoids.  The two inclusion functors then
form the natural square required by generic extension-homotopy-fiber base
change.

The resulting theorem preserves the full admission fiber groupoid and, as a
corollary, preserves and reflects existence of an admitted extension.  It
does not prove local recognition for an unspecified cover, descend
proof-relevant certificates, or establish carrier-changing incidence or
whole-ladder readiness.
-/

noncomputable section

open CategoryTheory

universe vC vD uC uD

namespace VerificationKernel.Mechanics.Descent.PropositionAdmission

variable {C : Type uC} [CategoryTheory.Groupoid.{vC} C]
variable {D : Type uD} [CategoryTheory.Groupoid.{vD} D]
variable (A : PropositionAdmission C) (B : PropositionAdmission D)
variable (e : C ≌ D)
variable
    (recognition :
      LocallyRecognized A B e.functor)

noncomputable local instance admittedGroupoidC
    (A : PropositionAdmission C) :
    CategoryTheory.Groupoid A.Admitted :=
  CategoryTheory.Groupoid.ofIsGroupoid

noncomputable local instance admittedGroupoidD
    (B : PropositionAdmission D) :
    CategoryTheory.Groupoid B.Admitted :=
  CategoryTheory.Groupoid.ofIsGroupoid

/-- Exact square relating the admitted-subgroupoid inclusions to the
ambient realization equivalence.  Its components are identities because
the restricted equivalence retains the ambient objects and arrows
literally. -/
def admittedInclusionSquare :
    (recognition.admittedEquivalence e).functor ⋙ B.inclusion ≅
      A.inclusion ⋙ e.functor :=
  NatIso.ofComponents
    (fun _ => Iso.refl _)
    (by
      intro X Y f
      change
        ((recognition.admittedEquivalence e).functor.map f).hom ≫
            𝟙 (e.functor.obj Y.obj) =
          𝟙 (e.functor.obj X.obj) ≫ e.functor.map f.hom
      rw [recognition.admittedEquivalence_functor_map_hom e f]
      simp)

@[simp]
theorem admittedInclusionSquare_hom_app
    (X : A.Admitted) :
    (admittedInclusionSquare A B e recognition).hom.app X =
      𝟙 (e.functor.obj X.obj) :=
  by
    change 𝟙 (e.functor.obj X.obj) = 𝟙 (e.functor.obj X.obj)
    rfl

/-- Proposition-valued admission fibers return along an ambient
realization equivalence whenever admission is locally recognized. -/
noncomputable def admittedExtensionFiberEquivalence
    {x : C} {y : D}
    (recognition : LocallyRecognized A B e.functor)
    (boundary : e.functor.obj x ≅ y) :
    VerificationKernel.Mechanics.Groupoid.extensionHomotopyFiber A.inclusion x ≌
      VerificationKernel.Mechanics.Groupoid.extensionHomotopyFiber B.inclusion y :=
  VerificationKernel.Mechanics.Groupoid.extensionHomotopyFiberBaseChangeEquivalence
    (recognition.admittedEquivalence e).functor
    e.functor
    (admittedInclusionSquare A B e recognition)
    boundary

/-- Exact object-level return criterion for proposition-valued admission.
It is a corollary of the retained fiber-groupoid equivalence, not a
replacement for it. -/
theorem admittedExtensionExists_iff
    {x : C} {y : D}
    (recognition : LocallyRecognized A B e.functor)
    (boundary : e.functor.obj x ≅ y) :
    VerificationKernel.Mechanics.Groupoid.ExtensionExists A.inclusion x ↔
      VerificationKernel.Mechanics.Groupoid.ExtensionExists B.inclusion y :=
  VerificationKernel.Mechanics.Groupoid.extensionExists_baseChange_iff
    (recognition.admittedEquivalence e).functor
    e.functor
    (admittedInclusionSquare A B e recognition)
    boundary

end VerificationKernel.Mechanics.Descent.PropositionAdmission

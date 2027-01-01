import VerificationKernel.Mechanics.Descent.PropositionAdmissionReturn
import VerificationKernel.Mechanics.Descent.RealizationReturn

/-!
# Generic admission-row return

The admission row has exactly the same categorical shape as the already
proved realization-row return: two projection functors, two vertical
equivalences, and one comparison square.  `AdmissionReturn` is therefore an
alias of `RealizationReturn`, not a second implementation of the same
base-change theorem.

The admission-facing accessors below keep the obligations separate:

* `admissionComparison` is the admission-row return equivalence;
* `extensionPullback` is the admission-to-realization comparison square;
* doctrine recognition remains an input to a doctrine-specific constructor;
* carrier admission incidence is not part of this interface.

In particular, this module proves no admission-incidence result and makes no
certificate-admission claim.
-/

noncomputable section

open CategoryTheory

universe
  vGlobalAdmission vDescendedAdmission
  vGlobalRealization vDescendedRealization
  uGlobalAdmission uDescendedAdmission
  uGlobalRealization uDescendedRealization

namespace VerificationKernel.Mechanics.Descent

variable
    {GlobalAdmission : Type uGlobalAdmission}
    [CategoryTheory.Groupoid.{vGlobalAdmission} GlobalAdmission]
    {DescendedAdmission : Type uDescendedAdmission}
    [CategoryTheory.Groupoid.{vDescendedAdmission} DescendedAdmission]
    {GlobalRealization : Type uGlobalRealization}
    [CategoryTheory.Groupoid.{vGlobalRealization} GlobalRealization]
    {DescendedRealization : Type uDescendedRealization}
    [CategoryTheory.Groupoid.{vDescendedRealization} DescendedRealization]

/-- Admission return is the realization-return square with its two rows
renamed.  The alias ensures that admission fibers use the already proved
generic base-change engine. -/
abbrev AdmissionReturn :=
  RealizationReturn
    (GlobalRealization := GlobalAdmission)
    (DescendedRealization := DescendedAdmission)
    (GlobalPacket := GlobalRealization)
    (DescendedPacket := DescendedRealization)

namespace AdmissionReturn

variable
    (R :
      AdmissionReturn
        (GlobalAdmission := GlobalAdmission)
        (DescendedAdmission := DescendedAdmission)
        (GlobalRealization := GlobalRealization)
        (DescendedRealization := DescendedRealization))

/-- Global admission-to-realization projection. -/
abbrev globalToRealization :
    GlobalAdmission ⥤ GlobalRealization :=
  RealizationReturn.globalToPacket R

/-- Descended admission-to-realization projection. -/
abbrev descendedToRealization :
    DescendedAdmission ⥤ DescendedRealization :=
  RealizationReturn.descendedToPacket R

/-- Return equivalence on the admission row. -/
abbrev admissionComparison :
    GlobalAdmission ≌ DescendedAdmission :=
  RealizationReturn.realizationComparison R

/-- Return equivalence on the realization row. -/
abbrev realizationComparison :
    GlobalRealization ≌ DescendedRealization :=
  RealizationReturn.packetComparison R

/-- The extension-pullback square, kept distinct from both row
equivalences. -/
abbrev extensionPullback :
    (admissionComparison R).functor ⋙ descendedToRealization R ≅
      globalToRealization R ⋙ (realizationComparison R).functor :=
  RealizationReturn.extensionPullback R

/-- Admission-named constructor for the common two-row comparison shape. -/
def ofComparisonSquare
    (globalToRealization : GlobalAdmission ⥤ GlobalRealization)
    (descendedToRealization : DescendedAdmission ⥤ DescendedRealization)
    (admissionComparison : GlobalAdmission ≌ DescendedAdmission)
    (realizationComparison : GlobalRealization ≌ DescendedRealization)
    (extensionPullback :
      admissionComparison.functor ⋙ descendedToRealization ≅
        globalToRealization ⋙ realizationComparison.functor) :
    AdmissionReturn
      (GlobalAdmission := GlobalAdmission)
      (DescendedAdmission := DescendedAdmission)
      (GlobalRealization := GlobalRealization)
      (DescendedRealization := DescendedRealization) where
  globalToPacket := globalToRealization
  descendedToPacket := descendedToRealization
  realizationComparison := admissionComparison
  packetComparison := realizationComparison
  extensionPullback := extensionPullback

variable
    {globalBoundary : GlobalRealization}
    {descendedBoundary : DescendedRealization}

/-- Admission extension fibers return along the supplied comparison square
and realization-boundary isomorphism.  This is the existing realization-row
base-change equivalence under the admission alias. -/
noncomputable def admissionExtensionFiberEquivalence
    (boundary :
      (realizationComparison R).functor.obj globalBoundary ≅
        descendedBoundary) :
    VerificationKernel.Mechanics.Groupoid.extensionHomotopyFiber
        (globalToRealization R) globalBoundary ≌
      VerificationKernel.Mechanics.Groupoid.extensionHomotopyFiber
        (descendedToRealization R) descendedBoundary :=
  RealizationReturn.extensionFiberEquivalence R boundary

/-- Exact existence criterion induced by the retained admission-fiber
equivalence.  No separate base-change proof is introduced. -/
theorem admissionExtensionExists_iff
    (boundary :
      (realizationComparison R).functor.obj globalBoundary ≅
        descendedBoundary) :
    VerificationKernel.Mechanics.Groupoid.ExtensionExists
        (globalToRealization R) globalBoundary ↔
      VerificationKernel.Mechanics.Groupoid.ExtensionExists
        (descendedToRealization R) descendedBoundary :=
  RealizationReturn.extensionExists_iff R boundary

end AdmissionReturn

namespace PropositionAdmission

variable {C : Type uGlobalRealization}
variable [CategoryTheory.Groupoid.{vGlobalRealization} C]
variable {D : Type uDescendedRealization}
variable [CategoryTheory.Groupoid.{vDescendedRealization} D]
variable (A : PropositionAdmission C) (B : PropositionAdmission D)
variable (e : C ≌ D)

noncomputable local instance admissionReturnAdmittedGroupoidC :
    CategoryTheory.Groupoid A.Admitted :=
  CategoryTheory.Groupoid.ofIsGroupoid

noncomputable local instance admissionReturnAdmittedGroupoidD :
    CategoryTheory.Groupoid B.Admitted :=
  CategoryTheory.Groupoid.ofIsGroupoid

/-- A locally recognized replete proposition admission supplies the generic
admission-return square.  Recognition is the doctrine-specific obligation;
this constructor neither adds nor infers carrier admission incidence. -/
noncomputable def admissionReturn
    (recognition : LocallyRecognized A B e.functor) :
    AdmissionReturn
      (GlobalAdmission := A.Admitted)
      (DescendedAdmission := B.Admitted)
      (GlobalRealization := C)
      (DescendedRealization := D) :=
  AdmissionReturn.ofComparisonSquare
    A.inclusion
    B.inclusion
    (recognition.admittedEquivalence e)
    e
    (admittedInclusionSquare A B e recognition)

end PropositionAdmission

end VerificationKernel.Mechanics.Descent

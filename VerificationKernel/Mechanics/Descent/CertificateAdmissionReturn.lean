import VerificationKernel.Mechanics.Descent.AdmissionReturn
import VerificationKernel.Mechanics.Descent.CertificateAdmissionFiniteCechReturn
import VerificationKernel.Mechanics.Descent.NormalizedTransportProjectionConcreteCech

/-!
# Proof-relevant certificate admission return

This module instantiates the generic two-row `AdmissionReturn` square for a
coherent proof-relevant certificate marking on a realization transport and
an actual selected finite effective cover.

The admission row is the category-of-elements transport of the certificate
marking, both globally and as concrete Čech descent data.  The realization
row is the underlying realization transport in the same two presentations.
The horizontal comparisons are the already proved selected-cover
equivalences.  The vertical maps are induced by the normalized
category-of-elements projection, and their comparison is exactly the
shared-cover projection isomorphism.

Certificates remain proof-relevant category-of-elements data.  No
proposition-valued admission, truncation, carrier incidence, packet
semantics, gate, capstone, or control statement is introduced here.
-/

noncomputable section

open CategoryTheory

universe u uR vR uCert

namespace VerificationKernel.Mechanics.Descent

variable
    {U B : Type u}
    [Groupoid.{u} U] [Groupoid.{u} B]
    {q : U ⥤ B}
    {R : NormalizedGroupoidTransport.{u, u, uR, vR} B}

/-- The complete admission-return square for a proof-relevant certificate
marking over one selected finite effective cover. -/
noncomputable def certificateAdmissionReturn
    (cover : SelectedFiniteEffectiveCover q)
    (Cert : CertificateAdmissionDoctrine.{u, uR, vR, uCert} (R := R)) :
    AdmissionReturn
      (GlobalAdmission :=
        CartesianSectionGroupoid (certificateAdmissionTransport Cert))
      (DescendedAdmission :=
        ConcreteCechDescentGroupoid q
          (certificateAdmissionTransport Cert))
      (GlobalRealization := CartesianSectionGroupoid R)
      (DescendedRealization := ConcreteCechDescentGroupoid q R) :=
  AdmissionReturn.ofComparisonSquare
    (categoryOfElementsProjection Cert).mapCartesianSections
    (NormalizedTransportProjection.mapConcreteCechDescent
      (q := q) (categoryOfElementsProjection Cert))
    (certificateAdmissionFiniteCechEquivalence cover Cert)
    (cover.concreteCechRestrictionEquivalence R)
    (NormalizedTransportProjection.concreteCechRestrictionProjectionIso
      (q := q) (categoryOfElementsProjection Cert))

@[simp]
theorem certificateAdmissionReturn_globalToRealization
    (cover : SelectedFiniteEffectiveCover q)
    (Cert : CertificateAdmissionDoctrine.{u, uR, vR, uCert} (R := R)) :
    (certificateAdmissionReturn cover Cert).globalToRealization =
      (categoryOfElementsProjection Cert).mapCartesianSections :=
  rfl

@[simp]
theorem certificateAdmissionReturn_descendedToRealization
    (cover : SelectedFiniteEffectiveCover q)
    (Cert : CertificateAdmissionDoctrine.{u, uR, vR, uCert} (R := R)) :
    (certificateAdmissionReturn cover Cert).descendedToRealization =
      NormalizedTransportProjection.mapConcreteCechDescent
        (q := q) (categoryOfElementsProjection Cert) :=
  rfl

@[simp]
theorem certificateAdmissionReturn_admissionComparison
    (cover : SelectedFiniteEffectiveCover q)
    (Cert : CertificateAdmissionDoctrine.{u, uR, vR, uCert} (R := R)) :
    (certificateAdmissionReturn cover Cert).admissionComparison =
      certificateAdmissionFiniteCechEquivalence cover Cert :=
  rfl

@[simp]
theorem certificateAdmissionReturn_realizationComparison
    (cover : SelectedFiniteEffectiveCover q)
    (Cert : CertificateAdmissionDoctrine.{u, uR, vR, uCert} (R := R)) :
    (certificateAdmissionReturn cover Cert).realizationComparison =
      cover.concreteCechRestrictionEquivalence R :=
  rfl

@[simp]
theorem certificateAdmissionReturn_extensionPullback
    (cover : SelectedFiniteEffectiveCover q)
    (Cert : CertificateAdmissionDoctrine.{u, uR, vR, uCert} (R := R)) :
    (certificateAdmissionReturn cover Cert).extensionPullback =
      NormalizedTransportProjection.concreteCechRestrictionProjectionIso
        (q := q) (categoryOfElementsProjection Cert) :=
  rfl

variable
    {globalBoundary : CartesianSectionGroupoid R}
    {descendedBoundary : ConcreteCechDescentGroupoid q R}

/-- The inherited equivalence of proof-relevant certificate-admission
extension fibers.  This is the generic admission base-change theorem
specialized to the selected-cover square above. -/
noncomputable def certificateAdmissionExtensionFiberEquivalence
    (cover : SelectedFiniteEffectiveCover q)
    (Cert : CertificateAdmissionDoctrine.{u, uR, vR, uCert} (R := R))
    (boundary :
      (cover.concreteCechRestrictionEquivalence R).functor.obj
          globalBoundary ≅
        descendedBoundary) :
    VerificationKernel.Mechanics.Groupoid.extensionHomotopyFiber
        (categoryOfElementsProjection Cert).mapCartesianSections
        globalBoundary ≌
      VerificationKernel.Mechanics.Groupoid.extensionHomotopyFiber
        (NormalizedTransportProjection.mapConcreteCechDescent
          (q := q) (categoryOfElementsProjection Cert))
        descendedBoundary :=
  AdmissionReturn.admissionExtensionFiberEquivalence
    (certificateAdmissionReturn cover Cert)
    boundary

/-- Existence of a certificate-admitted extension is preserved and
reflected by the same retained fiber equivalence. -/
theorem certificateAdmissionExtensionExists_iff
    (cover : SelectedFiniteEffectiveCover q)
    (Cert : CertificateAdmissionDoctrine.{u, uR, vR, uCert} (R := R))
    (boundary :
      (cover.concreteCechRestrictionEquivalence R).functor.obj
          globalBoundary ≅
        descendedBoundary) :
    VerificationKernel.Mechanics.Groupoid.ExtensionExists
        (categoryOfElementsProjection Cert).mapCartesianSections
        globalBoundary ↔
      VerificationKernel.Mechanics.Groupoid.ExtensionExists
        (NormalizedTransportProjection.mapConcreteCechDescent
          (q := q) (categoryOfElementsProjection Cert))
        descendedBoundary :=
  AdmissionReturn.admissionExtensionExists_iff
    (certificateAdmissionReturn cover Cert)
    boundary

end VerificationKernel.Mechanics.Descent

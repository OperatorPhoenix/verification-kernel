import VerificationKernel.Mechanics.Descent.MarkedFiniteCechReturn

/-!
# Proof-relevant certificate admission over a selected finite cover

F4 Unit 10 keeps proof-relevant admission distinct from a proposition-valued
admission predicate.  A certificate doctrine is a coherent type-valued
marking on the realization transport.  Its admitted objects are the actual
category-of-elements pairs `(realization, certificate)`, so certificate
transport remains part of the object rather than being truncated to
`Nonempty`.

An actual selected finite effective cover applies to this total transport by
the marked-return theorem.  The resulting equivalence is proof-relevant: its
target consists of coherent Čech descent objects in the certificate transport,
not merely one inhabited certificate type on each chart.

This file does not derive the certificate coherence from unrelated local
inhabitance, prove the structural Čech Fubini decomposition, or supply
carrier-changing admission incidence or whole-ladder readiness.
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

/-- A proof-relevant certificate admission doctrine on a realization
transport is exactly a coherent type-valued marking. -/
abbrev CertificateAdmissionDoctrine :=
  CoherentTypeValuedMarking.{u, u, uR, vR, uCert} R

/-- The transport of admitted `(realization, certificate)` pairs. -/
abbrev certificateAdmissionTransport
    (Cert : CertificateAdmissionDoctrine (R := R)) :
    NormalizedGroupoidTransport.{u, u, max uR uCert, vR} B :=
  Cert.categoryOfElementsTransport (E := R)

/-- Exact proof-relevant certificate return over an actual selected finite
effective cover. -/
noncomputable def certificateAdmissionFiniteCechEquivalence
    (cover : SelectedFiniteEffectiveCover q)
    (Cert : CertificateAdmissionDoctrine (R := R)) :
    CartesianSectionGroupoid (certificateAdmissionTransport Cert) ≌
      ConcreteCechDescentGroupoid q
        (certificateAdmissionTransport Cert) :=
  markedFiniteCechReturn cover Cert

/-- The certificate-admission return functor is literally the canonical
concrete Čech restriction functor. -/
@[simp]
theorem certificateAdmissionFiniteCechEquivalence_functor
    (cover : SelectedFiniteEffectiveCover q)
    (Cert : CertificateAdmissionDoctrine (R := R)) :
    (certificateAdmissionFiniteCechEquivalence cover Cert).functor =
      concreteCechRestrictionFunctor
        (q := q)
        (E := certificateAdmissionTransport Cert) :=
  rfl

/-- Exact certificate-row effectivity consequence for the selected cover. -/
theorem certificateAdmissionConcreteRestriction_isEquivalence
    (cover : SelectedFiniteEffectiveCover q)
    (Cert : CertificateAdmissionDoctrine (R := R)) :
    (concreteCechRestrictionFunctor
      (q := q)
      (E := certificateAdmissionTransport Cert)).IsEquivalence :=
  markedConcreteCechRestriction_isEquivalence cover Cert

end VerificationKernel.Mechanics.Descent

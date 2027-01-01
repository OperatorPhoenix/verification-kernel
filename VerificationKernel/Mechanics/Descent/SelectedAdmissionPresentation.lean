import VerificationKernel.Mechanics.Descent.CertificateAdmissionReturn
import VerificationKernel.Mechanics.Descent.FiveRowCoverFormation
import VerificationKernel.Mechanics.Descent.MarkedPacketDescentGates

/-!
# Selected admission presentations

This module places either admission doctrine on the already formed
five-row cover ladder without declaring that its doctrine-specific gate
has succeeded.

The raw proposition presentation identifies the two formed admission rows
with full replete admitted subgroupoids of the two formed realization
rows.  It also identifies the formed projections and comparison functor
with authored subgroupoid data.  Local recognition is absent from the raw
presentation.

The raw certificate presentation identifies the two formed realization
and admission rows with the global and concrete Cech presentations of a
normalized realization transport and its category-of-elements certificate
transport.  It likewise identifies the formed projections and comparison
with authored data.  Finite-Cech effectivity is absent from the raw
presentation.

The selected witness type then asks for exactly the doctrine-specific
obligation:

* proposition mode supplies an ambient realization equivalence, local
  recognition, and exact compatibility of the authored admitted
  comparison with the recognized restriction;
* certificate mode supplies finite-Cech effectivity for the
  category-of-elements transport and exact compatibility of the authored
  admission comparison with canonical concrete-Cech restriction.

The mode-indexed definitions expose only the selected presentation and
witness.  They do not assign any status to the unselected gate.

No extension square, packet Beck--Chevalley theorem, cross-law, incidence
success, witness lifting, coverage, readiness, selected object, or control
is asserted here.
-/

noncomputable section

open CategoryTheory

universe u

namespace VerificationKernel.Mechanics.Descent

variable
    {U B : Type u}
    [Groupoid.{u} U]
    [Groupoid.{u} B]
    {q : U ⥤ B}
    (D : FiveRowCoverFormation q)

/-! ## Proposition-valued presentation -/

/-- Raw presentation of the formed admission row by proposition-valued,
full replete admitted subgroupoids.

`admittedComparison` is authored raw data.  It need not be an equivalence
and need not yet be the restriction of the realization comparison.  The
two projection isomorphisms and `comparisonAnchor` only say how the
authored presentation names the already formed functors.
-/
structure PropositionAdmissionPresentation where
  globalDoctrine :
    PropositionAdmission D.realization.global
  descendedDoctrine :
    PropositionAdmission D.realization.descended
  globalAdmissionPresentation :
    D.admission.global ≌ globalDoctrine.Admitted
  descendedAdmissionPresentation :
    D.admission.descended ≌ descendedDoctrine.Admitted
  globalProjection :
    globalAdmissionPresentation.functor ⋙
          globalDoctrine.inclusion ≅
      D.admission.globalToParent
  descendedProjection :
    descendedAdmissionPresentation.functor ⋙
          descendedDoctrine.inclusion ≅
      D.admission.descendedToParent
  admittedComparison :
    globalDoctrine.Admitted ⥤ descendedDoctrine.Admitted
  comparisonAnchor :
    D.admission.comparison ⋙
          descendedAdmissionPresentation.functor ≅
      globalAdmissionPresentation.functor ⋙ admittedComparison

namespace PropositionAdmissionPresentation

variable {D : FiveRowCoverFormation q}

noncomputable local instance globalAdmittedGroupoid
    (P : PropositionAdmissionPresentation D) :
    Groupoid P.globalDoctrine.Admitted :=
  Groupoid.ofIsGroupoid

noncomputable local instance descendedAdmittedGroupoid
    (P : PropositionAdmissionPresentation D) :
    Groupoid P.descendedDoctrine.Admitted :=
  Groupoid.ofIsGroupoid

/-- The selected proposition-mode gate.

Repleteness is already part of each raw `PropositionAdmission`.  This
witness adds the genuinely local statement: the predicates are recognized
along an ambient realization equivalence whose functor is explicitly
identified with the formed comparison.  The final field says that the raw
admitted comparison is exactly, up to natural isomorphism, the restricted
equivalence returned by recognition.
-/
structure GateWitness
    (P : PropositionAdmissionPresentation D) where
  realizationEquivalence :
    D.realization.global ≌ D.realization.descended
  realizationComparisonCompatibility :
    realizationEquivalence.functor ≅
      D.realization.comparison
  recognition :
    PropositionAdmission.LocallyRecognized
      P.globalDoctrine
      P.descendedDoctrine
      realizationEquivalence.functor
  comparisonCompatibility :
    P.admittedComparison ≅
      (recognition.admittedEquivalence
        realizationEquivalence).functor

/-- The already proved proposition-admission return attached to a selected
gate witness.  This is the canonical return on the presented admitted
subgroupoids; the raw row anchors above are the separate bridge back to the
formed five-row ladder.
-/
noncomputable def GateWitness.admissionReturn
    (P : PropositionAdmissionPresentation D)
    (W : GateWitness P) :
    AdmissionReturn
      (GlobalAdmission := P.globalDoctrine.Admitted)
      (DescendedAdmission := P.descendedDoctrine.Admitted)
      (GlobalRealization := D.realization.global)
      (DescendedRealization := D.realization.descended) :=
  PropositionAdmission.admissionReturn
    P.globalDoctrine
    P.descendedDoctrine
    W.realizationEquivalence
    W.recognition

end PropositionAdmissionPresentation

/-! ## Proof-relevant certificate presentation -/

/-- Raw presentation of the formed realization and admission rows by one
normalized realization transport and the category-of-elements transport
of a proof-relevant certificate doctrine.

The fixed row groupoids are connected to the canonical global and
concrete-Cech groupoids by explicit equivalences; no definitional
identification is assumed.  The projection isomorphisms anchor the two
formed admission-to-realization maps to the canonical
category-of-elements projections.  `admissionComparison` remains authored
raw data, and `comparisonAnchor` only identifies how it presents the formed
comparison.  Neither field asserts finite-Cech effectivity.
-/
structure CertificateAdmissionPresentation where
  realizationTransport :
    NormalizedGroupoidTransport.{u, u, u, u} B
  certificate :
    CertificateAdmissionDoctrine.{u, u, u, u}
      (R := realizationTransport)
  globalRealizationPresentation :
    D.realization.global ≌
      CartesianSectionGroupoid realizationTransport
  descendedRealizationPresentation :
    D.realization.descended ≌
      ConcreteCechDescentGroupoid q realizationTransport
  globalAdmissionPresentation :
    D.admission.global ≌
      CartesianSectionGroupoid
        (certificateAdmissionTransport certificate)
  descendedAdmissionPresentation :
    D.admission.descended ≌
      ConcreteCechDescentGroupoid q
        (certificateAdmissionTransport certificate)
  globalProjection :
    globalAdmissionPresentation.functor ⋙
          (categoryOfElementsProjection certificate).mapCartesianSections ≅
      D.admission.globalToParent ⋙
        globalRealizationPresentation.functor
  descendedProjection :
    descendedAdmissionPresentation.functor ⋙
          NormalizedTransportProjection.mapConcreteCechDescent
            (q := q)
            (categoryOfElementsProjection certificate) ≅
      D.admission.descendedToParent ⋙
        descendedRealizationPresentation.functor
  admissionComparison :
    CartesianSectionGroupoid
          (certificateAdmissionTransport certificate) ⥤
      ConcreteCechDescentGroupoid q
        (certificateAdmissionTransport certificate)
  comparisonAnchor :
    D.admission.comparison ⋙
          descendedAdmissionPresentation.functor ≅
      globalAdmissionPresentation.functor ⋙
        admissionComparison

namespace CertificateAdmissionPresentation

variable {D : FiveRowCoverFormation q}

/-- The selected certificate-mode gate.

The effectivity field is stated on the literal canonical concrete-Cech
restriction functor for the category-of-elements transport.  The
compatibility field prevents that canonical theorem from being silently
applied to a different raw comparison.
-/
structure GateWitness
    (P : CertificateAdmissionPresentation D) where
  finiteCechEffectivity :
    (concreteCechRestrictionFunctor
      (q := q)
      (E := certificateAdmissionTransport P.certificate)).IsEquivalence
  comparisonCompatibility :
    P.admissionComparison ≅
      concreteCechRestrictionFunctor
        (q := q)
        (E := certificateAdmissionTransport P.certificate)

/-- Construct the certificate gate once the raw comparison has been
identified with canonical restriction.  Effectivity is exactly the
previously proved selected-cover theorem, not a new descent argument.
-/
def GateWitness.ofCanonicalComparison
    (P : CertificateAdmissionPresentation D)
    (comparisonCompatibility :
      P.admissionComparison ≅
        concreteCechRestrictionFunctor
          (q := q)
          (E := certificateAdmissionTransport P.certificate)) :
    GateWitness P where
  finiteCechEffectivity :=
    certificateAdmissionConcreteRestriction_isEquivalence
      D.three.cover P.certificate
  comparisonCompatibility := comparisonCompatibility

/-- The already proved proof-relevant admission return for the certificate
transport presented by `P`.
-/
noncomputable def admissionReturn
    (P : CertificateAdmissionPresentation D) :
    AdmissionReturn
      (GlobalAdmission :=
        CartesianSectionGroupoid
          (certificateAdmissionTransport P.certificate))
      (DescendedAdmission :=
        ConcreteCechDescentGroupoid q
          (certificateAdmissionTransport P.certificate))
      (GlobalRealization :=
        CartesianSectionGroupoid P.realizationTransport)
      (DescendedRealization :=
        ConcreteCechDescentGroupoid q P.realizationTransport) :=
  certificateAdmissionReturn D.three.cover P.certificate

end CertificateAdmissionPresentation

/-! ## Exactly one selected doctrine -/

/-- Raw admission presentation selected by the declared admission mode.
The other presentation is not a field and therefore has no obligation.
-/
inductive SelectedAdmissionPresentation
    (F : FiveRowCoverFormation q) :
    MarkedPacketDescentGates.AdmissionMode →
      Type (u + 1)
  | proposition
      (presentation :
        PropositionAdmissionPresentation F) :
      SelectedAdmissionPresentation F .proposition
  | certificate
      (presentation :
        CertificateAdmissionPresentation F) :
      SelectedAdmissionPresentation F .certificate

/-- Doctrine-specific witness for exactly the selected raw presentation.
No proposition concerning the unselected mode is generated.
-/
def SelectedAdmissionGateWitness
    (F : FiveRowCoverFormation q) :
    (mode : MarkedPacketDescentGates.AdmissionMode) →
      SelectedAdmissionPresentation F mode →
        Type u
  | .proposition, .proposition P =>
      PropositionAdmissionPresentation.GateWitness P
  | .certificate, .certificate P =>
      CertificateAdmissionPresentation.GateWitness P

end VerificationKernel.Mechanics.Descent

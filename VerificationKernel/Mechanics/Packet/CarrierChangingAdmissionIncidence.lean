import VerificationKernel.Mechanics.Packet.CarrierChangingCoverReturn

/-!
# Carrier-changing admission incidence

Admission incidence is raw doctrine data, not a consequence of an admission
equivalence.  This module records, on both sides of a carrier-changing
comparison,

* the object projection from admission to realization;
* the reader from an admission object to an actual packet incidence;
* the realization-state and packet-incidence-state readers; and
* the law that the chosen incidence lies over the projected realization.

The successful comparison certificate is indexed by an already supplied
`CarrierCoverRealizationIncidence` and its exact shadow equivalence.  It adds
one equation only: the shadow incidence equivalence sends the incidence read
from a global admission object to the incidence read from its returned
admission object.  The carrier-state compatibility theorem is then forced by
the two lies-over laws and the shadow's incidence-state square.

Admission objects remain arbitrary types, so proof-relevant certificates are
not truncated.  No reader, return comparison, or doctrine effectivity is
inferred here.
-/

universe
  uState₁ uState₂ uData uAttach₁ uAttach₂ uRow₁ uRow₂
  uGlobalAdmission uDescendedAdmission
  uGlobalRealization uDescendedRealization

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core

section

variable
    {RowIndex₁ : Type uRow₁}
    {RowIndex₂ : Type uRow₂}
    {Y₁ : Type uState₁}
    {Y₂ : Type uState₂}
    {LiteralPath₁ LiteralPath₂ : Type uData}
    {Disposition₁ Disposition₂ : Type uData}
    {Provenance₁ Provenance₂ : Type uData}
    {realize₁ :
      LiteralPath₁ → Y₁ → PathOutcome Y₁ Disposition₁}
    {realize₂ :
      LiteralPath₂ → Y₂ → PathOutcome Y₂ Disposition₂}
    (route₁ :
      CarrierChangingCoverProarrow.{
        uState₁, uData, uAttach₁, uRow₁}
        RowIndex₁ Y₁ LiteralPath₁ Disposition₁ Provenance₁ realize₁)
    (route₂ :
      CarrierChangingCoverProarrow.{
        uState₂, uData, uAttach₂, uRow₂}
        RowIndex₂ Y₂ LiteralPath₂ Disposition₂ Provenance₂ realize₂)

/-- Raw two-sided doctrine assigning packet incidences to admission objects.

The packet shadows supply the incidence types and incidence-state readers.
The remaining readers and both lies-over laws are authored data.  In
particular, the admission-to-incidence maps are not reconstructed from a
categorical return equivalence. -/
structure CarrierChangingAdmissionIncidenceDoctrine
    (GlobalAdmission : Type uGlobalAdmission)
    (DescendedAdmission : Type uDescendedAdmission)
    (GlobalRealization : Type uGlobalRealization)
    (DescendedRealization : Type uDescendedRealization) where
  globalAdmissionToRealization :
    GlobalAdmission → GlobalRealization
  descendedAdmissionToRealization :
    DescendedAdmission → DescendedRealization
  globalAdmissionIncidence :
    GlobalAdmission → route₁.diagram.shadow.Incidence
  descendedAdmissionIncidence :
    DescendedAdmission → route₂.diagram.shadow.Incidence
  globalRealizationState :
    GlobalRealization → Y₁
  descendedRealizationState :
    DescendedRealization → Y₂
  global_liesOver :
    ∀ admission,
      route₁.diagram.shadow.incidenceState
          (globalAdmissionIncidence admission) =
        globalRealizationState
          (globalAdmissionToRealization admission)
  descended_liesOver :
    ∀ admission,
      route₂.diagram.shadow.incidenceState
          (descendedAdmissionIncidence admission) =
        descendedRealizationState
          (descendedAdmissionToRealization admission)

namespace CarrierChangingAdmissionIncidenceDoctrine

variable
    {GlobalAdmission : Type uGlobalAdmission}
    {DescendedAdmission : Type uDescendedAdmission}
    {GlobalRealization : Type uGlobalRealization}
    {DescendedRealization : Type uDescendedRealization}
    (D :
      CarrierChangingAdmissionIncidenceDoctrine
        route₁ route₂
        GlobalAdmission DescendedAdmission
        GlobalRealization DescendedRealization)

/-- The global incidence-state reader retained by the actual packet
shadow. -/
abbrev globalIncidenceState :
    route₁.diagram.shadow.Incidence → Y₁ :=
  route₁.diagram.shadow.incidenceState

/-- The descended incidence-state reader retained by the actual packet
shadow. -/
abbrev descendedIncidenceState :
    route₂.diagram.shadow.Incidence → Y₂ :=
  route₂.diagram.shadow.incidenceState

end CarrierChangingAdmissionIncidenceDoctrine

variable
    {GlobalAdmission : Type uGlobalAdmission}
    {DescendedAdmission : Type uDescendedAdmission}
    {GlobalRealization : Type uGlobalRealization}
    {DescendedRealization : Type uDescendedRealization}
    (doctrine :
      CarrierChangingAdmissionIncidenceDoctrine
        route₁ route₂
        GlobalAdmission DescendedAdmission
        GlobalRealization DescendedRealization)
    (admissionComparison :
      GlobalAdmission → DescendedAdmission)
    (state : Y₁ ≃ Y₂)
    (literalPath : LiteralPath₁ ≃ LiteralPath₂)
    (disposition : Disposition₁ ≃ Disposition₂)
    (provenance : Provenance₁ ≃ Provenance₂)
    (shadow :
      PacketAttachmentShadowEquivalence
        route₁.diagram.shadow route₂.diagram.shadow
        state literalPath disposition provenance)
    (realizationIncidence :
      CarrierCoverRealizationIncidence
        route₁ route₂ state literalPath disposition provenance shadow)

/-- Successful carrier-changing admission-incidence comparison.

The realization-incidence certificate is an index, not a copied field.  Once
the raw readers and lies-over laws have been declared, the only new
admission-specific obligation is preservation of the chosen incidence. -/
structure CarrierCoverAdmissionIncidence
    (_realizationIncidence :
      CarrierCoverRealizationIncidence
        route₁ route₂ state literalPath disposition provenance shadow) where
  incidence_comparison :
    ∀ admission,
      shadow.incidences
          (doctrine.globalAdmissionIncidence admission) =
        doctrine.descendedAdmissionIncidence
          (admissionComparison admission)

namespace CarrierCoverAdmissionIncidence

variable
    (certificate :
      CarrierCoverAdmissionIncidence
        route₁ route₂ doctrine admissionComparison
        state literalPath disposition provenance shadow
        realizationIncidence)

include certificate

/-- Reindex an admission-incidence certificate along a different
realization-incidence witness over the same fixed boundary.

The realization witness is deliberately a phantom index of
`CarrierCoverAdmissionIncidence`: the only admission-specific datum is
`incidence_comparison`.  This helper lets a capstone choose the realization
incidence canonically projected from its packet Beck--Chevalley certificate
without identifying proof terms or rebuilding the admission comparison. -/
theorem reindexRealizationIncidence
    (replacement :
      CarrierCoverRealizationIncidence
        route₁ route₂ state literalPath disposition provenance shadow) :
    CarrierCoverAdmissionIncidence
      route₁ route₂ doctrine admissionComparison
      state literalPath disposition provenance shadow replacement where
  incidence_comparison := certificate.incidence_comparison

/-- The incidence comparison forces the projected admission realizations to
name compatible carrier states.

This is a derived theorem: the certificate contributes only
`incidence_comparison`; the other three equalities are the global lies-over
law, the existing shadow incidence-state square, and the descended lies-over
law. -/
theorem carrierStateCompatibility
    (admission : GlobalAdmission) :
    state
        (doctrine.globalRealizationState
          (doctrine.globalAdmissionToRealization admission)) =
      doctrine.descendedRealizationState
        (doctrine.descendedAdmissionToRealization
          (admissionComparison admission)) := by
  calc
    state
        (doctrine.globalRealizationState
          (doctrine.globalAdmissionToRealization admission)) =
        state
          (route₁.diagram.shadow.incidenceState
            (doctrine.globalAdmissionIncidence admission)) :=
      congrArg state (doctrine.global_liesOver admission).symm
    _ =
        route₂.diagram.shadow.incidenceState
          (PacketAttachmentShadowEquivalence.incidences shadow
            (doctrine.globalAdmissionIncidence admission)) :=
      PacketAttachmentShadowEquivalence.incidence_state shadow
        (doctrine.globalAdmissionIncidence admission)
    _ =
        route₂.diagram.shadow.incidenceState
          (doctrine.descendedAdmissionIncidence
            (admissionComparison admission)) :=
      congrArg route₂.diagram.shadow.incidenceState
        (CarrierCoverAdmissionIncidence.incidence_comparison
          certificate admission)
    _ =
        doctrine.descendedRealizationState
          (doctrine.descendedAdmissionToRealization
            (admissionComparison admission)) :=
      doctrine.descended_liesOver
        (admissionComparison admission)

end CarrierCoverAdmissionIncidence

end

end VerificationKernel.Mechanics.Packet

import VerificationKernel.Mechanics.Packet.CompletePacketReflexivity.IdentityLawAndReflRectangle

/-!
# Complete-packet reflexivity: bundled rectangle and presentation laws

Bundled `CompletePacketRectangle` wrappers (`diagonal`, `refl`,
`rightIdentity`, `leftIdentity`) and `CompletePacketPresentation` reflexivity
laws (`refl_identityLaw`, `refl_unitorLaw`, `refl_compositionLaw`).
-/

noncomputable section

universe uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core

namespace CompletePacketRectangle

/-- Public bundled form of direct diagonal route reflexivity. -/
theorem diagonal
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {source middle target :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    (first : source.Equivalence middle)
    (second : middle.Equivalence target) :
    CompletePacketRectangle
      (A := source)
      (B := middle)
      (C := middle)
      (D' := target)
      first second first second :=
  CompletePacketEquivalence.diagonal_rectangle first second

/-- Direct all-reflexive rectangle at one bundled packet presentation. -/
theorem refl
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (presentation :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k) :
    CompletePacketRectangle
      (CompletePacketPresentation.refl presentation)
      (CompletePacketPresentation.refl presentation)
      (CompletePacketPresentation.refl presentation)
      (CompletePacketPresentation.refl presentation) :=
  diagonal
    (CompletePacketPresentation.refl presentation)
    (CompletePacketPresentation.refl presentation)

/-- Right-identity rectangle for one actual varying packet equivalence. -/
theorem rightIdentity
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {source target :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    (edge : source.Equivalence target) :
    CompletePacketRectangle
      edge
      (CompletePacketPresentation.refl target)
      edge
      (CompletePacketPresentation.refl target) :=
  diagonal edge (CompletePacketPresentation.refl target)

/-- Left-identity rectangle for one actual varying packet equivalence. -/
theorem leftIdentity
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {source target :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    (edge : source.Equivalence target) :
    CompletePacketRectangle
      (CompletePacketPresentation.refl source)
      edge
      (CompletePacketPresentation.refl source)
      edge :=
  diagonal (CompletePacketPresentation.refl source) edge

end CompletePacketRectangle

namespace CompletePacketPresentation

/-- The bundled reflexivity equivalence satisfies the complete authored
identity law. -/
theorem refl_identityLaw
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (presentation :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k) :
    CompletePacketPresentationIdentityLaw (refl presentation) :=
  CompletePacketEquivalence.refl_identityLaw
    presentation.system c k presentation.Open
    presentation.packet presentation.attachment

/-- Reflexivity supplies the selected presentation unitor law. -/
theorem refl_unitorLaw
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (presentation :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k) :
    CompletePacketPresentationUnitorLaw
      (refl presentation) (refl presentation) where
  identityLaw := refl_identityLaw presentation
  rectangle := CompletePacketRectangle.refl presentation

/-- Reflexivity supplies the selected all-identity composition law. -/
theorem refl_compositionLaw
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (presentation :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k) :
    CompletePacketPresentationCompositionLaw
      (refl presentation)
      (refl presentation)
      (refl presentation)
      (refl presentation) where
  identityLaw := refl_identityLaw presentation
  rectangle := CompletePacketRectangle.refl presentation

end CompletePacketPresentation

end VerificationKernel.Mechanics.Packet

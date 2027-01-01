import VerificationKernel.Mechanics.Indexed.FlatPacketField.StrictFlatTransport

/-!
# Flat packet field: fixed-doctrine packet denotation

Fixed-endpoint complete-packet endomorphisms and horizontal equivalences
(`FixedCompletePacketEndomorphism`, `FixedCompletePacketHorizontal`) together
with `FixedPacketFieldDenotation` decoding transport and fiber arrows into
actual `CompletePacketEquivalence` certificates.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

universe
  vP vCandidate vPacket
  uP uCandidate uPacket uCompleteArrow uValue
  uDoctrine uGlobalState uLocalState uScalar uK uI uData
  uGlobalAttach uLocalAttach

namespace VerificationKernel.Mechanics.Indexed

open VerificationKernel.Mechanics.Packet

/-- Actual complete-packet automorphisms at one fixed typed endpoint. -/
abbrev FixedCompletePacketEndomorphism
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    (system :
      VerificationKernel.Mechanics.Core.DeterministicSystem.{
        uDoctrine, uGlobalState, uDoctrine} D G O)
    (c : D.Color) (k : Type uScalar) [CommSemiring k]
    (Open : Type uK) [DistribLattice Open] [BoundedOrder Open]
    (packet :
      CompletePacket.{
        uDoctrine, uGlobalState, uScalar, uK, uData}
        system c k Open)
    (attachment :
      PacketAttachmentDiagram.{
        uGlobalState, uData, uGlobalAttach}
        (packet.state.quotient.target.State c)
        packet.pathRecovery.LiteralName
        packet.pathRecovery.Disposition
        packet.pathRecovery.Provenance
        packet.pathRecovery.realize) :=
  CompletePacketEquivalence
    system system c k Open Open packet packet
    attachment attachment

/-- Actual complete-packet equivalences between two fixed typed endpoints. -/
abbrev FixedCompletePacketHorizontal
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    (sourceSystem :
      VerificationKernel.Mechanics.Core.DeterministicSystem.{
        uDoctrine, uGlobalState, uDoctrine} D G O)
    (targetSystem :
      VerificationKernel.Mechanics.Core.DeterministicSystem.{
        uDoctrine, uLocalState, uDoctrine} D G O)
    (c : D.Color) (k : Type uScalar) [CommSemiring k]
    (SourceOpen : Type uK)
    [DistribLattice SourceOpen] [BoundedOrder SourceOpen]
    (TargetOpen : Type (max uI uK))
    [DistribLattice TargetOpen] [BoundedOrder TargetOpen]
    (sourcePacket :
      CompletePacket.{
        uDoctrine, uGlobalState, uScalar, uK, uData}
        sourceSystem c k SourceOpen)
    (targetPacket :
      CompletePacket.{
        uDoctrine, uLocalState, uScalar, max uI uK, uData}
        targetSystem c k TargetOpen)
    (sourceAttachment :
      PacketAttachmentDiagram.{
        uGlobalState, uData, uGlobalAttach}
        (sourcePacket.state.quotient.target.State c)
        sourcePacket.pathRecovery.LiteralName
        sourcePacket.pathRecovery.Disposition
        sourcePacket.pathRecovery.Provenance
        sourcePacket.pathRecovery.realize)
    (targetAttachment :
      PacketAttachmentDiagram.{
        uLocalState, uData, uLocalAttach}
        (targetPacket.state.quotient.target.State c)
        targetPacket.pathRecovery.LiteralName
        targetPacket.pathRecovery.Disposition
        targetPacket.pathRecovery.Provenance
        targetPacket.pathRecovery.realize) :=
  CompletePacketEquivalence
    sourceSystem targetSystem c k SourceOpen TargetOpen
    sourcePacket targetPacket sourceAttachment targetAttachment

/-! ## Fixed-doctrine packet denotation -/

set_option linter.unusedVariables false in
/-- Decode one selected packet field into actual complete-packet
endomorphisms at a fixed doctrine endpoint.

Every selected packet object retains both its complete-packet meaning and its
F3 attachment meaning.  `packet_fixed` and `attachment_fixed` state that all
of those meanings have the displayed fixed endpoint.

The semantic arrows are never opaque tokens.  `decode`,
`packetTransportVertical`, and `candidateVertical` all return literal
`CompletePacketEquivalence` records.  Identity, composition, packet-transport
naturality, and the factorization

```text
packet transport ; decoded interpretation mate = candidate transport
```

are certified directly on every complete-packet cell and attachment map.
No global composition operation on heterogeneous packet equivalences is
postulated. -/
structure FixedPacketFieldDenotation
    {P : Type uP} [Groupoid.{vP} P]
    (F :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P)
    (field : FlatPacketFieldSkeleton F)
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    (system :
      VerificationKernel.Mechanics.Core.DeterministicSystem.{
        uDoctrine, uGlobalState, uDoctrine} D G O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (Open : Type uK)
    [DistribLattice Open]
    [BoundedOrder Open]
    (packet :
      CompletePacket.{
        uDoctrine, uGlobalState, uScalar, uK, uData}
        system c k Open)
    (attachment :
      PacketAttachmentDiagram.{
        uGlobalState, uData, uGlobalAttach}
        (packet.state.quotient.target.State c)
        packet.pathRecovery.LiteralName
        packet.pathRecovery.Disposition
        packet.pathRecovery.Provenance
        packet.pathRecovery.realize) where
  packetDenotation :
    (p : P) → F.packet p →
      CompletePacket.{
        uDoctrine, uGlobalState, uScalar, uK, uData}
        system c k Open
  attachmentDenotation :
    ∀ (p : P) (selected : F.packet p),
      PacketAttachmentDiagram.{
        uGlobalState, uData, uGlobalAttach}
        ((packetDenotation p selected).state.quotient.target.State c)
        (packetDenotation p selected).pathRecovery.LiteralName
        (packetDenotation p selected).pathRecovery.Disposition
        (packetDenotation p selected).pathRecovery.Provenance
        (packetDenotation p selected).pathRecovery.realize
  packet_fixed :
    ∀ (p : P) (selected : F.packet p),
      packetDenotation p selected = packet
  attachment_fixed :
    ∀ (p : P) (selected : F.packet p),
      HEq (attachmentDenotation p selected) attachment
  decode :
    ∀ (p : P) {source target : F.packet p},
      (F.packet p).CompleteArrow source target →
        FixedCompletePacketEndomorphism
          system c k Open packet attachment
  decode_injective :
    ∀ (p : P) {source target : F.packet p},
      Function.Injective
        (decode p :
          (F.packet p).CompleteArrow source target →
            FixedCompletePacketEndomorphism
              system c k Open packet attachment)
  identity :
    FixedCompletePacketEndomorphism
      system c k Open packet attachment
  identityLaw :
    CompletePacketIdentityLaw identity
  decode_identity :
    ∀ (p : P) (selected : F.packet p),
      CompletePacketIdentityLaw
        (decode p ((F.packet p).identity selected))
  decode_compose :
    ∀ (p : P) {source middle target : F.packet p}
      (first : (F.packet p).CompleteArrow source middle)
      (second : (F.packet p).CompleteArrow middle target),
      CompletePacketCompositionLaw
        identity
        (decode p first)
        (decode p second)
        (decode p ((F.packet p).compose first second))
  packetTransportVertical :
    ∀ {source target : P} (f : source ⟶ target)
      (selected : F.packet source),
      FixedCompletePacketEndomorphism
        system c k Open packet attachment
  packetTransportVertical_id :
    ∀ (p : P) (selected : F.packet p),
      CompletePacketIdentityLaw
        (packetTransportVertical (𝟙 p) selected)
  packetTransportVertical_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
      (selected : F.packet p),
      CompletePacketCompositionLaw
        identity
        (packetTransportVertical f selected)
        (packetTransportVertical g
          ((field.transport f).packetTransport.obj selected))
        (packetTransportVertical (f ≫ g) selected)
  packetTransport_naturality :
    ∀ {source target : P} (f : source ⟶ target)
      {left right : F.packet source}
      (arrow : (F.packet source).CompleteArrow left right),
      CompletePacketPastingSquare
        (packetTransportVertical f left)
        (decode target
          ((F.packet target).completeArrow
            ((field.transport f).packetTransport.map
              ((F.packet source).denote arrow))))
        (decode source arrow)
        (packetTransportVertical f right)
  candidateVertical :
    ∀ {source target : P} (f : source ⟶ target)
      (x : F.candidate source),
      FixedCompletePacketEndomorphism
        system c k Open packet attachment
  candidateVertical_composition :
    ∀ {source target : P} (f : source ⟶ target)
      (x : F.candidate source),
      CompletePacketCompositionLaw
        identity
        (packetTransportVertical f ((F.asPacket source).obj x))
        (decode target
          ((F.packet target).completeArrow
            ((field.transport f).interpretationMate.hom.app x)))
        (candidateVertical f x)
  candidateVertical_naturality :
    ∀ {source target : P} (f : source ⟶ target)
      {x y : F.candidate source} (h : x ⟶ y),
      CompletePacketPastingSquare
        (candidateVertical f x)
        (decode target
          (F.completeArrowOfCandidate
            ((field.transport f).candidateTransport.map h)))
        (decode source (F.completeArrowOfCandidate h))
        (candidateVertical f y)
  candidateVertical_id :
    ∀ (p : P) (x : F.candidate p),
      CompletePacketIdentityLaw
        (candidateVertical (𝟙 p) x)
  candidateVertical_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
      (x : F.candidate p),
      CompletePacketCompositionLaw
        identity
        (candidateVertical f x)
        (candidateVertical g
          ((field.transport f).candidateTransport.obj x))
        (candidateVertical (f ≫ g) x)

namespace FixedPacketFieldDenotation

variable
    {P : Type uP} [Groupoid.{vP} P]
    {F :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P}
    {field : FlatPacketFieldSkeleton F}
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    {system :
      VerificationKernel.Mechanics.Core.DeterministicSystem.{
        uDoctrine, uGlobalState, uDoctrine} D G O}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {Open : Type uK}
    [DistribLattice Open]
    [BoundedOrder Open]
    {packet :
      CompletePacket.{
        uDoctrine, uGlobalState, uScalar, uK, uData}
        system c k Open}
    {attachment :
      PacketAttachmentDiagram.{
        uGlobalState, uData, uGlobalAttach}
        (packet.state.quotient.target.State c)
        packet.pathRecovery.LiteralName
        packet.pathRecovery.Disposition
        packet.pathRecovery.Provenance
        packet.pathRecovery.realize}

/-- Decode a candidate-groupoid arrow through `asPacket` into the actual
fixed complete-packet endomorphism type. -/
def candidateArrow
    (denotation :
      FixedPacketFieldDenotation
        F field system c k Open packet attachment)
    {p : P} {source target : F.candidate p}
    (arrow : source ⟶ target) :
    FixedCompletePacketEndomorphism
      system c k Open packet attachment :=
  denotation.decode p (F.completeArrowOfCandidate arrow)

end FixedPacketFieldDenotation

end VerificationKernel.Mechanics.Indexed

import VerificationKernel.Mechanics.Indexed.FlatPacketField.TransportedInterchange

/-!
# Flat packet field: all-arrow interchange pseudonaturality

The all-arrow strict pseudonatural packet-interchange certificate
(`PacketInterchangePseudonatural`) and its assembly
(`fixedPacketInterchange_pseudonatural`) from named mate and pasting data.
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

section PacketInterchangePseudonatural

variable
    {P : Type uP} [Groupoid.{vP} P]
    {Raw Closed :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P}
    {rawField : FlatPacketFieldSkeleton Raw}
    {closedField : FlatPacketFieldSkeleton Closed}
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    {globalSystem :
      VerificationKernel.Mechanics.Core.DeterministicSystem.{
        uDoctrine, uGlobalState, uDoctrine} D G O}
    {localSystem :
      VerificationKernel.Mechanics.Core.DeterministicSystem.{
        uDoctrine, uLocalState, uDoctrine} D G O}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {K : Type uK}
    [TopologicalSpace K]
    [CompactSpace K]
    [T2Space K]
    {B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K}
    [Finite B]
    {I : Type uI}
    [Fintype I]
    {chart : I → B}
    {globalPacket :
      CompletePacket.{
        uDoctrine, uGlobalState, uScalar, uK, uData}
        globalSystem c k B}
    {localPacket :
      CompletePacket.{
        uDoctrine, uLocalState, uScalar, max uI uK, uData}
        localSystem c k
          (FiniteClopenLocalFrame B chart)}
    {globalAttachment :
      PacketAttachmentDiagram.{
        uGlobalState, uData, uGlobalAttach}
        (globalPacket.state.quotient.target.State c)
        globalPacket.pathRecovery.LiteralName
        globalPacket.pathRecovery.Disposition
        globalPacket.pathRecovery.Provenance
        globalPacket.pathRecovery.realize}
    {localAttachment :
      PacketAttachmentDiagram.{
        uLocalState, uData, uLocalAttach}
        (localPacket.state.quotient.target.State c)
        localPacket.pathRecovery.LiteralName
        localPacket.pathRecovery.Disposition
        localPacket.pathRecovery.Provenance
        localPacket.pathRecovery.realize}
    (diagram :
      TransportedInterchangeCandidate
        Raw Closed rawField closedField
        globalSystem localSystem c k K B I chart
        globalPacket localPacket globalAttachment localAttachment)

/-- The all-arrow strict pseudonatural packet-interchange certificate.

Unlike the former one-arrow subtype, `mate` is one family over every
parameter arrow.  The bundle retains its component identification,
naturality, normalized unit and composition equations, the objectwise
FCI/`ExactInterchange`/complete-equivalence linkage, decoded cartesian
vertical laws, and the actual full-CPE packet-pasting square. -/
structure PacketInterchangePseudonatural where
  mate :
    ∀ {source target : P} (f : source ⟶ target),
      (rawField.transport f).candidateTransport ⋙
          diagram.interchange target ≅
        diagram.interchange source ⋙
          (closedField.transport f).candidateTransport
  mate_component :
    ∀ {source target : P} (f : source ⟶ target)
      (x : Raw.candidate source),
      (mate f).hom.app x = (diagram.mateComponent f x).hom
  mate_naturality :
    ∀ {source target : P} (f : source ⟶ target)
      {x y : Raw.candidate source} (h : x ⟶ y),
      ((rawField.transport f).candidateTransport ⋙
          diagram.interchange target).map h ≫
            (mate f).hom.app y =
        (mate f).hom.app x ≫
          (diagram.interchange source ⋙
            (closedField.transport f).candidateTransport).map h
  mate_id :
    ∀ (p : P) (x : Raw.candidate p),
      HEq ((mate (𝟙 p)).hom.app x)
        (𝟙 ((diagram.interchange p).obj x))
  mate_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
      (x : Raw.candidate p),
      HEq
        ((mate (f ≫ g)).hom.app x)
        (((mate g).hom.app
              ((rawField.transport f).candidateTransport.obj x)) ≫
          (closedField.transport g).candidateTransport.map
            ((mate f).hom.app x))
  complete_cellwise :
    ∀ (p : P) (x : Raw.candidate p),
      (diagram.complete p x).cellwise =
        (diagram.exact p x).toCellwisePacketEquivalence
  horizontal_naturality :
    ∀ (p : P) {x y : Raw.candidate p} (h : x ⟶ y),
      CompletePacketPastingSquare
        (diagram.rawDenotation.candidateArrow h)
        (diagram.complete p y)
        (diagram.complete p x)
        (diagram.closedDenotation.candidateArrow
          ((diagram.interchange p).map h))
  raw_packetTransport_naturality :
    ∀ {source target : P} (f : source ⟶ target)
      {left right : Raw.packet source}
      (arrow : (Raw.packet source).CompleteArrow left right),
      CompletePacketPastingSquare
        (diagram.rawDenotation.packetTransportVertical f left)
        (diagram.rawDenotation.decode target
          ((Raw.packet target).completeArrow
            ((rawField.transport f).packetTransport.map
              ((Raw.packet source).denote arrow))))
        (diagram.rawDenotation.decode source arrow)
        (diagram.rawDenotation.packetTransportVertical f right)
  closed_packetTransport_naturality :
    ∀ {source target : P} (f : source ⟶ target)
      {left right : Closed.packet source}
      (arrow : (Closed.packet source).CompleteArrow left right),
      CompletePacketPastingSquare
        (diagram.closedDenotation.packetTransportVertical f left)
        (diagram.closedDenotation.decode target
          ((Closed.packet target).completeArrow
            ((closedField.transport f).packetTransport.map
              ((Closed.packet source).denote arrow))))
        (diagram.closedDenotation.decode source arrow)
        (diagram.closedDenotation.packetTransportVertical f right)
  raw_packetTransport_id :
    ∀ (p : P) (selected : Raw.packet p),
      CompletePacketIdentityLaw
        (diagram.rawDenotation.packetTransportVertical
          (𝟙 p) selected)
  closed_packetTransport_id :
    ∀ (p : P) (selected : Closed.packet p),
      CompletePacketIdentityLaw
        (diagram.closedDenotation.packetTransportVertical
          (𝟙 p) selected)
  raw_packetTransport_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
      (selected : Raw.packet p),
      CompletePacketCompositionLaw
        diagram.rawDenotation.identity
        (diagram.rawDenotation.packetTransportVertical f selected)
        (diagram.rawDenotation.packetTransportVertical g
          ((rawField.transport f).packetTransport.obj selected))
        (diagram.rawDenotation.packetTransportVertical
          (f ≫ g) selected)
  closed_packetTransport_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
      (selected : Closed.packet p),
      CompletePacketCompositionLaw
        diagram.closedDenotation.identity
        (diagram.closedDenotation.packetTransportVertical f selected)
        (diagram.closedDenotation.packetTransportVertical g
          ((closedField.transport f).packetTransport.obj selected))
        (diagram.closedDenotation.packetTransportVertical
          (f ≫ g) selected)
  rawCandidateVertical_composition :
    ∀ {source target : P} (f : source ⟶ target)
      (x : Raw.candidate source),
      CompletePacketCompositionLaw
        diagram.rawDenotation.identity
        (diagram.rawDenotation.packetTransportVertical f
          ((Raw.asPacket source).obj x))
        (diagram.rawDenotation.decode target
          ((Raw.packet target).completeArrow
            ((rawField.transport f).interpretationMate.hom.app x)))
        (diagram.rawDenotation.candidateVertical f x)
  closedCandidateVertical_composition :
    ∀ {source target : P} (f : source ⟶ target)
      (x : Closed.candidate source),
      CompletePacketCompositionLaw
        diagram.closedDenotation.identity
        (diagram.closedDenotation.packetTransportVertical f
          ((Closed.asPacket source).obj x))
        (diagram.closedDenotation.decode target
          ((Closed.packet target).completeArrow
            ((closedField.transport f).interpretationMate.hom.app x)))
        (diagram.closedDenotation.candidateVertical f x)
  rawCandidateVertical_naturality :
    ∀ {source target : P} (f : source ⟶ target)
      {x y : Raw.candidate source} (h : x ⟶ y),
      CompletePacketPastingSquare
        (diagram.rawDenotation.candidateVertical f x)
        (diagram.rawDenotation.candidateArrow
          ((rawField.transport f).candidateTransport.map h))
        (diagram.rawDenotation.candidateArrow h)
        (diagram.rawDenotation.candidateVertical f y)
  closedCandidateVertical_naturality :
    ∀ {source target : P} (f : source ⟶ target)
      {x y : Closed.candidate source} (h : x ⟶ y),
      CompletePacketPastingSquare
        (diagram.closedDenotation.candidateVertical f x)
        (diagram.closedDenotation.candidateArrow
          ((closedField.transport f).candidateTransport.map h))
        (diagram.closedDenotation.candidateArrow h)
        (diagram.closedDenotation.candidateVertical f y)
  rawCandidateVertical_id :
    ∀ (p : P) (x : Raw.candidate p),
      CompletePacketIdentityLaw
        (diagram.rawDenotation.candidateVertical (𝟙 p) x)
  closedCandidateVertical_id :
    ∀ (p : P) (x : Closed.candidate p),
      CompletePacketIdentityLaw
        (diagram.closedDenotation.candidateVertical (𝟙 p) x)
  rawCandidateVertical_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
      (x : Raw.candidate p),
      CompletePacketCompositionLaw
        diagram.rawDenotation.identity
        (diagram.rawDenotation.candidateVertical f x)
        (diagram.rawDenotation.candidateVertical g
          ((rawField.transport f).candidateTransport.obj x))
        (diagram.rawDenotation.candidateVertical (f ≫ g) x)
  closedCandidateVertical_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
      (x : Closed.candidate p),
      CompletePacketCompositionLaw
        diagram.closedDenotation.identity
        (diagram.closedDenotation.candidateVertical f x)
        (diagram.closedDenotation.candidateVertical g
          ((closedField.transport f).candidateTransport.obj x))
        (diagram.closedDenotation.candidateVertical (f ≫ g) x)
  closedCorrectedVertical_id :
    ∀ (p : P) (x : Raw.candidate p),
      CompletePacketIdentityLaw
        (diagram.closedCorrectedVertical (𝟙 p) x)
  closedCorrectedVertical_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
      (x : Raw.candidate p),
      CompletePacketCompositionLaw
        diagram.closedDenotation.identity
        (diagram.closedCorrectedVertical f x)
        (diagram.closedCorrectedVertical g
          ((rawField.transport f).candidateTransport.obj x))
        (diagram.closedCorrectedVertical (f ≫ g) x)
  packet_pasting :
    ∀ {source target : P} (f : source ⟶ target)
      (x : Raw.candidate source),
      CompletePacketCorrectedPastingSquare
        (diagram.rawDenotation.candidateVertical f x)
        (diagram.complete target
          ((rawField.transport f).candidateTransport.obj x))
        (diagram.complete source x)
        (diagram.closedDenotation.candidateVertical f
          ((diagram.interchange source).obj x))
        (diagram.closedDenotation.candidateArrow
          (diagram.mateComponent f x).inv)
        diagram.closedDenotation.identity
        (diagram.closedCorrectedVertical f x)

/-- Assemble the all-arrow strict packet-interchange certificate from the
named mate components and the actual fixed-doctrine CPE pasting data. -/
noncomputable def fixedPacketInterchange_pseudonatural :
    PacketInterchangePseudonatural diagram where
  mate := fun f => NatIso.ofComponents (diagram.mateComponent f) (fun h => diagram.mate_naturality f h)
  mate_component := fun _ _ => rfl
  mate_naturality := fun {_ _} f {_ _} h => diagram.mate_naturality f h
  mate_id := diagram.mate_id
  mate_comp := fun f g x => diagram.mate_comp f g x
  complete_cellwise := diagram.complete_cellwise
  horizontal_naturality := diagram.horizontal_naturality
  raw_packetTransport_naturality :=
    diagram.rawDenotation.packetTransport_naturality
  closed_packetTransport_naturality :=
    diagram.closedDenotation.packetTransport_naturality
  raw_packetTransport_id :=
    diagram.rawDenotation.packetTransportVertical_id
  closed_packetTransport_id :=
    diagram.closedDenotation.packetTransportVertical_id
  raw_packetTransport_comp :=
    diagram.rawDenotation.packetTransportVertical_comp
  closed_packetTransport_comp :=
    diagram.closedDenotation.packetTransportVertical_comp
  rawCandidateVertical_composition :=
    diagram.rawDenotation.candidateVertical_composition
  closedCandidateVertical_composition :=
    diagram.closedDenotation.candidateVertical_composition
  rawCandidateVertical_naturality :=
    diagram.rawDenotation.candidateVertical_naturality
  closedCandidateVertical_naturality :=
    diagram.closedDenotation.candidateVertical_naturality
  rawCandidateVertical_id :=
    diagram.rawDenotation.candidateVertical_id
  closedCandidateVertical_id :=
    diagram.closedDenotation.candidateVertical_id
  rawCandidateVertical_comp :=
    diagram.rawDenotation.candidateVertical_comp
  closedCandidateVertical_comp :=
    diagram.closedDenotation.candidateVertical_comp
  closedCorrectedVertical_id :=
    diagram.closedCorrectedVertical_id
  closedCorrectedVertical_comp :=
    diagram.closedCorrectedVertical_comp
  packet_pasting := diagram.packet_pasting

end PacketInterchangePseudonatural

end VerificationKernel.Mechanics.Indexed

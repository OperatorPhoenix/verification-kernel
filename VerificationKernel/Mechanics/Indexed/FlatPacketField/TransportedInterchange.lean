import VerificationKernel.Mechanics.Indexed.FlatPacketField.FixedPacketDenotation

/-!
# Flat packet field: transported interchange candidates

Transported diagram of exact finite-clopen interchange candidates
(`TransportedInterchangeCandidate`) linking literal FCI data, fixed-doctrine
packet denotations, named mate components, and five-edge packet pasting.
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

set_option linter.unusedVariables false in
/-- A transported diagram of already formed, exact finite-clopen
interchange candidates.

The `candidate` and `exact` fields retain the literal F3
`FiniteClopenInterchangeCandidate` and its `ExactInterchange` at every raw
candidate object.  The `complete` field adds the separately supplied F3
attachment diagrams, and `complete_cellwise` identifies its cellwise layer
with the canonical projection of the exact finite-clopen comparison.  Thus
the diagram cannot be populated merely by an unrelated endpoint
equivalence.

`interchange` is the objectwise raw-to-closed candidate functor.  The named
mate components and their naturality are the new Unit 7 datum.  Identity and
composition coherence are strict-representative component equations.

`rawDenotation` and `closedDenotation` are load-bearing.  Packet transport,
decoded packet arrows, and candidate transport are literal fixed-endpoint
`CompletePacketEquivalence` values with direct identity, composition, and
naturality certificates.  `horizontal_naturality` is the direct
complete-packet square for every fiber arrow.

`closedCorrectedVertical` is certified as closed candidate transport followed
by the inverse decoded candidate mate.  `packet_pasting` then states the
five-edge parameter square directly on every packet cell and attachment map.
There is no local-constancy hypothesis: the FCI, exact interchange, and
complete equivalence are allowed to vary and are related by these cartesian
squares.

This is a fixed-doctrine strict specialization.  No canonical heterogeneous
identity, composition, or strictification theorem is claimed. -/
structure TransportedInterchangeCandidate
    {P : Type uP} [Groupoid.{vP} P]
    (Raw Closed :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P)
    (rawField : FlatPacketFieldSkeleton Raw)
    (closedField : FlatPacketFieldSkeleton Closed)
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    (globalSystem :
      VerificationKernel.Mechanics.Core.DeterministicSystem.{
        uDoctrine, uGlobalState, uDoctrine} D G O)
    (localSystem :
      VerificationKernel.Mechanics.Core.DeterministicSystem.{
        uDoctrine, uLocalState, uDoctrine} D G O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (K : Type uK)
    [TopologicalSpace K]
    [CompactSpace K]
    [T2Space K]
    (B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K)
    [Finite B]
    (I : Type uI)
    [Fintype I]
    (chart : I → B)
    (globalPacket :
      CompletePacket.{
        uDoctrine, uGlobalState, uScalar, uK, uData}
        globalSystem c k B)
    (localPacket :
      CompletePacket.{
        uDoctrine, uLocalState, uScalar, max uI uK, uData}
        localSystem c k
          (FiniteClopenLocalFrame B chart))
    (globalAttachment :
      PacketAttachmentDiagram.{
        uGlobalState, uData, uGlobalAttach}
        (globalPacket.state.quotient.target.State c)
        globalPacket.pathRecovery.LiteralName
        globalPacket.pathRecovery.Disposition
        globalPacket.pathRecovery.Provenance
        globalPacket.pathRecovery.realize)
    (localAttachment :
      PacketAttachmentDiagram.{
        uLocalState, uData, uLocalAttach}
        (localPacket.state.quotient.target.State c)
        localPacket.pathRecovery.LiteralName
        localPacket.pathRecovery.Disposition
        localPacket.pathRecovery.Provenance
        localPacket.pathRecovery.realize) where
  interchange :
    (p : P) → Raw.candidate p ⥤ Closed.candidate p
  rawDenotation :
    FixedPacketFieldDenotation
      Raw rawField globalSystem c k B
      globalPacket globalAttachment
  closedDenotation :
    FixedPacketFieldDenotation
      Closed closedField localSystem c k
      (FiniteClopenLocalFrame B chart)
      localPacket localAttachment
  candidate :
    (p : P) → Raw.candidate p →
      FiniteClopenInterchangeCandidate
        globalSystem localSystem c k K B I chart
        globalPacket localPacket
  exact :
    ∀ (p : P) (x : Raw.candidate p),
      (candidate p x).ExactInterchange
  complete :
    ∀ (p : P) (_x : Raw.candidate p),
      FixedCompletePacketHorizontal
        globalSystem localSystem c k
        B (FiniteClopenLocalFrame B chart)
        globalPacket localPacket
        globalAttachment localAttachment
  complete_cellwise :
    ∀ (p : P) (x : Raw.candidate p),
      (complete p x).cellwise =
        (exact p x).toCellwisePacketEquivalence
  horizontal_naturality :
    ∀ (p : P) {x y : Raw.candidate p} (h : x ⟶ y),
      CompletePacketPastingSquare
        (rawDenotation.candidateArrow h)
        (complete p y)
        (complete p x)
        (closedDenotation.candidateArrow ((interchange p).map h))
  mateComponent :
    ∀ {source target : P} (f : source ⟶ target)
      (x : Raw.candidate source),
      ((rawField.transport f).candidateTransport ⋙
          interchange target).obj x ≅
        (interchange source ⋙
          (closedField.transport f).candidateTransport).obj x
  mate_naturality :
    ∀ {source target : P} (f : source ⟶ target)
      {x y : Raw.candidate source} (h : x ⟶ y),
      ((rawField.transport f).candidateTransport ⋙
          interchange target).map h ≫
            (mateComponent f y).hom =
        (mateComponent f x).hom ≫
          (interchange source ⋙
            (closedField.transport f).candidateTransport).map h
  mate_id :
    ∀ (p : P) (x : Raw.candidate p),
      HEq
        (mateComponent (𝟙 p) x).hom
        (𝟙 ((interchange p).obj x))
  mate_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
      (x : Raw.candidate p),
      HEq
        (mateComponent (f ≫ g) x).hom
        ((mateComponent g
              ((rawField.transport f).candidateTransport.obj x)).hom ≫
          (closedField.transport g).candidateTransport.map
            (mateComponent f x).hom)
  closedCorrectedVertical :
    ∀ {source target : P} (f : source ⟶ target)
      (x : Raw.candidate source),
      FixedCompletePacketEndomorphism
        localSystem c k
          (FiniteClopenLocalFrame B chart)
          localPacket localAttachment
  closedCorrectedVertical_id :
    ∀ (p : P) (x : Raw.candidate p),
      CompletePacketIdentityLaw
        (closedCorrectedVertical (𝟙 p) x)
  closedCorrectedVertical_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
      (x : Raw.candidate p),
      CompletePacketCompositionLaw
        closedDenotation.identity
        (closedCorrectedVertical f x)
        (closedCorrectedVertical g
          ((rawField.transport f).candidateTransport.obj x))
        (closedCorrectedVertical (f ≫ g) x)
  packet_pasting :
    ∀ {source target : P} (f : source ⟶ target)
      (x : Raw.candidate source),
      CompletePacketCorrectedPastingSquare
        (rawDenotation.candidateVertical f x)
        (complete target
          ((rawField.transport f).candidateTransport.obj x))
        (complete source x)
        (closedDenotation.candidateVertical f
          ((interchange source).obj x))
        (closedDenotation.candidateArrow
          (mateComponent f x).inv)
        closedDenotation.identity
        (closedCorrectedVertical f x)

end VerificationKernel.Mechanics.Indexed

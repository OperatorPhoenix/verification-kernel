import VerificationKernel.Mechanics.Indexed.VaryingFlatPacketFieldCoherence
import VerificationKernel.Mechanics.Packet.CompletePacketReflexivity

/-!
# Exact finite-clopen origins for varying packet interchange

The varying cartesian wrapper already proves the new Unit 7 coherence:
objectwise closure equivalences assemble pseudonaturally over every parameter
arrow.  This file retains the missing objectwise provenance.  Every closure
edge is required to come from one literal
`FiniteClopenInterchangeCandidate`, its `ExactInterchange`, and one full
`CompletePacketEquivalence` carrying the separately supplied F3 attachment
diagrams.

The source and target presentations are identified explicitly with the two
finite-clopen endpoints.  The full equivalence's cellwise layer is definitionally
the canonical projection selected by exact interchange, up to a stated
equality; the varying closure itself is then identified with that full
equivalence.  Consequently an unrelated endpoint equivalence cannot populate
the refined varying candidate.

No finite-clopen theorem is reproved here.  Exactness remains the checked F3
datum, while only cartesian pseudonaturality is delegated to the existing
varying-field wrapper.
-/

noncomputable section

open CategoryTheory

universe
  vP vCandidate vPacket
  uP uCandidate uPacket uCompleteArrow
  uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Indexed

open VerificationKernel.Mechanics.Packet

/-- A literal finite-clopen origin for one varying complete-packet closure
edge.

`K` and the chart roster live in the presentation's declared open-carrier
universe.  The two endpoint equalities are therefore literal
presentation identifications; `closure_identification` is heterogeneous only
because its type depends on those explicit endpoint equalities.
-/
structure FiniteClopenInterchangeExactOrigin
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (source target :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k)
    (closure : source.Equivalence target) where
  K : Type uOpen
  [topologicalSpaceK : TopologicalSpace K]
  [compactSpaceK : CompactSpace K]
  [t2SpaceK : T2Space K]
  B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K
  [finiteB : Finite B]
  I : Type uOpen
  [fintypeI : Fintype I]
  chart : I → B
  globalSystem :
    VerificationKernel.Mechanics.Core.DeterministicSystem.{
      uDoctrine, uState, uDoctrine} D G O
  localSystem :
    VerificationKernel.Mechanics.Core.DeterministicSystem.{
      uDoctrine, uState, uDoctrine} D G O
  globalPacket :
    CompletePacket.{
      uDoctrine, uState, uScalar, uOpen, uData}
      globalSystem c k B
  localPacket :
    CompletePacket.{
      uDoctrine, uState, uScalar, uOpen, uData}
      localSystem c k (FiniteClopenLocalFrame B chart)
  globalAttachment :
    PacketAttachmentDiagram.{uState, uData, uAttach}
      (globalPacket.state.quotient.target.State c)
      globalPacket.pathRecovery.LiteralName
      globalPacket.pathRecovery.Disposition
      globalPacket.pathRecovery.Provenance
      globalPacket.pathRecovery.realize
  localAttachment :
    PacketAttachmentDiagram.{uState, uData, uAttach}
      (localPacket.state.quotient.target.State c)
      localPacket.pathRecovery.LiteralName
      localPacket.pathRecovery.Disposition
      localPacket.pathRecovery.Provenance
      localPacket.pathRecovery.realize
  candidate :
    FiniteClopenInterchangeCandidate
      globalSystem localSystem c k K B I chart
      globalPacket localPacket
  exact : candidate.ExactInterchange
  complete :
    CompletePacketEquivalence
      globalSystem localSystem c k
      B (FiniteClopenLocalFrame B chart)
      globalPacket localPacket globalAttachment localAttachment
  complete_cellwise :
    complete.cellwise = exact.toCellwisePacketEquivalence
  source_identification :
    source =
      (CompletePacketPresentation.ofData
        globalSystem c k B globalPacket globalAttachment)
  target_identification :
    target =
      (CompletePacketPresentation.ofData
        localSystem c k (FiniteClopenLocalFrame B chart)
          localPacket localAttachment)
  closure_identification :
    HEq closure complete

/-- A varying cartesian-interchange candidate whose every objectwise closure
edge retains its literal finite-clopen exact origin.

The underlying diagram still carries all horizontal and parameter-direction
rectangles.  `exactOrigin` adds no new coherence axiom: it prevents those
rectangles from being certified by closure equivalences unrelated to the
already checked finite-clopen construction.
-/
structure VaryingExactInterchangeCandidate
    {P : Type uP} [Groupoid.{vP} P]
    (Raw Closed :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P)
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (rawField :
      FlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) Raw c k)
    (closedField :
      FlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) Closed c k) where
  varying :
    VaryingTransportedInterchangeCandidate
      Raw Closed c k rawField.raw closedField.raw
  exactOrigin :
    ∀ (p : P) (x : Raw.candidate p),
      FiniteClopenInterchangeExactOrigin.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        c k
        (rawField.denotation.presentation p
          ((Raw.asPacket p).obj x))
        (closedField.denotation.presentation p
          ((Closed.asPacket p).obj ((varying.interchange p).obj x)))
        (varying.closure p x)

namespace VaryingExactInterchangeCandidate

variable
    {P : Type uP} [Groupoid.{vP} P]
    {Raw Closed :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P}
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {rawField :
      FlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) Raw c k}
    {closedField :
      FlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) Closed c k}

/-- Constructor from the already checked varying cartesian diagram and a
literal exact-origin witness at every object. -/
def ofExactOrigins
    (varying :
      VaryingTransportedInterchangeCandidate
        Raw Closed c k rawField.raw closedField.raw)
    (exactOrigin :
      ∀ (p : P) (x : Raw.candidate p),
        FiniteClopenInterchangeExactOrigin.{
          uDoctrine, uState, uScalar, uOpen, uData, uAttach}
          c k
          (rawField.denotation.presentation p
            ((Raw.asPacket p).obj x))
          (closedField.denotation.presentation p
            ((Closed.asPacket p).obj ((varying.interchange p).obj x)))
          (varying.closure p x)) :
    VaryingExactInterchangeCandidate.{
      vP, vCandidate, vPacket,
      uP, uCandidate, uPacket, uCompleteArrow,
      uDoctrine, uState, uScalar, uOpen, uData, uAttach}
      Raw Closed c k rawField closedField where
  varying := varying
  exactOrigin := exactOrigin

/-- The retained full attachment-bearing equivalence at one varying
candidate object. -/
def complete_exactOrigin
    (diagram :
      VaryingExactInterchangeCandidate.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        Raw Closed c k rawField closedField)
    (p : P) (x : Raw.candidate p) :=
  (diagram.exactOrigin p x).complete

/-- The full retained equivalence has exactly the cellwise comparison
selected by the same finite-clopen exact interchange. -/
theorem complete_exactOrigin_cellwise
    (diagram :
      VaryingExactInterchangeCandidate.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        Raw Closed c k rawField closedField)
    (p : P) (x : Raw.candidate p) :
    let origin := diagram.exactOrigin p x
    letI : TopologicalSpace origin.K := origin.topologicalSpaceK
    letI : CompactSpace origin.K := origin.compactSpaceK
    letI : T2Space origin.K := origin.t2SpaceK
    letI : Finite origin.B := origin.finiteB
    letI : Fintype origin.I := origin.fintypeI
    origin.complete.cellwise =
      origin.exact.toCellwisePacketEquivalence := by
  dsimp only
  exact (diagram.exactOrigin p x).complete_cellwise

end VaryingExactInterchangeCandidate

/-- Reserved Unit 7 cartesian pseudonaturality theorem.

Both endpoint fields carry the full semantic triangle and pentagon data, and
the refined candidate carries a literal exact finite-clopen origin for every
closure edge.  Only the cartesian mate/rectangle assembly is delegated to the
existing coherent-field wrapper.
-/
noncomputable def packetInterchange_pseudonatural
    {P : Type uP} [Groupoid.{vP} P]
    {Raw Closed :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P}
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (rawField :
      FlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) Raw c k)
    (closedField :
      FlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) Closed c k)
    (diagram :
      VaryingExactInterchangeCandidate.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        Raw Closed c k rawField closedField) :
    VaryingPacketInterchangePseudonatural diagram.varying :=
  FlatPacketField.packetInterchange_pseudonatural
    rawField closedField diagram.varying

end VerificationKernel.Mechanics.Indexed

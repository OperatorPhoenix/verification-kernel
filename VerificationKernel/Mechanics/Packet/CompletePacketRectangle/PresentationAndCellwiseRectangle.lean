import VerificationKernel.Mechanics.Packet.CompletePacketPasting

/-!
# Complete-packet rectangle: presentations and cellwise rectangle law

Bundled `CompletePacketPresentation` endpoints, varying equivalences, the
four-corner `CellwisePacketRectangleLaw`, and `CompletePacketPresentation.SeamApex`.
-/

noncomputable section

universe uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core

set_option linter.checkUnivs false in
/-- One fully typed endpoint for varying complete-packet transport.

The doctrine, grammar, selected color, and scalar semiring remain fixed
outside the bundle.  The deterministic system, operational-open carrier,
packet, and literal F3 attachment diagram may vary from endpoint to endpoint.
-/
structure CompletePacketPresentation
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k] where
  system :
    DeterministicSystem.{uDoctrine, uState, uDoctrine} D G O
  Open : Type uOpen
  openDistribLattice : DistribLattice Open
  openBoundedOrder : BoundedOrder Open
  packet :
    letI := openDistribLattice
    letI := openBoundedOrder
    CompletePacket.{uDoctrine, uState, uScalar, uOpen, uData}
      system c k Open
  attachment :
    PacketAttachmentDiagram.{uState, uData, uAttach}
      (packet.state.quotient.target.State c)
      packet.pathRecovery.LiteralName
      packet.pathRecovery.Disposition
      packet.pathRecovery.Provenance
      packet.pathRecovery.realize

instance CompletePacketPresentation.instDistribLattice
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
    DistribLattice presentation.Open :=
  presentation.openDistribLattice

instance CompletePacketPresentation.instBoundedOrder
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
    BoundedOrder presentation.Open :=
  presentation.openBoundedOrder

/-- Actual complete-packet equivalences between two bundled presentations.

This is only a typed abbreviation.  It does not add identity or composition
to the heterogeneous family of complete-packet equivalences.
-/
abbrev CompletePacketPresentation.Equivalence
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (source target :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k) : Type _ :=
  letI := source.openDistribLattice
  letI := source.openBoundedOrder
  letI := target.openDistribLattice
  letI := target.openBoundedOrder
  CompletePacketEquivalence
    source.system target.system c k source.Open target.Open
    source.packet target.packet source.attachment target.attachment

variable
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {A B C D' :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}

/-- Direct agreement of the two routes around a genuinely varying
four-corner diagram on every primitive complete-packet cell map.

The boundary is

```text
A --top--> B
|           |
left       right
|           |
v           v
C --bottom->D
```

Covariant cells compose in boundary order.  Algebra, module, and operational
open cells pull back and therefore compose in the reverse order.  Histories
are dependent on both the transported path and state, so their comparison is
an `HEq`.
-/
structure CellwisePacketRectangleLaw
    (top : A.Equivalence B)
    (right : B.Equivalence D')
    (left : A.Equivalence C)
    (bottom : C.Equivalence D') : Prop where
  rawState :
    top.cellwise.rawState.trans right.cellwise.rawState =
      left.cellwise.rawState.trans bottom.cellwise.rawState
  state :
    top.cellwise.state.trans right.cellwise.state =
      left.cellwise.state.trans bottom.cellwise.state
  currentValues :
    top.cellwise.currentValues.trans right.cellwise.currentValues =
      left.cellwise.currentValues.trans bottom.cellwise.currentValues
  behavioral :
    right.cellwise.behavioral.trans top.cellwise.behavioral =
      bottom.cellwise.behavioral.trans left.cellwise.behavioral
  formula :
    right.cellwise.formula.trans top.cellwise.formula =
      bottom.cellwise.formula.trans left.cellwise.formula
  base :
    right.cellwise.base.trans top.cellwise.base =
      bottom.cellwise.base.trans left.cellwise.base
  behavioralMarks :
    top.cellwise.behavioralMarks.trans
        right.cellwise.behavioralMarks =
      left.cellwise.behavioralMarks.trans
        bottom.cellwise.behavioralMarks
  formulaMarks :
    top.cellwise.formulaMarks.trans right.cellwise.formulaMarks =
      left.cellwise.formulaMarks.trans bottom.cellwise.formulaMarks
  baseMarks :
    top.cellwise.baseMarks.trans right.cellwise.baseMarks =
      left.cellwise.baseMarks.trans bottom.cellwise.baseMarks
  observation :
    right.cellwise.observation.trans top.cellwise.observation =
      bottom.cellwise.observation.trans left.cellwise.observation
  selected :
    right.cellwise.selected.trans top.cellwise.selected =
      bottom.cellwise.selected.trans left.cellwise.selected
  future :
    right.cellwise.future.trans top.cellwise.future =
      bottom.cellwise.future.trans left.cellwise.future
  seeds :
    top.cellwise.seeds.trans right.cellwise.seeds =
      left.cellwise.seeds.trans bottom.cellwise.seeds
  actions :
    top.cellwise.actions.trans right.cellwise.actions =
      left.cellwise.actions.trans bottom.cellwise.actions
  operationalOpens :
    right.cellwise.operationalOpens.trans
        top.cellwise.operationalOpens =
      bottom.cellwise.operationalOpens.trans
        left.cellwise.operationalOpens
  outcomeStrata :
    top.cellwise.outcomeStrata.trans right.cellwise.outcomeStrata =
      left.cellwise.outcomeStrata.trans bottom.cellwise.outcomeStrata
  observationState :
    top.cellwise.observationState.toEquiv.trans
        right.cellwise.observationState.toEquiv =
      left.cellwise.observationState.toEquiv.trans
        bottom.cellwise.observationState.toEquiv
  observationBasics :
    top.cellwise.observationBasics.trans
        right.cellwise.observationBasics =
      left.cellwise.observationBasics.trans
        bottom.cellwise.observationBasics
  literalPaths :
    top.cellwise.literalPaths.trans right.cellwise.literalPaths =
      left.cellwise.literalPaths.trans bottom.cellwise.literalPaths
  dispositions :
    top.cellwise.dispositions.trans right.cellwise.dispositions =
      left.cellwise.dispositions.trans bottom.cellwise.dispositions
  histories :
    ∀ (p : A.packet.pathRecovery.LiteralName)
      (y : A.packet.state.quotient.target.State c),
      HEq
        ((top.cellwise.histories p y).trans
          (right.cellwise.histories
            (top.cellwise.literalPaths p)
            (top.cellwise.state y)))
        ((left.cellwise.histories p y).trans
          (bottom.cellwise.histories
            (left.cellwise.literalPaths p)
            (left.cellwise.state y)))
  provenances :
    top.cellwise.provenances.trans right.cellwise.provenances =
      left.cellwise.provenances.trans bottom.cellwise.provenances
  recoveries :
    top.cellwise.recoveries.trans right.cellwise.recoveries =
      left.cellwise.recoveries.trans bottom.cellwise.recoveries

/-- The actual provenance-apex type retained by one presentation's
support-birth attachment. -/
abbrev CompletePacketPresentation.SeamApex
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (presentation :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k) :=
  VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
    uAttach, uAttach, uAttach, uAttach,
    uAttach, uAttach, uAttach, uAttach}
    presentation.attachment.seam.comparison

end VerificationKernel.Mechanics.Packet

import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence

/-!
# Complete-packet pasting: cellwise pasting laws

Endpoint abbreviations (`RawPacketEndomorphism`, `ClosedPacketEndomorphism`,
`RawClosedPacketEquivalence`) and the four- and five-edge cellwise route
agreement laws (`CellwisePastingLaw`, `CellwiseCorrectedPastingLaw`).
-/

noncomputable section

universe uDoctrine uRawState uClosedState uScalar uRawOpen uClosedOpen uData uRawAttach uClosedAttach

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core

variable
  {D : OutcomeDoctrine.{uDoctrine}} {G : GeneratorRoster D} {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
  {rawSystem : DeterministicSystem.{uDoctrine, uRawState, uDoctrine} D G O}
  {closedSystem : DeterministicSystem.{uDoctrine, uClosedState, uDoctrine} D G O}
  {c : D.Color} {k : Type uScalar} [CommSemiring k]
  {RawOpen : Type uRawOpen} [DistribLattice RawOpen] [BoundedOrder RawOpen]
  {ClosedOpen : Type uClosedOpen} [DistribLattice ClosedOpen] [BoundedOrder ClosedOpen]
  {rawPacket : CompletePacket.{uDoctrine, uRawState, uScalar, uRawOpen, uData} rawSystem c k RawOpen}
  {closedPacket : CompletePacket.{uDoctrine, uClosedState, uScalar, uClosedOpen, uData} closedSystem c k ClosedOpen}
  {rawAttachment : PacketAttachmentDiagram.{uRawState, uData, uRawAttach}
    (rawPacket.state.quotient.target.State c) rawPacket.pathRecovery.LiteralName
    rawPacket.pathRecovery.Disposition rawPacket.pathRecovery.Provenance rawPacket.pathRecovery.realize}
  {closedAttachment : PacketAttachmentDiagram.{uClosedState, uData, uClosedAttach}
    (closedPacket.state.quotient.target.State c) closedPacket.pathRecovery.LiteralName
    closedPacket.pathRecovery.Disposition closedPacket.pathRecovery.Provenance closedPacket.pathRecovery.realize}

abbrev RawPacketEndomorphism :=
  CompletePacketEquivalence
    rawSystem rawSystem c k RawOpen RawOpen
    rawPacket rawPacket rawAttachment rawAttachment

abbrev ClosedPacketEndomorphism :=
  CompletePacketEquivalence
    closedSystem closedSystem c k ClosedOpen ClosedOpen
    closedPacket closedPacket closedAttachment closedAttachment

abbrev RawClosedPacketEquivalence :=
  CompletePacketEquivalence
    rawSystem closedSystem c k RawOpen ClosedOpen
    rawPacket closedPacket rawAttachment closedAttachment

/-! ## Primitive complete-packet cells -/

/-- Direct agreement of the two four-edge routes on every primitive
complete-packet cell map.

Covariant cells are composed in boundary order.  Function-algebra,
future-module, and open-frame cells have the opposite variance and are
therefore composed in reverse order.  The history family is dependent on
the transported path and state, so its route equation is stated with
`HEq`. -/
structure CellwisePastingLaw
    (rawVertical :
      CompletePacketEquivalence
        rawSystem rawSystem c k RawOpen RawOpen
        rawPacket rawPacket rawAttachment rawAttachment)
    (closureTarget :
      CompletePacketEquivalence
        rawSystem closedSystem c k RawOpen ClosedOpen
        rawPacket closedPacket rawAttachment closedAttachment)
    (closureSource :
      CompletePacketEquivalence
        rawSystem closedSystem c k RawOpen ClosedOpen
        rawPacket closedPacket rawAttachment closedAttachment)
    (closedVertical :
      CompletePacketEquivalence
        closedSystem closedSystem c k ClosedOpen ClosedOpen
        closedPacket closedPacket closedAttachment closedAttachment) : Prop where
  rawState :
    rawVertical.cellwise.rawState.trans
        closureTarget.cellwise.rawState =
      closureSource.cellwise.rawState.trans
        closedVertical.cellwise.rawState
  state :
    rawVertical.cellwise.state.trans
        closureTarget.cellwise.state =
      closureSource.cellwise.state.trans
        closedVertical.cellwise.state
  currentValues :
    rawVertical.cellwise.currentValues.trans
        closureTarget.cellwise.currentValues =
      closureSource.cellwise.currentValues.trans
        closedVertical.cellwise.currentValues
  behavioral :
    closureTarget.cellwise.behavioral.trans
        rawVertical.cellwise.behavioral =
      closedVertical.cellwise.behavioral.trans
        closureSource.cellwise.behavioral
  formula :
    closureTarget.cellwise.formula.trans
        rawVertical.cellwise.formula =
      closedVertical.cellwise.formula.trans
        closureSource.cellwise.formula
  base :
    closureTarget.cellwise.base.trans
        rawVertical.cellwise.base =
      closedVertical.cellwise.base.trans
        closureSource.cellwise.base
  behavioralMarks :
    rawVertical.cellwise.behavioralMarks.trans
        closureTarget.cellwise.behavioralMarks =
      closureSource.cellwise.behavioralMarks.trans
        closedVertical.cellwise.behavioralMarks
  formulaMarks :
    rawVertical.cellwise.formulaMarks.trans
        closureTarget.cellwise.formulaMarks =
      closureSource.cellwise.formulaMarks.trans
        closedVertical.cellwise.formulaMarks
  baseMarks :
    rawVertical.cellwise.baseMarks.trans
        closureTarget.cellwise.baseMarks =
      closureSource.cellwise.baseMarks.trans
        closedVertical.cellwise.baseMarks
  observation :
    closureTarget.cellwise.observation.trans
        rawVertical.cellwise.observation =
      closedVertical.cellwise.observation.trans
        closureSource.cellwise.observation
  selected :
    closureTarget.cellwise.selected.trans
        rawVertical.cellwise.selected =
      closedVertical.cellwise.selected.trans
        closureSource.cellwise.selected
  future :
    closureTarget.cellwise.future.trans
        rawVertical.cellwise.future =
      closedVertical.cellwise.future.trans
        closureSource.cellwise.future
  seeds :
    rawVertical.cellwise.seeds.trans
        closureTarget.cellwise.seeds =
      closureSource.cellwise.seeds.trans
        closedVertical.cellwise.seeds
  actions :
    rawVertical.cellwise.actions.trans
        closureTarget.cellwise.actions =
      closureSource.cellwise.actions.trans
        closedVertical.cellwise.actions
  operationalOpens :
    closureTarget.cellwise.operationalOpens.trans
        rawVertical.cellwise.operationalOpens =
      closedVertical.cellwise.operationalOpens.trans
        closureSource.cellwise.operationalOpens
  outcomeStrata :
    rawVertical.cellwise.outcomeStrata.trans
        closureTarget.cellwise.outcomeStrata =
      closureSource.cellwise.outcomeStrata.trans
        closedVertical.cellwise.outcomeStrata
  observationState :
    rawVertical.cellwise.observationState.toEquiv.trans
        closureTarget.cellwise.observationState.toEquiv =
      closureSource.cellwise.observationState.toEquiv.trans
        closedVertical.cellwise.observationState.toEquiv
  observationBasics :
    rawVertical.cellwise.observationBasics.trans
        closureTarget.cellwise.observationBasics =
      closureSource.cellwise.observationBasics.trans
        closedVertical.cellwise.observationBasics
  literalPaths :
    rawVertical.cellwise.literalPaths.trans
        closureTarget.cellwise.literalPaths =
      closureSource.cellwise.literalPaths.trans
        closedVertical.cellwise.literalPaths
  dispositions :
    rawVertical.cellwise.dispositions.trans
        closureTarget.cellwise.dispositions =
      closureSource.cellwise.dispositions.trans
        closedVertical.cellwise.dispositions
  histories :
    ∀ (p : rawPacket.pathRecovery.LiteralName)
      (y : rawPacket.state.quotient.target.State c),
      HEq
        ((rawVertical.cellwise.histories p y).trans
          (closureTarget.cellwise.histories
            (rawVertical.cellwise.literalPaths p)
            (rawVertical.cellwise.state y)))
        ((closureSource.cellwise.histories p y).trans
          (closedVertical.cellwise.histories
            (closureSource.cellwise.literalPaths p)
            (closureSource.cellwise.state y)))
  provenances :
    rawVertical.cellwise.provenances.trans
        closureTarget.cellwise.provenances =
      closureSource.cellwise.provenances.trans
        closedVertical.cellwise.provenances
  recoveries :
    rawVertical.cellwise.recoveries.trans
        closureTarget.cellwise.recoveries =
      closureSource.cellwise.recoveries.trans
        closedVertical.cellwise.recoveries

/-- The same primitive-cell route law with one explicit closed-packet
correction on the lower-right route. -/
structure CellwiseCorrectedPastingLaw
    (rawVertical :
      CompletePacketEquivalence
        rawSystem rawSystem c k RawOpen RawOpen
        rawPacket rawPacket rawAttachment rawAttachment)
    (closureTarget :
      CompletePacketEquivalence
        rawSystem closedSystem c k RawOpen ClosedOpen
        rawPacket closedPacket rawAttachment closedAttachment)
    (closureSource :
      CompletePacketEquivalence
        rawSystem closedSystem c k RawOpen ClosedOpen
        rawPacket closedPacket rawAttachment closedAttachment)
    (closedVertical candidateCorrection :
      CompletePacketEquivalence
        closedSystem closedSystem c k ClosedOpen ClosedOpen
        closedPacket closedPacket closedAttachment closedAttachment) : Prop where
  rawState :
    rawVertical.cellwise.rawState.trans
        closureTarget.cellwise.rawState =
      (closureSource.cellwise.rawState.trans
        closedVertical.cellwise.rawState).trans
          candidateCorrection.cellwise.rawState
  state :
    rawVertical.cellwise.state.trans
        closureTarget.cellwise.state =
      (closureSource.cellwise.state.trans
        closedVertical.cellwise.state).trans
          candidateCorrection.cellwise.state
  currentValues :
    rawVertical.cellwise.currentValues.trans
        closureTarget.cellwise.currentValues =
      (closureSource.cellwise.currentValues.trans
        closedVertical.cellwise.currentValues).trans
          candidateCorrection.cellwise.currentValues
  behavioral :
    closureTarget.cellwise.behavioral.trans
        rawVertical.cellwise.behavioral =
      (candidateCorrection.cellwise.behavioral.trans
        closedVertical.cellwise.behavioral).trans
          closureSource.cellwise.behavioral
  formula :
    closureTarget.cellwise.formula.trans
        rawVertical.cellwise.formula =
      (candidateCorrection.cellwise.formula.trans
        closedVertical.cellwise.formula).trans
          closureSource.cellwise.formula
  base :
    closureTarget.cellwise.base.trans
        rawVertical.cellwise.base =
      (candidateCorrection.cellwise.base.trans
        closedVertical.cellwise.base).trans
          closureSource.cellwise.base
  behavioralMarks :
    rawVertical.cellwise.behavioralMarks.trans
        closureTarget.cellwise.behavioralMarks =
      (closureSource.cellwise.behavioralMarks.trans
        closedVertical.cellwise.behavioralMarks).trans
          candidateCorrection.cellwise.behavioralMarks
  formulaMarks :
    rawVertical.cellwise.formulaMarks.trans
        closureTarget.cellwise.formulaMarks =
      (closureSource.cellwise.formulaMarks.trans
        closedVertical.cellwise.formulaMarks).trans
          candidateCorrection.cellwise.formulaMarks
  baseMarks :
    rawVertical.cellwise.baseMarks.trans
        closureTarget.cellwise.baseMarks =
      (closureSource.cellwise.baseMarks.trans
        closedVertical.cellwise.baseMarks).trans
          candidateCorrection.cellwise.baseMarks
  observation :
    closureTarget.cellwise.observation.trans
        rawVertical.cellwise.observation =
      (candidateCorrection.cellwise.observation.trans
        closedVertical.cellwise.observation).trans
          closureSource.cellwise.observation
  selected :
    closureTarget.cellwise.selected.trans
        rawVertical.cellwise.selected =
      (candidateCorrection.cellwise.selected.trans
        closedVertical.cellwise.selected).trans
          closureSource.cellwise.selected
  future :
    closureTarget.cellwise.future.trans
        rawVertical.cellwise.future =
      (candidateCorrection.cellwise.future.trans
        closedVertical.cellwise.future).trans
          closureSource.cellwise.future
  seeds :
    rawVertical.cellwise.seeds.trans
        closureTarget.cellwise.seeds =
      (closureSource.cellwise.seeds.trans
        closedVertical.cellwise.seeds).trans
          candidateCorrection.cellwise.seeds
  actions :
    rawVertical.cellwise.actions.trans
        closureTarget.cellwise.actions =
      (closureSource.cellwise.actions.trans
        closedVertical.cellwise.actions).trans
          candidateCorrection.cellwise.actions
  operationalOpens :
    closureTarget.cellwise.operationalOpens.trans
        rawVertical.cellwise.operationalOpens =
      (candidateCorrection.cellwise.operationalOpens.trans
        closedVertical.cellwise.operationalOpens).trans
          closureSource.cellwise.operationalOpens
  outcomeStrata :
    rawVertical.cellwise.outcomeStrata.trans
        closureTarget.cellwise.outcomeStrata =
      (closureSource.cellwise.outcomeStrata.trans
        closedVertical.cellwise.outcomeStrata).trans
          candidateCorrection.cellwise.outcomeStrata
  observationState :
    rawVertical.cellwise.observationState.toEquiv.trans
        closureTarget.cellwise.observationState.toEquiv =
      (closureSource.cellwise.observationState.toEquiv.trans
        closedVertical.cellwise.observationState.toEquiv).trans
          candidateCorrection.cellwise.observationState.toEquiv
  observationBasics :
    rawVertical.cellwise.observationBasics.trans
        closureTarget.cellwise.observationBasics =
      (closureSource.cellwise.observationBasics.trans
        closedVertical.cellwise.observationBasics).trans
          candidateCorrection.cellwise.observationBasics
  literalPaths :
    rawVertical.cellwise.literalPaths.trans
        closureTarget.cellwise.literalPaths =
      (closureSource.cellwise.literalPaths.trans
        closedVertical.cellwise.literalPaths).trans
          candidateCorrection.cellwise.literalPaths
  dispositions :
    rawVertical.cellwise.dispositions.trans
        closureTarget.cellwise.dispositions =
      (closureSource.cellwise.dispositions.trans
        closedVertical.cellwise.dispositions).trans
          candidateCorrection.cellwise.dispositions
  histories :
    ∀ (p : rawPacket.pathRecovery.LiteralName)
      (y : rawPacket.state.quotient.target.State c),
      HEq
        ((rawVertical.cellwise.histories p y).trans
          (closureTarget.cellwise.histories
            (rawVertical.cellwise.literalPaths p)
            (rawVertical.cellwise.state y)))
        (((closureSource.cellwise.histories p y).trans
          (closedVertical.cellwise.histories
            (closureSource.cellwise.literalPaths p)
            (closureSource.cellwise.state y))).trans
          (candidateCorrection.cellwise.histories
            (closedVertical.cellwise.literalPaths
              (closureSource.cellwise.literalPaths p))
            (closedVertical.cellwise.state
              (closureSource.cellwise.state y))))
  provenances :
    rawVertical.cellwise.provenances.trans
        closureTarget.cellwise.provenances =
      (closureSource.cellwise.provenances.trans
        closedVertical.cellwise.provenances).trans
          candidateCorrection.cellwise.provenances
  recoveries :
    rawVertical.cellwise.recoveries.trans
        closureTarget.cellwise.recoveries =
      (closureSource.cellwise.recoveries.trans
        closedVertical.cellwise.recoveries).trans
          candidateCorrection.cellwise.recoveries

end VerificationKernel.Mechanics.Packet

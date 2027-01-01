import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.CarrierAndReceiptEquivalence
import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.SeamEquivalence

/-!
# Complete-packet equivalence: diagram and cellwise equivalences

Full comparison of attachment diagrams (`PacketAttachmentDiagramEquivalence`)
and variance-typed comparison of all primitive packet cells
(`CellwisePacketEquivalence`).
-/

noncomputable section

universe
  uDoctrine uState₁ uState₂ uScalar uOpen₁ uOpen₂ uData
  uAttach₁ uAttach₂
  uGlobalState uLocalState uI uK

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

/-- Full comparison of attachment diagrams.

The first field preserves the packet-facing presentation.  The next three
fields independently preserve the literal carrier/thread, receipt-graph,
and seam-formation packages.  The remaining equations state that the
faithful presentation maps themselves commute. -/
structure PacketAttachmentDiagramEquivalence
    {Y₁ : Type uState₁}
    {Y₂ : Type uState₂}
    {LiteralPath₁ LiteralPath₂ : Type uData}
    {Disposition₁ Disposition₂ : Type uData}
    {Provenance₁ Provenance₂ : Type uData}
    {realize₁ :
      LiteralPath₁ → Y₁ → PathOutcome Y₁ Disposition₁}
    {realize₂ :
      LiteralPath₂ → Y₂ → PathOutcome Y₂ Disposition₂}
    (A₁ :
      PacketAttachmentDiagram.{
        uState₁, uData, uAttach₁}
        Y₁ LiteralPath₁ Disposition₁ Provenance₁ realize₁)
    (A₂ :
      PacketAttachmentDiagram.{
        uState₂, uData, uAttach₂}
        Y₂ LiteralPath₂ Disposition₂ Provenance₂ realize₂)
    (state : Y₁ ≃ Y₂)
    (literalPath : LiteralPath₁ ≃ LiteralPath₂)
    (disposition : Disposition₁ ≃ Disposition₂)
    (provenance : Provenance₁ ≃ Provenance₂) where
  shadow :
    PacketAttachmentShadowEquivalence
      A₁.shadow A₂.shadow state literalPath disposition provenance
  carrier :
    CarrierChangingAttachmentEquivalence
      A₁.carrier A₂.carrier state
  receiptGraph :
    PacketReceiptAttachmentEquivalence
      A₁.receiptGraph A₂.receiptGraph
      state literalPath disposition provenance
  seam :
    SupportBirthAttachmentEquivalence
      A₁.seam A₂.seam state disposition
  selected_external :
    ∀ q,
      shadow.externalCarriers (A₁.selectedExternal q) =
        A₂.selectedExternal (carrier.oldQuotients q)
  selected_incidence :
    ∀ q,
      shadow.incidences (A₁.selectedIncidences q) =
        A₂.selectedIncidences (carrier.selectedApices q)
  thread_direct_incidence :
    ∀ q,
      shadow.incidences (A₁.threadDirectIncidences q) =
        A₂.threadDirectIncidences (carrier.threadDirectApices q)
  thread_direct_state_incidence :
    ∀ q,
      state
          (A₁.shadow.incidenceState
            (A₁.threadDirectIncidences q)) =
        A₂.shadow.incidenceState
          (A₂.threadDirectIncidences
            (carrier.threadDirectApices q))
  thread_pullback_incidence :
    ∀ q,
      shadow.incidences (A₁.threadPullbackIncidence q) =
        A₂.threadPullbackIncidence
          (carrier.threadPullbackApices q)
  thread_pullback_state_incidence :
    ∀ q,
      state
          (A₁.shadow.incidenceState
            (A₁.threadPullbackIncidence q)) =
        A₂.shadow.incidenceState
          (A₂.threadPullbackIncidence
            (carrier.threadPullbackApices q))
  graph_witness :
    ∀ w,
      shadow.witnesses (A₁.graphWitnesses w) =
        A₂.graphWitnesses (receiptGraph.witnesses w)
  graph_source_incidence :
    ∀ source,
      shadow.incidences (A₁.graphSourceIncidence source) =
        A₂.graphSourceIncidence
          (receiptGraph.sourceCarriers source)
  graph_source_state_incidence :
    ∀ source,
      state
          (A₁.shadow.incidenceState
            (A₁.graphSourceIncidence source)) =
        A₂.shadow.incidenceState
          (A₂.graphSourceIncidence
            (receiptGraph.sourceCarriers source))
  graph_path :
    ∀ w,
      literalPath
          (A₁.shadow.witnessPath (A₁.graphWitnesses w)) =
        A₂.shadow.witnessPath
          (A₂.graphWitnesses (receiptGraph.witnesses w))
  graph_outcome :
    ∀ w,
      (A₁.shadow.witnessOutcome
          (A₁.graphWitnesses w)).mapAcross
            state disposition =
        A₂.shadow.witnessOutcome
          (A₂.graphWitnesses (receiptGraph.witnesses w))
  graph_provenance :
    ∀ w,
      provenance
          (A₁.shadow.witnessProvenance
            (A₁.graphWitnesses w)) =
        A₂.shadow.witnessProvenance
          (A₂.graphWitnesses (receiptGraph.witnesses w))
  graph_receipt :
    ∀ w,
      receiptGraph.receipts w
          (A₁.graphReceipts w
            (A₁.shadow.receipt (A₁.graphWitnesses w))) =
        A₂.graphReceipts (receiptGraph.witnesses w)
          (A₂.shadow.receipt
            (A₂.graphWitnesses (receiptGraph.witnesses w)))
  seamPresentation :
    SeamFormationPresentationEquivalence
      A₁.shadow A₂.shadow state literalPath disposition provenance
      shadow A₁.seam A₂.seam seam
      A₁.seamPresentation A₂.seamPresentation

/-! ## Mixed-variance cellwise equivalence -/

/-- Cellwise equivalences between two complete-packet endpoints.

The doctrine, grammar, selected color, and scalar semiring are fixed.  The
underlying deterministic systems and operational-open carriers may differ.
This record asserts no square between its fields.

Variance is load-bearing:

* raw state, realized state, values, marks, seeds, actions, outcome labels,
  observation labels, paths, dispositions, histories, provenance, and
  recoveries point from endpoint 1 to endpoint 2;
* algebra flags, module flags, and operational opens point from endpoint 2
  back to endpoint 1.

The observation-homeomorphism component is kept separate from the realized
state equivalence.  Their agreement is a full-packet cross-law below, not a
cellwise definitional identification. -/
structure CellwisePacketEquivalence
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    (X₁ :
      DeterministicSystem.{uDoctrine, uState₁, uDoctrine} D G O)
    (X₂ :
      DeterministicSystem.{uDoctrine, uState₂, uDoctrine} D G O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (Open₁ : Type uOpen₁)
    [DistribLattice Open₁]
    [BoundedOrder Open₁]
    (Open₂ : Type uOpen₂)
    [DistribLattice Open₂]
    [BoundedOrder Open₂]
    (P₁ :
      CompletePacket.{uDoctrine, uState₁, uScalar, uOpen₁, uData}
        X₁ c k Open₁)
    (P₂ :
      CompletePacket.{uDoctrine, uState₂, uScalar, uOpen₂, uData}
        X₂ c k Open₂) where
  rawState : X₁.State c ≃ X₂.State c
  state :
    P₁.state.quotient.target.State c ≃
      P₂.state.quotient.target.State c
  currentValues :
    P₁.currentOutput.Value ≃ P₂.currentOutput.Value
  behavioral :
    P₂.algebra.behavioral ≃ₐ[k] P₁.algebra.behavioral
  formula :
    P₂.algebra.formula ≃ₐ[k] P₁.algebra.formula
  base :
    P₂.algebra.base ≃ₐ[k] P₁.algebra.base
  behavioralMarks :
    P₁.algebra.BehavioralMark ≃ P₂.algebra.BehavioralMark
  formulaMarks :
    P₁.algebra.FormulaMark ≃ P₂.algebra.FormulaMark
  baseMarks :
    P₁.algebra.BaseMark ≃ P₂.algebra.BaseMark
  observation :
    P₂.moduleCell.observation ≃ₗ[k] P₁.moduleCell.observation
  selected :
    P₂.moduleCell.selected ≃ₗ[k] P₁.moduleCell.selected
  future :
    P₂.moduleCell.future ≃ₗ[k] P₁.moduleCell.future
  behavioral_pullback :
    ∀ (f : P₂.algebra.behavioral)
      (y : P₁.state.quotient.target.State c),
      (behavioral f).1 y = f.1 (state y)
  formula_pullback :
    ∀ (f : P₂.algebra.formula)
      (y : P₁.state.quotient.target.State c),
      (formula f).1 y = f.1 (state y)
  base_pullback :
    ∀ (f : P₂.algebra.base)
      (y : P₁.state.quotient.target.State c),
      (base f).1 y = f.1 (state y)
  observation_pullback :
    ∀ (f : P₂.moduleCell.observation)
      (y : P₁.state.quotient.target.State c),
      (observation f).1 y = f.1 (state y)
  selected_pullback :
    ∀ (f : P₂.moduleCell.selected)
      (y : P₁.state.quotient.target.State c),
      (selected f).1 y = f.1 (state y)
  future_pullback :
    ∀ (f : P₂.moduleCell.future)
      (y : P₁.state.quotient.target.State c),
      (future f).1 y = f.1 (state y)
  seeds :
    P₁.moduleCell.SeedName ≃ P₂.moduleCell.SeedName
  actions :
    P₁.moduleCell.Action ≃ P₂.moduleCell.Action
  operationalOpens : Open₂ ≃o Open₁
  operational_carrier :
    ∀ U : Open₂,
      P₁.operationalFrame.carrier (operationalOpens U) =
        state ⁻¹' P₂.operationalFrame.carrier U
  outcomeStrata :
    P₁.operationalFrame.OutcomeStratum ≃
      P₂.operationalFrame.OutcomeStratum
  observationState :
    ExplicitHomeomorph
      (P₁.state.quotient.target.State c)
      (P₂.state.quotient.target.State c)
      P₁.observationTopology.topology
      P₂.observationTopology.topology
  observation_state :
    observationState.toEquiv = state
  observationBasics :
    P₁.observationTopology.BasicObservationOpen ≃
      P₂.observationTopology.BasicObservationOpen
  literalPaths :
    P₁.pathRecovery.LiteralName ≃ P₂.pathRecovery.LiteralName
  dispositions :
    P₁.pathRecovery.Disposition ≃ P₂.pathRecovery.Disposition
  histories :
    ∀ (p : P₁.pathRecovery.LiteralName)
      (y : P₁.state.quotient.target.State c),
      P₁.pathRecovery.History p y ≃
        P₂.pathRecovery.History (literalPaths p) (state y)
  provenances :
    P₁.pathRecovery.Provenance ≃ P₂.pathRecovery.Provenance
  recoveries :
    P₁.pathRecovery.Recovery ≃ P₂.pathRecovery.Recovery

end VerificationKernel.Mechanics.Packet

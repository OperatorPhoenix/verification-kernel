import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.ShadowBoundary
import VerificationKernel.Mechanics.Transport.CarrierChangingSpan
import VerificationKernel.Mechanics.Transport.ReceiptGraph
import VerificationKernel.Mechanics.Transport.SpanCoherence
import VerificationKernel.Mechanics.Transport.SupportBirthSeam
import VerificationKernel.Mechanics.Transport.WitnessProarrow

/-!
# Complete-packet equivalence: literal F3 attachment packages

Literal F3 carrier-changing, receipt-bearing graph, and support-birth seam
packages together with their faithful packet-shadow presentations and the
bundled `PacketAttachmentDiagram`.
-/

noncomputable section

universe
  uDoctrine uState₁ uState₂ uScalar uOpen₁ uOpen₂ uData
  uAttach₁ uAttach₂
  uGlobalState uLocalState uI uK

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

/-! ## Literal F3 packages and faithful packet interpretation -/

/-- Literal carrier-changing F3 package over one packet state.

Both existing F3 objects are retained.  The selected embedding is interpreted
through its actual pullback apex and quotient legs.  The three-stage
`ThreadComparison` is interpreted through its actual direct and pullback
apices, and its `kappa` comparator commutes in packet state. -/
structure CarrierChangingAttachment
    (Y : Type uState₁) where
  OldCarrier : Type uAttach₁
  NewCarrier : Type uAttach₁
  oldSetoid : Setoid OldCarrier
  newSetoid : Setoid NewCarrier
  selected :
    VerificationKernel.Mechanics.Transport.SelectedCarrierEmbedding
      OldCarrier NewCarrier oldSetoid newSetoid
  oldState : Quotient oldSetoid → Y
  newState : Quotient newSetoid → Y
  selected_incidence :
    ∀ q : selected.Apex,
      oldState (selected.coarseLeg q) =
        newState (selected.fineLeg q)
  ThreadSource : Type uAttach₁
  ThreadTarget : Type uAttach₁
  thread :
    VerificationKernel.Mechanics.Transport.ThreadComparison
      ThreadSource ThreadTarget
  threadDirectState : thread.DirectApex → Y
  threadPullbackState : thread.PullbackApex → Y
  thread_kappa_state :
    ∀ q,
      threadPullbackState (thread.kappa q) =
        threadDirectState q

/-- Literal receipt-bearing witness graph interpreted in packet path
semantics.

The dependent receipt is not copied into an untyped payload.  It remains the
actual `RealizedGraph.receipt`, indexed by the exact
`ReceiptAlgebra.Endpoint`. -/
structure PacketReceiptAttachment
    (Y : Type uState₁)
    (LiteralPath : Type uData)
    (Disposition : Type uData)
    (Provenance : Type uData)
    (realize : LiteralPath → Y → PathOutcome Y Disposition) where
  nonlive :
    VerificationKernel.Mechanics.Transport.NonliveSignature.{
      uAttach₁, uAttach₁}
  Color : Type uAttach₁
  receiptAlgebra :
    VerificationKernel.Mechanics.Transport.ReceiptAlgebra.{
      uAttach₁, uAttach₁, uAttach₁, uAttach₁}
      nonlive Color
  Carrier : Color → Type uAttach₁
  sourceColor : Color
  targetColor : Color
  graph :
    VerificationKernel.Mechanics.Transport.RealizedGraph.{
      uAttach₁, uAttach₁, uAttach₁, uAttach₁, uAttach₁, uAttach₁}
      nonlive receiptAlgebra Carrier sourceColor targetColor
  sourceState : Carrier sourceColor → Y
  targetState : Carrier targetColor → Y
  nonliveDisposition :
    (tag : nonlive.Tag) → nonlive.Payload tag → Disposition
  witnessPath : graph.Witness → LiteralPath
  witnessProvenance : graph.Witness → Provenance
  realizes :
    ∀ w,
      realize (witnessPath w)
          (sourceState (graph.source w)) =
        match graph.result w with
        | .live target => PathOutcome.live (targetState target)
        | .nonlive tag payload =>
            PathOutcome.stopped (nonliveDisposition tag payload)

namespace PacketReceiptAttachment

variable
    {Y : Type uState₁}
    {LiteralPath : Type uData}
    {Disposition : Type uData}
    {Provenance : Type uData}
    {realize : LiteralPath → Y → PathOutcome Y Disposition}
    (R :
      PacketReceiptAttachment.{
        uState₁, uData, uAttach₁}
        Y LiteralPath Disposition Provenance realize)

/-- Packet outcome of one literal F3 graph witness. -/
def witnessOutcome
    (w : R.graph.Witness) :
    PathOutcome Y Disposition :=
  match R.graph.result w with
  | .live target => PathOutcome.live (R.targetState target)
  | .nonlive tag payload =>
      PathOutcome.stopped (R.nonliveDisposition tag payload)

/-- Exact endpoint-typed receipt of one literal witness. -/
def typedReceipt
    (w : R.graph.Witness) :
    R.receiptAlgebra.Receipt
      R.sourceColor (R.graph.endpoint w) :=
  R.graph.receipt w

/-- The receipt algebra's source identity composes on the left with every
endpoint-typed witness receipt. -/
theorem id_comp_typedReceipt
    (w : R.graph.Witness) :
    R.receiptAlgebra.comp
        (R.receiptAlgebra.id R.sourceColor)
        (R.typedReceipt w) =
      R.typedReceipt w :=
  R.receiptAlgebra.comp_id_left (R.typedReceipt w)

/-- A LIVE witness receipt composes on the right with the target identity. -/
theorem typedReceipt_comp_id
    (w : R.graph.LiveWitness) :
    R.receiptAlgebra.comp
        (R.graph.liveReceipt w)
        (R.receiptAlgebra.id R.targetColor) =
      R.graph.liveReceipt w :=
  R.receiptAlgebra.comp_id_right (R.graph.liveReceipt w)

end PacketReceiptAttachment

/-- Literal support-birth comparison together with its explicit F3 formation
state.

An absent provenance apex is stored as `SeamFormation.undefined reason`.
Nothing in this package replaces that status by an empty seam. -/
structure SupportBirthAttachment
    (Y : Type uState₁)
    (Disposition : Type uData) where
  nonlive :
    VerificationKernel.Mechanics.Transport.NonliveSignature.{
      uAttach₁, uAttach₁}
  Request : Type uAttach₁
  OldLive : Type uAttach₁
  NewLive : Type uAttach₁
  comparison :
    VerificationKernel.Mechanics.Transport.SupportBirthComparison
      nonlive Request OldLive NewLive
  requestState : Request → Y
  oldLiveState : OldLive → Y
  newLiveState : NewLive → Y
  nonliveDisposition :
    (tag : nonlive.Tag) → nonlive.Payload tag → Disposition
  Reason : Type uAttach₁
  formation :
    VerificationKernel.Mechanics.Transport.WitnessedSeamFormation.{
      uAttach₁, uAttach₁, uAttach₁, uAttach₁, uAttach₁,
      uAttach₁, uAttach₁, uAttach₁, uAttach₁}
      comparison Reason

namespace SupportBirthAttachment

variable
    {Y : Type uState₁}
    {Disposition : Type uData}
    (B :
      SupportBirthAttachment.{
        uState₁, uData, uAttach₁}
        Y Disposition)

/-- Packet-facing outcome represented by one old support endpoint. -/
def oldOutcome :
    VerificationKernel.Mechanics.Transport.TypedResult
        B.nonlive B.OldLive →
      PathOutcome Y Disposition
  | .live value => .live (B.oldLiveState value)
  | .nonlive tag payload =>
      .stopped (B.nonliveDisposition tag payload)

/-- Packet-facing outcome represented by one new support endpoint. -/
def newOutcome :
    VerificationKernel.Mechanics.Transport.TypedResult
        B.nonlive B.NewLive →
      PathOutcome Y Disposition
  | .live value => .live (B.newLiveState value)
  | .nonlive tag payload =>
      .stopped (B.nonliveDisposition tag payload)

end SupportBirthAttachment

/-- Interpretation of a formed provenance apex in the packet shadow.

Only actual change rows represent witnessed seam rows.  Their old and new
dependent provenance values are mapped into the packet provenance sort, and
the selected packet witness on that row carries the mapped new provenance. -/
structure FormedSeamShadowPresentation
    {Y : Type uState₁}
    {LiteralPath : Type uData}
    {Disposition : Type uData}
    {Provenance : Type uData}
    {realize : LiteralPath → Y → PathOutcome Y Disposition}
    (S :
      PacketAttachmentShadow.{
        uState₁, uData, uAttach₁}
        Y LiteralPath Disposition Provenance realize)
    (B :
      SupportBirthAttachment.{
        uState₁, uData, uAttach₁}
        Y Disposition)
    (A :
      VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
        uAttach₁, uAttach₁, uAttach₁, uAttach₁,
        uAttach₁, uAttach₁, uAttach₁, uAttach₁}
        B.comparison) where
  requestIncidence : B.Request → S.Incidence
  request_incidence_state :
    ∀ request,
      S.incidenceState (requestIncidence request) =
        B.requestState request
  rows :
    {row : A.Row // row ∈ A.ChangeRows} ≃ S.SeamRow
  oldProvenance :
    ∀ row : A.Row, A.OldProvenance row → Provenance
  newProvenance :
    ∀ row : A.Row, A.NewProvenance row → Provenance
  oldWitness :
    {row : A.Row // row ∈ A.ChangeRows} → S.Witness
  row_incidence :
    ∀ row,
      S.seamIncidence (rows row) =
        requestIncidence (A.key row.1)
  old_witness_incidence :
    ∀ row,
      S.witnessIncidence (oldWitness row) =
        requestIncidence (A.key row.1)
  row_old_provenance :
    ∀ row,
      S.witnessProvenance (oldWitness row) =
        oldProvenance row.1 (A.oldProvenance row.1)
  row_old_outcome :
    ∀ row,
      S.witnessOutcome (oldWitness row) =
        B.oldOutcome (A.oldProjection row.1)
  row_new_outcome :
    ∀ row,
      S.witnessOutcome (S.seamWitness (rows row)) =
        B.newOutcome (A.newProjection row.1)
  row_new_provenance :
    ∀ row,
      S.witnessProvenance (S.seamWitness (rows row)) =
        newProvenance row.1 (A.newProvenance row.1)

/-- Faithful interpretation indexed by the actual seam-formation status.

The undefined constructor retains the reason and supplies no fabricated
rows.  The formed constructor can be built only from the actual
`ProvenanceApex` stored by `WitnessedSeamFormation.formed`. -/
inductive SeamFormationPresentation
    {Y : Type uState₁}
    {LiteralPath : Type uData}
    {Disposition : Type uData}
    {Provenance : Type uData}
    {realize : LiteralPath → Y → PathOutcome Y Disposition}
    (S :
      PacketAttachmentShadow.{
        uState₁, uData, uAttach₁}
        Y LiteralPath Disposition Provenance realize)
    (B :
      SupportBirthAttachment.{
        uState₁, uData, uAttach₁}
        Y Disposition) :
    VerificationKernel.Mechanics.Transport.WitnessedSeamFormation
        B.comparison B.Reason →
      Type (max uState₁ uData (uAttach₁ + 1)) where
  | undefined
      (reason : B.Reason)
      (seamRowsEmpty : IsEmpty S.SeamRow) :
      SeamFormationPresentation S B (.undefined reason)
  | formed
      (A :
        VerificationKernel.Mechanics.Transport.SupportBirthComparison.ProvenanceApex.{
          uAttach₁, uAttach₁, uAttach₁, uAttach₁,
          uAttach₁, uAttach₁, uAttach₁, uAttach₁}
          B.comparison)
      (presentation : FormedSeamShadowPresentation S B A) :
      SeamFormationPresentation S B (.formed A)

/-- A complete attachment diagram contains literal F3 packages plus a
faithful interpretation into its packet-facing shadow.

The equivalences from actual carrier apices and actual graph witnesses make
the shadow a presentation of retained F3 objects; it cannot be supplied as a
free roster. -/
structure PacketAttachmentDiagram
    (Y : Type uState₁)
    (LiteralPath : Type uData)
    (Disposition : Type uData)
    (Provenance : Type uData)
    (realize : LiteralPath → Y → PathOutcome Y Disposition) where
  shadow :
    PacketAttachmentShadow.{
      uState₁, uData, uAttach₁}
      Y LiteralPath Disposition Provenance realize
  carrier :
    CarrierChangingAttachment.{uState₁, uAttach₁} Y
  selectedExternal :
    Quotient carrier.oldSetoid ≃ shadow.ExternalCarrier
  selectedIncidences :
    carrier.selected.Apex ≃ shadow.Incidence
  selected_external :
    ∀ q,
      selectedExternal (carrier.selected.coarseLeg q) =
        shadow.incidenceExternal (selectedIncidences q)
  selected_state :
    ∀ q,
      carrier.newState (carrier.selected.fineLeg q) =
        shadow.incidenceState (selectedIncidences q)
  threadDirectIncidences :
    carrier.thread.DirectApex ≃ shadow.Incidence
  thread_direct_incidence_state :
    ∀ q,
      shadow.incidenceState (threadDirectIncidences q) =
        carrier.threadDirectState q
  threadPullbackIncidence :
    carrier.thread.PullbackApex → shadow.Incidence
  thread_pullback_incidence_state :
    ∀ q,
      shadow.incidenceState (threadPullbackIncidence q) =
        carrier.threadPullbackState q
  thread_kappa_incidence :
    ∀ q,
      threadPullbackIncidence (carrier.thread.kappa q) =
        threadDirectIncidences q
  receiptGraph :
    PacketReceiptAttachment.{
      uState₁, uData, uAttach₁}
      Y LiteralPath Disposition Provenance realize
  graphWitnesses :
    receiptGraph.graph.Witness ≃ shadow.Witness
  graphSourceIncidence :
    receiptGraph.Carrier receiptGraph.sourceColor →
      shadow.Incidence
  graph_source_incidence_state :
    ∀ source,
      shadow.incidenceState (graphSourceIncidence source) =
        receiptGraph.sourceState source
  graph_witness_incidence :
    ∀ w,
      shadow.witnessIncidence (graphWitnesses w) =
        graphSourceIncidence (receiptGraph.graph.source w)
  graph_path :
    ∀ w,
      shadow.witnessPath (graphWitnesses w) =
        receiptGraph.witnessPath w
  graph_outcome :
    ∀ w,
      shadow.witnessOutcome (graphWitnesses w) =
        receiptGraph.witnessOutcome w
  graph_provenance :
    ∀ w,
      shadow.witnessProvenance (graphWitnesses w) =
        receiptGraph.witnessProvenance w
  graphReceipts :
    ∀ w,
      shadow.Receipt (graphWitnesses w) ≃
        receiptGraph.receiptAlgebra.Receipt
          receiptGraph.sourceColor
          (receiptGraph.graph.endpoint w)
  graph_receipt :
    ∀ w,
      graphReceipts w (shadow.receipt (graphWitnesses w)) =
        receiptGraph.typedReceipt w
  seam :
    SupportBirthAttachment.{
      uState₁, uData, uAttach₁}
      Y Disposition
  seamPresentation :
    SeamFormationPresentation shadow seam seam.formation

end VerificationKernel.Mechanics.Packet

import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence

/-!
# Carrier-changing cover proarrow

This module gives the minimal raw carrier-cover wrapper around the existing
`PacketAttachmentDiagram`.  The diagram remains the sole owner of the
selected carrier embedding, thread comparison, realized receipt graph, and
support-birth seam data.  The wrapper adds only:

* a tag preserved through the diagram's thread comparison;
* source-totality and semantic determinism of its realized graph; and
* one generic coverage ledger for every externally chosen row index.

The accessors below are definitional projections.  They expose the retained
typed objects without copying their data into a second presentation.

No ledger exhaustiveness, Cartesianity, Beck--Chevalley law, incidence or
witness lifting, admission, composition, readiness, or capstone theorem is
asserted here.  In particular, the actual realized graph is not replaced by a
thin or witness companion, and the row ledgers are not replaced by independent
Boolean receipt axes.
-/

universe uState uData uAttach uRow

namespace VerificationKernel.Mechanics.Packet

namespace CoverageLedger

/-- Every entry of a coverage ledger is recorded by at least one of its rows.

This is only the generic predicate.  A carrier-changing cover proarrow carries
row-indexed ledgers but does not assume this predicate for any of them. -/
def Exhaustive
    (ledger : CoverageLedger.{uAttach}) : Prop :=
  ∀ entry : ledger.Entry,
    ∃ row : ledger.Row, ledger.records row entry

end CoverageLedger

/-- Minimal carrier-changing cover data over an existing packet attachment
diagram.

`RowIndex` selects the external family of coverage questions.  Each selected
question retains a fully typed `CoverageLedger`, whose internal row and entry
types need not agree with those of any other selected question. -/
structure CarrierChangingCoverProarrow
    (RowIndex : Type uRow)
    (Y : Type uState)
    (LiteralPath : Type uData)
    (Disposition : Type uData)
    (Provenance : Type uData)
    (realize : LiteralPath → Y → PathOutcome Y Disposition) where
  diagram :
    PacketAttachmentDiagram.{uState, uData, uAttach}
      Y LiteralPath Disposition Provenance realize
  Tag : Type uAttach
  preservedTag :
    diagram.carrier.thread.PreservedTag (Tag := Tag)
  graphSourceTotal :
    diagram.receiptGraph.graph.SourceTotal
  graphSemanticDeterministic :
    diagram.receiptGraph.graph.SemanticDeterministic
  rowCoverage :
    RowIndex → CoverageLedger.{uAttach}

namespace CarrierChangingCoverProarrow

variable
    {RowIndex : Type uRow}
    {Y : Type uState}
    {LiteralPath : Type uData}
    {Disposition : Type uData}
    {Provenance : Type uData}
    {realize : LiteralPath → Y → PathOutcome Y Disposition}
    (P :
      CarrierChangingCoverProarrow.{
        uState, uData, uAttach, uRow}
        RowIndex Y LiteralPath Disposition Provenance realize)

/-- The retained selected carrier embedding. -/
abbrev selectedCarrierEmbedding :
    VerificationKernel.Mechanics.Transport.SelectedCarrierEmbedding
      P.diagram.carrier.OldCarrier
      P.diagram.carrier.NewCarrier
      P.diagram.carrier.oldSetoid
      P.diagram.carrier.newSetoid :=
  P.diagram.carrier.selected

/-- The retained direct/pullback thread comparison. -/
abbrev threadComparison :
    VerificationKernel.Mechanics.Transport.ThreadComparison
      P.diagram.carrier.ThreadSource
      P.diagram.carrier.ThreadTarget :=
  P.diagram.carrier.thread

/-- The retained comparison map from the direct apex to the pullback apex. -/
abbrev threadKappa :
    P.diagram.carrier.thread.DirectApex →
      P.diagram.carrier.thread.PullbackApex :=
  P.diagram.carrier.thread.kappa

/-- The retained receipt-bearing realized graph. -/
abbrev realizedGraph :=
  P.diagram.receiptGraph.graph

/-- The retained support-birth attachment. -/
abbrev supportBirthAttachment :=
  P.diagram.seam

/-- The retained support-birth comparison. -/
abbrev supportBirthComparison :=
  P.diagram.seam.comparison

/-- The retained witnessed seam-formation object. -/
abbrev seamFormation :=
  P.diagram.seam.formation

/-- The typed coverage ledger selected by one external row index. -/
abbrev coverageLedger
    (row : RowIndex) :
    CoverageLedger.{uAttach} :=
  P.rowCoverage row

/-- Internal row type of one selected coverage ledger. -/
abbrev coverageRows
    (row : RowIndex) :
    Type uAttach :=
  (P.coverageLedger row).Row

/-- Internal entry type of one selected coverage ledger. -/
abbrev coverageEntries
    (row : RowIndex) :
    Type uAttach :=
  (P.coverageLedger row).Entry

/-- Actual incidence relation of one selected coverage ledger. -/
abbrev coverageRecords
    (row : RowIndex) :
    P.coverageRows row → P.coverageEntries row → Prop :=
  (P.coverageLedger row).records

end CarrierChangingCoverProarrow

end VerificationKernel.Mechanics.Packet

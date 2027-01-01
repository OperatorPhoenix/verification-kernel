import VerificationKernel.Mechanics.Packet.FiniteClopenInterchange

/-!
# Complete-packet equivalence: structured F3 shadow boundary

Coverage ledgers (`CoverageLedger`, `CoverageLedgerEquivalence`) and the
packet-facing F3 attachment shadow (`PacketAttachmentShadow`,
`PacketAttachmentShadowEquivalence`).
-/

noncomputable section

universe
  uDoctrine uState₁ uState₂ uScalar uOpen₁ uOpen₂ uData
  uAttach₁ uAttach₂
  uGlobalState uLocalState uI uK

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

/-! ## Structured F3 attachment boundary -/

/-- One typed coverage ledger.

Rows and entries remain distinct, and `records` is the actual incidence
relation.  This shape is intentionally general enough for a kernel/module
ledger or a missing-witness ledger without identifying either with a Boolean
flag. -/
structure CoverageLedger where
  Row : Type uAttach₁
  Entry : Type uAttach₁
  records : Row → Entry → Prop

/-- Isomorphism of coverage ledgers, including the recorded incidence and not
only the row and entry cardinalities. -/
structure CoverageLedgerEquivalence
    (L₁ : CoverageLedger.{uAttach₁})
    (L₂ : CoverageLedger.{uAttach₂}) where
  rows : L₁.Row ≃ L₂.Row
  entries : L₁.Entry ≃ L₂.Entry
  records_iff :
    ∀ row entry,
      L₁.records row entry ↔
        L₂.records (rows row) (entries entry)

/-- F3 attachment data incident to one complete packet.

`Incidence` is the packet-facing image of a carrier-changing apex.  A literal
witness lies over one incidence row, carries packet provenance, and has a
dependent receipt.  This record is only a shadow: the literal F3 objects and
their formation status are mandatory in `PacketAttachmentDiagram` below.

The four coverage ledgers are separate fields because chart/carrier
localization, raw-support span exactness, carrier-level missing threads, and
fixed-face empty rectangles are independent diagnostics. -/
structure PacketAttachmentShadow
    (Y : Type uState₁)
    (LiteralPath : Type uData)
    (Disposition : Type uData)
    (Provenance : Type uData)
    (realize : LiteralPath → Y → PathOutcome Y Disposition) where
  ExternalCarrier : Type uAttach₁
  Incidence : Type uAttach₁
  incidenceExternal : Incidence → ExternalCarrier
  incidenceState : Incidence → Y
  Witness : Type uAttach₁
  witnessIncidence : Witness → Incidence
  witnessPath : Witness → LiteralPath
  witnessOutcome : Witness → PathOutcome Y Disposition
  witnessProvenance : Witness → Provenance
  witness_outcome_exact :
    ∀ w,
      witnessOutcome w =
        realize (witnessPath w)
          (incidenceState (witnessIncidence w))
  Receipt : Witness → Type uAttach₁
  receipt : (w : Witness) → Receipt w
  SeamRow : Type uAttach₁
  seamIncidence : SeamRow → Incidence
  seamWitness : SeamRow → Witness
  seam_witness_incidence :
    ∀ row,
      witnessIncidence (seamWitness row) =
        seamIncidence row
  Xi : CoverageLedger.{uAttach₁}
  xiIncidence : Xi.Row → Incidence
  Sigma : CoverageLedger.{uAttach₁}
  sigmaIncidence : Sigma.Row → Incidence
  OmegaCarrier : CoverageLedger.{uAttach₁}
  omegaCarrierIncidence : OmegaCarrier.Row → Incidence
  OmegaFace : CoverageLedger.{uAttach₁}
  omegaFaceSeam : OmegaFace.Row → SeamRow

/-- Exact comparison of two F3 attachment diagrams over a realized-state and
provenance equivalence.

Dependent receipts are compared fiberwise after transporting their witness.
Every incidence, provenance, seam, and coverage relation has its own
commuting field. -/
structure PacketAttachmentShadowEquivalence
    {Y₁ : Type uState₁}
    {Y₂ : Type uState₂}
    {LiteralPath₁ : Type uData}
    {LiteralPath₂ : Type uData}
    {Disposition₁ : Type uData}
    {Disposition₂ : Type uData}
    {Provenance₁ : Type uData}
    {Provenance₂ : Type uData}
    {realize₁ :
      LiteralPath₁ → Y₁ → PathOutcome Y₁ Disposition₁}
    {realize₂ :
      LiteralPath₂ → Y₂ → PathOutcome Y₂ Disposition₂}
    (A₁ :
      PacketAttachmentShadow.{
        uState₁, uData, uAttach₁}
        Y₁ LiteralPath₁ Disposition₁ Provenance₁ realize₁)
    (A₂ :
      PacketAttachmentShadow.{
        uState₂, uData, uAttach₂}
        Y₂ LiteralPath₂ Disposition₂ Provenance₂ realize₂)
    (state : Y₁ ≃ Y₂)
    (literalPath : LiteralPath₁ ≃ LiteralPath₂)
    (disposition : Disposition₁ ≃ Disposition₂)
    (provenance : Provenance₁ ≃ Provenance₂) where
  externalCarriers : A₁.ExternalCarrier ≃ A₂.ExternalCarrier
  incidences : A₁.Incidence ≃ A₂.Incidence
  witnesses : A₁.Witness ≃ A₂.Witness
  receipts :
    ∀ w : A₁.Witness,
      A₁.Receipt w ≃ A₂.Receipt (witnesses w)
  seamRows : A₁.SeamRow ≃ A₂.SeamRow
  incidence_external :
    ∀ i,
      externalCarriers (A₁.incidenceExternal i) =
        A₂.incidenceExternal (incidences i)
  incidence_state :
    ∀ i,
      state (A₁.incidenceState i) =
        A₂.incidenceState (incidences i)
  witness_incidence :
    ∀ w,
      incidences (A₁.witnessIncidence w) =
        A₂.witnessIncidence (witnesses w)
  witness_path :
    ∀ w,
      literalPath (A₁.witnessPath w) =
        A₂.witnessPath (witnesses w)
  witness_outcome :
    ∀ w,
      (A₁.witnessOutcome w).mapAcross state disposition =
        A₂.witnessOutcome (witnesses w)
  witness_provenance :
    ∀ w,
      provenance (A₁.witnessProvenance w) =
        A₂.witnessProvenance (witnesses w)
  receipt_preservation :
    ∀ w,
      receipts w (A₁.receipt w) =
        A₂.receipt (witnesses w)
  seam_incidence :
    ∀ row,
      incidences (A₁.seamIncidence row) =
        A₂.seamIncidence (seamRows row)
  seam_witness :
    ∀ row,
      witnesses (A₁.seamWitness row) =
        A₂.seamWitness (seamRows row)
  xi :
    CoverageLedgerEquivalence A₁.Xi A₂.Xi
  xi_incidence :
    ∀ row,
      incidences (A₁.xiIncidence row) =
        A₂.xiIncidence (xi.rows row)
  sigma :
    CoverageLedgerEquivalence A₁.Sigma A₂.Sigma
  sigma_incidence :
    ∀ row,
      incidences (A₁.sigmaIncidence row) =
        A₂.sigmaIncidence (sigma.rows row)
  omegaCarrier :
    CoverageLedgerEquivalence A₁.OmegaCarrier A₂.OmegaCarrier
  omegaCarrier_incidence :
    ∀ row,
      incidences (A₁.omegaCarrierIncidence row) =
        A₂.omegaCarrierIncidence (omegaCarrier.rows row)
  omegaFace :
    CoverageLedgerEquivalence A₁.OmegaFace A₂.OmegaFace
  omegaFace_seam :
    ∀ row,
      seamRows (A₁.omegaFaceSeam row) =
        A₂.omegaFaceSeam (omegaFace.rows row)

end VerificationKernel.Mechanics.Packet

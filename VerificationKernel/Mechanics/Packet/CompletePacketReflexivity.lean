import VerificationKernel.Mechanics.Packet.CompletePacketReflexivity.AttachmentRefl
import VerificationKernel.Mechanics.Packet.CompletePacketReflexivity.SeamAndDiagramRefl
import VerificationKernel.Mechanics.Packet.CompletePacketReflexivity.CellwiseAndCrossLawRefl
import VerificationKernel.Mechanics.Packet.CompletePacketReflexivity.InternalWitnesses
import VerificationKernel.Mechanics.Packet.CompletePacketReflexivity.IdentityLawAndReflRectangle
import VerificationKernel.Mechanics.Packet.CompletePacketReflexivity.PresentationRectangles

/-!
# Reflexivity for complete packet equivalence

Thin re-export barrel for the six sub-modules of complete-packet reflexivity:

- `AttachmentRefl`: literal reflexivity for ledgers, shadows, carriers, and receipts.
- `SeamAndDiagramRefl`: literal reflexivity for seam formations and attachment diagrams.
- `CellwiseAndCrossLawRefl`: cellwise, cross-law, complete-equivalence, and presentation reflexivity.
- `InternalWitnesses`: internal dependent-index witness extractors for seam formations.
- `IdentityLawAndReflRectangle`: `refl_identityLaw`, `diagonal_rectangle`, and `refl_rectangle`.
- `PresentationRectangles`: bundled rectangle and presentation identity/unitor/composition laws.
-/

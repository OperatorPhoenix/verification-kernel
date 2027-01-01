import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.ShadowBoundary
import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.AttachmentPackages
import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.CarrierAndReceiptEquivalence
import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.SeamEquivalence
import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.DiagramAndCellwiseEquivalence
import VerificationKernel.Mechanics.Packet.CompletePacketEquivalence.CrossLawsAndCompleteEquivalence

/-!
# Complete-packet equivalence

Thin re-export barrel for the six schema sub-modules of F4 Unit 7
complete-packet equivalence:

- `ShadowBoundary`: coverage ledgers and packet-facing attachment shadow.
- `AttachmentPackages`: literal F3 carrier, receipt-graph, and seam packages.
- `CarrierAndReceiptEquivalence`: carrier-changing and receipt equivalences.
- `SeamEquivalence`: provenance-apex, seam-formation, and presentation comparisons.
- `DiagramAndCellwiseEquivalence`: full attachment-diagram and cellwise comparisons.
- `CrossLawsAndCompleteEquivalence`: cross-laws, `CompletePacketEquivalence`, and
  the finite-clopen exact-interchange projection.
-/

import VerificationKernel.Mechanics.Packet.CompletePacketPasting.CellwisePasting
import VerificationKernel.Mechanics.Packet.CompletePacketPasting.SeamPastingBoundaries
import VerificationKernel.Mechanics.Packet.CompletePacketPasting.AttachmentAndSquarePasting
import VerificationKernel.Mechanics.Packet.CompletePacketPasting.IdentityAndCorrectedPasting

/-!
# Complete-packet pasting

Thin re-export barrel for the four sub-modules of F4 Unit 7 complete-packet
pasting:

- `CellwisePasting`: endpoint abbreviations and four- and five-edge cellwise pasting laws.
- `SeamPastingBoundaries`: formed-apex and undefined-seam dependent boundary data.
- `AttachmentAndSquarePasting`: `AttachmentPastingLaw` and `CompletePacketPastingSquare`.
- `IdentityAndCorrectedPasting`: identity laws, map agreement, and corrected pasting squares.
-/

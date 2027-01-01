import VerificationKernel.Mechanics.Packet.CompletePacketRectangle.PresentationAndCellwiseRectangle
import VerificationKernel.Mechanics.Packet.CompletePacketRectangle.SeamRectangleBoundaries
import VerificationKernel.Mechanics.Packet.CompletePacketRectangle.AttachmentRectangleLaw
import VerificationKernel.Mechanics.Packet.CompletePacketRectangle.RectanglePastingLaws

/-!
# Complete-packet rectangle

Thin re-export barrel for the four sub-modules of varying four-corner
complete-packet rectangles:

- `PresentationAndCellwiseRectangle`: `CompletePacketPresentation` and `CellwisePacketRectangleLaw`.
- `SeamRectangleBoundaries`: formed-apex and undefined-seam four-corner boundary data.
- `AttachmentRectangleLaw`: `AttachmentPacketRectangleLaw` over F3 attachment diagrams.
- `RectanglePastingLaws`: `CompletePacketRectangle`, thinness, and horizontal/vertical pasting.
-/

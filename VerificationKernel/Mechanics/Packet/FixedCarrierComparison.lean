import VerificationKernel.Mechanics.Packet.FixedCarrierComparison.EffectiveQuotientAndStateMap
import VerificationKernel.Mechanics.Packet.FixedCarrierComparison.PathRealizationAndComparisonData
import VerificationKernel.Mechanics.Packet.FixedCarrierComparison.DerivedFrameAndOutputSquares

/-!
# Fixed-carrier packet comparison

Thin re-export barrel for the three sub-modules of fixed-carrier complete-packet
comparison:

- `EffectiveQuotientAndStateMap`: selected-color elimination and the forced `packetStateMap`.
- `PathRealizationAndComparisonData`: path realization laws and `FixedCarrierPacketComparison`.
- `DerivedFrameAndOutputSquares`: derived frame-action and current-output naturality squares.
-/

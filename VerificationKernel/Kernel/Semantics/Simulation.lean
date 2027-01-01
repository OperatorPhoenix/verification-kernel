import VerificationKernel.Kernel.Semantics.Simulation.WordSimulation
import VerificationKernel.Kernel.Semantics.Simulation.QuotientFirstMaxCycle
import VerificationKernel.Kernel.Semantics.Simulation.LocalAdmissionPullback
import VerificationKernel.Kernel.Semantics.Simulation.ModeSystem
import VerificationKernel.Kernel.Semantics.Simulation.DecisionSelectorFrames
import VerificationKernel.Kernel.Semantics.Simulation.DefectFidelityCore
import VerificationKernel.Kernel.Semantics.Simulation.BandDecisionSharpness
import VerificationKernel.Kernel.Semantics.Simulation.ModeFidelity
import VerificationKernel.Kernel.Semantics.Simulation.DefectReference

/-!
# Simulation (barrel)

Umbrella re-exporting all nine thematic modules of the transducer simulation, mode-system,
bounded-defect fidelity, and reference-band theory so all downstream importers compile unchanged.
-/

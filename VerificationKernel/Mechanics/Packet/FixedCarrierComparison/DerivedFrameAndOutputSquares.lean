import VerificationKernel.Mechanics.Packet.FixedCarrierComparison.PathRealizationAndComparisonData

/-!
# Fixed-carrier packet comparison: derived frame and current-output squares

Derives `frameAction_naturality`, canonical packet-to-output state factors, and
`currentOutput_naturality` from `FixedCarrierPacketComparison`.
-/

noncomputable section

universe uSemantic uState uScalar uFineOpen uCoarseOpen uData

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

/-! ## Derived frame and current-output squares -/

/-- Exact operational-carrier pullback forces the frame-action square on
ambient functions. -/
theorem FixedCarrierPacketComparison.frameAction_naturality
    {D : OutcomeDoctrine.{uSemantic}}
    {G H : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}
    {u : DeterministicSystem.Grammar.Inclusion G H}
    {X : DeterministicSystem.{uSemantic, uState, uSemantic} D H O}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {FineOpen : Type uFineOpen}
    [DistribLattice FineOpen]
    [BoundedOrder FineOpen]
    {CoarseOpen : Type uCoarseOpen}
    [DistribLattice CoarseOpen]
    [BoundedOrder CoarseOpen]
    {fine :
      CompletePacket.{uSemantic, uState, uScalar, uFineOpen, uData}
        X c k FineOpen}
    {coarse :
      CompletePacket.{uSemantic, uState, uScalar, uCoarseOpen, uData}
        (u.reduct X) c k CoarseOpen}
    (comparison :
      FixedCarrierPacketComparison
        u X c k FineOpen CoarseOpen fine coarse)
    (U : CoarseOpen)
    (f : coarse.state.quotient.target.State c → k) :
    pullbackFunction
        (packetStateMap
          u X c k FineOpen CoarseOpen fine coarse)
        (coarse.operationalFrame.frameAction U f) =
      fine.operationalFrame.frameAction
        (comparison.operationalOpenMap U)
    (pullbackFunction
          (packetStateMap
            u X c k FineOpen CoarseOpen fine coarse) f) := by
  funext y
  dsimp only [pullbackFunction, Function.comp_apply]
  classical
  by_cases hy : packetStateMap u X c k FineOpen CoarseOpen fine coarse y ∈ coarse.operationalFrame.carrier U
  · have hyFine : y ∈ fine.operationalFrame.carrier (comparison.operationalOpenMap U) :=
      (comparison.operational_carrier U).symm ▸ hy
    rw [coarse.operationalFrame.frameAction_on U f _ hy,
      fine.operationalFrame.frameAction_on (comparison.operationalOpenMap U) _ y hyFine]
    rfl
  · have hyFine : y ∉ fine.operationalFrame.carrier (comparison.operationalOpenMap U) :=
      (comparison.operational_carrier U).symm ▸ hy
    rw [coarse.operationalFrame.frameAction_off U f _ hy,
      fine.operationalFrame.frameAction_off (comparison.operationalOpenMap U) _ y hyFine]

/-- Canonical output factor from an arbitrary exact packet state.

It is the unit-025 future-to-output factor after the core terminal map from
the packet's effective realized quotient to `CrystalState`. -/
def packetToOutputState
    {D : OutcomeDoctrine.{uSemantic}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}
    (X : DeterministicSystem.{uSemantic, uState, uSemantic} D G O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (Open : Type uFineOpen)
    [DistribLattice Open]
    [BoundedOrder Open]
    (packet :
      CompletePacket.{uSemantic, uState, uScalar, uFineOpen, uData}
        X c k Open) :
    packet.state.quotient.target.State c →
      OutputState packet.currentOutput.read :=
  futureToOutputState X c
      packet.currentOutput.read
      packet.current_output_future_invariant ∘
    realizedQuotientTerminalState packet.state.quotient c

/-- The packet-to-output factor commutes with the source projection. -/
@[simp] theorem packetToOutputState_projection
    {D : OutcomeDoctrine.{uSemantic}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}
    (X : DeterministicSystem.{uSemantic, uState, uSemantic} D G O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (Open : Type uFineOpen)
    [DistribLattice Open]
    [BoundedOrder Open]
    (packet :
      CompletePacket.{uSemantic, uState, uScalar, uFineOpen, uData}
        X c k Open)
    (x : X.State c) :
    packetToOutputState X c k Open packet
        (packet.state.quotient.projection.toState c x) =
      outputQuotient packet.currentOutput.read x := by
  simp only [packetToOutputState, Function.comp_apply,
    realizedQuotientTerminalState_projection,
    futureToOutputState_factorization]

/-- A pointwise exact value-map compatibility induces the canonical map
between current-output kernel quotients. -/
def outputStateMap
    {S : Type uState}
    {FineValue CoarseValue : Type uData}
    (fineOutput : S → FineValue)
    (coarseOutput : S → CoarseValue)
    (valueMap : FineValue → CoarseValue)
    (exact : ∀ x, valueMap (fineOutput x) = coarseOutput x) :
    OutputState fineOutput → OutputState coarseOutput :=
  Quotient.lift
    (outputQuotient coarseOutput)
    (fun x y hxy => by
      apply Quotient.sound
      change coarseOutput x = coarseOutput y
      rw [← exact x, ← exact y]
      exact congrArg valueMap hxy)

@[simp] theorem outputStateMap_projection
    {S : Type uState}
    {FineValue CoarseValue : Type uData}
    (fineOutput : S → FineValue)
    (coarseOutput : S → CoarseValue)
    (valueMap : FineValue → CoarseValue)
    (exact : ∀ x, valueMap (fineOutput x) = coarseOutput x)
    (x : S) :
    outputStateMap fineOutput coarseOutput valueMap exact
        (outputQuotient fineOutput x) =
      outputQuotient coarseOutput x :=
  rfl

theorem outputStateMap_surjective
    {S : Type uState}
    {FineValue CoarseValue : Type uData}
    (fineOutput : S → FineValue)
    (coarseOutput : S → CoarseValue)
    (valueMap : FineValue → CoarseValue)
    (exact : ∀ x, valueMap (fineOutput x) = coarseOutput x) :
    Function.Surjective
      (outputStateMap fineOutput coarseOutput valueMap exact) := by
  intro z
  refine Quotient.inductionOn z ?_
  intro x
  exact ⟨outputQuotient fineOutput x, rfl⟩

@[simp] theorem outputStateMap_id
    {S : Type uState}
    {Value : Type uData}
    (output : S → Value) :
    outputStateMap output output id (fun _ => rfl) = id := by
  funext z
  refine Quotient.inductionOn z ?_
  intro x
  rfl

@[simp] theorem outputStateMap_comp
    {S : Type uState}
    {FirstValue SecondValue ThirdValue : Type uData}
    (firstOutput : S → FirstValue)
    (secondOutput : S → SecondValue)
    (thirdOutput : S → ThirdValue)
    (firstMap : FirstValue → SecondValue)
    (secondMap : SecondValue → ThirdValue)
    (firstExact :
      ∀ x, firstMap (firstOutput x) = secondOutput x)
    (secondExact :
      ∀ x, secondMap (secondOutput x) = thirdOutput x) :
    outputStateMap firstOutput thirdOutput
        (secondMap ∘ firstMap)
        (fun x => by rw [Function.comp_apply, firstExact, secondExact]) =
      outputStateMap secondOutput thirdOutput secondMap secondExact ∘
        outputStateMap firstOutput secondOutput firstMap firstExact := by
  funext z
  refine Quotient.inductionOn z ?_
  intro x
  rfl

/-- Current-output quotient map carried by a packet comparison. -/
def FixedCarrierPacketComparison.currentOutputStateMap
    {D : OutcomeDoctrine.{uSemantic}}
    {G H : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}
    {u : DeterministicSystem.Grammar.Inclusion G H}
    {X : DeterministicSystem.{uSemantic, uState, uSemantic} D H O}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {FineOpen : Type uFineOpen}
    [DistribLattice FineOpen]
    [BoundedOrder FineOpen]
    {CoarseOpen : Type uCoarseOpen}
    [DistribLattice CoarseOpen]
    [BoundedOrder CoarseOpen]
    {fine :
      CompletePacket.{uSemantic, uState, uScalar, uFineOpen, uData}
        X c k FineOpen}
    {coarse :
      CompletePacket.{uSemantic, uState, uScalar, uCoarseOpen, uData}
        (u.reduct X) c k CoarseOpen}
    (comparison :
      FixedCarrierPacketComparison
        u X c k FineOpen CoarseOpen fine coarse) :
    OutputState fine.currentOutput.read →
      OutputState coarse.currentOutput.read :=
  outputStateMap
    fine.currentOutput.read
    coarse.currentOutput.read
    comparison.currentValueMap
    comparison.currentOutput_exact

/-- The current-output square commutes exactly.

The vertical maps are the unit-025 canonical future-output factors transported
through each packet's terminal state map.  The proof uses only their source
triangles, the fixed-carrier state source triangle, and exact current-output
compatibility. -/
theorem FixedCarrierPacketComparison.currentOutput_naturality
    {D : OutcomeDoctrine.{uSemantic}}
    {G H : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}
    {u : DeterministicSystem.Grammar.Inclusion G H}
    {X : DeterministicSystem.{uSemantic, uState, uSemantic} D H O}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {FineOpen : Type uFineOpen}
    [DistribLattice FineOpen]
    [BoundedOrder FineOpen]
    {CoarseOpen : Type uCoarseOpen}
    [DistribLattice CoarseOpen]
    [BoundedOrder CoarseOpen]
    {fine :
      CompletePacket.{uSemantic, uState, uScalar, uFineOpen, uData}
        X c k FineOpen}
    {coarse :
      CompletePacket.{uSemantic, uState, uScalar, uCoarseOpen, uData}
        (u.reduct X) c k CoarseOpen}
    (comparison :
      FixedCarrierPacketComparison
        u X c k FineOpen CoarseOpen fine coarse) :
    comparison.currentOutputStateMap ∘
        packetToOutputState X c k FineOpen fine =
      packetToOutputState (u.reduct X) c k CoarseOpen coarse ∘
        packetStateMap
          u X c k FineOpen CoarseOpen fine coarse := by
  funext y
  obtain ⟨x, rfl⟩ :=
    fine.state.quotient.effective.surjective c y
  simp only [Function.comp_apply,
    FixedCarrierPacketComparison.currentOutputStateMap,
    packetToOutputState_projection,
    outputStateMap_projection,
    packetStateMap_projection]
  rfl

end VerificationKernel.Mechanics.Packet

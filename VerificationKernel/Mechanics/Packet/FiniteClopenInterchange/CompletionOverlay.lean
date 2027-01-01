import VerificationKernel.Mechanics.Packet.FiniteClopenInterchange.Endpoints

noncomputable section

open Function Set Topology

universe
  uDoctrine uGlobalState uLocalState uScalar
  uGlobalOpen uLocalOpen uData uI uK uReason

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem
open VerificationKernel.Mechanics.Descent

/-! ## Thin compact completion overlays -/

/-- A selected compact-value overlay around one literal complete packet.

`completedState` extends the packet's realized quotient state into a compact
Hausdorff support.  `realizedState` is retained separately and is required
only to have dense range, not to be surjective.  The selected completed
value roster is a subalgebra of scalar functions on the support, with an
exact restriction into the packet's formula flag.

This structure neither identifies completion points with reachable states
nor claims that the selected value roster is all continuous functions. -/
structure CompletionOverlay
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    (X : DeterministicSystem.{uDoctrine, uGlobalState, uDoctrine} D G O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (Open : Type uGlobalOpen)
    [DistribLattice Open]
    [BoundedOrder Open]
    (packet :
      CompletePacket.{uDoctrine, uGlobalState, uScalar, uGlobalOpen, uData}
        X c k Open)
    (K : Type uK)
    [TopologicalSpace K]
    [CompactSpace K]
    [T2Space K] where
  completedState :
    packet.state.quotient.target.State c → K
  realizedState :
    X.State c → K
  realized_dense :
    DenseRange realizedState
  completed_projection :
    ∀ x : X.State c,
      completedState
          (packet.state.quotient.projection.toState c x) =
        realizedState x
  completedValues :
    Subalgebra k (K → k)
  valueRestriction :
    completedValues →ₐ[k] packet.algebra.formula
  valueRestriction_apply :
    ∀ (f : completedValues) (x : X.State c),
      (valueRestriction f).1
          (packet.state.quotient.projection.toState c x) =
        f.1 (realizedState x)

namespace CompletionOverlay

variable
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {X : DeterministicSystem.{uDoctrine, uGlobalState, uDoctrine} D G O}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {Open : Type uGlobalOpen}
    [DistribLattice Open]
    [BoundedOrder Open]
    {packet :
      CompletePacket.{uDoctrine, uGlobalState, uScalar, uGlobalOpen, uData}
        X c k Open}
    {K : Type uK}
    [TopologicalSpace K]
    [CompactSpace K]
    [T2Space K]
    (E : CompletionOverlay X c k Open packet K)

/-- The packet quotient projection is effective, so the completed packet
state and the raw realized state have exactly the same image in `K`. -/
theorem range_completedState_eq_range_realizedState :
    Set.range E.completedState =
      Set.range E.realizedState := by
  apply Set.Subset.antisymm
  · rintro z ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ :=
      packet.state.quotient.effective.surjective c y
    exact ⟨x, (E.completed_projection x).symm⟩
  · rintro z ⟨x, rfl⟩
    exact
      ⟨packet.state.quotient.projection.toState c x,
        E.completed_projection x⟩

/-- Density passes from the raw realized map to the packet quotient state
without choosing a section of the effective quotient. -/
theorem completedState_denseRange :
    DenseRange E.completedState := by
  rw [DenseRange, E.range_completedState_eq_range_realizedState]
  exact E.realized_dense

/-- The selected completed-value restriction evaluates through
`completedState` at every packet state, not only at a displayed raw
representative. -/
theorem valueRestriction_completedState
    (f : E.completedValues)
    (y : packet.state.quotient.target.State c) :
    (E.valueRestriction f).1 y =
      f.1 (E.completedState y) := by
  obtain ⟨x, rfl⟩ :=
    packet.state.quotient.effective.surjective c y
  rw [E.valueRestriction_apply]
  rw [E.completed_projection]

end CompletionOverlay

/-! ## Completion support transported through the exact state fork -/

/-- Agreement of the two raw dense-support maps propagates to the complete
packet-state equivalence.  Effectivity of the global packet projection, not
a selected section, supplies the representative used in the proof. -/
theorem completionSupportSquare_of_raw
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    {globalSystem :
      DeterministicSystem.{uDoctrine, uGlobalState, uDoctrine} D G O}
    {localSystem :
      DeterministicSystem.{uDoctrine, uLocalState, uDoctrine} D G O}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    {GlobalOpen : Type uGlobalOpen}
    [DistribLattice GlobalOpen]
    [BoundedOrder GlobalOpen]
    {LocalOpen : Type uLocalOpen}
    [DistribLattice LocalOpen]
    [BoundedOrder LocalOpen]
    {globalPacket :
      CompletePacket.{uDoctrine, uGlobalState, uScalar, uGlobalOpen, uData}
        globalSystem c k GlobalOpen}
    {localPacket :
      CompletePacket.{uDoctrine, uLocalState, uScalar, uLocalOpen, uData}
        localSystem c k LocalOpen}
    {I : Type uI}
    (P :
      PacketStateFork globalSystem localSystem c k
        GlobalOpen LocalOpen globalPacket localPacket I)
    {K : Type uK}
    [TopologicalSpace K]
    [CompactSpace K]
    [T2Space K]
    (globalOverlay :
      CompletionOverlay
        globalSystem c k GlobalOpen globalPacket K)
    (localOverlay :
      CompletionOverlay
        localSystem c k LocalOpen localPacket K)
    (stateExact : P.atlas.ExactStateSpan)
    (rawSquare :
      ∀ x : globalSystem.State c,
        localOverlay.realizedState (P.sourceState x) =
          globalOverlay.realizedState x)
    (y : globalPacket.state.quotient.target.State c) :
    localOverlay.completedState (P.endpointEquiv stateExact y) =
      globalOverlay.completedState y := by
  obtain ⟨x, rfl⟩ :=
    globalPacket.state.quotient.effective.surjective c y
  rw [P.endpointEquiv_projection]
  rw [localOverlay.completed_projection]
  rw [globalOverlay.completed_projection]
  exact rawSquare x

end VerificationKernel.Mechanics.Packet

end

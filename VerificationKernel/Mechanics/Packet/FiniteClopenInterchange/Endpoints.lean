import VerificationKernel.Mechanics.Descent.FiniteStateInterchange
import VerificationKernel.Mechanics.Packet.Complete
import Mathlib.Topology.Separation.Hausdorff

/-!
# Finite-clopen complete-packet interchange

F3 Unit 12.  This file begins the assembly of the selected finite-clopen
closure/descent comparison around literal F2 `CompletePacket` endpoints.

The state comparison is not an endpoint map at formation.  It is Unit 11's
always-formed fork, equipped with links from its two endpoint quotients to
the state cells of two complete packets.  Only `ExactStateSpan` produces the
canonical endpoint equivalence.

The completion layer is likewise an overlay around an existing packet.  Its
compact Hausdorff support may contain points outside the dense realized
image; it never replaces the packet's effective realized quotient.

Later sections add the mixed-variance cell candidate, its exactness
predicate, and the finite-clopen assembly theorem.  The definitions below
are kept separately usable because they carry the two statement corrections
on which the full theorem depends.
-/

noncomputable section

open Function Set Topology

universe
  uDoctrine uGlobalState uLocalState uScalar
  uGlobalOpen uLocalOpen uData uI uK uReason

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem
open VerificationKernel.Mechanics.Descent

/-- A homeomorphism between explicitly stored topologies.  F2 keeps the
observation topologies as packet fields rather than typeclass instances, so
this record avoids installing either topology globally. -/
structure ExplicitHomeomorph
    (X : Type uGlobalState)
    (Y : Type uLocalState)
    (topologyX : TopologicalSpace X)
    (topologyY : TopologicalSpace Y) where
  toEquiv : X ≃ Y
  continuous_toFun :
    @Continuous X Y topologyX topologyY toEquiv
  continuous_invFun :
    @Continuous Y X topologyY topologyX toEquiv.symm

/-! ## Universe-polymorphic path-outcome transport -/

/-- Map a totalized path outcome across independently sized state carriers.
The F2 fixed-carrier helper uses one state universe because its endpoints
share a carrier universe; Unit 12 deliberately permits distinct endpoint
systems. -/
def PathOutcome.mapAcross
    {Y : Type uGlobalState}
    {Z : Type uLocalState}
    {Disposition₁ Disposition₂ : Type uData}
    (stateMap : Y → Z)
    (dispositionMap : Disposition₁ → Disposition₂) :
    PathOutcome Y Disposition₁ →
      PathOutcome Z Disposition₂
  | .live y => .live (stateMap y)
  | .stopped d => .stopped (dispositionMap d)

@[simp]
theorem PathOutcome.mapAcross_live
    {Y : Type uGlobalState}
    {Z : Type uLocalState}
    {Disposition₁ Disposition₂ : Type uData}
    (stateMap : Y → Z)
    (dispositionMap : Disposition₁ → Disposition₂)
    (y : Y) :
    (PathOutcome.live y).mapAcross stateMap dispositionMap =
      PathOutcome.live (stateMap y) :=
  rfl

@[simp]
theorem PathOutcome.mapAcross_stopped
    {Y : Type uGlobalState}
    {Z : Type uLocalState}
    {Disposition₁ Disposition₂ : Type uData}
    (stateMap : Y → Z)
    (dispositionMap : Disposition₁ → Disposition₂)
    (d : Disposition₁) :
    (PathOutcome.stopped d).mapAcross stateMap dispositionMap =
      PathOutcome.stopped (dispositionMap d) :=
  rfl

@[simp]
theorem PathOutcome.liveEndpoint_mapAcross
    {Y : Type uGlobalState}
    {Z : Type uLocalState}
    {Disposition₁ Disposition₂ : Type uData}
    (stateMap : Y → Z)
    (dispositionMap : Disposition₁ → Disposition₂)
    (result : PathOutcome Y Disposition₁) :
    (result.mapAcross stateMap dispositionMap).liveEndpoint =
      Option.map stateMap result.liveEndpoint := by
  cases result <;> rfl

/-! ## Literal complete-packet endpoints around the Unit 11 fork -/

/-- Links from Unit 11's two state-fork endpoints to the state cells of two
literal F2 complete packets.

The two packets may be built from different deterministic systems with the
same doctrine, grammar, observation roster, and selected color.  Their raw
selected-color carriers are identified by `sourceState`.  This is necessary:
two complete packets over definitionally the same system already have the
same complete-future kernel, which would collapse the intended pre-exact
state boundary.

The endpoint links commute with the raw projections, but no map between the
two packet state cells is included. -/
structure PacketStateFork
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    (globalSystem :
      DeterministicSystem.{uDoctrine, uGlobalState, uDoctrine} D G O)
    (localSystem :
      DeterministicSystem.{uDoctrine, uLocalState, uDoctrine} D G O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (GlobalOpen : Type uGlobalOpen)
    [DistribLattice GlobalOpen]
    [BoundedOrder GlobalOpen]
    (LocalOpen : Type uLocalOpen)
    [DistribLattice LocalOpen]
    [BoundedOrder LocalOpen]
    (globalPacket :
      CompletePacket.{uDoctrine, uGlobalState, uScalar, uGlobalOpen, uData}
        globalSystem c k GlobalOpen)
    (localPacket :
      CompletePacket.{uDoctrine, uLocalState, uScalar, uLocalOpen, uData}
        localSystem c k LocalOpen)
    (I : Type uI) where
  sourceState :
    globalSystem.State c ≃ localSystem.State c
  atlas :
    StrictStateAtlas (globalSystem.State c) I
  globalEndpoint :
    Quotient atlas.global ≃
      globalPacket.state.quotient.target.State c
  localEndpoint :
    Quotient atlas.authoredGenerated ≃
      localPacket.state.quotient.target.State c
  global_projection :
    ∀ x : globalSystem.State c,
      globalEndpoint (Quotient.mk atlas.global x) =
        globalPacket.state.quotient.projection.toState c x
  local_projection :
    ∀ x : globalSystem.State c,
      localEndpoint
          (Quotient.mk atlas.authoredGenerated x) =
        localPacket.state.quotient.projection.toState c
          (sourceState x)

namespace PacketStateFork

variable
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

/-- Always-formed left-to-global state leg from the Unit 11 fork apex. -/
def apexToGlobalState :
    Quotient P.atlas.actualGenerated →
      globalPacket.state.quotient.target.State c :=
  P.globalEndpoint ∘ P.atlas.effectivityLeg

/-- Always-formed left-to-authored state leg from the Unit 11 fork apex. -/
def apexToLocalState :
    Quotient P.atlas.actualGenerated →
      localPacket.state.quotient.target.State c :=
  P.localEndpoint ∘ P.atlas.localLeg

@[simp]
theorem apexToGlobalState_mk
    (x : globalSystem.State c) :
    P.apexToGlobalState
        (Quotient.mk P.atlas.actualGenerated x) =
      globalPacket.state.quotient.projection.toState c x := by
  exact P.global_projection x

@[simp]
theorem apexToLocalState_mk
    (x : globalSystem.State c) :
    P.apexToLocalState
        (Quotient.mk P.atlas.actualGenerated x) =
      localPacket.state.quotient.projection.toState c
        (P.sourceState x) := by
  exact P.local_projection x

/-- The global apex leg is surjective without state exactness. -/
theorem apexToGlobalState_surjective :
    Function.Surjective P.apexToGlobalState :=
  P.globalEndpoint.surjective.comp P.atlas.effectivityLeg_surjective

/-- The authored apex leg is surjective without state exactness. -/
theorem apexToLocalState_surjective :
    Function.Surjective P.apexToLocalState :=
  P.localEndpoint.surjective.comp P.atlas.localLeg_surjective

/-- Local recovery extracted from exactness of the always-formed fork. -/
theorem localRecovery_of_exact
    (h : P.atlas.ExactStateSpan) :
    P.atlas.LocalRecovery :=
  ((P.atlas.exactStateSpan_iff).1 h).1

/-- Quotient effectivity extracted independently from exactness of the
always-formed fork. -/
theorem quotientEffective_of_exact
    (h : P.atlas.ExactStateSpan) :
    P.atlas.QuotientEffective :=
  ((P.atlas.exactStateSpan_iff).1 h).2

/-- The canonical packet-state equivalence, formed only after the Unit 11
fork is exact.  It is the Unit 11 quotient equivalence conjugated through the
two supplied endpoint links. -/
noncomputable def endpointEquiv
    (h : P.atlas.ExactStateSpan) :
    globalPacket.state.quotient.target.State c ≃
      localPacket.state.quotient.target.State c :=
  P.globalEndpoint.symm.trans
    ((P.atlas.exactEndpointEquiv
      (P.localRecovery_of_exact h)
      (P.quotientEffective_of_exact h)).trans
        P.localEndpoint)

/-- The exact endpoint equivalence carries every raw global state to the
corresponding raw local state.  No quotient representative is selected. -/
@[simp]
theorem endpointEquiv_projection
    (h : P.atlas.ExactStateSpan)
    (x : globalSystem.State c) :
    P.endpointEquiv h
        (globalPacket.state.quotient.projection.toState c x) =
      localPacket.state.quotient.projection.toState c
        (P.sourceState x) := by
  rw [← P.global_projection x]
  change
    P.localEndpoint
        (P.atlas.exactEndpointEquiv
          (P.localRecovery_of_exact h)
          (P.quotientEffective_of_exact h)
          (P.globalEndpoint.symm
            (P.globalEndpoint
              (Quotient.mk P.atlas.global x)))) =
      _
  rw [P.globalEndpoint.symm_apply_apply]
  rw [P.atlas.exactEndpointEquiv_mk]
  exact P.local_projection x

end PacketStateFork

/-! ## Saturated-chart effectivity boundary -/

/-- If every state chart is the full pullback of a jointly covering support
chart along a map constant on global future classes, the actual chart
restrictions automatically generate the entire global relation.

This theorem explains why Unit 12 formation retains only chart
*subordination*.  A biconditional chart/support alignment would silently
discharge quotient effectivity and erase one half of Unit 11's independent
state boundary. -/
theorem StrictStateAtlas.quotientEffective_of_saturated_chart_map
    {R : Type uGlobalState}
    {I : Type uI}
    (P : StrictStateAtlas R I)
    {K : Type uK}
    (supportMap : R → K)
    (supportChart : I → Set K)
    (supportCover :
      ∀ z : K, ∃ i : I, z ∈ supportChart i)
    (global_constant :
      ∀ ⦃x y : R⦄, P.global x y →
        supportMap x = supportMap y)
    (chart_exact :
      ∀ (i : I) (x : R),
        x ∈ P.chart i ↔ supportMap x ∈ supportChart i) :
    P.QuotientEffective := by
  apply le_antisymm P.actualGenerated_le_global
  intro x y hxy
  obtain ⟨i, hix⟩ := supportCover (supportMap x)
  have hx : x ∈ P.chart i :=
    (chart_exact i x).2 hix
  have hy : y ∈ P.chart i := by
    apply (chart_exact i y).2
    rwa [← global_constant hxy]
  exact Relation.EqvGen.rel _ _
    ⟨i, ⟨x, hx⟩, ⟨y, hy⟩, hxy, rfl, rfl⟩

end VerificationKernel.Mechanics.Packet

end

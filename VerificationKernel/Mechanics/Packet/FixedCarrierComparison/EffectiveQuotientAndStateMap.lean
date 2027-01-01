import VerificationKernel.Mechanics.Packet.Complete
import VerificationKernel.Mechanics.Packet.CurrentOutput
import VerificationKernel.Mechanics.Core.Grammar

/-!
# Fixed-carrier packet comparison: effective quotient and forced state map

Selected-color elimination for effective quotients and construction/uniqueness
of the forced `packetStateMap` between fine and coarse complete packets.
-/

noncomputable section

universe uSemantic uState uScalar uFineOpen uCoarseOpen uData

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

/-! ## Selected-color elimination for an effective quotient -/

/-- Eliminate from one selected color of an effective quotient.

The core quotient eliminator is color-family-valued.  The family
`d ↦ (d = c → Z)` isolates one color without a color-equality decision or
default elements in the other fibers. -/
def effectiveDescendAt
    {D : OutcomeDoctrine.{uSemantic}}
    {Source Target : D.Color → Type uState}
    {q : (d : D.Color) → Source d → Target d}
    (Q : EffectiveQuotientMap Source Target q)
    (c : D.Color)
    {Z : Type uState}
    (f : Source c → Z)
    (kernel :
      ∀ x y, q c x = q c y → f x = f y) :
    Target c → Z :=
  fun z =>
    Q.descend
        (fun d => d = c → Z)
        (fun _ x h => by
          cases h
          exact f x)
        (by
          intro d x y hxy
          funext h
          cases h
          exact kernel x y hxy)
        c z rfl

/-- Selected-color elimination has the expected source computation rule. -/
@[simp] theorem effectiveDescendAt_projection
    {D : OutcomeDoctrine.{uSemantic}}
    {Source Target : D.Color → Type uState}
    {q : (d : D.Color) → Source d → Target d}
    (Q : EffectiveQuotientMap Source Target q)
    (c : D.Color)
    {Z : Type uState}
    (f : Source c → Z)
    (kernel :
      ∀ x y, q c x = q c y → f x = f y)
    (x : Source c) :
    effectiveDescendAt Q c f kernel (q c x) = f x := by
  change
    (Q.descend
        (fun d => d = c → Z)
        (fun _ x h => by
          cases h
          exact f x)
        _
        c (q c x)) rfl =
      f x
  rw [Q.descend_comp]

/-- The selected-color factor is uniquely determined by its source
triangle. -/
theorem effectiveDescendAt_unique
    {D : OutcomeDoctrine.{uSemantic}}
    {Source Target : D.Color → Type uState}
    {q : (d : D.Color) → Source d → Target d}
    (Q : EffectiveQuotientMap Source Target q)
    (c : D.Color)
    {Z : Type uState}
    (f : Source c → Z)
    (kernel :
      ∀ x y, q c x = q c y → f x = f y)
    (other : Target c → Z)
    (triangle : ∀ x, other (q c x) = f x) :
    other = effectiveDescendAt Q c f kernel := by
  funext z
  obtain ⟨x, rfl⟩ := Q.surjective c z
  rw [triangle, effectiveDescendAt_projection]

/-- Effective selected-color comparisons have the ordinary identity law. -/
theorem effectiveDescendAt_id
    {D : OutcomeDoctrine.{uSemantic}}
    {Source Target : D.Color → Type uState}
    {q : (d : D.Color) → Source d → Target d}
    (Q : EffectiveQuotientMap Source Target q)
    (c : D.Color) :
    effectiveDescendAt Q c (q c)
        (fun _ _ h => h) =
      id := by
  funext z
  obtain ⟨x, rfl⟩ := Q.surjective c z
  rw [effectiveDescendAt_projection]
  rfl

/-- Effective selected-color comparisons compose in the ordinary order. -/
theorem effectiveDescendAt_comp
    {D : OutcomeDoctrine.{uSemantic}}
    {Source First Second : D.Color → Type uState}
    {qFirst : (d : D.Color) → Source d → First d}
    {qSecond : (d : D.Color) → Source d → Second d}
    (QFirst : EffectiveQuotientMap Source First qFirst)
    (QSecond : EffectiveQuotientMap Source Second qSecond)
    (c : D.Color)
    {Third : Type uState}
    (qThird : Source c → Third)
    (kernelFirstSecond :
      ∀ x y, qFirst c x = qFirst c y →
        qSecond c x = qSecond c y)
    (kernelFirstThird :
      ∀ x y, qFirst c x = qFirst c y →
        qThird x = qThird y)
    (kernelSecondThird :
      ∀ x y, qSecond c x = qSecond c y →
        qThird x = qThird y) :
    effectiveDescendAt QFirst c qThird kernelFirstThird =
      effectiveDescendAt QSecond c qThird kernelSecondThird ∘
        effectiveDescendAt QFirst c (qSecond c)
          kernelFirstSecond := by
  funext z
  obtain ⟨x, rfl⟩ := QFirst.surjective c z
  simp only [Function.comp_apply, effectiveDescendAt_projection]

/-! ## The forced state comparison -/

/-- Fine-to-coarse state comparison for two complete packet state cells.

No coordinate presentation or representative selector enters the
construction. -/
def packetStateMap
    {D : OutcomeDoctrine.{uSemantic}}
    {G H : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}
    (u : DeterministicSystem.Grammar.Inclusion G H)
    (X : DeterministicSystem.{uSemantic, uState, uSemantic} D H O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (FineOpen : Type uFineOpen)
    [DistribLattice FineOpen]
    [BoundedOrder FineOpen]
    (CoarseOpen : Type uCoarseOpen)
    [DistribLattice CoarseOpen]
    [BoundedOrder CoarseOpen]
    (fine :
      CompletePacket.{uSemantic, uState, uScalar, uFineOpen, uData}
        X c k FineOpen)
    (coarse :
      CompletePacket.{uSemantic, uState, uScalar, uCoarseOpen, uData}
        (u.reduct X) c k CoarseOpen) :
    fine.state.quotient.target.State c →
      coarse.state.quotient.target.State c :=
  effectiveDescendAt
    fine.state.quotient.effective c
    (coarse.state.quotient.projection.toState c)
    (fun x y hxy =>
      (coarse.state.kernel_exact x y).2
        (DeterministicSystem.Grammar.fineFuture_le_coarse
          u X c x y
          ((fine.state.kernel_exact x y).1 hxy)))

/-- The state comparison commutes with the two source projections. -/
@[simp] theorem packetStateMap_projection
    {D : OutcomeDoctrine.{uSemantic}}
    {G H : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}
    (u : DeterministicSystem.Grammar.Inclusion G H)
    (X : DeterministicSystem.{uSemantic, uState, uSemantic} D H O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (FineOpen : Type uFineOpen)
    [DistribLattice FineOpen]
    [BoundedOrder FineOpen]
    (CoarseOpen : Type uCoarseOpen)
    [DistribLattice CoarseOpen]
    [BoundedOrder CoarseOpen]
    (fine :
      CompletePacket.{uSemantic, uState, uScalar, uFineOpen, uData}
        X c k FineOpen)
    (coarse :
      CompletePacket.{uSemantic, uState, uScalar, uCoarseOpen, uData}
        (u.reduct X) c k CoarseOpen)
    (x : X.State c) :
    packetStateMap u X c k FineOpen CoarseOpen fine coarse
        (fine.state.quotient.projection.toState c x) =
      coarse.state.quotient.projection.toState c x :=
  effectiveDescendAt_projection _ _ _ _ _

/-- Function-level source triangle. -/
theorem packetStateMap_triangle
    {D : OutcomeDoctrine.{uSemantic}}
    {G H : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}
    (u : DeterministicSystem.Grammar.Inclusion G H)
    (X : DeterministicSystem.{uSemantic, uState, uSemantic} D H O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (FineOpen : Type uFineOpen)
    [DistribLattice FineOpen]
    [BoundedOrder FineOpen]
    (CoarseOpen : Type uCoarseOpen)
    [DistribLattice CoarseOpen]
    [BoundedOrder CoarseOpen]
    (fine :
      CompletePacket.{uSemantic, uState, uScalar, uFineOpen, uData}
        X c k FineOpen)
    (coarse :
      CompletePacket.{uSemantic, uState, uScalar, uCoarseOpen, uData}
        (u.reduct X) c k CoarseOpen) :
    packetStateMap u X c k FineOpen CoarseOpen fine coarse ∘
        fine.state.quotient.projection.toState c =
      coarse.state.quotient.projection.toState c := by
  funext x
  exact packetStateMap_projection
    u X c k FineOpen CoarseOpen fine coarse x

/-- Fixed-carrier state comparison is surjective. -/
theorem packetStateMap_surjective
    {D : OutcomeDoctrine.{uSemantic}}
    {G H : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}
    (u : DeterministicSystem.Grammar.Inclusion G H)
    (X : DeterministicSystem.{uSemantic, uState, uSemantic} D H O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (FineOpen : Type uFineOpen)
    [DistribLattice FineOpen]
    [BoundedOrder FineOpen]
    (CoarseOpen : Type uCoarseOpen)
    [DistribLattice CoarseOpen]
    [BoundedOrder CoarseOpen]
    (fine :
      CompletePacket.{uSemantic, uState, uScalar, uFineOpen, uData}
        X c k FineOpen)
    (coarse :
      CompletePacket.{uSemantic, uState, uScalar, uCoarseOpen, uData}
        (u.reduct X) c k CoarseOpen) :
    Function.Surjective
      (packetStateMap u X c k FineOpen CoarseOpen fine coarse) := by
  intro z
  obtain ⟨x, rfl⟩ :=
    coarse.state.quotient.effective.surjective c z
  exact
    ⟨fine.state.quotient.projection.toState c x,
      packetStateMap_projection
        u X c k FineOpen CoarseOpen fine coarse x⟩

/-- The packet source triangle uniquely determines the state comparison. -/
theorem packetStateMap_unique
    {D : OutcomeDoctrine.{uSemantic}}
    {G H : GeneratorRoster D}
    {O : ObservationDoctrine.{uSemantic, uSemantic} D}
    (u : DeterministicSystem.Grammar.Inclusion G H)
    (X : DeterministicSystem.{uSemantic, uState, uSemantic} D H O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (FineOpen : Type uFineOpen)
    [DistribLattice FineOpen]
    [BoundedOrder FineOpen]
    (CoarseOpen : Type uCoarseOpen)
    [DistribLattice CoarseOpen]
    [BoundedOrder CoarseOpen]
    (fine :
      CompletePacket.{uSemantic, uState, uScalar, uFineOpen, uData}
        X c k FineOpen)
    (coarse :
      CompletePacket.{uSemantic, uState, uScalar, uCoarseOpen, uData}
        (u.reduct X) c k CoarseOpen)
    (other :
      fine.state.quotient.target.State c →
        coarse.state.quotient.target.State c)
    (triangle :
      other ∘ fine.state.quotient.projection.toState c =
        coarse.state.quotient.projection.toState c) :
    other =
      packetStateMap u X c k FineOpen CoarseOpen fine coarse := by
  apply effectiveDescendAt_unique
  intro x
  exact congrFun triangle x

end VerificationKernel.Mechanics.Packet

import VerificationKernel.Mechanics.Core.Crystallization
import VerificationKernel.Mechanics.Core.Paths
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Defs.Basic

/-!
# Independent cells of a complete deterministic packet

Assistant-level encoding of `FMF-LOCAL-024`.

This file defines the selected-color interface of a complete deterministic
packet.  Its state, present output, marked algebras, pointed future module,
operational frame, observation topology, and literal path/recovery data are
supplied independently.  The final packet record contains only the named
incidence and action laws which make those cells one packet.

In particular:

* the future state is an effective realized quotient, not a chosen coordinate
  presentation;
* the present-output datum is not defined from that quotient;
* the three algebra subflags and the three module subspaces are not identified;
* the operational frame is not identified with the observation topology; and
* literal paths are not quotiented by equality of their realized actions.

No comparison category, Section 41 adapter, carrier-changing span, inverse
resolver, or current-output quotient theorem is defined here.
-/

noncomputable section

universe uDoctrine uState uScalar uOpen uData

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

/-! ## State and present-output cells -/

/-- A complete future-state cell at one selected color.

The effective realized quotient is existing core data.  Completeness at the
selected color is the reverse inclusion missing from the general sound-kernel
theorem: its projection kernel is exactly complete-future equivalence. -/
structure CompleteFutureStateCell
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    (X : DeterministicSystem.{uDoctrine, uState, uDoctrine} D G O)
    (c : D.Color) where
  quotient : DeterministicRealizedQuotient X
  kernel_exact :
    ∀ x y : X.State c,
      quotient.projection.toState c x =
          quotient.projection.toState c y ↔
        FutureEquivalent X c x y

/-- The present-output datum is deliberately a separate source-state map.

Whether it respects complete-future equivalence is an explicit packet
cross-law below, rather than a definitional consequence of the state cell. -/
structure CurrentOutputDatum
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    (X : DeterministicSystem.{uDoctrine, uState, uDoctrine} D G O)
    (c : D.Color) where
  Value : Type uData
  read : X.State c → Value

/-! ## Marked algebra and pointed future-module cells -/

/-- Three independently supplied descended algebra subflags, with their
literal marks retained.

The only flag incidences imposed here are
`behavioral ≤ formula` and `base ≤ formula`.  In particular, neither
subalgebra is defined by the other, by the future module, or by its marks. -/
structure MarkedAlgebraCell
    (k : Type uScalar)
    [CommSemiring k]
    (Y : Type uState) where
  behavioral : Subalgebra k (Y → k)
  formula : Subalgebra k (Y → k)
  base : Subalgebra k (Y → k)
  behavioral_le_formula : behavioral ≤ formula
  base_le_formula : base ≤ formula
  BehavioralMark : Type uData
  FormulaMark : Type uData
  BaseMark : Type uData
  behavioralMark : BehavioralMark → behavioral
  formulaMark : FormulaMark → formula
  baseMark : BaseMark → base

/-- A pointed module flag and its declared legal-action closure.

`future_le_of_selected_le_of_stable` is the explicit least-closure clause:
every action-stable submodule containing the selected subspace contains the
future subspace.  Together with `selected_le_future` and `future_stable`, it
states that `future` is exactly the least such closure without choosing a
basis or a finite word bound. -/
structure PointedFutureModuleCell
    (k : Type uScalar)
    [CommSemiring k]
    (Y : Type uState) where
  observation : Submodule k (Y → k)
  selected : Submodule k (Y → k)
  future : Submodule k (Y → k)
  observation_le_selected : observation ≤ selected
  selected_le_future : selected ≤ future
  SeedName : Type uData
  seed : SeedName → selected
  Action : Type uData
  action : Action → Module.End k (Y → k)
  future_stable :
    ∀ a f, f ∈ future → action a f ∈ future
  future_le_of_selected_le_of_stable :
    ∀ N : Submodule k (Y → k),
      selected ≤ N →
      (∀ a f, f ∈ N → action a f ∈ N) →
      future ≤ N

/-! ## Operational frame and observation topology -/

/-- A finite-meet/join operational frame represented on its realized carrier.

The inverse-image operation is allowed to be partial: it preserves bottom,
finite meets, and finite joins, but is not required to send top to top.
`stateAction a x = none` records that the action has no live successor at
`x`; the named outcome strata remain separate data.

The frame action on functions is specified by its on-carrier/off-carrier
semantics.  Its stability and pullback equation are the explicit frame/module
cross-laws used by complete packets. -/
structure OperationalFrameCell
    (k : Type uScalar)
    [CommSemiring k]
    (Y : Type uState)
    (M : PointedFutureModuleCell k Y)
    (Open : Type uOpen)
    [DistribLattice Open]
    [BoundedOrder Open] where
  carrier : Open → Set Y
  carrier_top : carrier ⊤ = Set.univ
  carrier_bot : carrier ⊥ = ∅
  carrier_inf :
    ∀ U V, carrier (U ⊓ V) = carrier U ∩ carrier V
  carrier_sup :
    ∀ U V, carrier (U ⊔ V) = carrier U ∪ carrier V
  stateAction : M.Action → Y → Option Y
  inverseImage : M.Action → Open → Open
  inverseImage_bot :
    ∀ a, inverseImage a ⊥ = ⊥
  inverseImage_inf :
    ∀ a U V,
      inverseImage a (U ⊓ V) =
        inverseImage a U ⊓ inverseImage a V
  inverseImage_sup :
    ∀ a U V,
      inverseImage a (U ⊔ V) =
        inverseImage a U ⊔ inverseImage a V
  inverseImage_carrier :
    ∀ a U x,
      x ∈ carrier (inverseImage a U) ↔
        ∃ y, stateAction a x = some y ∧ y ∈ carrier U
  OutcomeStratum : Type uData
  outcomeOpen : OutcomeStratum → Open
  outcomeCarrier : OutcomeStratum → Set Y
  outcome_exact :
    ∀ s, carrier (outcomeOpen s) = outcomeCarrier s
  frameAction : Open → Module.End k (Y → k)
  frameAction_on :
    ∀ U f x, x ∈ carrier U → frameAction U f x = f x
  frameAction_off :
    ∀ U f x, x ∉ carrier U → frameAction U f x = 0
  frame_preserves_future :
    ∀ U f, f ∈ M.future → frameAction U f ∈ M.future
  frame_pullback_cross :
    ∀ a U f,
      M.action a (frameAction U f) =
        frameAction (inverseImage a U) (M.action a f)

/-- An independently supplied observation topology on the realized state.

The basic observation opens are named and interpreted as open subsets.  No
field compares this topology with the operational frame; any such comparison
must be declared by a later doctrine rather than obtained by definitional
equality. -/
structure ObservationTopologyCell
    (Y : Type uState) where
  topology : TopologicalSpace Y
  BasicObservationOpen : Type uData
  basicCarrier : BasicObservationOpen → Set Y
  basic_isOpen :
    ∀ U, topology.IsOpen (basicCarrier U)

/-! ## Literal path, history, recovery, disposition, and provenance data -/

/-- The totalized result retained by the abstract path-history cell. -/
inductive PathOutcome
    (Y : Type uState)
    (Disposition : Type uData) :
    Type (max uState uData) where
  | live (finish : Y)
  | stopped (disposition : Disposition)

namespace PathOutcome

/-- Sequential execution propagates the first stopped disposition and invokes
the continuation only after a live endpoint. -/
def bind
    {Y : Type uState}
    {Z : Type uState}
    {Disposition : Type uData}
    (result : PathOutcome Y Disposition)
    (next : Y → PathOutcome Z Disposition) :
    PathOutcome Z Disposition :=
  match result with
  | .live y => next y
  | .stopped d => .stopped d

/-- Forget only the stopped disposition, retaining a live endpoint when one
exists. -/
def liveEndpoint
    {Y : Type uState}
    {Disposition : Type uData} :
    PathOutcome Y Disposition → Option Y
  | .live y => some y
  | .stopped _ => none

end PathOutcome

/-- Literal selected-color path data, kept separate from realized action.

`typedPath` records the underlying grammar word but need not be injective:
coefficient or provenance distinctions may retain different literal names
with the same grammar word or endpoint action.  Recovery is likewise an
on-domain realized law, not an equality of literal path names. -/
structure PathRecoveryCell
    {D : OutcomeDoctrine.{uDoctrine}}
    (G : GeneratorRoster D)
    (c : D.Color)
    (Y : Type uState) where
  LiteralName : Type uData
  identity : LiteralName
  compose : LiteralName → LiteralName → LiteralName
  identity_after :
    ∀ p, compose identity p = p
  identity_before :
    ∀ p, compose p identity = p
  compose_assoc :
    ∀ third second first,
      compose third (compose second first) =
        compose (compose third second) first
  typedPath : LiteralName → Path G c c
  typed_identity :
    typedPath identity = Path.nil c
  typed_compose :
    ∀ second first,
      typedPath (compose second first) =
        Path.comp (typedPath second) (typedPath first)
  Disposition : Type uData
  realize : LiteralName → Y → PathOutcome Y Disposition
  realize_identity :
    ∀ x, realize identity x = .live x
  realize_compose :
    ∀ second first x,
      realize (compose second first) x =
        (realize first x).bind (realize second)
  History : LiteralName → Y → Type uData
  history_nonempty :
    ∀ p x, Nonempty (History p x)
  historyOutcome :
    ∀ {p x}, History p x → PathOutcome Y Disposition
  history_realizes :
    ∀ {p x} (h : History p x),
      historyOutcome h = realize p x
  Provenance : Type uData
  provenanceIdentity : Provenance
  provenanceComp : Provenance → Provenance → Provenance
  provenance_identity_after :
    ∀ p, provenanceComp provenanceIdentity p = p
  provenance_identity_before :
    ∀ p, provenanceComp p provenanceIdentity = p
  provenance_assoc :
    ∀ third second first,
      provenanceComp third (provenanceComp second first) =
        provenanceComp (provenanceComp third second) first
  provenance : LiteralName → Provenance
  provenance_identity :
    provenance identity = provenanceIdentity
  provenance_compose :
    ∀ second first,
      provenance (compose second first) =
        provenanceComp (provenance second) (provenance first)
  Recovery : Type uData
  recoveryForward : Recovery → LiteralName
  recoveryBackward : Recovery → LiteralName
  recoveryDomain : Recovery → Set Y
  recovery_after :
    ∀ r x, x ∈ recoveryDomain r →
      realize
          (compose (recoveryBackward r) (recoveryForward r)) x =
        .live x
  recovery_before :
    ∀ r x, x ∈ recoveryDomain r →
      realize
          (compose (recoveryForward r) (recoveryBackward r)) x =
        .live x

/-! ## Complete selected-color packet -/

/-- One complete deterministic packet at a selected color.

Every major cell is supplied as a field.  The remaining fields are explicit
cross-laws: present output is future-invariant; the future module lands in
the formula algebra; literal path actions agree with module composition and
the operational partial action; and each marked algebra subflag is stable
under those path pullbacks. -/
structure CompletePacket
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
    (X : DeterministicSystem.{uDoctrine, uState, uDoctrine} D G O)
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k]
    (Open : Type uOpen)
    [DistribLattice Open]
    [BoundedOrder Open] where
  state : CompleteFutureStateCell X c
  currentOutput :
    CurrentOutputDatum.{uDoctrine, uState, uData} X c
  algebra :
    MarkedAlgebraCell.{uState, uScalar, uData} k
      (state.quotient.target.State c)
  moduleCell :
    PointedFutureModuleCell.{uState, uScalar, uData} k
      (state.quotient.target.State c)
  operationalFrame :
    OperationalFrameCell.{uState, uScalar, uOpen, uData} k
      (state.quotient.target.State c) moduleCell Open
  observationTopology :
    ObservationTopologyCell.{uState, uData}
      (state.quotient.target.State c)
  pathRecovery :
    PathRecoveryCell.{uDoctrine, uState, uData} G c
      (state.quotient.target.State c)
  current_output_future_invariant :
    ∀ x y : X.State c,
      FutureEquivalent X c x y →
        currentOutput.read x = currentOutput.read y
  futureModule_le_formula :
    moduleCell.future ≤ algebra.formula.toSubmodule
  pathAction : pathRecovery.LiteralName → moduleCell.Action
  pathAction_identity :
    moduleCell.action (pathAction pathRecovery.identity) =
      LinearMap.id
  pathAction_compose :
    ∀ second first,
      moduleCell.action
          (pathAction (pathRecovery.compose second first)) =
        (moduleCell.action (pathAction first)).comp
          (moduleCell.action (pathAction second))
  pathStateAction :
    ∀ p,
      operationalFrame.stateAction (pathAction p) =
        fun x => (pathRecovery.realize p x).liveEndpoint
  path_preserves_behavioral :
    ∀ p f, f ∈ algebra.behavioral →
      moduleCell.action (pathAction p) f ∈ algebra.behavioral
  path_preserves_formula :
    ∀ p f, f ∈ algebra.formula →
      moduleCell.action (pathAction p) f ∈ algebra.formula
  path_preserves_base :
    ∀ p f, f ∈ algebra.base →
      moduleCell.action (pathAction p) f ∈ algebra.base

end VerificationKernel.Mechanics.Packet

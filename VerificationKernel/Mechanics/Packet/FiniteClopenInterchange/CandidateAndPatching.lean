import VerificationKernel.Mechanics.Descent.MarkedZeroExtension
import VerificationKernel.Mechanics.Transport.SupportBirthSeam
import VerificationKernel.Mechanics.Packet.FiniteClopenInterchange.FlagBridgesAndFrame

noncomputable section

open Function Set Topology

universe
  uDoctrine uGlobalState uLocalState uScalar
  uGlobalOpen uLocalOpen uData uI uK uReason

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem
open VerificationKernel.Mechanics.Descent

/-! ## Formation-level mixed-variance comparison

Formation now carries the canonical *forward restriction forks*.  In
particular, the six algebra/module maps point from the global flag to the
matching local flag and need not be surjective.  Their inverse pullback
equivalences exist only after exactness.  Atom-patching data is deliberately
absent from this record.

State charts are merely subordinate to the completed-support charts.  The
reverse implication would saturate every state chart by global quotient
classes and force quotient effectivity, destroying the independent Unit 11
state boundary.
-/

/-- A fully typed finite-clopen comparison before any component exactness is
claimed.  Every required map is present, so a value of this type is formed;
noninvertible maps and wrong supplied equations remain possible defects. -/
structure FiniteClopenInterchangeCandidate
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
    (K : Type uK)
    [TopologicalSpace K]
    [CompactSpace K]
    [T2Space K]
    (B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K)
    [Finite B]
    (I : Type uI)
    [Fintype I]
    (chart : I → B)
    (globalPacket :
      CompletePacket.{uDoctrine, uGlobalState, uScalar, uK, uData}
        globalSystem c k B)
    (localPacket :
      CompletePacket.{
        uDoctrine, uLocalState, uScalar, max uI uK, uData}
        localSystem c k (FiniteClopenLocalFrame B chart)) where
  stateFork :
    PacketStateFork globalSystem localSystem c k
      B (FiniteClopenLocalFrame B chart)
      globalPacket localPacket I
  globalOverlay :
    CompletionOverlay globalSystem c k B globalPacket K
  localOverlay :
    CompletionOverlay localSystem c k
      (FiniteClopenLocalFrame B chart) localPacket K
  cover :
    VerificationKernel.Mechanics.Descent.FiniteAtomPatching.GuardCover B chart
  guards_clopen :
    ∀ U : B, IsClopen (U : Set K)
  atlas_chart_refines :
    ∀ (i : I) (x : globalSystem.State c),
      x ∈ stateFork.atlas.chart i →
        globalOverlay.realizedState x ∈ (chart i : Set K)
  PrimitiveName : Type uData
  primitiveExactDomain : PrimitiveName → Set K
  primitivePullback :
    PrimitiveName →
      Σ P : VerificationKernel.Mechanics.Topology.PartialBooleanPullback B B,
        MarkedAdmittedGuardMap B B P
  WordName : Type uData
  wordIdentity : WordName
  wordCompose : WordName → WordName → WordName
  primitiveWord : PrimitiveName → WordName
  wordExactDomain : WordName → Set K
  wordPullback :
    WordName →
      Σ P : VerificationKernel.Mechanics.Topology.PartialBooleanPullback B B,
        MarkedAdmittedGuardMap B B P
  wordPath :
    WordName → globalPacket.pathRecovery.LiteralName
  globalWordCompleted :
    WordName →
      globalOverlay.completedValues →
        globalOverlay.completedValues
  localWordCompleted :
    WordName →
      localOverlay.completedValues →
        localOverlay.completedValues
  completedValueRestriction :
    globalOverlay.completedValues →ₐ[k]
      localOverlay.completedValues
  behavioralRestriction :
    globalPacket.algebra.behavioral →ₐ[k]
      localPacket.algebra.behavioral
  formulaRestriction :
    globalPacket.algebra.formula →ₐ[k]
      localPacket.algebra.formula
  baseRestriction :
    globalPacket.algebra.base →ₐ[k]
      localPacket.algebra.base
  observationRestriction :
    globalPacket.moduleCell.observation →ₗ[k]
      localPacket.moduleCell.observation
  selectedRestriction :
    globalPacket.moduleCell.selected →ₗ[k]
      localPacket.moduleCell.selected
  futureRestriction :
    globalPacket.moduleCell.future →ₗ[k]
      localPacket.moduleCell.future
  currentValueMap :
    globalPacket.currentOutput.Value →
      localPacket.currentOutput.Value
  behavioralMarkMap :
    globalPacket.algebra.BehavioralMark →
      localPacket.algebra.BehavioralMark
  formulaMarkMap :
    globalPacket.algebra.FormulaMark →
      localPacket.algebra.FormulaMark
  baseMarkMap :
    globalPacket.algebra.BaseMark →
      localPacket.algebra.BaseMark
  seedMap :
    globalPacket.moduleCell.SeedName →
      localPacket.moduleCell.SeedName
  actionMap :
    globalPacket.moduleCell.Action →
      localPacket.moduleCell.Action
  outcomeStratumMap :
    globalPacket.operationalFrame.OutcomeStratum →
      localPacket.operationalFrame.OutcomeStratum
  observationBasicMap :
    globalPacket.observationTopology.BasicObservationOpen →
      localPacket.observationTopology.BasicObservationOpen
  legalPathMap :
    globalPacket.pathRecovery.LiteralName →
      localPacket.pathRecovery.LiteralName
  dispositionMap :
    globalPacket.pathRecovery.Disposition →
      localPacket.pathRecovery.Disposition
  endpointHistoryMap :
    ∀ (stateExact : stateFork.atlas.ExactStateSpan)
      (p : globalPacket.pathRecovery.LiteralName)
      (y : globalPacket.state.quotient.target.State c),
      globalPacket.pathRecovery.History p y →
        localPacket.pathRecovery.History
          (legalPathMap p) (stateFork.endpointEquiv stateExact y)
  provenanceMap :
    globalPacket.pathRecovery.Provenance →
      localPacket.pathRecovery.Provenance
  recoveryMap :
    globalPacket.pathRecovery.Recovery →
      localPacket.pathRecovery.Recovery

/-- Exact reasons why the selected comparison cannot yet be typed.  These
are formation failures, not empty comparisons and not false exactness
equations. -/
inductive FiniteClopenUndefinedReason
  | noCommonCompletedAtlas
  | missingPrimitivePullback
  | missingWordPullback
  | missingPacketCell
  | supportBirthRequiresSpan
  | realizedCoverOnly
  | missingExactCozero
  | missingEndpointHistoryComparison
  | missingPathComparison

set_option linter.checkUnivs false in
/-- Unit 12 formation uses the same `undefined`/`formed` type-level split as
the Unit 7 seam.  Missing common atlases, domain representatives, pullbacks,
packet cells, or comparison cells never become empty formed candidates. -/
abbrev FiniteClopenInterchangeFormation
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
    (K : Type uK)
    [TopologicalSpace K]
    [CompactSpace K]
    [T2Space K]
    (B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K)
    [Finite B]
    (I : Type uI)
    [Fintype I]
    (chart : I → B)
    (globalPacket :
      CompletePacket.{uDoctrine, uGlobalState, uScalar, uK, uData}
        globalSystem c k B)
    (localPacket :
      CompletePacket.{
        uDoctrine, uLocalState, uScalar, max uI uK, uData}
        localSystem c k (FiniteClopenLocalFrame B chart))
    (Reason : Type uReason) :=
  VerificationKernel.Mechanics.Transport.SeamFormation Reason
    (FiniteClopenInterchangeCandidate
      globalSystem localSystem c k K B I chart
      globalPacket localPacket)

namespace FiniteClopenInterchangeCandidate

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
    {K : Type uK}
    [TopologicalSpace K]
    [CompactSpace K]
    [T2Space K]
    {B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K}
    [Finite B]
    {I : Type uI}
    [Fintype I]
    {chart : I → B}
    {globalPacket :
      CompletePacket.{uDoctrine, uGlobalState, uScalar, uK, uData}
        globalSystem c k B}
    {localPacket :
      CompletePacket.{
        uDoctrine, uLocalState, uScalar, max uI uK, uData}
        localSystem c k (FiniteClopenLocalFrame B chart)}
    (C :
      FiniteClopenInterchangeCandidate
        globalSystem localSystem c k K B I chart
        globalPacket localPacket)

/-- The canonical state equivalence, available only after the Unit 11 fork
is exact. -/
abbrev stateEquiv
    (stateExact : C.stateFork.atlas.ExactStateSpan) :=
  C.stateFork.endpointEquiv stateExact

/-- The formation-level global-to-local frame equivalence supplied by the
finite completed-support cover. -/
abbrev frameEquiv :=
  finiteClopenFrameEquiv B chart C.cover

/-- Native completed-support result of one selected primitive.  Unlike its
scalar zero extension, this `Option K` value still detects the native endpoint
when the scalar semiring is trivial and at nonrealized completion points. -/
def completedPrimitiveResult
    (a : C.PrimitiveName)
    (z : K) :
    Option K := by
  letI := (C.primitivePullback a).2.domainDecidable z
  exact
    if hz :
        z ∈
          ((((C.primitivePullback a).1.domain : B)) : Set K)
    then
      some ((C.primitivePullback a).2.nativeMap ⟨z, hz⟩)
    else
      none

@[simp]
theorem completedPrimitiveResult_of_mem
    (a : C.PrimitiveName)
    (z : K)
    (hz :
      z ∈
        ((((C.primitivePullback a).1.domain : B)) : Set K)) :
    C.completedPrimitiveResult a z =
      some ((C.primitivePullback a).2.nativeMap ⟨z, hz⟩) := by
  simp [completedPrimitiveResult, hz]

@[simp]
theorem completedPrimitiveResult_of_not_mem
    (a : C.PrimitiveName)
    (z : K)
    (hz :
      z ∉
        ((((C.primitivePullback a).1.domain : B)) : Set K)) :
    C.completedPrimitiveResult a z = none := by
  simp [completedPrimitiveResult, hz]

/-- Native completed-support result of one selected word.  This forgets only
the stopped disposition; the packet path cell retains that disposition
separately. -/
def completedWordResult
    (w : C.WordName)
    (z : K) :
    Option K := by
  letI := (C.wordPullback w).2.domainDecidable z
  exact
    if hz :
        z ∈
          ((((C.wordPullback w).1.domain : B)) : Set K)
    then
      some ((C.wordPullback w).2.nativeMap ⟨z, hz⟩)
    else
      none

@[simp]
theorem completedWordResult_of_mem
    (w : C.WordName)
    (z : K)
    (hz :
      z ∈
        ((((C.wordPullback w).1.domain : B)) : Set K)) :
    C.completedWordResult w z =
      some ((C.wordPullback w).2.nativeMap ⟨z, hz⟩) := by
  simp [completedWordResult, hz]

@[simp]
theorem completedWordResult_of_not_mem
    (w : C.WordName)
    (z : K)
    (hz :
      z ∉
        ((((C.wordPullback w).1.domain : B)) : Set K)) :
    C.completedWordResult w z = none := by
  simp [completedWordResult, hz]

/-! ## Finite-clopen sufficiency for the six restriction forks -/

/-- The completed-support square forced by state exactness and the raw dense
support square. -/
theorem supportSquare
    (stateExact : C.stateFork.atlas.ExactStateSpan)
    (rawSquare :
      ∀ x : globalSystem.State c,
        C.localOverlay.realizedState (C.stateFork.sourceState x) =
          C.globalOverlay.realizedState x)
    (y : globalPacket.state.quotient.target.State c) :
    C.localOverlay.completedState (C.stateEquiv stateExact y) =
      C.globalOverlay.completedState y :=
  completionSupportSquare_of_raw
    C.stateFork C.globalOverlay C.localOverlay
    stateExact rawSquare y

/-- Six independent atom-patching certificates for the six formed forward
restriction maps.  This is sufficient data, never formation data. -/
structure FlagPatching where
  mask :
    VerificationKernel.Mechanics.Descent.FiniteAtomPatching.BooleanMaskAction B k
  behavioralBridge :
    SubalgebraFlagBridge B chart mask
      globalPacket.algebra.behavioral
      localPacket.algebra.behavioral
  formulaBridge :
    SubalgebraFlagBridge B chart mask
      globalPacket.algebra.formula
      localPacket.algebra.formula
  baseBridge :
    SubalgebraFlagBridge B chart mask
      globalPacket.algebra.base
      localPacket.algebra.base
  observationBridge :
    SubmoduleFlagBridge B chart mask
      globalPacket.moduleCell.observation
      localPacket.moduleCell.observation
  selectedBridge :
    SubmoduleFlagBridge B chart mask
      globalPacket.moduleCell.selected
      localPacket.moduleCell.selected
  futureBridge :
    SubmoduleFlagBridge B chart mask
      globalPacket.moduleCell.future
      localPacket.moduleCell.future
  behavioral_restriction :
    C.behavioralRestriction =
      behavioralBridge.globalEquivLocal.toAlgHom
  formula_restriction :
    C.formulaRestriction =
      formulaBridge.globalEquivLocal.toAlgHom
  base_restriction :
    C.baseRestriction =
      baseBridge.globalEquivLocal.toAlgHom
  observation_restriction :
    C.observationRestriction =
      observationBridge.globalEquivLocal.toLinearMap
  selected_restriction :
    C.selectedRestriction =
      selectedBridge.globalEquivLocal.toLinearMap
  future_restriction :
    C.futureRestriction =
      futureBridge.globalEquivLocal.toLinearMap
  behavioral_semantic :
    behavioralBridge.IsSemantic
      C.globalOverlay.completedState
      C.localOverlay.completedState
  formula_semantic :
    formulaBridge.IsSemantic
      C.globalOverlay.completedState
      C.localOverlay.completedState
  base_semantic :
    baseBridge.IsSemantic
      C.globalOverlay.completedState
      C.localOverlay.completedState
  observation_semantic :
    observationBridge.IsSemantic
      C.globalOverlay.completedState
      C.localOverlay.completedState
  selected_semantic :
    selectedBridge.IsSemantic
      C.globalOverlay.completedState
      C.localOverlay.completedState
  future_semantic :
    futureBridge.IsSemantic
      C.globalOverlay.completedState
      C.localOverlay.completedState

end FiniteClopenInterchangeCandidate

end VerificationKernel.Mechanics.Packet

end

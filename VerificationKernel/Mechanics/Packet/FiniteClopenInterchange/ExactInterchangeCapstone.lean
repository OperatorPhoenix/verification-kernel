import VerificationKernel.Mechanics.Packet.FiniteClopenInterchange.DerivedFlagSquares

noncomputable section

open Function Set Topology

universe uDoctrine uGlobalState uLocalState uScalar uGlobalOpen uLocalOpen uData uI uK uReason

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core VerificationKernel.Mechanics.Core.DeterministicSystem VerificationKernel.Mechanics.Descent

namespace FiniteClopenInterchangeCandidate

variable {D : OutcomeDoctrine.{uDoctrine}} {G : GeneratorRoster D}
  {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
  {globalSystem : DeterministicSystem.{uDoctrine, uGlobalState, uDoctrine} D G O}
  {localSystem : DeterministicSystem.{uDoctrine, uLocalState, uDoctrine} D G O}
  {c : D.Color} {k : Type uScalar} [CommSemiring k]
  {K : Type uK} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {B : VerificationKernel.Mechanics.Topology.ConcreteGuardAlgebra K} [Finite B]
  {I : Type uI} [Fintype I] {chart : I → B}
  {globalPacket : CompletePacket.{uDoctrine, uGlobalState, uScalar, uK, uData} globalSystem c k B}
  {localPacket : CompletePacket.{uDoctrine, uLocalState, uScalar, max uI uK, uData}
    localSystem c k (FiniteClopenLocalFrame B chart)}
  (C : FiniteClopenInterchangeCandidate globalSystem localSystem c k K B I chart
    globalPacket localPacket)

/-! ## Canonical complete-packet interchange capstone -/

/-- The cross-laws forced by exactness of the already formed canonical
comparison.  This record packages the genuinely derived support, incidence,
frame, state, forward action, and contravariant path squares. -/
structure DerivedCrossLaws (E : C.IsExact) : Prop where
  completed_support :
    ∀ y : globalPacket.state.quotient.target.State c,
      C.localOverlay.completedState (C.stateEquiv E.state y) =
        C.globalOverlay.completedState y
  behavioral_formula :
    ∀ f : globalPacket.algebra.behavioral,
      C.formulaRestriction
          ⟨f.1,
            globalPacket.algebra.behavioral_le_formula f.property⟩ =
        ⟨(C.behavioralRestriction f).1,
          localPacket.algebra.behavioral_le_formula
            (C.behavioralRestriction f).property⟩
  base_formula :
    ∀ f : globalPacket.algebra.base,
      C.formulaRestriction
          ⟨f.1, globalPacket.algebra.base_le_formula f.property⟩ =
        ⟨(C.baseRestriction f).1,
          localPacket.algebra.base_le_formula
            (C.baseRestriction f).property⟩
  observation_selected :
    ∀ f : globalPacket.moduleCell.observation,
      C.selectedRestriction
          ⟨f.1,
            globalPacket.moduleCell.observation_le_selected f.property⟩ =
        ⟨(C.observationRestriction f).1,
          localPacket.moduleCell.observation_le_selected
            (C.observationRestriction f).property⟩
  selected_future :
    ∀ f : globalPacket.moduleCell.selected,
      C.futureRestriction
          ⟨f.1,
            globalPacket.moduleCell.selected_le_future f.property⟩ =
        ⟨(C.selectedRestriction f).1,
          localPacket.moduleCell.selected_le_future
            (C.selectedRestriction f).property⟩
  future_formula :
    ∀ f : globalPacket.moduleCell.future,
      C.formulaRestriction
          ⟨f.1, globalPacket.futureModule_le_formula f.property⟩ =
        ⟨(C.futureRestriction f).1,
          localPacket.futureModule_le_formula
            (C.futureRestriction f).property⟩
  frame_action :
    ∀ (U : B)
      (f : globalPacket.state.quotient.target.State c → k)
      (y : globalPacket.state.quotient.target.State c),
      localPacket.operationalFrame.frameAction
          (C.frameEquiv U)
          (fun z => f ((C.stateEquiv E.state).symm z))
          (C.stateEquiv E.state y) =
        globalPacket.operationalFrame.frameAction U f y
  ambient_action :
    ∀ (a : globalPacket.moduleCell.Action)
      (f : globalPacket.state.quotient.target.State c → k)
      (y : globalPacket.state.quotient.target.State c),
      localPacket.moduleCell.action
          (C.actionMap a)
          (fun z => f ((C.stateEquiv E.state).symm z))
          (C.stateEquiv E.state y) =
        globalPacket.moduleCell.action a f y
  state_action :
    ∀ (a : globalPacket.moduleCell.Action)
      (y : globalPacket.state.quotient.target.State c),
      Option.map (C.stateEquiv E.state)
          (globalPacket.operationalFrame.stateAction a y) =
        localPacket.operationalFrame.stateAction
          (C.actionMap a) (C.stateEquiv E.state y)
  state_apex :
    ∀ q : Quotient C.stateFork.atlas.actualGenerated,
      C.stateEquiv E.state
          (C.stateFork.apexToGlobalState q) =
        C.stateFork.apexToLocalState q
  path_state_action :
    ∀ (p : globalPacket.pathRecovery.LiteralName)
      (y : globalPacket.state.quotient.target.State c),
      Option.map (C.stateEquiv E.state)
          (globalPacket.operationalFrame.stateAction
            (globalPacket.pathAction p)
            y) =
        localPacket.operationalFrame.stateAction
          (localPacket.pathAction (C.legalPathMap p))
          (C.stateEquiv E.state y)
  future_path :
    ∀ (p : globalPacket.pathRecovery.LiteralName)
      (f : globalPacket.moduleCell.future),
      C.futureRestriction
          ⟨globalPacket.moduleCell.action
              (globalPacket.pathAction p) f,
            globalPacket.moduleCell.future_stable
              (globalPacket.pathAction p) f f.property⟩ =
        ⟨localPacket.moduleCell.action
            (localPacket.pathAction (C.legalPathMap p))
            (C.futureRestriction f),
          localPacket.moduleCell.future_stable
            (localPacket.pathAction (C.legalPathMap p))
            (C.futureRestriction f)
            (C.futureRestriction f).property⟩
  future_path_inverse :
    ∀ (p : globalPacket.pathRecovery.LiteralName)
      (f : localPacket.moduleCell.future),
      C.futureEquiv E
          ⟨localPacket.moduleCell.action
              (localPacket.pathAction (C.legalPathMap p)) f,
            localPacket.moduleCell.future_stable
              (localPacket.pathAction (C.legalPathMap p))
              f f.property⟩ =
        ⟨globalPacket.moduleCell.action
            (globalPacket.pathAction p)
            (C.futureEquiv E f),
          globalPacket.moduleCell.future_stable
            (globalPacket.pathAction p)
            (C.futureEquiv E f)
            (C.futureEquiv E f).property⟩
  behavioral_path_inverse :
    ∀ (p : globalPacket.pathRecovery.LiteralName)
      (f : localPacket.algebra.behavioral),
      C.behavioralEquiv E
          ⟨localPacket.moduleCell.action
              (localPacket.pathAction (C.legalPathMap p)) f,
            localPacket.path_preserves_behavioral
              (C.legalPathMap p) f f.property⟩ =
        ⟨globalPacket.moduleCell.action
            (globalPacket.pathAction p)
            (C.behavioralEquiv E f),
          globalPacket.path_preserves_behavioral
            p (C.behavioralEquiv E f)
            (C.behavioralEquiv E f).property⟩
  formula_path_inverse :
    ∀ (p : globalPacket.pathRecovery.LiteralName)
      (f : localPacket.algebra.formula),
      C.formulaEquiv E
          ⟨localPacket.moduleCell.action
              (localPacket.pathAction (C.legalPathMap p)) f,
            localPacket.path_preserves_formula
              (C.legalPathMap p) f f.property⟩ =
        ⟨globalPacket.moduleCell.action
            (globalPacket.pathAction p)
            (C.formulaEquiv E f),
          globalPacket.path_preserves_formula
            p (C.formulaEquiv E f)
            (C.formulaEquiv E f).property⟩
  base_path_inverse :
    ∀ (p : globalPacket.pathRecovery.LiteralName)
      (f : localPacket.algebra.base),
      C.baseEquiv E
          ⟨localPacket.moduleCell.action
              (localPacket.pathAction (C.legalPathMap p)) f,
            localPacket.path_preserves_base
              (C.legalPathMap p) f f.property⟩ =
        ⟨globalPacket.moduleCell.action
            (globalPacket.pathAction p)
            (C.baseEquiv E f),
          globalPacket.path_preserves_base
            p (C.baseEquiv E f)
            (C.baseEquiv E f).property⟩

theorem derivedCrossLaws
    (E : C.IsExact) :
    C.DerivedCrossLaws E where
  completed_support := E.completedSupportSquare
  behavioral_formula := E.behavioral_formula_incidence
  base_formula := E.base_formula_incidence
  observation_selected := E.observation_selected_incidence
  selected_future := E.selected_future_incidence
  future_formula := E.future_formula_incidence
  frame_action := E.frameAction_naturality
  ambient_action := E.actions_intertwine_ambient
  state_action := E.state_actions_intertwine
  state_apex := E.stateEquiv_apex
  path_state_action := E.pathStateAction_naturality
  future_path := E.future_path_stability
  future_path_inverse := E.future_path_stability_inverse
  behavioral_path_inverse := E.behavioral_path_stability_inverse
  formula_path_inverse := E.formula_path_stability_inverse
  base_path_inverse := E.base_path_stability_inverse

/-- The canonical exact complete-packet comparison.  Its component
equivalences are definitions below, so no arbitrary endpoint isomorphism can
be substituted for the comparison selected at formation. -/
structure ExactInterchange : Prop where
  exact : C.IsExact
  cross : C.DerivedCrossLaws exact

/-- Assemble the canonical exact comparison from exactness of the formed
candidate. -/
theorem assembleExact
    (E : C.IsExact) :
    C.ExactInterchange :=
  ⟨E, C.derivedCrossLaws E⟩

/-- Finite-clopen atom patching plus the supplied typed packet cells is the
candidatewise sufficient theorem.  Closure of the permanent Unit 12 control
roster is a separate calibration result. -/
theorem finiteClopenInterchange
    (P : C.FlagPatching)
    (S : C.SuppliedExactCells) :
    C.ExactInterchange :=
  C.assembleExact (C.exact_of_flagPatching P S)

/-- Instancewise converse: exactness of this already formed canonical
comparison projects to every retained component.  This says nothing about
minimality or necessity of the H0--H8 presentation roster. -/
theorem exactInterchange_iff :
    Nonempty C.ExactInterchange ↔ C.IsExact :=
  ⟨fun ⟨E⟩ => E.exact, fun h => ⟨C.assembleExact h⟩⟩

/-- A formed candidate is defective exactly when its complete exactness
predicate fails.  Formation itself is handled separately by
`FiniteClopenInterchangeFormation`. -/
def IsDefect : Prop :=
  ¬ C.IsExact

namespace ExactInterchange

variable (E : C.ExactInterchange)

/-- Covariant realized-state component, fixed canonically by Unit 11. -/
abbrev state :=
  C.stateEquiv E.exact.state

/-- The common completed support is literal; its covariant component is the
identity homeomorphism. -/
abbrev completedSupport : K ≃ₜ K :=
  Homeomorph.refl K

/-- The canonical frame component has inverse-image variance. -/
abbrev frame :=
  C.frameEquiv.symm

/-- Forward global-to-local restriction mate for the frame component. -/
abbrev frameRestriction :=
  C.frameEquiv

/-- The state equivalence is also the canonical homeomorphism for the two
independently supplied observation topologies. -/
noncomputable def observationState :
    ExplicitHomeomorph
      (globalPacket.state.quotient.target.State c)
      (localPacket.state.quotient.target.State c)
      globalPacket.observationTopology.topology
      localPacket.observationTopology.topology where
  toEquiv := C.stateEquiv E.exact.state
  continuous_toFun := E.exact.observation_continuous
  continuous_invFun := E.exact.observation_continuous_inverse

/-- Six contravariant flag components. -/
abbrev behavioral :=
  C.behavioralEquiv E.exact

abbrev formula :=
  C.formulaEquiv E.exact

abbrev base :=
  C.baseEquiv E.exact

abbrev observation :=
  C.observationEquiv E.exact

abbrev selected :=
  C.selectedEquiv E.exact

abbrev future :=
  C.futureEquiv E.exact

/-- Remaining formed bijections, all built from the exact component maps
rather than chosen independently. -/
noncomputable def completedValueRestrictionEquiv :
    C.globalOverlay.completedValues ≃ₐ[k]
      C.localOverlay.completedValues :=
  AlgEquiv.ofBijective
    C.completedValueRestriction
    E.exact.completed_values_bijective

/-- Selected completed values are contravariant in the canonical mixed
comparison. -/
noncomputable def completedValues :
    C.localOverlay.completedValues ≃ₐ[k]
      C.globalOverlay.completedValues :=
  (completedValueRestrictionEquiv C E).symm

noncomputable def currentValues :
    globalPacket.currentOutput.Value ≃
      localPacket.currentOutput.Value :=
  Equiv.ofBijective
    C.currentValueMap E.exact.current_values_bijective

noncomputable def behavioralMarks :
    globalPacket.algebra.BehavioralMark ≃
      localPacket.algebra.BehavioralMark :=
  Equiv.ofBijective
    C.behavioralMarkMap E.exact.behavioral_marks_bijective

noncomputable def formulaMarks :
    globalPacket.algebra.FormulaMark ≃
      localPacket.algebra.FormulaMark :=
  Equiv.ofBijective
    C.formulaMarkMap E.exact.formula_marks_bijective

noncomputable def baseMarks :
    globalPacket.algebra.BaseMark ≃
      localPacket.algebra.BaseMark :=
  Equiv.ofBijective
    C.baseMarkMap E.exact.base_marks_bijective

noncomputable def seeds :
    globalPacket.moduleCell.SeedName ≃
      localPacket.moduleCell.SeedName :=
  Equiv.ofBijective C.seedMap E.exact.seeds_bijective

noncomputable def actions :
    globalPacket.moduleCell.Action ≃
      localPacket.moduleCell.Action :=
  Equiv.ofBijective C.actionMap E.exact.actions_bijective

noncomputable def outcomeStrata :
    globalPacket.operationalFrame.OutcomeStratum ≃
      localPacket.operationalFrame.OutcomeStratum :=
  Equiv.ofBijective
    C.outcomeStratumMap E.exact.outcome_strata_bijective

noncomputable def observationBasics :
    globalPacket.observationTopology.BasicObservationOpen ≃
      localPacket.observationTopology.BasicObservationOpen :=
  Equiv.ofBijective
    C.observationBasicMap E.exact.observation_basics_bijective

/-- The closure-word roster covers exactly the literal F2 path roster. -/
noncomputable def wordPaths :
    C.WordName ≃ globalPacket.pathRecovery.LiteralName :=
  Equiv.ofBijective C.wordPath E.exact.word_paths_bijective

noncomputable def legalPaths :
    globalPacket.pathRecovery.LiteralName ≃
      localPacket.pathRecovery.LiteralName :=
  Equiv.ofBijective C.legalPathMap E.exact.legal_paths_bijective

noncomputable def dispositions :
    globalPacket.pathRecovery.Disposition ≃
      localPacket.pathRecovery.Disposition :=
  Equiv.ofBijective
    C.dispositionMap E.exact.dispositions_bijective

noncomputable def histories
    (p : globalPacket.pathRecovery.LiteralName)
    (y : globalPacket.state.quotient.target.State c) :
    globalPacket.pathRecovery.History p y ≃
      localPacket.pathRecovery.History
        (C.legalPathMap p) (C.stateEquiv E.exact.state y) :=
  Equiv.ofBijective
    (C.endpointHistoryMap E.exact.state p y)
    (E.exact.histories_bijective p y)

noncomputable def provenances :
    globalPacket.pathRecovery.Provenance ≃
      localPacket.pathRecovery.Provenance :=
  Equiv.ofBijective
    C.provenanceMap E.exact.provenances_bijective

noncomputable def recoveries :
    globalPacket.pathRecovery.Recovery ≃
      localPacket.pathRecovery.Recovery :=
  Equiv.ofBijective C.recoveryMap E.exact.recoveries_bijective

end ExactInterchange

end FiniteClopenInterchangeCandidate

/-!
## Boundary

The formed comparison, its six finite-clopen flag-patching certificates, and
the canonical exactness assembly are typed.  Every action is compared on the
ambient function space and on states; primitive names enter the actual typed
grammar through length-one word paths, every length-one literal path has a
primitive name, and the closure-word roster is equivalent to the literal F2
path roster.  Guard pullbacks, native partial results, scalar zero
extensions, completed values, endpoint-indexed histories, dispositions,
provenance, and recoveries are linked to that literal packet.

F2's receipt surface is exactly its typed histories, dispositions,
provenance, and recovery data.  A future theorem may add Unit 4 nonthin raw
graph receipts as a separate typed extension; no opaque receipt or
higher-coherence predicate is part of this theorem.

Formation is still not exactness, and finite Boolean patching constructs only
the six restriction equivalences.  Unit 12 is not closed until the nontrivial
exact Section 41 plant and the permanent exact/defect/undefined controls are
independently checked.
-/

end VerificationKernel.Mechanics.Packet

end

import VerificationKernel.Mechanics.Transport.CarrierChangingSpan

/-!
# Finite strict span coherence and independent receipt axes

F3 Unit 6.  Four selected carriers determine four separately typed
three-stage comparisons.  This file proves the representative-choice-free
four-stage reassociation law, records every required missing-thread roster,
and keeps typed strata, behavior/mechanism grains, and operational receipts
as independent data.

The scope is deliberately finite and strict.  There is no selected-witness
category, general pseudofunctor, complete-packet transport, algebra or
module base change, or support-birth seam in this file.
-/

universe uI uJ uK uL

namespace VerificationKernel.Mechanics.Transport

/-! ## Selected identities and normal unit comparators -/

/-- The selected identity embedding on a quotient carrier. -/
def selectedIdentity
    {A : Type uI}
    (E : Setoid A) :
    SelectedCarrierEmbedding A A E E where
  embedding := {
    toFun := id
    inj' := by
      intro x y h
      exact h
  }
  refines := by
    intro x y h
    exact h

namespace selectedIdentity

variable
    {A : Type uI}
    {B : Type uJ}
    {E_A : Setoid A}
    {E_B : Setoid B}

/-- Canonical forward identification `C_II -> Q_I`. -/
def toQuotient
    (E : Setoid A) :
    (selectedIdentity E).Apex → Quotient E :=
  (selectedIdentity E).fineLeg

/-- Canonical inverse identification `Q_I -> C_II`, defined by quotient
elimination rather than a chosen representative. -/
def fromQuotient
    (E : Setoid A) :
    Quotient E → (selectedIdentity E).Apex :=
  Quotient.lift
    (fun x =>
      Quotient.mk (selectedIdentity E).pulled x)
    (fun _ _ h => Quotient.sound h)

/-- The identity apex is canonically the state quotient.  Both directions
are representative-choice-free. -/
def apexEquiv
    (E : Setoid A) :
    (selectedIdentity E).Apex ≃ Quotient E where
  toFun := toQuotient E
  invFun := fromQuotient E
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => rfl
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => rfl

/-- The strict chain expressing composition on the source side by an
identity witness. -/
def rightUnitChain
    (ρ : SelectedCarrierEmbedding A B E_A E_B) :
    StrictCarrierChain A A B E_A E_A E_B where
  lower := selectedIdentity E_A
  upper := ρ

/-- The strict chain expressing composition on the target side by an
identity witness. -/
def leftUnitChain
    (ρ : SelectedCarrierEmbedding A B E_A E_B) :
    StrictCarrierChain A B B E_A E_B E_B where
  lower := ρ
  upper := selectedIdentity E_B

/-- The source-identity comparator is bijective. -/
theorem rightUnitKappa_bijective
    (ρ : SelectedCarrierEmbedding A B E_A E_B) :
    Function.Bijective (rightUnitChain ρ).kappa := by
  refine
    ⟨(rightUnitChain ρ).kappa_injective, ?_⟩
  apply
    (rightUnitChain ρ).threadComparison
      |>.kappa_surjective_of_threadLift
  intro y x _
  exact
    ⟨y,
      (rightUnitChain ρ).threadComparison.fine.refl y⟩

/-- The target-identity comparator is bijective. -/
theorem leftUnitKappa_bijective
    (ρ : SelectedCarrierEmbedding A B E_A E_B) :
    Function.Bijective (leftUnitChain ρ).kappa := by
  refine
    ⟨(leftUnitChain ρ).kappa_injective, ?_⟩
  apply
    (leftUnitChain ρ).threadComparison
      |>.kappa_surjective_of_threadLift
  intro y x h
  exact ⟨x, h⟩

end selectedIdentity

/-! ## A selected four-carrier tower -/

/-- Four carriers with three adjacent, strictly composable selected
embeddings.  Every nonadjacent witness used below is the literal composite
of these three fields. -/
structure StrictFourCarrierTower
    (I : Type uI)
    (J : Type uJ)
    (K : Type uK)
    (L : Type uL)
    (E_I : Setoid I)
    (E_J : Setoid J)
    (E_K : Setoid K)
    (E_L : Setoid L) where
  stepJI : SelectedCarrierEmbedding I J E_I E_J
  stepKJ : SelectedCarrierEmbedding J K E_J E_K
  stepLK : SelectedCarrierEmbedding K L E_K E_L

namespace StrictFourCarrierTower

variable
    {I : Type uI}
    {J : Type uJ}
    {K : Type uK}
    {L : Type uL}
    {E_I : Setoid I}
    {E_J : Setoid J}
    {E_K : Setoid K}
    {E_L : Setoid L}
    (T : StrictFourCarrierTower I J K L E_I E_J E_K E_L)

/-- The consecutive comparison on `I -> J -> K` (`210`). -/
def chainKJI :
    StrictCarrierChain I J K E_I E_J E_K where
  lower := T.stepJI
  upper := T.stepKJ

/-- The consecutive comparison on `J -> K -> L` (`321`). -/
def chainLKJ :
    StrictCarrierChain J K L E_J E_K E_L where
  lower := T.stepKJ
  upper := T.stepLK

/-- The skipped comparison on `I -> J -> L` (`310`). -/
def chainLJI :
    StrictCarrierChain I J L E_I E_J E_L where
  lower := T.stepJI
  upper := T.stepLK.comp T.stepKJ

/-- The skipped comparison on `I -> K -> L` (`320`). -/
def chainLKI :
    StrictCarrierChain I K L E_I E_K E_L where
  lower := T.stepKJ.comp T.stepJI
  upper := T.stepLK

/-- The literal three-step selected composite `I -> L`. -/
def directEmbedding :
    SelectedCarrierEmbedding I L E_I E_L :=
  T.stepLK.comp (T.stepKJ.comp T.stepJI)

/-! ## The reassociated three-span apex -/

/-- The common direct apex `C_LI`. -/
abbrev DirectApex :=
  T.directEmbedding.Apex

/-- The explicitly reassociated apex
`C_LK x_{Q_K} C_KJ x_{Q_J} C_JI`.

The tuple is right-associated merely as a Lean presentation; both matching
equations are retained as fields of the subtype. -/
abbrev ThreeSpanApex :=
  {
    p :
      T.stepLK.Apex ×
        (T.stepKJ.Apex × T.stepJI.Apex) //
    T.stepLK.coarseLeg p.1 =
        T.stepKJ.fineLeg p.2.1 ∧
      T.stepKJ.coarseLeg p.2.1 =
        T.stepJI.fineLeg p.2.2
  }

/-- The common representative-level direct-class formula for both
reassociation routes. -/
def threeSpanPoint
    (x : I) :
    T.ThreeSpanApex :=
  ⟨
    (Quotient.mk T.stepLK.pulled
        (T.stepKJ.embedding (T.stepJI.embedding x)),
      (Quotient.mk T.stepKJ.pulled
          (T.stepJI.embedding x),
        Quotient.mk T.stepJI.pulled x)),
    ⟨rfl, rfl⟩
  ⟩

/-- Left reassociation:
`kappa_LKI`, followed by `1 x kappa_KJI`. -/
def leftRoute
    (q : T.DirectApex) :
    T.ThreeSpanApex := by
  let outer := T.chainLKI.kappa q
  let inner := T.chainKJI.kappa outer.1.2
  refine
    ⟨(outer.1.1, (inner.1.1, inner.1.2)), ?_⟩
  constructor
  · calc
      T.stepLK.coarseLeg outer.1.1 =
          (T.stepKJ.comp T.stepJI).fineLeg outer.1.2 :=
        outer.2
      _ = T.stepKJ.fineLeg inner.1.1 :=
        (T.chainKJI.kappa_fine_triangle outer.1.2).symm
  · exact inner.2

/-- Right reassociation:
`kappa_LJI`, followed by `kappa_LKJ x 1`. -/
def rightRoute
    (q : T.DirectApex) :
    T.ThreeSpanApex := by
  let outer := T.chainLJI.kappa q
  let inner := T.chainLKJ.kappa outer.1.1
  refine
    ⟨(inner.1.1, (inner.1.2, outer.1.2)), ?_⟩
  constructor
  · exact inner.2
  · calc
      T.stepKJ.coarseLeg inner.1.2 =
          T.chainLKJ.directCoarseLeg outer.1.1 :=
        T.chainLKJ.kappa_coarse_triangle outer.1.1
      _ = (T.stepLK.comp T.stepKJ).coarseLeg outer.1.1 :=
        rfl
      _ = T.stepJI.fineLeg outer.1.2 :=
        outer.2

@[simp]
theorem leftRoute_mk
    (x : I) :
    T.leftRoute
        (Quotient.mk T.directEmbedding.pulled x) =
      T.threeSpanPoint x := by
  rfl

@[simp]
theorem rightRoute_mk
    (x : I) :
    T.rightRoute
        (Quotient.mk T.directEmbedding.pulled x) =
      T.threeSpanPoint x := by
  rfl

/-- Both compositor routes have the same direct-class formula, without
choosing a representative of any quotient class. -/
theorem reassociation_routes_agree
    (q : T.DirectApex) :
    T.leftRoute q = T.rightRoute q := by
  induction q using Quotient.inductionOn with
  | _ x =>
      rw [T.leftRoute_mk, T.rightRoute_mk]

/-! ## The full four-compositor exactness audit -/

/-- Consecutive roster `Omega_210`. -/
abbrev Missing210 :
    Set T.chainKJI.PullbackApex :=
  T.chainKJI.MissingThreads

/-- Consecutive roster `Omega_321`. -/
abbrev Missing321 :
    Set T.chainLKJ.PullbackApex :=
  T.chainLKJ.MissingThreads

/-- Skipped roster `Omega_310`. -/
abbrev Missing310 :
    Set T.chainLJI.PullbackApex :=
  T.chainLJI.MissingThreads

/-- Skipped roster `Omega_320`. -/
abbrev Missing320 :
    Set T.chainLKI.PullbackApex :=
  T.chainLKI.MissingThreads

/-- Pseudo-exactness at this selected four-object tower means bijectivity of
all four separately formed compositors, including the two skipped triples. -/
def TowerPseudo : Prop :=
  Function.Bijective T.chainKJI.kappa ∧
    Function.Bijective T.chainLKJ.kappa ∧
    Function.Bijective T.chainLJI.kappa ∧
    Function.Bijective T.chainLKI.kappa

/-- The four positive realized Beck--Chevalley laws.  Unlike complement
emptiness, these saturation equalities expose the constructive lifting
content of every required compositor. -/
def FourSaturationLaws : Prop :=
  ThreadComparison.SetoidSaturation
        T.chainKJI.threadComparison.coarse
        T.chainKJI.threadComparison.OldImage =
      ThreadComparison.SetoidSaturation
        T.chainKJI.threadComparison.fine
        T.chainKJI.threadComparison.OldImage ∧
    ThreadComparison.SetoidSaturation
        T.chainLKJ.threadComparison.coarse
        T.chainLKJ.threadComparison.OldImage =
      ThreadComparison.SetoidSaturation
        T.chainLKJ.threadComparison.fine
        T.chainLKJ.threadComparison.OldImage ∧
    ThreadComparison.SetoidSaturation
        T.chainLJI.threadComparison.coarse
        T.chainLJI.threadComparison.OldImage =
      ThreadComparison.SetoidSaturation
        T.chainLJI.threadComparison.fine
        T.chainLJI.threadComparison.OldImage ∧
    ThreadComparison.SetoidSaturation
        T.chainLKI.threadComparison.coarse
        T.chainLKI.threadComparison.OldImage =
      ThreadComparison.SetoidSaturation
        T.chainLKI.threadComparison.fine
        T.chainLKI.threadComparison.OldImage

/-- Choice-free positive classification of selected four-stage
pseudo-exactness by the four realized saturation laws. -/
theorem towerPseudo_iff_four_saturationLaws :
    T.TowerPseudo ↔ T.FourSaturationLaws := by
  constructor
  · rintro ⟨h210, h321, h310, h320⟩
    exact
      ⟨T.chainKJI.kappa_bijective_iff_saturation_eq.mp h210,
        T.chainLKJ.kappa_bijective_iff_saturation_eq.mp h321,
        T.chainLJI.kappa_bijective_iff_saturation_eq.mp h310,
        T.chainLKI.kappa_bijective_iff_saturation_eq.mp h320⟩
  · rintro ⟨h210, h321, h310, h320⟩
    exact
      ⟨T.chainKJI.kappa_bijective_iff_saturation_eq.mpr h210,
        T.chainLKJ.kappa_bijective_iff_saturation_eq.mpr h321,
        T.chainLJI.kappa_bijective_iff_saturation_eq.mpr h310,
        T.chainLKI.kappa_bijective_iff_saturation_eq.mpr h320⟩

/-- The four separately typed roster-vanishing claims.  They cannot be
replaced by an equality chain because their ambient pullback types differ. -/
def FourMissingRostersEmpty : Prop :=
  T.Missing210 = ∅ ∧
    T.Missing321 = ∅ ∧
    T.Missing310 = ∅ ∧
    T.Missing320 = ∅

/-- Classical complement form of the exact finite classification: the
selected tower is pseudo exactly when every consecutive and skipped
missing-thread roster vanishes.  The positive saturation theorem above is
the choice-free capstone. -/
theorem towerPseudo_iff_four_missingRosters_empty :
    T.TowerPseudo ↔ T.FourMissingRostersEmpty := by
  constructor
  · rintro ⟨h210, h321, h310, h320⟩
    exact
      ⟨T.chainKJI.cartesian_iff_missingThreads_empty.mp h210,
        T.chainLKJ.cartesian_iff_missingThreads_empty.mp h321,
        T.chainLJI.cartesian_iff_missingThreads_empty.mp h310,
        T.chainLKI.cartesian_iff_missingThreads_empty.mp h320⟩
  · rintro ⟨h210, h321, h310, h320⟩
    exact
      ⟨T.chainKJI.cartesian_iff_missingThreads_empty.mpr h210,
        T.chainLKJ.cartesian_iff_missingThreads_empty.mpr h321,
        T.chainLJI.cartesian_iff_missingThreads_empty.mpr h310,
        T.chainLKI.cartesian_iff_missingThreads_empty.mpr h320⟩

end StrictFourCarrierTower

/-! ## Typed-stratum decomposition of one exact roster -/

namespace ThreadComparison

variable
    {I : Type uI}
    {J : Type uJ}
    {Tag : Type uK}
    (C : ThreadComparison I J)

/-- A declared tag on the source and intermediate carriers, constant on
both declared intermediate equivalences and preserved by the selected map.
These hypotheses form the quotient-level tag; they do not identify different
outcome strata. -/
structure PreservedTag where
  sourceTag : I → Tag
  middleTag : J → Tag
  fine_constant :
    ∀ ⦃y y' : J⦄,
      C.fine.r y y' →
        middleTag y = middleTag y'
  coarse_constant :
    ∀ ⦃y y' : J⦄,
      C.coarse.r y y' →
        middleTag y = middleTag y'
  map_preserves :
    ∀ x : I,
      middleTag (C.map x) = sourceTag x

namespace PreservedTag

variable
    (tag : C.PreservedTag (Tag := Tag))

/-- The descended tag on the upper fine quotient. -/
def upperTag :
    C.UpperApex → Tag :=
  Quotient.lift tag.middleTag
    (fun _ _ h => tag.fine_constant h)

/-- The descended tag on the intermediate coarse quotient. -/
def middleCoarseTag :
    C.MiddleQuotient → Tag :=
  Quotient.lift tag.middleTag
    (fun _ _ h => tag.coarse_constant h)

/-- The descended tag on the lower apex.  Its well-definedness uses both
coarse constancy at the intermediate carrier and preservation by the
selected carrier map. -/
def lowerTag :
    C.LowerApex → Tag :=
  Quotient.lift tag.sourceTag (by
    intro x x' h
    calc
      tag.sourceTag x = tag.middleTag (C.map x) :=
        (tag.map_preserves x).symm
      _ = tag.middleTag (C.map x') :=
        tag.coarse_constant h
      _ = tag.sourceTag x' :=
        tag.map_preserves x')

/-- The quotient-level tag of a formal pullback thread. -/
def pullbackTag :
    C.PullbackApex → Tag :=
  fun p => upperTag C tag p.1.1

@[simp]
theorem upperTag_mk
    (y : J) :
    upperTag C tag (Quotient.mk C.fine y) =
      tag.middleTag y :=
  rfl

@[simp]
theorem middleCoarseTag_mk
    (y : J) :
    middleCoarseTag C tag (Quotient.mk C.coarse y) =
      tag.middleTag y :=
  rfl

@[simp]
theorem lowerTag_mk
    (x : I) :
    lowerTag C tag (Quotient.mk C.lowerSetoid x) =
      tag.sourceTag x :=
  rfl

/-- The upper tag descends along the upper-to-middle span leg. -/
theorem upperTag_to_middle
    (u : C.UpperApex) :
    upperTag C tag u =
      middleCoarseTag C tag (C.upperCoarseLeg u) := by
  induction u using Quotient.inductionOn with
  | _ y => rfl

/-- The lower tag descends along the lower-to-middle span leg. -/
theorem lowerTag_to_middle
    (l : C.LowerApex) :
    lowerTag C tag l =
      middleCoarseTag C tag (C.lowerFineLeg l) := by
  induction l using Quotient.inductionOn with
  | _ x => exact (tag.map_preserves x).symm

/-- Pullback compatibility is tag compatibility: the upper and lower
coordinates of every formal thread carry the same descended stratum. -/
theorem pullbackTag_agrees_lower
    (p : C.PullbackApex) :
    pullbackTag C tag p =
      lowerTag C tag p.1.2 := by
  calc
    pullbackTag C tag p =
        upperTag C tag p.1.1 := rfl
    _ =
        middleCoarseTag C tag
          (C.upperCoarseLeg p.1.1) :=
      upperTag_to_middle C tag p.1.1
    _ =
        middleCoarseTag C tag
          (C.lowerFineLeg p.1.2) :=
      congrArg (middleCoarseTag C tag) p.2
    _ =
        lowerTag C tag p.1.2 :=
      (lowerTag_to_middle C tag p.1.2).symm

@[simp]
theorem pullbackTag_kappa_mk
    (x : I) :
    pullbackTag C tag
        (C.kappa
          (Quotient.mk C.directSetoid x)) =
      tag.sourceTag x :=
  tag.map_preserves x

/-- The exact missing roster restricted to one declared outcome stratum. -/
def MissingStratum
    (τ : Tag) :
    Set C.PullbackApex :=
  {p |
    p ∈ C.MissingThreads ∧
      pullbackTag C tag p = τ}

@[simp]
theorem mem_missingStratum_iff
    (τ : Tag)
    (p : C.PullbackApex) :
    p ∈ MissingStratum C tag τ ↔
      p ∈ C.MissingThreads ∧
        pullbackTag C tag p = τ :=
  Iff.rfl

/-- A missing thread belongs to the subroster named by its own tag. -/
theorem mem_missingStratum_self
    {p : C.PullbackApex}
    (hp : p ∈ C.MissingThreads) :
    p ∈
      MissingStratum C tag
        (pullbackTag C tag p) :=
  ⟨hp, rfl⟩

/-- Typed-stratum decomposition of exactness.  No stratum can fill another:
the whole roster vanishes exactly when every separately typed subroster
vanishes. -/
theorem missingThreads_eq_empty_iff_all_strata_empty :
    C.MissingThreads = ∅ ↔
      ∀ τ : Tag, MissingStratum C tag τ = ∅ := by
  constructor
  · intro h τ
    apply Set.eq_empty_iff_forall_notMem.2
    intro p hp
    have : p ∈ C.MissingThreads := hp.1
    rw [h] at this
    exact this
  · intro h
    apply Set.eq_empty_iff_forall_notMem.2
    intro p hp
    have hself :
        p ∈
          MissingStratum C tag
            (pullbackTag C tag p) :=
      mem_missingStratum_self C tag hp
    rw [h (pullbackTag C tag p)] at hself
    exact hself

end PreservedTag
end ThreadComparison

/-! ## Behavior and exact-mechanism grains -/

/-- Two separately formed thread audits on one selected carrier map.
Mechanism equivalence refines behavior equivalence at both intermediate
levels, but the two missing-thread rosters remain independent because they
compare different fine/coarse pairs. -/
structure TwoGrainThreadComparison
    (I : Type uI)
    (J : Type uJ) where
  map : I → J
  behaviorFine : Setoid J
  behaviorCoarse : Setoid J
  behaviorRefines :
    ∀ ⦃y y' : J⦄,
      behaviorFine.r y y' →
        behaviorCoarse.r y y'
  mechanismFine : Setoid J
  mechanismCoarse : Setoid J
  mechanismRefines :
    ∀ ⦃y y' : J⦄,
      mechanismFine.r y y' →
        mechanismCoarse.r y y'
  mechanismFine_refines_behaviorFine :
    ∀ ⦃y y' : J⦄,
      mechanismFine.r y y' →
        behaviorFine.r y y'
  mechanismCoarse_refines_behaviorCoarse :
    ∀ ⦃y y' : J⦄,
      mechanismCoarse.r y y' →
        behaviorCoarse.r y y'

namespace TwoGrainThreadComparison

variable
    {I : Type uI}
    {J : Type uJ}
    (G : TwoGrainThreadComparison I J)

/-- The behavior-grain audit. -/
def behaviorAudit :
    ThreadComparison I J where
  map := G.map
  fine := G.behaviorFine
  coarse := G.behaviorCoarse
  refines := G.behaviorRefines

/-- The exact-mechanism-grain audit. -/
def mechanismAudit :
    ThreadComparison I J where
  map := G.map
  fine := G.mechanismFine
  coarse := G.mechanismCoarse
  refines := G.mechanismRefines

/-- The behavior missing-thread roster. -/
abbrev BehaviorMissingThreads :
    Set G.behaviorAudit.PullbackApex :=
  G.behaviorAudit.MissingThreads

/-- The exact-mechanism missing-thread roster. -/
abbrev MechanismMissingThreads :
    Set G.mechanismAudit.PullbackApex :=
  G.mechanismAudit.MissingThreads

/-- Behavior-grain exactness is its own roster-vanishing claim. -/
def BehaviorExact : Prop :=
  G.BehaviorMissingThreads = ∅

/-- Exact-mechanism-grain exactness is its own roster-vanishing claim. -/
def MechanismExact : Prop :=
  G.MechanismMissingThreads = ∅

/-- The declared mechanism-to-behavior refinement on the upper fine
equivalence is retained verbatim. -/
theorem mechanismFine_refines_behaviorFine_audit
    {y y' : J}
    (h : G.mechanismAudit.fine.r y y') :
    G.behaviorAudit.fine.r y y' :=
  G.mechanismFine_refines_behaviorFine h

/-- The declared mechanism-to-behavior refinement on the intermediate
coarse equivalence is retained verbatim. -/
theorem mechanismCoarse_refines_behaviorCoarse_audit
    {y y' : J}
    (h : G.mechanismAudit.coarse.r y y') :
    G.behaviorAudit.coarse.r y y' :=
  G.mechanismCoarse_refines_behaviorCoarse h

/-!
There is intentionally no theorem from `BehaviorExact` to `MechanismExact`
or conversely.  The Unit 6 controls inhabit both counter-directions while
the two refinement fields above hold.
-/

end TwoGrainThreadComparison

/-! ## Independent operational receipt axes -/

/-- Proposition-valued receipt declarations for one selected
carrier-changing comparison.

The fields are data, not consequences of `supportBeckChevalley`.  In
particular, forming this record proves no implication among support, value,
identity, path/provenance, recovery, residual, or hybrid-event claims. -/
structure IndependentReceiptAxes where
  comparisonFormation : Prop
  typedStratumPreservation : Prop
  supportBeckChevalley : Prop
  behaviorGrainExactness : Prop
  mechanismGrainExactness : Prop
  valueCommutation : Prop
  identityBinding : Prop
  directStateEquation : Prop
  directLabelEquation : Prop
  directPathEquation : Prop
  directHistoryEquation : Prop
  directProvenanceEquation : Prop
  coherentTypedCell : Prop
  namedRecovery : Prop
  zeroChildResidual : Prop
  zeroParentResidual : Prop
  zeroIdentityResidual : Prop
  hybridEventValueContribution : Prop

namespace IndependentReceiptAxes

variable (R : IndependentReceiptAxes)

/-- The support axis is precisely the separately supplied
Beck--Chevalley receipt. -/
def SupportReceipt : Prop :=
  R.supportBeckChevalley

/-- The value axis is precisely the separately supplied commutation
receipt. -/
def ValueReceipt : Prop :=
  R.valueCommutation

/-- The identity axis is precisely the separately supplied binding
receipt. -/
def IdentityReceipt : Prop :=
  R.identityBinding

/-- A path/provenance receipt is either the full literal
direct-versus-composite equation roster or a separately supplied coherent
typed cell. -/
def PathReceipt : Prop :=
  (R.directStateEquation ∧
      R.directLabelEquation ∧
      R.directPathEquation ∧
      R.directHistoryEquation ∧
      R.directProvenanceEquation) ∨
    R.coherentTypedCell

/-- Conservative recovery requires a named recovery and all three residual
receipts; none is inferred from support exactness. -/
def RecoveryReceipt : Prop :=
  R.namedRecovery ∧
    R.zeroChildResidual ∧
    R.zeroParentResidual ∧
    R.zeroIdentityResidual

/-- A hybrid event contribution remains its own typed value declaration. -/
def HybridEventReceipt : Prop :=
  R.hybridEventValueContribution

/-!
No implication theorem between the predicates above is exported.  Controls
may therefore set any one axis to `True` and the others to `False`, making
the intended logical independence explicit without inventing semantics.
-/

end IndependentReceiptAxes

end VerificationKernel.Mechanics.Transport

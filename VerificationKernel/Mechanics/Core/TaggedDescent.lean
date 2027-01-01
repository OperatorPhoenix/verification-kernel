import VerificationKernel.Mechanics.Core.System

/-!
# Exact tagged descent through an effective quotient

Assistant-level encoding of the remaining quotient-facing obligations of
`FMF-LOCAL-003` and of `FMF-LOCAL-013`.

An arbitrary effective quotient is represented directly by a color-indexed
family of setoids and Lean's effective quotient.  The theorem below compares
four statements about one primitive evaluator:

* unique factorization of its mapped totalized evaluator;
* constancy on quotient classes;
* constructor-exact relation lifting; and
* saturation plus branch-data compatibility.

The last formulation keeps live labels, live successors, exact nonlive
payloads, and structural exclusion separate.  In particular, structural
exclusion is still controlled by the doctrine's literal Boolean flag; it is
not a nonlive disposition.

This module makes no converse claim that an arbitrary partial-domain predicate
admits a complemented totalization.  It also does not replace a semantic
nonlive result by an absorbing successor.
-/

universe uDoctrine uObservation uState

namespace VerificationKernel.Mechanics.Core
namespace DeterministicSystem

variable
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uObservation} D}
    {X : DeterministicSystem D G O}

/-- The effective color-indexed quotient of a system carrier by a family of
setoids.  No representative selector is part of this construction. -/
abbrev QuotientState
    (E : (c : D.Color) → Setoid (X.State c))
    (c : D.Color) :=
  Quotient (E c)

/-- Canonical projection to the effective quotient. -/
def quotientMap
    (E : (c : D.Color) → Setoid (X.State c))
    (c : D.Color) :
    X.State c → QuotientState E c :=
  Quotient.mk (E c)

/-- One live-tag domain as the source predicate represented choice freely by
`LiveFiber`. -/
def InLiveDomain
    {c : D.Color}
    (a : G.Generator c)
    (tag : D.LiveTag a.1)
    (x : X.State c) : Prop :=
  ∃ (label : D.LiveLabel a.1 tag)
    (next : X.State (D.target a.1 tag)),
      X.evaluate a x = .live tag label next

/-- One nonlive-tag stratum, retaining but not yet fixing its payload. -/
def InNonliveStratum
    {c : D.Color}
    (a : G.Generator c)
    (tag : D.NonliveTag a.1)
    (x : X.State c) : Prop :=
  ∃ payload : D.NonlivePayload a.1 tag,
    X.evaluate a x = .nonlive tag payload

/-- One exact nonlive fiber.  Both the disposition tag and its retained
payload are fixed. -/
def InExactNonliveFiber
    {c : D.Color}
    (a : G.Generator c)
    (tag : D.NonliveTag a.1)
    (payload : D.NonlivePayload a.1 tag)
    (x : X.State c) : Prop :=
  X.evaluate a x = .nonlive tag payload

/-- Structural-exclusion stratum.  Its witness exposes the literal doctrine
guard `hasExclusion a = true`; no semantic nonlive tag is involved. -/
def InExcludedStratum
    {c : D.Color}
    (a : G.Generator c)
    (x : X.State c) : Prop :=
  ∃ witness : D.hasExclusion a.1 = true,
    X.evaluate a x = .excluded witness

/-- The graph-fiber carrier projects onto exactly the stated live-domain
predicate.  The forward construction retains the label and successor as data,
so no witness selector is used later. -/
theorem inLiveDomain_iff_exists_liveFiber
    {c : D.Color}
    (a : G.Generator c)
    (tag : D.LiveTag a.1)
    (x : X.State c) :
    InLiveDomain (X := X) a tag x ↔
      ∃ entry : LiveFiber X a tag, entry.source = x := by
  constructor
  · rintro ⟨label, next, evaluates⟩
    exact ⟨⟨x, label, next, evaluates⟩, rfl⟩
  · rintro ⟨entry, sourceEq⟩
    subst sourceEq
    exact ⟨entry.label, entry.next, entry.realizes⟩

/-- Determinism makes the live graph-fiber projection injective: a source in a
fixed live-tag domain carries one exact label and one exact successor. -/
theorem liveFiber_source_injective
    {c : D.Color}
    (a : G.Generator c)
    (tag : D.LiveTag a.1) :
    Function.Injective
      (fun entry : LiveFiber X a tag => entry.source) := by
  intro left right sourceEq
  cases left with
  | mk leftSource leftLabel leftNext leftRealizes =>
      cases right with
      | mk rightSource rightLabel rightNext rightRealizes =>
          dsimp at sourceEq
          subst rightSource
          have outcomeEq := leftRealizes.symm.trans rightRealizes
          injection outcomeEq with tagEq labelEq nextEq
          subst labelEq
          subst nextEq
          rfl

/-- The analogous exact representation for one semantic nonlive tag. -/
theorem inNonliveStratum_iff_exists_nonliveFiber
    {c : D.Color}
    (a : G.Generator c)
    (tag : D.NonliveTag a.1)
    (x : X.State c) :
    InNonliveStratum (X := X) a tag x ↔
      ∃ entry : NonliveFiber X a tag, entry.source = x := by
  constructor
  · rintro ⟨payload, evaluates⟩
    exact ⟨⟨x, payload, evaluates⟩, rfl⟩
  · rintro ⟨entry, sourceEq⟩
    subst sourceEq
    exact ⟨entry.payload, entry.realizes⟩

/-- Determinism likewise makes each fixed nonlive-tag graph projection
injective, so its retained payload is an exact derived partial datum. -/
theorem nonliveFiber_source_injective
    {c : D.Color}
    (a : G.Generator c)
    (tag : D.NonliveTag a.1) :
    Function.Injective
      (fun entry : NonliveFiber X a tag => entry.source) := by
  intro left right sourceEq
  cases left with
  | mk leftSource leftPayload leftRealizes =>
      cases right with
      | mk rightSource rightPayload rightRealizes =>
          dsimp at sourceEq
          subst rightSource
          have outcomeEq := leftRealizes.symm.trans rightRealizes
          injection outcomeEq with tagEq payloadEq
          subst payloadEq
          rfl

/-- The exclusion graph fiber projects onto exactly the structural-exclusion
stratum, including the doctrine's Boolean witness. -/
theorem inExcludedStratum_iff_exists_excludedFiber
    {c : D.Color}
    (a : G.Generator c)
    (x : X.State c) :
    InExcludedStratum (X := X) a x ↔
      ∃ entry : ExcludedFiber X a, entry.source = x := by
  constructor
  · rintro ⟨witness, evaluates⟩
    exact ⟨⟨x, witness, evaluates⟩, rfl⟩
  · rintro ⟨entry, sourceEq⟩
    subst sourceEq
    exact ⟨entry.witness, entry.realizes⟩

/-- The attempted graph domain is exactly the complement of structural
exclusion for the declared totalized evaluator.  This is a theorem about the
given evaluator; it does not complement an arbitrary domain predicate. -/
theorem attemptedDomain_iff_not_excluded
    {c : D.Color}
    (a : G.Generator c)
    (x : X.State c) :
    (∃ entry : AttemptedDomain X a, entry.source = x) ↔
      ¬ InExcludedStratum (X := X) a x := by
  constructor
  · rintro ⟨entry, sourceEq⟩ excluded
    subst sourceEq
    rcases excluded with ⟨witness, excludedEq⟩
    cases entry with
    | live tag fiber =>
        change
          X.evaluate a fiber.source = .excluded witness
          at excludedEq
        rw [fiber.realizes] at excludedEq
        contradiction
    | nonlive tag fiber =>
        change
          X.evaluate a fiber.source = .excluded witness
          at excludedEq
        rw [fiber.realizes] at excludedEq
        contradiction
  · intro notExcluded
    cases evaluates : X.evaluate a x with
    | live tag label next =>
        exact
          ⟨.live tag ⟨x, label, next, evaluates⟩, rfl⟩
    | nonlive tag payload =>
        exact
          ⟨.nonlive tag ⟨x, payload, evaluates⟩, rfl⟩
    | excluded witness =>
        exact False.elim (notExcluded ⟨witness, evaluates⟩)

/-- A predicate is saturated when membership propagates along the quotient
relation.  Symmetry of the ambient setoid supplies the reverse implication. -/
def Saturated
    {α : Type uState}
    (E : Setoid α)
    (P : α → Prop) : Prop :=
  ∀ ⦃x y : α⦄, E.r x y → P x → P y

/-- Saturation is exactly equality with the pullback of the predicate's
quotient image.  This is the proposition-level form of
`D = q⁻¹(q(D))`; it uses quotient effectivity in both directions. -/
theorem saturated_iff_quotient_image_pullback
    {α : Type uState}
    (E : Setoid α)
    (P : α → Prop) :
    Saturated E P ↔
      ∀ x : α,
        P x ↔
          ∃ y : α,
            P y ∧ Quotient.mk E y = Quotient.mk E x := by
  constructor
  · intro saturated x
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, quotientEq⟩
      exact saturated (Quotient.exact quotientEq) hy
  · intro pullback x y hxy hx
    exact (pullback y).2 ⟨x, hx, Quotient.sound hxy⟩

/-- Exact quotient-facing data required branch by branch.

Live-domain saturation and live-data compatibility are independent fields.
Nonlive tag saturation and payload constancy are likewise independent fields.
Structural exclusion has its own saturation field and cannot be discharged by
either nonlive condition. -/
structure StrataCompatible
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    (a : G.Generator c) : Prop where
  liveDomain_saturated :
    ∀ tag : D.LiveTag a.1,
      Saturated (E c) (InLiveDomain (X := X) a tag)
  liveData_constant :
    ∀ (tag : D.LiveTag a.1)
      (left right : LiveFiber X a tag),
      (E c).r left.source right.source →
        left.label = right.label ∧
          (E (D.target a.1 tag)).r left.next right.next
  nonliveTag_saturated :
    ∀ tag : D.NonliveTag a.1,
      Saturated (E c) (InNonliveStratum (X := X) a tag)
  nonlivePayload_constant :
    ∀ (tag : D.NonliveTag a.1)
      (left right : NonliveFiber X a tag),
      (E c).r left.source right.source →
        left.payload = right.payload
  excluded_saturated :
    Saturated (E c) (InExcludedStratum (X := X) a)

/-- Exact nonlive fibers are saturated when both their semantic disposition
tag and retained payload survive passage along every quotient class. -/
def ExactNonliveFibersSaturated
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    (a : G.Generator c) : Prop :=
  ∀ (tag : D.NonliveTag a.1)
    (payload : D.NonlivePayload a.1 tag),
    Saturated (E c)
      (InExactNonliveFiber (X := X) a tag payload)

/-- The mapped totalized evaluator whose live successors lie in the effective
quotient.  Tags, labels, nonlive payloads, and exclusion remain literal. -/
def mappedEvaluator
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    (a : G.Generator c)
    (x : X.State c) :
    D.Outcome (QuotientState E) a.1 :=
  OutcomeDoctrine.Outcome.map (quotientMap E) (X.evaluate a x)

/-- Constancy of the mapped totalized evaluator on source quotient classes. -/
def TaggedConstant
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    (a : G.Generator c) : Prop :=
  ∀ ⦃x y : X.State c⦄,
    (E c).r x y →
      mappedEvaluator (X := X) E a x =
        mappedEvaluator (X := X) E a y

/-- Constructor-exact branch compatibility before quotienting successors. -/
def ConstructorCompatible
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    (a : G.Generator c) : Prop :=
  ∀ ⦃x y : X.State c⦄,
    (E c).r x y →
      OutcomeDoctrine.Outcome.Rel
        (fun d u v => (E d).r u v)
        (X.evaluate a x)
        (X.evaluate a y)

/-- The commutative triangle required of a descended totalized evaluator. -/
def IsTaggedFactorization
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    (a : G.Generator c)
    (descended :
      QuotientState E c → D.Outcome (QuotientState E) a.1) : Prop :=
  ∀ x : X.State c,
    descended (quotientMap E c x) =
      mappedEvaluator (X := X) E a x

/-- Effective quotient factorization is equivalent to tagged constancy, with
uniqueness forced by quotient induction rather than representative choice. -/
theorem taggedFactorization_iff_constant
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    (a : G.Generator c) :
    (∃ descended :
        QuotientState E c → D.Outcome (QuotientState E) a.1,
      IsTaggedFactorization (X := X) E a descended ∧
        ∀ other,
          IsTaggedFactorization (X := X) E a other →
            other = descended) ↔
      TaggedConstant (X := X) E a := by
  constructor
  · rintro ⟨descended, commutes, _⟩ x y hxy
    rw [← commutes x, ← commutes y]
    exact congrArg descended (Quotient.sound hxy)
  · intro constant
    let descended :
        QuotientState E c → D.Outcome (QuotientState E) a.1 :=
      Quotient.lift
        (mappedEvaluator (X := X) E a)
        (fun _ _ hxy => constant hxy)
    refine ⟨descended, ?_, ?_⟩
    · intro x
      rfl
    · intro other otherCommutes
      apply funext
      intro z
      exact Quotient.inductionOn z (fun x => otherCommutes x)

/-- Tagged constancy is exactly constructor-and-tag equality with quotient
congruence only on live successors. -/
theorem taggedConstant_iff_constructorCompatible
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    (a : G.Generator c) :
    TaggedConstant (X := X) E a ↔
      ConstructorCompatible (X := X) E a := by
  constructor
  · intro constant x y hxy
    have mappedEq := constant hxy
    have kernelRel :=
      (OutcomeDoctrine.Outcome.rel_kernel_iff_map_eq
        (f := quotientMap E)
        (X.evaluate a x)
        (X.evaluate a y)).2 mappedEq
    exact OutcomeDoctrine.Outcome.Rel.mono
      (fun _ _ _ h => Quotient.exact h)
      kernelRel
  · intro compatible x y hxy
    have branchRel := compatible hxy
    have kernelRel := OutcomeDoctrine.Outcome.Rel.mono
      (fun _ _ _ h => Quotient.sound h)
      branchRel
    exact
      (OutcomeDoctrine.Outcome.rel_kernel_iff_map_eq
        (f := quotientMap E)
        (X.evaluate a x)
        (X.evaluate a y)).1 kernelRel

/-- Constructor-exact compatibility supplies each of the five independent
branchwise quotient obligations. -/
theorem constructorCompatible_to_strataCompatible
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    (a : G.Generator c)
    (compatible : ConstructorCompatible (X := X) E a) :
    StrataCompatible (X := X) E a := by
  have constant :
      TaggedConstant (X := X) E a :=
    (taggedConstant_iff_constructorCompatible (X := X) E a).2 compatible
  refine
    { liveDomain_saturated := ?_
      liveData_constant := ?_
      nonliveTag_saturated := ?_
      nonlivePayload_constant := ?_
      excluded_saturated := ?_ }
  · intro tag x y hxy hx
    rcases hx with ⟨label, next, evaluates⟩
    have mappedEq := constant hxy
    unfold mappedEvaluator at mappedEq
    rw [evaluates] at mappedEq
    simp only [OutcomeDoctrine.Outcome.map_live] at mappedEq
    cases evaluatesY : X.evaluate a y with
    | live tagY labelY nextY =>
        rw [evaluatesY] at mappedEq
        simp only [OutcomeDoctrine.Outcome.map_live] at mappedEq
        injection mappedEq with tagEq labelEq nextEq
        subst tagEq
        exact ⟨labelY, nextY, evaluatesY⟩
    | nonlive tagY payloadY =>
        rw [evaluatesY] at mappedEq
        simp only [OutcomeDoctrine.Outcome.map_nonlive] at mappedEq
        contradiction
    | excluded witnessY =>
        rw [evaluatesY] at mappedEq
        simp only [OutcomeDoctrine.Outcome.map_excluded] at mappedEq
        contradiction
  · intro tag left right hxy
    have mappedEq := constant hxy
    unfold mappedEvaluator at mappedEq
    rw [left.realizes, right.realizes] at mappedEq
    simp only [OutcomeDoctrine.Outcome.map_live] at mappedEq
    injection mappedEq with tagEq labelEq nextEq
    exact ⟨labelEq, Quotient.exact nextEq⟩
  · intro tag x y hxy hx
    rcases hx with ⟨payload, evaluates⟩
    have mappedEq := constant hxy
    unfold mappedEvaluator at mappedEq
    rw [evaluates] at mappedEq
    simp only [OutcomeDoctrine.Outcome.map_nonlive] at mappedEq
    cases evaluatesY : X.evaluate a y with
    | live tagY labelY nextY =>
        rw [evaluatesY] at mappedEq
        simp only [OutcomeDoctrine.Outcome.map_live] at mappedEq
        contradiction
    | nonlive tagY payloadY =>
        rw [evaluatesY] at mappedEq
        simp only [OutcomeDoctrine.Outcome.map_nonlive] at mappedEq
        injection mappedEq with tagEq payloadEq
        subst tagEq
        exact ⟨payloadY, evaluatesY⟩
    | excluded witnessY =>
        rw [evaluatesY] at mappedEq
        simp only [OutcomeDoctrine.Outcome.map_excluded] at mappedEq
        contradiction
  · intro tag left right hxy
    have mappedEq := constant hxy
    unfold mappedEvaluator at mappedEq
    rw [left.realizes, right.realizes] at mappedEq
    simp only [OutcomeDoctrine.Outcome.map_nonlive] at mappedEq
    injection mappedEq with tagEq payloadEq
  · intro x y hxy hx
    rcases hx with ⟨witness, evaluates⟩
    have mappedEq := constant hxy
    unfold mappedEvaluator at mappedEq
    rw [evaluates] at mappedEq
    simp only [OutcomeDoctrine.Outcome.map_excluded] at mappedEq
    cases evaluatesY : X.evaluate a y with
    | live tagY labelY nextY =>
        rw [evaluatesY] at mappedEq
        simp only [OutcomeDoctrine.Outcome.map_live] at mappedEq
        contradiction
    | nonlive tagY payloadY =>
        rw [evaluatesY] at mappedEq
        simp only [OutcomeDoctrine.Outcome.map_nonlive] at mappedEq
        contradiction
    | excluded witnessY =>
        exact ⟨witnessY, evaluatesY⟩

/-- The saturated branch data reconstruct the constructor-exact relation
without choosing representatives or erasing any tag. -/
theorem strataCompatible_to_constructorCompatible
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    (a : G.Generator c)
    (strata : StrataCompatible (X := X) E a) :
    ConstructorCompatible (X := X) E a := by
  intro x y hxy
  cases evaluatesX : X.evaluate a x with
  | live tag label next =>
      have xIn : InLiveDomain (X := X) a tag x :=
        ⟨label, next, evaluatesX⟩
      rcases strata.liveDomain_saturated tag hxy xIn with
        ⟨labelY, nextY, evaluatesY⟩
      let left : LiveFiber X a tag :=
        ⟨x, label, next, evaluatesX⟩
      let right : LiveFiber X a tag :=
        ⟨y, labelY, nextY, evaluatesY⟩
      have data := strata.liveData_constant tag left right hxy
      rcases data with ⟨labelEq, nextRel⟩
      change label = labelY at labelEq
      change (E (D.target a.1 tag)).r next nextY at nextRel
      subst labelY
      rw [evaluatesY]
      exact .live tag label nextRel
  | nonlive tag payload =>
      have xIn : InNonliveStratum (X := X) a tag x :=
        ⟨payload, evaluatesX⟩
      rcases strata.nonliveTag_saturated tag hxy xIn with
        ⟨payloadY, evaluatesY⟩
      let left : NonliveFiber X a tag :=
        ⟨x, payload, evaluatesX⟩
      let right : NonliveFiber X a tag :=
        ⟨y, payloadY, evaluatesY⟩
      have payloadEq :=
        strata.nonlivePayload_constant tag left right hxy
      change payload = payloadY at payloadEq
      subst payloadY
      rw [evaluatesY]
      exact .nonlive tag payload
  | excluded witness =>
      have xIn : InExcludedStratum (X := X) a x :=
        ⟨witness, evaluatesX⟩
      rcases strata.excluded_saturated hxy xIn with
        ⟨witnessY, evaluatesY⟩
      rw [evaluatesY]
      exact .excluded witness witnessY

/-- Constructor-exact compatibility and the explicit saturation/data checklist
are propositionally equivalent. -/
theorem constructorCompatible_iff_strataCompatible
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    (a : G.Generator c) :
    ConstructorCompatible (X := X) E a ↔
      StrataCompatible (X := X) E a :=
  ⟨constructorCompatible_to_strataCompatible E a,
    strataCompatible_to_constructorCompatible E a⟩

/-- The two explicit nonlive obligations are equivalent to saturation of every
exact tag-and-payload fiber.  This is the precise fiber form of (6.1a). -/
theorem exactNonliveFibersSaturated_iff
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    (a : G.Generator c) :
    ExactNonliveFibersSaturated (X := X) E a ↔
      ((∀ tag : D.NonliveTag a.1,
          Saturated (E c) (InNonliveStratum (X := X) a tag)) ∧
        ∀ (tag : D.NonliveTag a.1)
          (left right : NonliveFiber X a tag),
          (E c).r left.source right.source →
            left.payload = right.payload) := by
  constructor
  · intro exactFibers
    constructor
    · intro tag x y hxy hx
      rcases hx with ⟨payload, evaluates⟩
      exact ⟨payload, exactFibers tag payload hxy evaluates⟩
    · intro tag left right hxy
      have rightInLeftFiber :=
        exactFibers tag left.payload hxy left.realizes
      have outcomeEq :=
        rightInLeftFiber.symm.trans right.realizes
      injection outcomeEq with tagEq payloadEq
  · rintro ⟨tagSaturated, payloadConstant⟩
    intro tag payload x y hxy evaluatesX
    have xIn : InNonliveStratum (X := X) a tag x :=
      ⟨payload, evaluatesX⟩
    rcases tagSaturated tag hxy xIn with
      ⟨payloadY, evaluatesY⟩
    let left : NonliveFiber X a tag :=
      ⟨x, payload, evaluatesX⟩
    let right : NonliveFiber X a tag :=
      ⟨y, payloadY, evaluatesY⟩
    have payloadEq := payloadConstant tag left right hxy
    change payload = payloadY at payloadEq
    subst payloadY
    exact evaluatesY

/-- The live-domain clause is literally the pullback-of-image equality for
every live tag. -/
theorem StrataCompatible.liveDomain_pullback
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    {a : G.Generator c}
    (strata : StrataCompatible (X := X) E a)
    (tag : D.LiveTag a.1)
    (x : X.State c) :
    InLiveDomain (X := X) a tag x ↔
      ∃ y : X.State c,
        InLiveDomain (X := X) a tag y ∧
          quotientMap E c y = quotientMap E c x :=
  (saturated_iff_quotient_image_pullback
    (E c) (InLiveDomain (X := X) a tag)).1
      (strata.liveDomain_saturated tag) x

/-- The exclusion clause is independently the pullback-of-image equality for
the structural marker branch. -/
theorem StrataCompatible.excluded_pullback
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    {a : G.Generator c}
    (strata : StrataCompatible (X := X) E a)
    (x : X.State c) :
    InExcludedStratum (X := X) a x ↔
      ∃ y : X.State c,
        InExcludedStratum (X := X) a y ∧
          quotientMap E c y = quotientMap E c x :=
  (saturated_iff_quotient_image_pullback
    (E c) (InExcludedStratum (X := X) a)).1
      strata.excluded_saturated x

/-- The nonlive part of the checklist saturates every exact retained-payload
fiber, not merely the union of all nonlive outcomes. -/
theorem StrataCompatible.exactNonliveFibers_saturated
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    {a : G.Generator c}
    (strata : StrataCompatible (X := X) E a) :
    ExactNonliveFibersSaturated (X := X) E a :=
  (exactNonliveFibersSaturated_iff (X := X) E a).2
    ⟨strata.nonliveTag_saturated,
      strata.nonlivePayload_constant⟩

/-- Consequently each exact nonlive tag-and-payload fiber also satisfies the
literal pullback-of-image equation. -/
theorem StrataCompatible.exactNonliveFiber_pullback
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    {a : G.Generator c}
    (strata : StrataCompatible (X := X) E a)
    (tag : D.NonliveTag a.1)
    (payload : D.NonlivePayload a.1 tag)
    (x : X.State c) :
    InExactNonliveFiber (X := X) a tag payload x ↔
      ∃ y : X.State c,
        InExactNonliveFiber (X := X) a tag payload y ∧
          quotientMap E c y = quotientMap E c x :=
  (saturated_iff_quotient_image_pullback
    (E c) (InExactNonliveFiber (X := X) a tag payload)).1
      (strata.exactNonliveFibers_saturated E tag payload) x

/-- The exact tagged-descent theorem: unique effective-quotient factorization
is equivalent to the complete saturation and branch-data checklist. -/
theorem taggedFactorization_iff_strataCompatible
    (E : (c : D.Color) → Setoid (X.State c))
    {c : D.Color}
    (a : G.Generator c) :
    (∃ descended :
        QuotientState E c → D.Outcome (QuotientState E) a.1,
      IsTaggedFactorization (X := X) E a descended ∧
        ∀ other,
          IsTaggedFactorization (X := X) E a other →
            other = descended) ↔
      StrataCompatible (X := X) E a :=
  (taggedFactorization_iff_constant (X := X) E a).trans
    ((taggedConstant_iff_constructorCompatible (X := X) E a).trans
      (constructorCompatible_iff_strataCompatible (X := X) E a))

end DeterministicSystem
end VerificationKernel.Mechanics.Core

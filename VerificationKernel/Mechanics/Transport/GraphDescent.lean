import VerificationKernel.Mechanics.Transport.ReceiptGraph
import VerificationKernel.Mechanics.Core.TaggedDescent

/-!
# Domain-exact quotient descent for receipt-bearing graphs

F3 Unit 2.  The semantic theorem is an adapter to the existing F1 tagged
factorization theorem.  Receipt constancy remains a separate factorization
problem and is not inferred from semantic outcome descent.

No witness proarrow, support relation, representability, equipment, or
carrier-changing structure is introduced here.
-/

universe uTag uPayload uColor uCarrier uReceipt uWitness

namespace VerificationKernel.Mechanics.Transport
namespace RealizedGraph

open VerificationKernel.Mechanics.Core
open VerificationKernel.Mechanics.Core.DeterministicSystem

variable
    {N : NonliveSignature.{uTag, uPayload}}
    {Color : Type uColor}
    {R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color}
    {X : Color → Type uCarrier}
    {c d : Color}

/-- The attempted source predicate of a raw graph. -/
def Attempted
    (a : RealizedGraph N R X c d)
    (x : X c) : Prop :=
  ∃ w : a.Witness, a.source w = x

/-- The image of the attempted domain in an effective source quotient. -/
def QuotientAttempted
    (a : RealizedGraph N R X c d)
    (E : Setoid (X c))
    (q : Quotient E) : Prop :=
  ∃ x : X c,
    a.Attempted x ∧ Quotient.mk E x = q

/-- The canonical quotient-image domain `q(A)`. -/
abbrev QuotientDomain
    (a : RealizedGraph N R X c d)
    (E : Setoid (X c)) :=
  {q : Quotient E // QuotientAttempted a E q}

/-- Exact semantic result with only LIVE carrier values quotient-mapped. -/
def mappedResult
    (a : RealizedGraph N R X c d)
    (E : Setoid (X d))
    (w : a.Witness) :
    TypedResult N (Quotient E) :=
  TypedResult.map (Quotient.mk E) (a.result w)

/-- Mapped typed outcomes are constant on related attempted sources. -/
def OutcomeCompatible
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d)) : Prop :=
  ∀ w w' : a.Witness,
    sourceSetoid.r (a.source w) (a.source w') →
      mappedResult a targetSetoid w =
        mappedResult a targetSetoid w'

/-- Exact reflection of the quotient-image domain:
`A = q⁻¹(q(A))`. -/
def DomainExact
    (a : RealizedGraph N R X c d)
    (E : Setoid (X c)) : Prop :=
  ∀ x : X c,
    a.Attempted x ↔
      QuotientAttempted a E (Quotient.mk E x)

/-- Domain exactness is precisely F1 saturation. -/
theorem domainExact_iff_saturated
    (a : RealizedGraph N R X c d)
    (E : Setoid (X c)) :
    DomainExact a E ↔
      Saturated E (Attempted a) :=
  (saturated_iff_quotient_image_pullback E (Attempted a)).symm

/-- A semantic quotient shadow commutes on every raw witness. -/
def IsGraphFactorization
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d))
    (descended :
      QuotientDomain a sourceSetoid →
        TypedResult N (Quotient targetSetoid)) : Prop :=
  ∀ w : a.Witness,
    descended
        ⟨Quotient.mk sourceSetoid (a.source w),
          ⟨a.source w, ⟨w, rfl⟩, rfl⟩⟩ =
      mappedResult a targetSetoid w

/-- Domain exactness and semantic factorization are one partial-map shadow
package; receipt data is intentionally absent. -/
def IsDomainExactShadow
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d))
    (descended :
      QuotientDomain a sourceSetoid →
        TypedResult N (Quotient targetSetoid)) : Prop :=
  DomainExact a sourceSetoid ∧
    IsGraphFactorization a sourceSetoid targetSetoid descended

/-! ## Private F1 tagged-evaluator adapter -/

private inductive AdapterColor
  | source
  | target

private abbrev AdapterColorU
    (_N : NonliveSignature.{uTag, uPayload}) :=
  ULift.{max uTag uPayload} AdapterColor

private def adapterGenerator
    (N : NonliveSignature.{uTag, uPayload})
    (k : AdapterColorU N) :
    Type (max uTag uPayload) :=
  match k.down with
  | .source => ULift.{max uTag uPayload} PUnit
  | .target => ULift.{max uTag uPayload} PEmpty

private def adapterDoctrine
    (N : NonliveSignature.{uTag, uPayload}) :
    OutcomeDoctrine.{max uTag uPayload} where
  Color := AdapterColorU N
  Generator := adapterGenerator N
  LiveTag := fun _ => ULift.{max uTag uPayload} PUnit
  target := fun _ _ => ULift.up AdapterColor.target
  LiveLabel := fun _ _ => ULift.{max uTag uPayload} PUnit
  NonliveTag := fun _ => ULift.{max uTag uPayload} N.Tag
  NonlivePayload := fun _ tag =>
    ULift.{max uTag uPayload} (N.Payload tag.down)
  hasExclusion := fun _ => true

private def adapterRoster
    (N : NonliveSignature.{uTag, uPayload}) :
    GeneratorRoster (adapterDoctrine N) where
  Admitted := fun _ => True

private def adapterObservations
    (N : NonliveSignature.{uTag, uPayload}) :
    ObservationDoctrine.{
      max uTag uPayload, max uTag uPayload}
      (adapterDoctrine N) where
  Name := fun _ => ULift.{max uTag uPayload} PEmpty
  Value := fun i => nomatch i.down

private def adapterState
    (_a : RealizedGraph N R X c d) :
    (adapterDoctrine N).Color → Type uCarrier
  | ⟨.source⟩ => X c
  | ⟨.target⟩ => X d

private def adapterRawStep
    (N : NonliveSignature.{uTag, uPayload}) :
    (adapterDoctrine N).Generator
      (ULift.up AdapterColor.source) :=
  ULift.up PUnit.unit

private def encodeResult
    (a : RealizedGraph N R X c d) :
    TypedResult N (X d) →
      (adapterDoctrine N).Outcome
        (adapterState a) (adapterRawStep N)
  | .live y =>
      .live (ULift.up PUnit.unit) (ULift.up PUnit.unit) y
  | .nonlive tag payload =>
      .nonlive (ULift.up tag) (ULift.up payload)

/-- Structural exclusion exists only inside the F1 adapter. -/
private noncomputable def completedResult
    (a : RealizedGraph N R X c d)
    (x : X c) :
    (adapterDoctrine N).Outcome
      (adapterState a) (adapterRawStep N) := by
  classical
  exact
    if h : a.Attempted x then
      encodeResult a (a.result (Classical.choose h))
    else
      .excluded rfl

private noncomputable def adapterSystem
    (a : RealizedGraph N R X c d) :
    DeterministicSystem
      (adapterDoctrine N)
      (adapterRoster N)
      (adapterObservations N) where
  State := adapterState a
  observe := fun i => nomatch i.down
  evaluate := fun {k} g x => by
    rcases k with ⟨k⟩
    cases k with
    | source =>
        rcases g.1 with ⟨u⟩
        cases u
        exact completedResult a x
    | target =>
        rcases g.1 with ⟨impossible⟩
        exact nomatch impossible

private def adapterStep
    (N : NonliveSignature.{uTag, uPayload}) :
    (adapterRoster N).Generator
      (ULift.up AdapterColor.source) :=
  ⟨adapterRawStep N, trivial⟩

private noncomputable def adapterSetoid
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d)) :
    (k : (adapterDoctrine N).Color) →
      Setoid ((adapterSystem a).State k)
  | ⟨.source⟩ => sourceSetoid
  | ⟨.target⟩ => targetSetoid

private def encodeQuotientResult
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d)) :
    TypedResult N (Quotient targetSetoid) →
      (adapterDoctrine N).Outcome
        (QuotientState
          (adapterSetoid a sourceSetoid targetSetoid))
        (adapterRawStep N)
  | .live y =>
      .live (ULift.up PUnit.unit) (ULift.up PUnit.unit) y
  | .nonlive tag payload =>
      .nonlive (ULift.up tag) (ULift.up payload)

private theorem completedResult_source
    (a : RealizedGraph N R X c d)
    (hdet : a.SemanticDeterministic)
    (w : a.Witness) :
    completedResult a (a.source w) =
      encodeResult a (a.result w) := by
  classical
  rw [completedResult]
  split
  next h =>
    congr 1
    exact hdet _ w (Classical.choose_spec h)
  next h =>
    exact False.elim (h ⟨w, rfl⟩)

private theorem mappedEvaluator_source
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d))
    (hdet : a.SemanticDeterministic)
    (w : a.Witness) :
    mappedEvaluator
        (X := adapterSystem a)
        (adapterSetoid a sourceSetoid targetSetoid)
        (adapterStep N)
        (a.source w) =
      encodeQuotientResult a sourceSetoid targetSetoid
        (mappedResult a targetSetoid w) := by
  rw [mappedEvaluator]
  change
    OutcomeDoctrine.Outcome.map _
        (completedResult a (a.source w)) =
      _
  rw [completedResult_source a hdet w]
  cases hresult : a.result w <;>
    simp [encodeResult, encodeQuotientResult, mappedResult, hresult,
      quotientMap, adapterSetoid]
  all_goals rfl

private def decodeQuotientResult
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d)) :
    (adapterDoctrine N).Outcome
        (QuotientState
          (adapterSetoid a sourceSetoid targetSetoid))
        (adapterRawStep N) →
      Option (TypedResult N (Quotient targetSetoid))
  | .live _ _ y => some (.live y)
  | .nonlive tag payload =>
      some (.nonlive tag.down payload.down)
  | .excluded _ => none

private theorem encodeQuotientResult_injective
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d)) :
    Function.Injective
      (encodeQuotientResult a sourceSetoid targetSetoid) := by
  intro left right h
  have decoded :=
    congrArg
      (decodeQuotientResult a sourceSetoid targetSetoid)
      h
  cases left <;> cases right <;>
    simp [encodeQuotientResult, decodeQuotientResult] at decoded ⊢
  all_goals exact decoded

private theorem mappedEvaluator_notAttempted
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d))
    (x : X c)
    (h : ¬ a.Attempted x) :
    mappedEvaluator
        (X := adapterSystem a)
        (adapterSetoid a sourceSetoid targetSetoid)
        (adapterStep N)
        x =
      .excluded rfl := by
  unfold mappedEvaluator
  change
    OutcomeDoctrine.Outcome.map _
        (completedResult a x) =
      _
  rw [completedResult, dif_neg h]
  rfl

private theorem adapterTaggedConstant_iff
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d))
    (hdet : a.SemanticDeterministic) :
    TaggedConstant
        (X := adapterSystem a)
        (adapterSetoid a sourceSetoid targetSetoid)
        (adapterStep N) ↔
      Saturated sourceSetoid (Attempted a) ∧
        OutcomeCompatible a sourceSetoid targetSetoid := by
  constructor
  · intro constant
    constructor
    · intro x y hxy hx
      by_contra hy
      obtain ⟨w, hw⟩ := hx
      have mappedEq := constant hxy
      rw [← hw, mappedEvaluator_source a sourceSetoid targetSetoid hdet w]
        at mappedEq
      rw [mappedEvaluator_notAttempted
            a sourceSetoid targetSetoid y hy]
        at mappedEq
      cases hresult : mappedResult a targetSetoid w <;>
        simp [encodeQuotientResult, hresult] at mappedEq
    · intro w w' hww'
      apply encodeQuotientResult_injective
        a sourceSetoid targetSetoid
      rw [← mappedEvaluator_source
            a sourceSetoid targetSetoid hdet w,
        ← mappedEvaluator_source
            a sourceSetoid targetSetoid hdet w']
      exact constant hww'
  · rintro ⟨saturated, compatible⟩ x y hxy
    classical
    change X c at x y
    change sourceSetoid.r x y at hxy
    by_cases hx : a.Attempted x
    · have hy : a.Attempted y := saturated hxy hx
      have chosenRelated :
          sourceSetoid.r
            (a.source (Classical.choose hx))
            (a.source (Classical.choose hy)) := by
        simpa only [
          Classical.choose_spec hx,
          Classical.choose_spec hy] using hxy
      have compatibleChosen :
          mappedResult a targetSetoid (Classical.choose hx) =
            mappedResult a targetSetoid (Classical.choose hy) :=
        compatible
          (Classical.choose hx)
          (Classical.choose hy)
          chosenRelated
      rw [
        ← Classical.choose_spec hx,
        ← Classical.choose_spec hy,
        mappedEvaluator_source
          a sourceSetoid targetSetoid hdet
            (Classical.choose hx),
        mappedEvaluator_source
          a sourceSetoid targetSetoid hdet
            (Classical.choose hy)]
      exact congrArg
        (encodeQuotientResult a sourceSetoid targetSetoid)
        compatibleChosen
    · have hy : ¬ a.Attempted y := by
        intro attemptedY
        exact hx (saturated (sourceSetoid.symm hxy) attemptedY)
      rw [
        mappedEvaluator_notAttempted
          a sourceSetoid targetSetoid x hx,
        mappedEvaluator_notAttempted
          a sourceSetoid targetSetoid y hy]

private theorem adapterFactorization_iff
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d))
    (hdet : a.SemanticDeterministic) :
    (∃ descended,
      IsTaggedFactorization
          (X := adapterSystem a)
          (adapterSetoid a sourceSetoid targetSetoid)
          (adapterStep N)
          descended ∧
        ∀ other,
          IsTaggedFactorization
              (X := adapterSystem a)
              (adapterSetoid a sourceSetoid targetSetoid)
              (adapterStep N)
              other →
            other = descended) ↔
      Saturated sourceSetoid (Attempted a) ∧
        OutcomeCompatible a sourceSetoid targetSetoid := by
  exact
    (taggedFactorization_iff_constant
      (X := adapterSystem a)
      (adapterSetoid a sourceSetoid targetSetoid)
      (adapterStep N)).trans
        (adapterTaggedConstant_iff
          a sourceSetoid targetSetoid hdet)

/-! ## Domain-exact semantic factorization -/

private noncomputable def quotientSource
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (q : QuotientDomain a sourceSetoid) :
    X c :=
  Classical.choose q.property

private theorem quotientSource_attempted
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (q : QuotientDomain a sourceSetoid) :
    a.Attempted (quotientSource a sourceSetoid q) :=
  (Classical.choose_spec q.property).1

private theorem quotientSource_class
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (q : QuotientDomain a sourceSetoid) :
    Quotient.mk sourceSetoid
        (quotientSource a sourceSetoid q) =
      q.1 :=
  (Classical.choose_spec q.property).2

private noncomputable def quotientWitness
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (q : QuotientDomain a sourceSetoid) :
    a.Witness :=
  Classical.choose (quotientSource_attempted a sourceSetoid q)

private theorem quotientWitness_source
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (q : QuotientDomain a sourceSetoid) :
    a.source (quotientWitness a sourceSetoid q) =
      quotientSource a sourceSetoid q :=
  Classical.choose_spec (quotientSource_attempted a sourceSetoid q)

private theorem quotientWitness_class
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (q : QuotientDomain a sourceSetoid) :
    Quotient.mk sourceSetoid
        (a.source (quotientWitness a sourceSetoid q)) =
      q.1 := by
  rw [quotientWitness_source]
  exact quotientSource_class a sourceSetoid q

private noncomputable def selectedQuotientResult
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d)) :
    QuotientDomain a sourceSetoid →
      TypedResult N (Quotient targetSetoid) :=
  fun q =>
    mappedResult a targetSetoid
      (quotientWitness a sourceSetoid q)

/-- A realized graph admits one and only one partial semantic map on the exact
quotient-image domain exactly when attemptedness is saturated and mapped
semantic outcomes are quotient-compatible.  Raw semantic determinism remains
an explicit hypothesis: target quotienting is not permitted to certify a
nondeterministic raw graph. -/
theorem domainExactFactorization_iff
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d))
    (hdet : a.SemanticDeterministic) :
    (∃ descended :
        QuotientDomain a sourceSetoid →
          TypedResult N (Quotient targetSetoid),
      IsDomainExactShadow
          a sourceSetoid targetSetoid descended ∧
        ∀ other,
          IsDomainExactShadow
              a sourceSetoid targetSetoid other →
            other = descended) ↔
      Saturated sourceSetoid (Attempted a) ∧
        OutcomeCompatible a sourceSetoid targetSetoid := by
  have _rawDeterminismBoundary := hdet
  constructor
  · rintro ⟨descended, ⟨domainExact, factorizes⟩, _⟩
    constructor
    · exact
        (domainExact_iff_saturated a sourceSetoid).1
          domainExact
    · intro w w' hrelated
      rw [← factorizes w, ← factorizes w']
      apply congrArg descended
      apply Subtype.ext
      exact Quotient.sound hrelated
  · intro conditions
    let descended :=
      selectedQuotientResult a sourceSetoid targetSetoid
    have factorizes :
        IsGraphFactorization
          a sourceSetoid targetSetoid descended :=
      by
        intro w
        let q : QuotientDomain a sourceSetoid :=
          ⟨Quotient.mk sourceSetoid (a.source w),
            ⟨a.source w, ⟨w, rfl⟩, rfl⟩⟩
        change
          mappedResult a targetSetoid
              (quotientWitness a sourceSetoid q) =
            mappedResult a targetSetoid w
        apply conditions.2
        apply Quotient.exact
        exact quotientWitness_class a sourceSetoid q
    refine
      ⟨descended,
        ⟨(domainExact_iff_saturated a sourceSetoid).2
            conditions.1,
          factorizes⟩,
        ?_⟩
    intro other otherShadow
    apply funext
    intro q
    let selected := quotientWitness a sourceSetoid q
    have qeq :
        (⟨Quotient.mk sourceSetoid (a.source selected),
            ⟨a.source selected, ⟨selected, rfl⟩, rfl⟩⟩ :
          QuotientDomain a sourceSetoid) =
          q := by
      apply Subtype.ext
      exact quotientWitness_class a sourceSetoid q
    rw [← qeq]
    exact
      (otherShadow.2 selected).trans
        (factorizes selected).symm

/-! ## Receipt factorization remains independent -/

/-- A receipt packed with its exact dependent endpoint.  Equality here
includes endpoint equality and the induced transport of the receipt. -/
abbrev PackedReceipt
    (_a : RealizedGraph N R X c d) :=
  Σ endpoint : Endpoint N Color, R.Receipt c endpoint

/-- The exact endpoint-and-receipt package carried by one raw witness. -/
def packedReceipt
    (a : RealizedGraph N R X c d)
    (w : a.Witness) :
    PackedReceipt a :=
  ⟨a.endpoint w, a.receipt w⟩

/-- Packed receipts, unlike semantic outcomes, need not be constant over an
effective source class unless this independent condition is declared. -/
def ReceiptConstant
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c)) : Prop :=
  ∀ w w' : a.Witness,
    sourceSetoid.r (a.source w) (a.source w') →
      packedReceipt a w = packedReceipt a w'

/-- A descended receipt map commutes with every raw witness. -/
def IsReceiptFactorization
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (descended :
      QuotientDomain a sourceSetoid → PackedReceipt a) : Prop :=
  ∀ w : a.Witness,
    descended
        ⟨Quotient.mk sourceSetoid (a.source w),
          ⟨a.source w, ⟨w, rfl⟩, rfl⟩⟩ =
      packedReceipt a w

/-- Domain exactness paired with receipt factorization, deliberately separate
from `IsDomainExactShadow`. -/
def IsDomainExactReceiptShadow
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (descended :
      QuotientDomain a sourceSetoid → PackedReceipt a) : Prop :=
  DomainExact a sourceSetoid ∧
    IsReceiptFactorization a sourceSetoid descended

private noncomputable def selectedQuotientReceipt
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c)) :
    QuotientDomain a sourceSetoid → PackedReceipt a :=
  fun q =>
    packedReceipt a (quotientWitness a sourceSetoid q)

/-- Receipt descent has its own exact criterion: attemptedness must be
saturated and the full dependent receipt package must be constant on source
classes.  Semantic determinism and semantic factorization do not imply it. -/
theorem domainExactReceiptFactorization_iff
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c)) :
    (∃ descended :
        QuotientDomain a sourceSetoid → PackedReceipt a,
      IsDomainExactReceiptShadow
          a sourceSetoid descended ∧
        ∀ other,
          IsDomainExactReceiptShadow
              a sourceSetoid other →
            other = descended) ↔
      Saturated sourceSetoid (Attempted a) ∧
        ReceiptConstant a sourceSetoid := by
  constructor
  · rintro ⟨descended, ⟨domainExact, factorizes⟩, _⟩
    constructor
    · exact
        (domainExact_iff_saturated a sourceSetoid).1
          domainExact
    · intro w w' hrelated
      rw [← factorizes w, ← factorizes w']
      apply congrArg descended
      apply Subtype.ext
      exact Quotient.sound hrelated
  · intro conditions
    let descended :=
      selectedQuotientReceipt a sourceSetoid
    have factorizes :
        IsReceiptFactorization a sourceSetoid descended :=
      by
        intro w
        let q : QuotientDomain a sourceSetoid :=
          ⟨Quotient.mk sourceSetoid (a.source w),
            ⟨a.source w, ⟨w, rfl⟩, rfl⟩⟩
        change
          packedReceipt a
              (quotientWitness a sourceSetoid q) =
            packedReceipt a w
        apply conditions.2
        apply Quotient.exact
        exact quotientWitness_class a sourceSetoid q
    refine
      ⟨descended,
        ⟨(domainExact_iff_saturated a sourceSetoid).2
            conditions.1,
          factorizes⟩,
        ?_⟩
    intro other otherShadow
    apply funext
    intro q
    let selected := quotientWitness a sourceSetoid q
    have qeq :
        (⟨Quotient.mk sourceSetoid (a.source selected),
            ⟨a.source selected, ⟨selected, rfl⟩, rfl⟩⟩ :
          QuotientDomain a sourceSetoid) =
          q := by
      apply Subtype.ext
      exact quotientWitness_class a sourceSetoid q
    rw [← qeq]
    exact
      (otherShadow.2 selected).trans
        (factorizes selected).symm

end RealizedGraph
end VerificationKernel.Mechanics.Transport

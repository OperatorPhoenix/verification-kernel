import VerificationKernel.Mechanics.Comparison.FiniteProarrow.CompositorCriteriaAndUnits

noncomputable section

open Function

universe u

namespace VerificationKernel.Mechanics.Comparison

/-! ## Three-step composition and flattened associativity -/

/-!
The two parenthesizations below are explicit sequential coends: literal
quotients of inner component quotients by the induced outer relation.  This
file proves that both sequential coends flatten to the same two-mediator
quotient.  It does not claim an additional identification with Mathlib's
category-theoretic coend or profunctor-composition APIs.
-/

section ThreeStepAssociativity

variable
  {Λ : Type u}
  [PartialOrder Λ]
  {A : RosterFamily Λ}
  {I J H G : Λ}
  (w : Reduct I J)
  (v : Reduct J H)
  (u : Reduct H G)
  (L : Occurrence A I)
  (K : Occurrence A G)

/-- Raw three-step comparison data before either coend quotient. -/
abbrev RawThreeComposite :=
  Σ M : Occurrence A J,
    Σ N : Occurrence A H,
      ComparisonEntry A w L M ×
        ComparisonEntry A v M N ×
          ComparisonEntry A u N K

/-- The common concrete carrier of two compatible mediators. -/
abbrev TwoMediator
    (A : RosterFamily Λ)
    (J H : Λ)
    {I G : Λ}
    (L : Occurrence A I)
    (K : Occurrence A G) :=
  {p : Occurrence A J × Occurrence A H //
    L.1 ≤ p.1.1 ∧ p.1.1 ≤ p.2.1 ∧ p.2.1 ≤ K.1}

/-- Erase the three unique entry proofs and retain the two mediators. -/
def rawThreeToTwoMediator :
    RawThreeComposite w v u L K → TwoMediator A J H L K :=
  fun x =>
    ⟨(x.1, x.2.1),
      x.2.2.1.down,
      x.2.2.2.1.down,
      x.2.2.2.2.down⟩

/-- Restore the three unique exact entries from two compatible mediators. -/
def twoMediatorToRawThree :
    TwoMediator A J H L K → RawThreeComposite w v u L K :=
  fun x =>
    ⟨x.1.1, x.1.2,
      ⟨x.2.1⟩,
      ⟨x.2.2.1⟩,
      ⟨x.2.2.2⟩⟩

/-- The unquotiented three-step composite is canonically the concrete
two-mediator carrier. -/
def rawThreeEquivTwoMediator :
    RawThreeComposite w v u L K ≃ TwoMediator A J H L K where
  toFun := rawThreeToTwoMediator w v u L K
  invFun := twoMediatorToRawThree w v u L K
  left_inv := by
    rintro ⟨M, N, ⟨hLM⟩, ⟨hMN⟩, ⟨hNK⟩⟩
    simp only [rawThreeToTwoMediator, twoMediatorToRawThree]
  right_inv := by
    rintro ⟨⟨M, N⟩, hLM, hMN, hNK⟩
    rfl

/-- Change the first mediator along a comparability edge while retaining the
second mediator literally. -/
def FirstMediatorComparable
    (A : RosterFamily Λ)
    (J H : Λ)
    {I G : Λ}
    (L : Occurrence A I)
    (K : Occurrence A G)
    (x y : TwoMediator A J H L K) : Prop :=
  x.1.2 = y.1.2 ∧
    (x.1.1 ≤ y.1.1 ∨ y.1.1 ≤ x.1.1)

/-- Change the second mediator along a comparability edge while retaining the
first mediator literally. -/
def SecondMediatorComparable
    (A : RosterFamily Λ)
    (J H : Λ)
    {I G : Λ}
    (L : Occurrence A I)
    (K : Occurrence A G)
    (x y : TwoMediator A J H L K) : Prop :=
  x.1.1 = y.1.1 ∧
    (x.1.2 ≤ y.1.2 ∨ y.1.2 ≤ x.1.2)

/-- The common flattened relation allows one mediator to move at a time. -/
def FlattenedComparable
    (A : RosterFamily Λ)
    (J H : Λ)
    {I G : Λ}
    (L : Occurrence A I)
    (K : Occurrence A G)
    (x y : TwoMediator A J H L K) : Prop :=
  FirstMediatorComparable A J H L K x y ∨
    SecondMediatorComparable A J H L K x y

/-- Inner quotient for the left-associated composite: first integrate the
`J`-mediator while the `H`-mediator is fixed. -/
abbrev FirstMediatorQuotient
    (A : RosterFamily Λ)
    (J H : Λ)
    {I G : Λ}
    (L : Occurrence A I)
    (K : Occurrence A G) :=
  Quotient
    (Relation.EqvGen.setoid
      (FirstMediatorComparable A J H L K))

/-- After the first-mediator quotient, a second-mediator edge is witnessed by
raw representatives with the same first mediator. -/
def LeftOuterComparable
    (A : RosterFamily Λ)
    (J H : Λ)
    {I G : Λ}
    (L : Occurrence A I)
    (K : Occurrence A G)
    (q r : FirstMediatorQuotient A J H L K) : Prop :=
  ∃ x y : TwoMediator A J H L K,
    Quotient.mk
        (Relation.EqvGen.setoid
          (FirstMediatorComparable A J H L K))
        x = q ∧
      Quotient.mk
          (Relation.EqvGen.setoid
            (FirstMediatorComparable A J H L K))
          y = r ∧
        SecondMediatorComparable A J H L K x y

/-- The explicit left sequential coend: first quotient the `J` mediator,
then quotient the induced `H`-mediator relation. -/
abbrev LeftSequentialCoend
    (A : RosterFamily Λ)
    (J H : Λ)
    {I G : Λ}
    (L : Occurrence A I)
    (K : Occurrence A G) :=
  Quotient
    (Relation.EqvGen.setoid
      (LeftOuterComparable A J H L K))

/-- Inner quotient for the right-associated composite: first integrate the
`H`-mediator while the `J`-mediator is fixed. -/
abbrev SecondMediatorQuotient
    (A : RosterFamily Λ)
    (J H : Λ)
    {I G : Λ}
    (L : Occurrence A I)
    (K : Occurrence A G) :=
  Quotient
    (Relation.EqvGen.setoid
      (SecondMediatorComparable A J H L K))

/-- After the second-mediator quotient, a first-mediator edge is witnessed by
raw representatives with the same second mediator. -/
def RightOuterComparable
    (A : RosterFamily Λ)
    (J H : Λ)
    {I G : Λ}
    (L : Occurrence A I)
    (K : Occurrence A G)
    (q r : SecondMediatorQuotient A J H L K) : Prop :=
  ∃ x y : TwoMediator A J H L K,
    Quotient.mk
        (Relation.EqvGen.setoid
          (SecondMediatorComparable A J H L K))
        x = q ∧
      Quotient.mk
          (Relation.EqvGen.setoid
            (SecondMediatorComparable A J H L K))
          y = r ∧
        FirstMediatorComparable A J H L K x y

/-- The explicit right sequential coend: first quotient the `H` mediator,
then quotient the induced `J`-mediator relation. -/
abbrev RightSequentialCoend
    (A : RosterFamily Λ)
    (J H : Λ)
    {I G : Λ}
    (L : Occurrence A I)
    (K : Occurrence A G) :=
  Quotient
    (Relation.EqvGen.setoid
      (RightOuterComparable A J H L K))

/-- The common flattened quotient of two-mediator data. -/
abbrev FlattenedThreeComposite
    (A : RosterFamily Λ)
    (J H : Λ)
    {I G : Λ}
    (L : Occurrence A I)
    (K : Occurrence A G) :=
  Quotient
    (Relation.EqvGen.setoid
      (FlattenedComparable A J H L K))

/-- Raw two-mediator data enters the left nested quotient. -/
def twoMediatorToLeftAssociated :
    TwoMediator A J H L K → LeftSequentialCoend A J H L K :=
  fun x =>
    Quotient.mk
      (Relation.EqvGen.setoid
        (LeftOuterComparable A J H L K))
      (Quotient.mk
        (Relation.EqvGen.setoid
          (FirstMediatorComparable A J H L K))
        x)

/-- Raw two-mediator data enters the right nested quotient. -/
def twoMediatorToRightAssociated :
    TwoMediator A J H L K → RightSequentialCoend A J H L K :=
  fun x =>
    Quotient.mk
      (Relation.EqvGen.setoid
        (RightOuterComparable A J H L K))
      (Quotient.mk
        (Relation.EqvGen.setoid
          (SecondMediatorComparable A J H L K))
        x)

/-- Raw two-mediator data enters the common flattened quotient. -/
def twoMediatorToFlattened :
    TwoMediator A J H L K → FlattenedThreeComposite A J H L K :=
  fun x =>
    Quotient.mk
      (Relation.EqvGen.setoid
        (FlattenedComparable A J H L K))
      x

/-- Equality of flattened representatives is exactly the equivalence closure
of one-mediator-at-a-time comparability. -/
theorem flattenedThreeComposite_mk_eq_iff
    (x y : TwoMediator A J H L K) :
    twoMediatorToFlattened L K x =
        twoMediatorToFlattened L K y ↔
      Relation.EqvGen
        (FlattenedComparable A J H L K)
        x y := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound h

end ThreeStepAssociativity

end VerificationKernel.Mechanics.Comparison

end

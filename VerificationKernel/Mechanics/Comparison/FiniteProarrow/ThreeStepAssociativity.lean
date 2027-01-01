import VerificationKernel.Mechanics.Comparison.FiniteProarrow.ThreeStepCore

noncomputable section

open Function

universe u

namespace VerificationKernel.Mechanics.Comparison

private theorem eqvGen_lift_eq
    {α β : Type*}
    {r : α → α → Prop}
    (f : α → β)
    (hrel : ∀ x y, r x y → f x = f y)
    {x y : α}
    (hxy : Relation.EqvGen r x y) :
    f x = f y := by
  induction hxy with
  | rel x y h =>
      exact hrel x y h
  | refl x =>
      rfl
  | symm x y _ ih =>
      exact ih.symm
  | trans x y z _ _ hxy hyz =>
      exact hxy.trans hyz

section ThreeStepAssociativity

variable {Λ : Type u} [PartialOrder Λ] {A : RosterFamily Λ} {I J H G : Λ}
  (w : Reduct I J) (v : Reduct J H) (u : Reduct H G) (L : Occurrence A I) (K : Occurrence A G)

/-- The first inner quotient maps canonically to the flattened quotient. -/
def firstMediatorQuotientToFlattened :
    FirstMediatorQuotient A J H L K →
      FlattenedThreeComposite A J H L K :=
  Quotient.lift
    (twoMediatorToFlattened L K)
    (by
      intro x y hxy
      apply Quotient.sound
      exact
        Relation.EqvGen.mono
          (fun _ _ h => Or.inl h)
          x y hxy)

/-- A generating outer second-mediator edge has equal flattened images. -/
theorem firstMediatorQuotientToFlattened_eq_of_leftOuter
    {q r : FirstMediatorQuotient A J H L K}
    (hqr : LeftOuterComparable A J H L K q r) :
    firstMediatorQuotientToFlattened L K q =
      firstMediatorQuotientToFlattened L K r := by
  obtain ⟨x, y, rfl, rfl, hxy⟩ := hqr
  apply Quotient.sound
  exact
    Relation.EqvGen.rel _ _
      (show FlattenedComparable A J H L K x y from
        Or.inr hxy)

/-- Flatten the nested left-associated quotient. -/
def leftAssociatedToFlattened :
    LeftSequentialCoend A J H L K →
      FlattenedThreeComposite A J H L K :=
  Quotient.lift
    (firstMediatorQuotientToFlattened L K)
    (by
      intro q r hqr
      exact
        eqvGen_lift_eq
          (firstMediatorQuotientToFlattened L K)
          (fun q r h =>
            firstMediatorQuotientToFlattened_eq_of_leftOuter
              L K h)
          hqr)

/-- The left nested class respects each flattened generating edge. -/
theorem twoMediatorToLeftAssociated_eq_of_flattened
    {x y : TwoMediator A J H L K}
    (hxy : FlattenedComparable A J H L K x y) :
    twoMediatorToLeftAssociated L K x =
      twoMediatorToLeftAssociated L K y := by
  rcases hxy with hfirst | hsecond
  · apply congrArg
      (Quotient.mk
        (Relation.EqvGen.setoid
          (LeftOuterComparable A J H L K)))
    exact Quotient.sound (Relation.EqvGen.rel _ _ hfirst)
  · apply Quotient.sound
    exact
      Relation.EqvGen.rel _ _
        ⟨x, y, rfl, rfl, hsecond⟩

/-- Unflatten into the nested left-associated quotient. -/
def flattenedToLeftAssociated :
    FlattenedThreeComposite A J H L K →
      LeftSequentialCoend A J H L K :=
  Quotient.lift
    (twoMediatorToLeftAssociated L K)
    (by
      intro x y hxy
      exact
        eqvGen_lift_eq
          (twoMediatorToLeftAssociated L K)
          (fun x y h =>
            twoMediatorToLeftAssociated_eq_of_flattened
              L K h)
          hxy)

/-- The left parenthesization is canonically the common flattened
two-mediator quotient. -/
def leftAssociatedEquivFlattened :
    LeftSequentialCoend A J H L K ≃
      FlattenedThreeComposite A J H L K where
  toFun := leftAssociatedToFlattened L K
  invFun := flattenedToLeftAssociated L K
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ inner =>
        induction inner using Quotient.inductionOn with
        | _ x => rfl
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => rfl

/-- The second inner quotient maps canonically to the flattened quotient. -/
def secondMediatorQuotientToFlattened :
    SecondMediatorQuotient A J H L K →
      FlattenedThreeComposite A J H L K :=
  Quotient.lift
    (twoMediatorToFlattened L K)
    (by
      intro x y hxy
      apply Quotient.sound
      exact
        Relation.EqvGen.mono
          (fun _ _ h => Or.inr h)
          x y hxy)

/-- A generating outer first-mediator edge has equal flattened images. -/
theorem secondMediatorQuotientToFlattened_eq_of_rightOuter
    {q r : SecondMediatorQuotient A J H L K}
    (hqr : RightOuterComparable A J H L K q r) :
    secondMediatorQuotientToFlattened L K q =
      secondMediatorQuotientToFlattened L K r := by
  obtain ⟨x, y, rfl, rfl, hxy⟩ := hqr
  apply Quotient.sound
  exact
    Relation.EqvGen.rel _ _
      (show FlattenedComparable A J H L K x y from
        Or.inl hxy)

/-- Flatten the nested right-associated quotient. -/
def rightAssociatedToFlattened :
    RightSequentialCoend A J H L K →
      FlattenedThreeComposite A J H L K :=
  Quotient.lift
    (secondMediatorQuotientToFlattened L K)
    (by
      intro q r hqr
      exact
        eqvGen_lift_eq
          (secondMediatorQuotientToFlattened L K)
          (fun q r h =>
            secondMediatorQuotientToFlattened_eq_of_rightOuter
              L K h)
          hqr)

/-- The right nested class respects each flattened generating edge. -/
theorem twoMediatorToRightAssociated_eq_of_flattened
    {x y : TwoMediator A J H L K}
    (hxy : FlattenedComparable A J H L K x y) :
    twoMediatorToRightAssociated L K x =
      twoMediatorToRightAssociated L K y := by
  rcases hxy with hfirst | hsecond
  · apply Quotient.sound
    exact
      Relation.EqvGen.rel _ _
        ⟨x, y, rfl, rfl, hfirst⟩
  · apply congrArg
      (Quotient.mk
        (Relation.EqvGen.setoid
          (RightOuterComparable A J H L K)))
    exact Quotient.sound (Relation.EqvGen.rel _ _ hsecond)

/-- Unflatten into the nested right-associated quotient. -/
def flattenedToRightAssociated :
    FlattenedThreeComposite A J H L K →
      RightSequentialCoend A J H L K :=
  Quotient.lift
    (twoMediatorToRightAssociated L K)
    (by
      intro x y hxy
      exact
        eqvGen_lift_eq
          (twoMediatorToRightAssociated L K)
          (fun x y h =>
            twoMediatorToRightAssociated_eq_of_flattened
              L K h)
          hxy)

/-- The right parenthesization is canonically the common flattened
two-mediator quotient. -/
def rightAssociatedEquivFlattened :
    RightSequentialCoend A J H L K ≃
      FlattenedThreeComposite A J H L K where
  toFun := rightAssociatedToFlattened L K
  invFun := flattenedToRightAssociated L K
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ inner =>
        induction inner using Quotient.inductionOn with
        | _ x => rfl
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => rfl

/-- Associator between the two genuinely nested three-step coends, factored
through their common flattened two-mediator quotient. -/
def threeStepAssociator :
    LeftSequentialCoend A J H L K ≃
      RightSequentialCoend A J H L K :=
  (leftAssociatedEquivFlattened L K).trans
    (rightAssociatedEquivFlattened L K).symm

/-- On every raw two-mediator representative, the associator keeps exactly
that representative.  This is the substantive flattened associativity law. -/
@[simp] theorem threeStepAssociator_mk
    (x : TwoMediator A J H L K) :
    threeStepAssociator L K
        (twoMediatorToLeftAssociated L K x) =
      twoMediatorToRightAssociated L K x :=
  rfl

/-- Both parenthesizations have literally the same flattened image on every
raw representative. -/
theorem threeStep_flattened_route
    (x : TwoMediator A J H L K) :
    leftAssociatedToFlattened L K
        (twoMediatorToLeftAssociated L K x) =
      rightAssociatedToFlattened L K
        (twoMediatorToRightAssociated L K x) :=
  rfl

/-- Every compatible mediator pair yields the unique direct three-step
comparison. -/
def twoMediatorCompositor :
    TwoMediator A J H L K →
      ComparisonEntry A
        ⟨le_trans u.down (le_trans v.down w.down)⟩
        L K :=
  fun x =>
    ⟨le_trans x.2.1 (le_trans x.2.2.1 x.2.2.2)⟩

/-- The direct compositor on the common flattened quotient. -/
def flattenedThreeCompositor :
    FlattenedThreeComposite A J H L K →
      ComparisonEntry A
        ⟨le_trans u.down (le_trans v.down w.down)⟩
        L K :=
  Quotient.lift
    (twoMediatorCompositor w v u L K)
    (fun _ _ _ => Subsingleton.elim _ _)

/-- Direct compositor from the left sequential coend. -/
def leftAssociatedCompositor :
    LeftSequentialCoend A J H L K →
      ComparisonEntry A
        ⟨le_trans u.down (le_trans v.down w.down)⟩
        L K :=
  fun q =>
    flattenedThreeCompositor w v u L K
      (leftAssociatedToFlattened L K q)

/-- Direct compositor from the right sequential coend. -/
def rightAssociatedCompositor :
    RightSequentialCoend A J H L K →
      ComparisonEntry A
        ⟨le_trans u.down (le_trans v.down w.down)⟩
        L K :=
  fun q =>
    flattenedThreeCompositor w v u L K
      (rightAssociatedToFlattened L K q)

@[simp] theorem flattenedThreeCompositor_mk
    (x : TwoMediator A J H L K) :
    flattenedThreeCompositor w v u L K
        (twoMediatorToFlattened L K x) =
      twoMediatorCompositor w v u L K x :=
  rfl

@[simp] theorem leftAssociatedCompositor_mk
    (x : TwoMediator A J H L K) :
    leftAssociatedCompositor w v u L K
        (twoMediatorToLeftAssociated L K x) =
      twoMediatorCompositor w v u L K x :=
  rfl

@[simp] theorem rightAssociatedCompositor_mk
    (x : TwoMediator A J H L K) :
    rightAssociatedCompositor w v u L K
        (twoMediatorToRightAssociated L K x) =
      twoMediatorCompositor w v u L K x :=
  rfl

/-- Associativity commutes with the direct compositor on every nested
coend class.  The proof uses the common flattened quotient rather than
subsingleton elimination at the direct target. -/
theorem threeStepAssociator_compositor
    (q : LeftSequentialCoend A J H L K) :
    rightAssociatedCompositor w v u L K
        (threeStepAssociator L K q) =
      leftAssociatedCompositor w v u L K q := by
  apply congrArg (flattenedThreeCompositor w v u L K)
  exact
    (rightAssociatedEquivFlattened L K).right_inv
      (leftAssociatedToFlattened L K q)

/-- The two representative routes through the flattened compositor agree
before reaching the proof-irrelevant direct entry. -/
theorem threeStep_flat_compositor_routes
    (x : TwoMediator A J H L K) :
    leftAssociatedCompositor w v u L K
        (twoMediatorToLeftAssociated L K x) =
      rightAssociatedCompositor w v u L K
        (twoMediatorToRightAssociated L K x) := by
  rfl

end ThreeStepAssociativity

end VerificationKernel.Mechanics.Comparison

end

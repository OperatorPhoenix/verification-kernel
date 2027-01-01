import VerificationKernel.Mechanics.Comparison.FiniteProarrow.RosterEntries

open Function

universe u

namespace VerificationKernel.Mechanics.Comparison

private theorem eqvGen_map
    {α β : Type*}
    {r : α → α → Prop}
    {s : β → β → Prop}
    (f : α → β)
    (hrel : ∀ x y, r x y → s (f x) (f y))
    {x y : α}
    (hxy : Relation.EqvGen r x y) :
    Relation.EqvGen s (f x) (f y) := by
  induction hxy with
  | rel x y h =>
      exact Relation.EqvGen.rel _ _ (hrel x y h)
  | refl x =>
      exact Relation.EqvGen.refl _
  | symm x y _ ih =>
      exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ hxy hyz =>
      exact Relation.EqvGen.trans _ _ _ hxy hyz

/-! ## The finite coend as interpolation components -/

section HorizontalComposition

variable
  {Λ : Type u}
  [PartialOrder Λ]
  {A : RosterFamily Λ}
  {J H G : Λ}
  (v : Reduct J H)
  (u : Reduct H G)
  (L : Occurrence A J)
  (K : Occurrence A G)

/-- The unquotiented coproduct of pairs of exact comparison entries through
an occurrence at the intermediate color. -/
abbrev RawComposite :=
  Σ M : Occurrence A H,
    ComparisonEntry A v L M × ComparisonEntry A u M K

/-- The concrete interpolation poset between the endpoint labels inside the
intermediate roster. -/
abbrev Interpolation
    (A : RosterFamily Λ)
    (H : Λ)
    {J G : Λ}
    (L : Occurrence A J)
    (K : Occurrence A G) :=
  {M : Occurrence A H // L.1 ≤ M.1 ∧ M.1 ≤ K.1}

/-- Erase the unique entry proofs and retain the intermediate occurrence. -/
def rawToInterpolation :
    RawComposite v u L K → Interpolation A H L K :=
  fun x => ⟨x.1, x.2.1.down, x.2.2.down⟩

/-- Restore the unique exact entries from an interpolation witness. -/
def interpolationToRaw :
    Interpolation A H L K → RawComposite v u L K :=
  fun x => ⟨x.1, ⟨x.2.1⟩, ⟨x.2.2⟩⟩

/-- Before quotienting, the composite coproduct is canonically the
interpolation type. -/
def rawCompositeEquivInterpolation :
    RawComposite v u L K ≃ Interpolation A H L K where
  toFun := rawToInterpolation v u L K
  invFun := interpolationToRaw v u L K
  left_inv := by
    rintro ⟨M, ⟨hLM⟩, ⟨hMK⟩⟩
    simp only [rawToInterpolation, interpolationToRaw]
  right_inv := by
    rintro ⟨M, hLM, hMK⟩
    rfl

/-- Undirected comparability of raw intermediate summands. -/
def RawComparable
    (x y : RawComposite v u L K) : Prop :=
  x.1 ≤ y.1 ∨ y.1 ≤ x.1

/-- Undirected comparability inside the interpolation poset. -/
def InterpolationComparable
    (x y : Interpolation A H L K) : Prop :=
  x.1 ≤ y.1 ∨ y.1 ≤ x.1

/-- The explicit finite coend quotient. -/
abbrev CompositeCoend :=
  Quotient (Relation.EqvGen.setoid (RawComparable v u L K))

/-- Connected components of the undirected comparability graph of the
interpolation poset. -/
abbrev InterpolationComponents
    (A : RosterFamily Λ)
    (H : Λ)
    {J G : Λ}
    (L : Occurrence A J)
    (K : Occurrence A G) :=
  Quotient
    (Relation.EqvGen.setoid
      (InterpolationComparable (A := A) (H := H) (L := L) (K := K)))

theorem rawComparable_iff_interpolationComparable
    (x y : RawComposite v u L K) :
    RawComparable v u L K x y ↔
      InterpolationComparable
        (A := A)
        (H := H)
        (L := L)
        (K := K)
        (rawToInterpolation v u L K x)
        (rawToInterpolation v u L K y) :=
  Iff.rfl

theorem interpolationComparable_iff_rawComparable
    (x y : Interpolation A H L K) :
    InterpolationComparable
        (A := A) (H := H) (L := L) (K := K) x y ↔
      RawComparable v u L K
        (interpolationToRaw v u L K x)
        (interpolationToRaw v u L K y) :=
  by
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    rfl

/-- Equality of explicit coend representatives is exactly generated
comparability. -/
theorem compositeCoend_mk_eq_iff
    (x y : RawComposite v u L K) :
    Quotient.mk
          (Relation.EqvGen.setoid (RawComparable v u L K))
          x =
        Quotient.mk
          (Relation.EqvGen.setoid (RawComparable v u L K))
          y ↔
      Relation.EqvGen (RawComparable v u L K) x y := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound h

/-- Equality of interpolation-component representatives is exactly generated
comparability. -/
theorem interpolationComponents_mk_eq_iff
    (x y : Interpolation A H L K) :
    Quotient.mk
          (Relation.EqvGen.setoid
            (InterpolationComparable
              (A := A) (H := H) (L := L) (K := K)))
          x =
        Quotient.mk
          (Relation.EqvGen.setoid
            (InterpolationComparable
              (A := A) (H := H) (L := L) (K := K)))
          y ↔
      Relation.EqvGen
        (InterpolationComparable
          (A := A) (H := H) (L := L) (K := K))
        x y := by
  constructor
  · exact Quotient.exact
  · intro h
    exact Quotient.sound h

/-- The raw-to-interpolation map descends to component quotients. -/
def coendToComponents :
    CompositeCoend v u L K → InterpolationComponents A H L K :=
  Quotient.lift
    (fun x =>
      Quotient.mk
        (Relation.EqvGen.setoid
          (InterpolationComparable
            (A := A) (H := H) (L := L) (K := K)))
        (rawToInterpolation v u L K x))
    (by
      intro x y hxy
      apply Quotient.sound
      exact
        eqvGen_map
          (rawToInterpolation v u L K)
          (fun x y h =>
            (rawComparable_iff_interpolationComparable
              v u L K x y).mp h)
          hxy)

/-- The interpolation-to-raw map descends to component quotients. -/
def componentsToCoend :
    InterpolationComponents A H L K → CompositeCoend v u L K :=
  Quotient.lift
    (fun x =>
      Quotient.mk
        (Relation.EqvGen.setoid (RawComparable v u L K))
        (interpolationToRaw v u L K x))
    (by
      intro x y hxy
      apply Quotient.sound
      exact
        eqvGen_map
          (interpolationToRaw v u L K)
          (fun x y h =>
            (interpolationComparable_iff_rawComparable
              v u L K x y).mp h)
          hxy)

/-- Exact interpolation-component formula for the finite coend. -/
def coendEquivComponents :
    CompositeCoend v u L K ≃ InterpolationComponents A H L K where
  toFun := coendToComponents v u L K
  invFun := componentsToCoend v u L K
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
        exact
          congrArg
            (Quotient.mk
              (Relation.EqvGen.setoid (RawComparable v u L K)))
            ((rawCompositeEquivInterpolation v u L K).left_inv x)
  right_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
        exact
          congrArg
            (Quotient.mk
              (Relation.EqvGen.setoid
                (InterpolationComparable
                  (A := A) (H := H) (L := L) (K := K))))
            ((rawCompositeEquivInterpolation v u L K).right_inv x)

/-- Transitivity sends every raw mediator to the unique direct comparison. -/
def rawCompositor :
    RawComposite v u L K →
      ComparisonEntry A ⟨le_trans u.down v.down⟩ L K
  | ⟨_, hLM, hMK⟩ => ⟨le_trans hLM.down hMK.down⟩

/-- The canonical compositor from the finite coend to the direct exact
comparison. -/
def compositor :
    CompositeCoend v u L K →
      ComparisonEntry A ⟨le_trans u.down v.down⟩ L K :=
  Quotient.lift
    (rawCompositor v u L K)
    (fun _ _ _ => Subsingleton.elim _ _)

@[simp] theorem compositor_mk
    (x : RawComposite v u L K) :
    compositor v u L K
        (Quotient.mk
          (Relation.EqvGen.setoid (RawComparable v u L K))
          x) =
      rawCompositor v u L K x :=
  rfl

end HorizontalComposition

end VerificationKernel.Mechanics.Comparison

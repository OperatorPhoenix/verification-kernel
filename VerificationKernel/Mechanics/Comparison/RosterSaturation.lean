import VerificationKernel.Mechanics.Comparison.FiniteProarrow
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Closure

/-!
# Greatest-trace representation and literal roster saturation

F3 Unit 10, representability and saturation half.  Exact comparison
columns are represented precisely when their source lower traces have
greatest elements.  Literal representation is the stronger condition that
the representing occurrence retains the target label.

Literal roster saturation freely propagates every admitted label upward
through the grammar order.  It is the closure operator, and hence the
reflection, from arbitrary concrete roster families to literal-stable ones.

The representation, saturation, and compositor-bridge results use only a
partial order.  The final bridge asserts only the forward implication from
literal stability to exact composition.

This file introduces no categorical profunctor, collage, fibration,
equipment, affine seed realization, or converse from compositionality to
literal stability.
-/

noncomputable section

open Set

universe u

namespace VerificationKernel.Mechanics.Comparison

variable
  {Λ : Type u}
  [PartialOrder Λ]

/-! ## Truth-valued equivalences -/

/-- Transport an iff between propositions through the exact `PLift`
truth-value carrier. -/
private def pliftEquivOfIff
    {P Q : Prop}
    (h : P ↔ Q) :
    PLift P ≃ PLift Q :=
  Equiv.plift.trans
    ((Equiv.ofIff h).trans Equiv.plift.symm)

/-! ## Lower traces and column representation -/

/-- Source-roster occurrences lying below one target occurrence. -/
def lowerTrace
    (A : RosterFamily Λ)
    (H : Λ)
    {G : Λ}
    (K : Occurrence A G) :
    Set (Occurrence A H) :=
  {L | L.1 ≤ K.1}

@[simp] theorem mem_lowerTrace
    {A : RosterFamily Λ}
    {H G : Λ}
    {K : Occurrence A G}
    {L : Occurrence A H} :
    L ∈ lowerTrace A H K ↔ L.1 ≤ K.1 :=
  Iff.rfl

/-- Representation of one target column by one source-roster occurrence. -/
structure ColumnRepresentation
    (A : RosterFamily Λ)
    {H G : Λ}
    (u : Reduct H G)
    (K : Occurrence A G) where
  representative : Occurrence A H
  represents :
    ∀ L : Occurrence A H,
      ComparisonEntry A u L K ≃
        RosterHom L representative

/-- One target column admits a representing source occurrence. -/
def ColumnRepresentable
    (A : RosterFamily Λ)
    {H G : Λ}
    (u : Reduct H G)
    (K : Occurrence A G) : Prop :=
  Nonempty (ColumnRepresentation A u K)

namespace ColumnRepresentation

variable
  {A : RosterFamily Λ}
  {H G : Λ}
  {u : Reduct H G}
  {K : Occurrence A G}

/-- Source naturality is automatic but retained explicitly: both paths land
in the same proof-irrelevant roster hom. -/
theorem source_naturality
    (R : ColumnRepresentation A u K)
    {L' L : Occurrence A H}
    (h : RosterHom L' L)
    (x : ComparisonEntry A u L K) :
    R.represents L'
        (ComparisonEntry.mapSource u h x) =
      (show RosterHom L' R.representative from
        ⟨le_trans h.down (R.represents L x).down⟩) :=
  Subsingleton.elim _ _

/-- The representative of a column is the greatest element of its source
lower trace. -/
theorem isGreatest_lowerTrace
    (R : ColumnRepresentation A u K) :
    IsGreatest (lowerTrace A H K) R.representative := by
  constructor
  · exact
      ((R.represents R.representative).symm
        (show RosterHom R.representative R.representative from
          ⟨le_rfl⟩)).down
  · intro L hL
    exact (R.represents L ⟨hL⟩).down

end ColumnRepresentation

/-- A column is represented exactly when its source lower trace has a
greatest element.  This theorem is choice-free. -/
theorem columnRepresentable_iff_isGreatest
    {A : RosterFamily Λ}
    {H G : Λ}
    (u : Reduct H G)
    (K : Occurrence A G) :
    ColumnRepresentable A u K ↔
      ∃ r : Occurrence A H,
        IsGreatest (lowerTrace A H K) r := by
  constructor
  · rintro ⟨R⟩
    exact ⟨R.representative, R.isGreatest_lowerTrace⟩
  · rintro ⟨r, hr⟩
    refine
      ⟨{
        representative := r
        represents := fun L =>
          pliftEquivOfIff
            ⟨fun hLK => hr.2 hLK,
              fun hLr => le_trans hLr hr.1⟩
      }⟩

/-- An empty lower trace cannot represent a target column. -/
theorem not_columnRepresentable_of_lowerTrace_eq_empty
    {A : RosterFamily Λ}
    {H G : Λ}
    (u : Reduct H G)
    (K : Occurrence A G)
    (hEmpty : lowerTrace A H K = ∅) :
    ¬ ColumnRepresentable A u K := by
  intro h
  obtain ⟨r, hr⟩ :=
    (columnRepresentable_iff_isGreatest u K).mp h
  have : r ∈ (∅ : Set (Occurrence A H)) := by
    rw [← hEmpty]
    exact hr.1
  exact this

/-! ## Global right representation -/

/-- A conjoint-oriented right representation of the complete exact
comparison matrix. -/
structure RightRepresentation
    (A : RosterFamily Λ)
    {H G : Λ}
    (u : Reduct H G) where
  representative :
    Occurrence A G →o Occurrence A H
  represents :
    ∀ (L : Occurrence A H) (K : Occurrence A G),
      ComparisonEntry A u L K ≃
        RosterHom L (representative K)

/-- The exact comparison matrix admits a conjoint-oriented right
representation. -/
def RightRepresentable
    (A : RosterFamily Λ)
    {H G : Λ}
    (u : Reduct H G) : Prop :=
  Nonempty (RightRepresentation A u)

namespace RightRepresentation

variable
  {A : RosterFamily Λ}
  {H G : Λ}
  {u : Reduct H G}

/-- Source naturality of the representing equivalences. -/
theorem source_naturality
    (R : RightRepresentation A u)
    {L' L : Occurrence A H}
    (K : Occurrence A G)
    (h : RosterHom L' L)
    (x : ComparisonEntry A u L K) :
    R.represents L' K
        (ComparisonEntry.mapSource u h x) =
      (show RosterHom L' (R.representative K) from
        ⟨le_trans h.down (R.represents L K x).down⟩) :=
  Subsingleton.elim _ _

/-- Target naturality of the representing equivalences. -/
theorem target_naturality
    (R : RightRepresentation A u)
    (L : Occurrence A H)
    {K K' : Occurrence A G}
    (h : RosterHom K K')
    (x : ComparisonEntry A u L K) :
    R.represents L K'
        (ComparisonEntry.mapTarget u h x) =
      (show RosterHom L (R.representative K') from
        ⟨le_trans
          (R.represents L K x).down
          (R.representative.mono h.down)⟩) :=
  Subsingleton.elim _ _

/-- Every selected global representative is greatest in its source lower
trace. -/
theorem isGreatest_lowerTrace
    (R : RightRepresentation A u)
    (K : Occurrence A G) :
    IsGreatest
      (lowerTrace A H K)
      (R.representative K) := by
  constructor
  · exact
      ((R.represents (R.representative K) K).symm
        (show
          RosterHom
            (R.representative K)
            (R.representative K) from
          ⟨le_rfl⟩)).down
  · intro L hL
    exact (R.represents L K ⟨hL⟩).down

/-- The representing order hom is unique. -/
theorem representative_unique
    (R S : RightRepresentation A u) :
    R.representative = S.representative := by
  apply OrderHom.ext
  funext K
  exact
    (R.isGreatest_lowerTrace K).unique
      (S.isGreatest_lowerTrace K)

end RightRepresentation

/-- Every target occurrence has a greatest source lower trace. -/
def HasGreatestLowerTraces
    (A : RosterFamily Λ)
    (H G : Λ) : Prop :=
  ∀ K : Occurrence A G,
    ∃ r : Occurrence A H,
      IsGreatest (lowerTrace A H K) r

/-- Selected greatest element of one source lower trace. -/
noncomputable def greatestTraceObject
    {A : RosterFamily Λ}
    {H G : Λ}
    (h : HasGreatestLowerTraces A H G)
    (K : Occurrence A G) :
    Occurrence A H :=
  Classical.choose (h K)

/-- The selected source occurrence is greatest in its lower trace. -/
theorem greatestTraceObject_spec
    {A : RosterFamily Λ}
    {H G : Λ}
    (h : HasGreatestLowerTraces A H G)
    (K : Occurrence A G) :
    IsGreatest
      (lowerTrace A H K)
      (greatestTraceObject h K) :=
  Classical.choose_spec (h K)

/-- Greatest lower traces vary monotonically with the target occurrence. -/
noncomputable def greatestTraceOrderHom
    {A : RosterFamily Λ}
    {H G : Λ}
    (h : HasGreatestLowerTraces A H G) :
    Occurrence A G →o Occurrence A H where
  toFun := greatestTraceObject h
  monotone' := by
    intro K K' hKK'
    apply (greatestTraceObject_spec h K').2
    exact
      le_trans
        (greatestTraceObject_spec h K).1
        hKK'

/-- Greatest lower traces construct the global right representation. -/
noncomputable def rightRepresentationOfGreatestLowerTraces
    {A : RosterFamily Λ}
    {H G : Λ}
    (u : Reduct H G)
    (h : HasGreatestLowerTraces A H G) :
    RightRepresentation A u where
  representative := greatestTraceOrderHom h
  represents := fun _ K =>
    pliftEquivOfIff
      ⟨fun hLK =>
          (greatestTraceObject_spec h K).2 hLK,
        fun hLr =>
          le_trans hLr
            (greatestTraceObject_spec h K).1⟩

/-- Exact greatest-trace criterion for global right representability. -/
theorem rightRepresentable_iff_greatestLowerTraces
    {A : RosterFamily Λ}
    {H G : Λ}
    (u : Reduct H G) :
    RightRepresentable A u ↔
      HasGreatestLowerTraces A H G := by
  constructor
  · rintro ⟨R⟩ K
    exact
      ⟨R.representative K,
        R.isGreatest_lowerTrace K⟩
  · intro h
    exact
      ⟨rightRepresentationOfGreatestLowerTraces u h⟩

/-- An empty target roster is vacuously right representable. -/
theorem rightRepresentable_of_isEmpty_target
    {A : RosterFamily Λ}
    {H G : Λ}
    (u : Reduct H G)
    [IsEmpty (Occurrence A G)] :
    RightRepresentable A u := by
  apply
    (rightRepresentable_iff_greatestLowerTraces u).2
  intro K
  exact isEmptyElim K

/-- A nonempty target roster cannot be represented in an empty source
roster. -/
theorem not_rightRepresentable_of_isEmpty_source
    {A : RosterFamily Λ}
    {H G : Λ}
    (u : Reduct H G)
    [Nonempty (Occurrence A G)]
    [IsEmpty (Occurrence A H)] :
    ¬ RightRepresentable A u := by
  intro h
  let K : Occurrence A G :=
    Classical.choice
      (inferInstance : Nonempty (Occurrence A G))
  obtain ⟨r, _⟩ :=
    (rightRepresentable_iff_greatestLowerTraces u).mp h K
  exact isEmptyElim r

/-! ## Literal representation -/

/-- A right representation is literal when it retains each target label. -/
def RightRepresentation.IsLiteral
    {A : RosterFamily Λ}
    {H G : Λ}
    {u : Reduct H G}
    (R : RightRepresentation A u) : Prop :=
  ∀ K : Occurrence A G,
    (R.representative K).1 = K.1

/-- The matrix has a right representation retaining every target label. -/
def LiteralRightRepresentable
    (A : RosterFamily Λ)
    {H G : Λ}
    (u : Reduct H G) : Prop :=
  ∃ R : RightRepresentation A u,
    R.IsLiteral

/-- Literal reindexing induced by source-roster admission of every target
label. -/
def literalReindex
    {A : RosterFamily Λ}
    {H G : Λ}
    (h : A.admitted G ⊆ A.admitted H) :
    Occurrence A G →o Occurrence A H where
  toFun := fun K => ⟨K.1, h K.2⟩
  monotone' := by
    intro K K' hKK'
    exact hKK'

/-- Literal roster inclusion gives the canonical literal right
representation. -/
def literalRightRepresentation
    {A : RosterFamily Λ}
    {H G : Λ}
    (u : Reduct H G)
    (h : A.admitted G ⊆ A.admitted H) :
    RightRepresentation A u where
  representative := literalReindex h
  represents := fun _ _ => Equiv.refl _

/-- The canonical inclusion representation retains labels definitionally. -/
theorem literalRightRepresentation_isLiteral
    {A : RosterFamily Λ}
    {H G : Λ}
    (u : Reduct H G)
    (h : A.admitted G ⊆ A.admitted H) :
    (literalRightRepresentation u h).IsLiteral :=
  fun _ => rfl

/-- Literal right representation is exactly target-roster inclusion in the
source roster. -/
theorem literalRightRepresentable_iff
    {A : RosterFamily Λ}
    {H G : Λ}
    (u : Reduct H G) :
    LiteralRightRepresentable A u ↔
      A.admitted G ⊆ A.admitted H := by
  constructor
  · rintro ⟨R, hLiteral⟩ K hK
    let target : Occurrence A G := ⟨K, hK⟩
    have hmem :
        (R.representative target).1 ∈ A.admitted H :=
      (R.representative target).2
    have hlabel :
        (R.representative target).1 = K :=
      hLiteral target
    rw [hlabel] at hmem
    exact hmem
  · intro h
    exact
      ⟨literalRightRepresentation u h,
        literalRightRepresentation_isLiteral u h⟩

/-! ## Literal stability -/

/-- Roster admission is stable under enrichment of the ambient grammar
color. -/
def LiteralStable
    (A : RosterFamily Λ) : Prop :=
  ∀ {G H : Λ}, G ≤ H →
    A.admitted G ⊆ A.admitted H

/-- Every base reduct has a literal right representation. -/
def AllLiteralRightRepresentable
    (A : RosterFamily Λ) : Prop :=
  ∀ {H G : Λ} (u : Reduct H G),
    LiteralRightRepresentable A u

/-- Literal stability is exactly literal right representability on every
reduct. -/
theorem literalStable_iff_allLiteralRightRepresentable
    {A : RosterFamily Λ} :
    LiteralStable A ↔
      AllLiteralRightRepresentable A := by
  constructor
  · intro hStable H G u
    exact
      (literalRightRepresentable_iff u).2
        (hStable u.down)
  · intro hAll G H hGH
    exact
      (literalRightRepresentable_iff
        (A := A)
        (show Reduct H G from ⟨hGH⟩)).1
        (hAll (show Reduct H G from ⟨hGH⟩))

/-! ## Least literal saturation -/

/-- Propagate every admitted label upward through the grammar order. -/
def saturate
    (A : RosterFamily Λ) :
    RosterFamily Λ where
  admitted H :=
    {K | ∃ G : Λ,
      G ≤ H ∧ K ∈ A.admitted G}
  admitted_le := by
    intro H K hK
    obtain ⟨G, hGH, hKG⟩ := hK
    exact le_trans (A.admitted_le hKG) hGH

@[simp] theorem mem_saturate
    {A : RosterFamily Λ}
    {H K : Λ} :
    K ∈ (saturate A).admitted H ↔
      ∃ G : Λ, G ≤ H ∧ K ∈ A.admitted G :=
  Iff.rfl

/-- Every roster family is contained in its literal saturation. -/
theorem le_saturate
    (A : RosterFamily Λ) :
    A ≤ saturate A := by
  intro H K hK
  exact ⟨H, le_rfl, hK⟩

/-- Literal saturation is monotone in the roster-family argument. -/
theorem saturate_mono :
    Monotone (saturate : RosterFamily Λ → RosterFamily Λ) := by
  intro A B hAB H K hK
  obtain ⟨G, hGH, hKG⟩ := hK
  exact ⟨G, hGH, hAB G hKG⟩

/-- The saturated roster is stable in the ambient grammar color. -/
theorem saturate_literalStable
    (A : RosterFamily Λ) :
    LiteralStable (saturate A) := by
  intro G H hGH K hK
  obtain ⟨F, hFG, hKF⟩ := hK
  exact ⟨F, le_trans hFG hGH, hKF⟩

/-- Literal saturation is idempotent. -/
theorem saturate_idempotent
    (A : RosterFamily Λ) :
    saturate (saturate A) = saturate A := by
  apply le_antisymm
  · intro H K hK
    obtain ⟨G, hGH, F, hFG, hKF⟩ := hK
    exact ⟨F, le_trans hFG hGH, hKF⟩
  · exact le_saturate (saturate A)

/-- Stable roster families are exactly the fixed points of saturation. -/
theorem literalStable_iff_saturate_eq
    {A : RosterFamily Λ} :
    LiteralStable A ↔
      saturate A = A := by
  constructor
  · intro hStable
    apply le_antisymm
    · intro H K hK
      obtain ⟨G, hGH, hKG⟩ := hK
      exact hStable hGH hKG
    · exact le_saturate A
  · intro hFixed G H hGH K hK
    have hKsat :
        K ∈ (saturate A).admitted G := by
      rw [hFixed]
      exact hK
    have hOut :
        K ∈ (saturate A).admitted H :=
      saturate_literalStable A hGH hKsat
    rw [hFixed] at hOut
    exact hOut

/-- Literal saturation as a genuine closure operator.  Its closed predicate
is definitionally literal stability. -/
def literalSaturation :
    ClosureOperator (RosterFamily Λ) where
  toFun := saturate
  monotone' := saturate_mono
  le_closure' := le_saturate
  idempotent' := saturate_idempotent
  IsClosed := LiteralStable
  isClosed_iff := literalStable_iff_saturate_eq

/-- Universal property of the least literal-stable enlargement. -/
theorem saturate_le_iff
    {A B : RosterFamily Λ}
    (hStable : LiteralStable B) :
    saturate A ≤ B ↔ A ≤ B := by
  constructor
  · intro h
    exact (le_saturate A).trans h
  · intro hAB H K hK
    obtain ⟨G, hGH, hKG⟩ := hK
    exact hStable hGH (hAB G hKG)

/-- The closed-element Galois insertion supplied by literal saturation.
Because `literalSaturation.IsClosed` is `LiteralStable`, this is precisely
the reflection into stable roster families. -/
def literalSaturationGaloisInsertion :
    GaloisInsertion
      (literalSaturation (Λ := Λ)).toCloseds
      ((↑) :
        (literalSaturation (Λ := Λ)).Closeds →
          RosterFamily Λ) :=
  (literalSaturation (Λ := Λ)).gi

/-- Saturation itself has literal representatives on every reduct. -/
theorem saturate_allLiteralRightRepresentable
    (A : RosterFamily Λ) :
    AllLiteralRightRepresentable (saturate A) :=
  literalStable_iff_allLiteralRightRepresentable.mp
    (saturate_literalStable A)

/-! ## Full rosters and diagonal occurrence -/

/-- The maximal valid roster family, admitting every lower color. -/
def fullRoster :
    RosterFamily Λ where
  admitted H := Set.Iic H
  admitted_le := by
    intro H K hK
    exact hK

@[simp] theorem mem_fullRoster
    {H K : Λ} :
    K ∈ (fullRoster (Λ := Λ)).admitted H ↔
      K ≤ H :=
  Iff.rfl

/-- Every valid roster family is contained in the full roster. -/
theorem le_fullRoster
    (A : RosterFamily Λ) :
    A ≤ fullRoster := by
  intro H K hK
  exact A.admitted_le hK

/-- The full roster is literal-stable. -/
theorem fullRoster_literalStable :
    LiteralStable (fullRoster (Λ := Λ)) := by
  intro G H hGH K hKG
  exact le_trans hKG hGH

/-- Every grammar color occurs in its own roster cell. -/
def DiagonalComplete
    (A : RosterFamily Λ) : Prop :=
  ∀ H : Λ, H ∈ A.admitted H

/-- Saturation is the full lower roster exactly when every color is admitted
on the diagonal before saturation. -/
theorem saturate_eq_fullRoster_iff
    {A : RosterFamily Λ} :
    saturate A = fullRoster ↔
      DiagonalComplete A := by
  constructor
  · intro hFull H
    have hH :
        H ∈ (saturate A).admitted H := by
      rw [hFull]
      exact le_rfl
    obtain ⟨G, hGH, hHG⟩ := hH
    have hHGOrder : H ≤ G :=
      A.admitted_le hHG
    have hEq : G = H :=
      le_antisymm hGH hHGOrder
    simpa only [hEq] using hHG
  · intro hDiagonal
    apply le_antisymm
    · exact le_fullRoster (saturate A)
    · intro H K hKH
      exact ⟨K, hKH, hDiagonal K⟩

/-! ## Stable rosters compose exactly in the coend doctrine -/

/-- Literal stability is sufficient for every comparison compositor
to be bijective.  No converse is asserted.

For a direct endpoint comparison, stability admits the literal target label
at the intermediate color.  That occurrence is a greatest mediator, so
every pair of mediators is joined through it in the undirected
comparability graph. -/
theorem LiteralStable.allCompositorsBijective
    {A : RosterFamily Λ}
    (hStable : LiteralStable A) :
    AllCompositorsBijective A := by
  rw [allCompositorsBijective_iff]
  intro J H G v u L K
  constructor
  · intro hLK
    let middleK : Occurrence A H :=
      ⟨K.1, hStable u.down K.2⟩
    exact
      ⟨⟨middleK, hLK, le_rfl⟩⟩
  · intro x y
    have hLK : L.1 ≤ K.1 :=
      le_trans x.2.1 x.2.2
    let middleK : Occurrence A H :=
      ⟨K.1, hStable u.down K.2⟩
    let top : Interpolation A H L K :=
      ⟨middleK, hLK, le_rfl⟩
    apply Relation.EqvGen.trans x top y
    · exact
        Relation.EqvGen.rel x top
          (Or.inl x.2.2)
    · exact
        Relation.EqvGen.symm y top
          (Relation.EqvGen.rel y top
            (Or.inl y.2.2))

end VerificationKernel.Mechanics.Comparison

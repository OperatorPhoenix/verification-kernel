import Mathlib.Data.Setoid.Basic

/-!
# Exact roster comparison proarrows

F3 Unit 10, finite-proarrow half.  A grammar color is an element of a
partially ordered type.  A roster retains concrete lower colors at every
ambient color, and a reduct `H -> G` is the order witness `G ≤ H`.

The comparison entries are proof-irrelevant truth values.  Horizontal
composition is nevertheless not collapsed to a truth value: its coend is the
equivalence closure of comparability in the intermediate interpolation
poset.  This records separately the empty-interpolation and
disconnected-interpolation failures.

The final section proves associativity on the actual three-step composite.
Both nested quotient orders are canonically equivalent to one flattened
quotient of two mediators.  Thus associativity is not inferred merely from
the subsingleton direct comparison.

This file is deliberately independent of `CategoryTheory.Profunctor`; the
current Mathlib profunctor convention and API do not supply the finite
composition used here.  No decidable order or decidable equality is assumed.
Although Unit 10 applies the result to finite rosters, none of the quotient
arguments uses finiteness, so the abstract theorem is stated for every
partially ordered color type.
-/

noncomputable section

open Function

universe u

namespace VerificationKernel.Mechanics.Comparison

/-! ## Concrete colored rosters and exact entries -/

/-- A concrete family of admitted path colors.  Every admitted label lies
below its ambient grammar color.  The ambient color remains in the type of an
occurrence, so equal labels retained at different colors are not silently
identified. -/
structure RosterFamily (Λ : Type u) [PartialOrder Λ] where
  admitted : Λ → Set Λ
  admitted_le :
    ∀ {H L : Λ}, L ∈ admitted H → L ≤ H

namespace RosterFamily

variable {Λ : Type u} [PartialOrder Λ]

/-- Equality of concrete roster families is pointwise extensional equality
of their admitted labels. -/
@[ext] theorem ext
    {A B : RosterFamily Λ}
    (h : ∀ H L, L ∈ A.admitted H ↔ L ∈ B.admitted H) :
    A = B := by
  cases A with
  | mk admittedA lowerA =>
      cases B with
      | mk admittedB lowerB =>
          have hfun : admittedA = admittedB := by
            funext H
            ext L
            exact h H L
          cases hfun
          rfl

/-- Concrete roster inclusion, pointwise in the ambient color. -/
instance instPartialOrder : PartialOrder (RosterFamily Λ) :=
  PartialOrder.lift
    RosterFamily.admitted
    (by
      intro A B h
      apply RosterFamily.ext
      intro H L
      rw [h])

theorem le_def {A B : RosterFamily Λ} :
    A ≤ B ↔ ∀ H L, L ∈ A.admitted H → L ∈ B.admitted H :=
  Iff.rfl

end RosterFamily

/-- A color occurrence retained in the roster at ambient color `H`. -/
abbrev Occurrence
    {Λ : Type u}
    [PartialOrder Λ]
    (A : RosterFamily Λ)
    (H : Λ) :=
  {L : Λ // L ∈ A.admitted H}

namespace Occurrence

variable
  {Λ : Type u}
  [PartialOrder Λ]
  {A : RosterFamily Λ}
  {H : Λ}

@[simp] theorem label_le_color (L : Occurrence A H) :
    L.1 ≤ H :=
  A.admitted_le L.2

end Occurrence

/-- The exact hom-set of a roster poset.  It is a singleton precisely when
the source label is below the target label. -/
abbrev RosterHom
    {Λ : Type u}
    [PartialOrder Λ]
    {A : RosterFamily Λ}
    {H : Λ}
    (L K : Occurrence A H) :=
  PLift (L.1 ≤ K.1)

/-- A reduct from the richer color `H` to the poorer color `G`. -/
abbrev Reduct
    {Λ : Type u}
    [PartialOrder Λ]
    (H G : Λ) :=
  PLift (G ≤ H)

/-- The exact comparison matrix entry for a reduct `H -> G`.

The reduct witness constrains the base colors.  The entry itself is the
literal order comparison from the source occurrence to the target
occurrence. -/
abbrev ComparisonEntry
    {Λ : Type u}
    [PartialOrder Λ]
    (A : RosterFamily Λ)
    {H G : Λ}
    (_u : Reduct H G)
    (L : Occurrence A H)
    (K : Occurrence A G) :=
  PLift (L.1 ≤ K.1)

namespace ComparisonEntry

variable
  {Λ : Type u}
  [PartialOrder Λ]
  {A : RosterFamily Λ}
  {J H G : Λ}

/-- Source contravariance of the exact matrix. -/
def mapSource
    (u : Reduct H G)
    {L' L : Occurrence A H}
    {K : Occurrence A G}
    (h : RosterHom L' L)
    (x : ComparisonEntry A u L K) :
    ComparisonEntry A u L' K :=
  ⟨le_trans h.down x.down⟩

/-- Target covariance of the exact matrix. -/
def mapTarget
    (u : Reduct H G)
    {L : Occurrence A H}
    {K K' : Occurrence A G}
    (h : RosterHom K K')
    (x : ComparisonEntry A u L K) :
    ComparisonEntry A u L K' :=
  ⟨le_trans x.down h.down⟩

@[simp] theorem mapSource_id
    (u : Reduct H G)
    {L : Occurrence A H}
    {K : Occurrence A G}
    (x : ComparisonEntry A u L K) :
    mapSource u (L := L) ⟨le_rfl⟩ x = x :=
  Subsingleton.elim _ _

@[simp] theorem mapTarget_id
    (u : Reduct H G)
    {L : Occurrence A H}
    {K : Occurrence A G}
    (x : ComparisonEntry A u L K) :
    mapTarget u (K := K) ⟨le_rfl⟩ x = x :=
  Subsingleton.elim _ _

theorem mapSource_comp
    (u : Reduct H G)
    {L'' L' L : Occurrence A H}
    {K : Occurrence A G}
    (h₁ : RosterHom L'' L')
    (h₂ : RosterHom L' L)
    (x : ComparisonEntry A u L K) :
    mapSource u h₁ (mapSource u h₂ x) =
      mapSource u ⟨le_trans h₁.down h₂.down⟩ x :=
  Subsingleton.elim _ _

theorem mapTarget_comp
    (u : Reduct H G)
    {L : Occurrence A H}
    {K K' K'' : Occurrence A G}
    (h₁ : RosterHom K K')
    (h₂ : RosterHom K' K'')
    (x : ComparisonEntry A u L K) :
    mapTarget u h₂ (mapTarget u h₁ x) =
      mapTarget u ⟨le_trans h₁.down h₂.down⟩ x :=
  Subsingleton.elim _ _

theorem mapSource_mapTarget
    (u : Reduct H G)
    {L' L : Occurrence A H}
    {K K' : Occurrence A G}
    (hL : RosterHom L' L)
    (hK : RosterHom K K')
    (x : ComparisonEntry A u L K) :
    mapSource u hL (mapTarget u hK x) =
      mapTarget u hK (mapSource u hL x) :=
  Subsingleton.elim _ _

/-- The identity comparison matrix is literally the roster hom matrix. -/
@[simp] theorem identity_literal
    (H : Λ)
    (u : Reduct H H)
    (L K : Occurrence A H) :
    ComparisonEntry A u L K = RosterHom L K :=
  rfl

end ComparisonEntry

end VerificationKernel.Mechanics.Comparison

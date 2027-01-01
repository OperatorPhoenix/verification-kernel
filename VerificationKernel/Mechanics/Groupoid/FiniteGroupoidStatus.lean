import Mathlib.CategoryTheory.ConnectedComponents
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.PUnit
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite groupoid status

F4 Unit 4, finite census and decision layer.

This file deliberately separates two kinds of data.

* A `Groupoid` supplies an already formed category in which every arrow is
  invertible.
* The external proposition passed to `decideFiniteGroupoidStatus` records
  whether the complete labeled atlas from which that groupoid is meant to
  arise has actually formed.

For the executable branch, `Fintype C` is the supplied exhaustive object
roster and `Fintype (X ⟶ Y)` is the supplied exhaustive arrow roster for
each ordered pair.  Equality on arrows is also supplied explicitly.  The
decider therefore does not manufacture a `Classical.decEq`.

The exact component object remains Mathlib's
`CategoryTheory.ConnectedComponents C`, hence a quotient by genuine
zigzags.  Before using finite counts, we prove that in a groupoid a zigzag
collapses to one direct arrow.  The noncomputable component count is kept
separate from the constructive finite status decision.

This is a finite labeled groupoid-table theorem.  It assumes that the
supplied rosters are exhaustive; it does not infer atlas completeness,
construct a coarse quotient, or choose a representative of a component.
-/

open CategoryTheory
open CategoryTheory.Category

universe v u

namespace VerificationKernel.Mechanics.Groupoid

variable {C : Type u} [Category.{v} C] [IsGroupoid C]

/-! ## Zigzags and exact connected components -/

/-- A single unoriented categorical step in a groupoid can be oriented
forward by inverting a backward arrow. -/
theorem nonempty_hom_of_zag
    {X Y : C}
    (h : Zag X Y) :
    Nonempty (X ⟶ Y) := by
  rcases h with h | h
  · exact h
  · rcases h with ⟨f⟩
    exact ⟨inv f⟩

/-- Every groupoid zigzag composes to one direct arrow.  This is the bridge
from Mathlib's quotient definition of `ConnectedComponents` to the supplied
finite Hom tables. -/
theorem nonempty_hom_of_zigzag
    {X Y : C}
    (h : Zigzag X Y) :
    Nonempty (X ⟶ Y) := by
  induction h with
  | refl =>
      exact ⟨𝟙 X⟩
  | tail hxy hyz ih =>
      rcases ih with ⟨f⟩
      rcases nonempty_hom_of_zag hyz with ⟨g⟩
      exact ⟨f ≫ g⟩

/-- In a groupoid, the zigzag relation is exactly direct reachability by a
single arrow. -/
theorem groupoid_zigzag_iff_nonempty_hom
    {X Y : C} :
    Zigzag X Y ↔ Nonempty (X ⟶ Y) := by
  constructor
  · exact nonempty_hom_of_zigzag
  · rintro ⟨f⟩
    exact Zigzag.of_hom f

/-- Equality in the exact `π₀` quotient is direct Hom nonemptiness for a
groupoid. -/
theorem connectedComponents_mk_eq_iff_nonempty_hom
    {X Y : C} :
    ConnectedComponents.mk X = ConnectedComponents.mk Y ↔
      Nonempty (X ⟶ Y) := by
  rw [← groupoid_zigzag_iff_nonempty_hom]
  exact Quotient.eq'

/-- The exact component type of a groupoid. -/
abbrev PiZero
    (C : Type u)
    [Category.{v} C]
    [IsGroupoid C] :=
  ConnectedComponents C

/-! ## Independently queryable component and gauge predicates -/

/-- There is exactly one object-component: the groupoid is nonempty and
every pair of objects is joined by an arrow. -/
def HasOneComponent
    (C : Type u)
    [Category.{v} C]
    [IsGroupoid C] :
    Prop :=
  Nonempty C ∧ ∀ X Y : C, Nonempty (X ⟶ Y)

/-- There are at least two object-components.  In a groupoid this is
equivalent to an empty Hom table for some ordered pair. -/
def ComponentAmbiguous
    (C : Type u)
    [Category.{v} C]
    [IsGroupoid C] :
    Prop :=
  ∃ X Y : C, IsEmpty (X ⟶ Y)

/-- All residual isotropy arrows are identities. -/
def TrivialIsotropy
    (C : Type u)
    [Category.{v} C]
    [IsGroupoid C] :
    Prop :=
  ∀ (X : C) (g : X ⟶ X), g = 𝟙 X

/-- Some object carries a nonidentity residual gauge arrow. -/
def GaugePresent
    (C : Type u)
    [Category.{v} C]
    [IsGroupoid C] :
    Prop :=
  ∃ (X : C) (g : X ⟶ X), g ≠ 𝟙 X

/-- Categorical coherent forcedness: equivalence to the terminal
groupoid. -/
def CoherentlyContractible
    (C : Type u)
    [Category.{v} C]
    [IsGroupoid C] :
    Prop :=
  Nonempty (C ≌ Discrete PUnit.{u + 1})

theorem componentAmbiguous_nonempty
    (h : ComponentAmbiguous C) :
    Nonempty C := by
  rcases h with ⟨X, Y, _⟩
  exact ⟨X⟩

theorem hasOneComponent_iff_nonempty_and_not_componentAmbiguous :
    HasOneComponent C ↔
      Nonempty C ∧ ¬ ComponentAmbiguous C := by
  constructor
  · rintro ⟨hC, hhom⟩
    refine ⟨hC, ?_⟩
    rintro ⟨X, Y, hEmpty⟩
    exact hEmpty.false (hhom X Y).some
  · rintro ⟨hC, hamb⟩
    refine ⟨hC, fun X Y => ?_⟩
    by_contra h
    haveI : IsEmpty (X ⟶ Y) := ⟨fun f => h ⟨f⟩⟩
    exact hamb ⟨X, Y, inferInstance⟩

theorem gaugePresent_iff_not_trivialIsotropy :
    GaugePresent C ↔ ¬ TrivialIsotropy C := by
  constructor
  · rintro ⟨X, g, hg⟩ htriv
    exact hg (htriv X g)
  · intro h
    by_contra hGauge
    apply h
    intro X g
    by_contra hg
    exact hGauge ⟨X, g, hg⟩

/-! ## Contractibility criterion -/

/-- Trivial isotropy makes every parallel Hom set subsingleton.  The proof
uses invertibility rather than assuming thinness. -/
theorem hom_subsingleton_of_trivialIsotropy
    (h : TrivialIsotropy C)
    (X Y : C) :
    Subsingleton (X ⟶ Y) := by
  constructor
  intro f g
  apply (cancel_mono (inv g)).1
  simpa using h X (f ≫ inv g)

/-- A groupoid is equivalent to the terminal groupoid exactly when it has
one component and trivial isotropy. -/
theorem coherentlyContractible_iff_oneComponent_and_trivialIsotropy :
    CoherentlyContractible C ↔
      HasOneComponent C ∧ TrivialIsotropy C := by
  rw [CoherentlyContractible, CategoryTheory.equiv_punit_iff_unique]
  constructor
  · rintro ⟨hC, hUnique⟩
    refine ⟨⟨hC, fun X Y => ?_⟩, ?_⟩
    · rcases hUnique X Y with ⟨hXY⟩
      exact ⟨hXY.default⟩
    · intro X g
      rcases hUnique X X with ⟨hXX⟩
      exact (hXX.uniq g).trans (hXX.uniq (𝟙 X)).symm
  · rintro ⟨⟨hC, hhom⟩, htriv⟩
    refine ⟨hC, fun X Y => ?_⟩
    rcases hhom X Y with ⟨f⟩
    letI : Subsingleton (X ⟶ Y) :=
      hom_subsingleton_of_trivialIsotropy htriv X Y
    exact ⟨uniqueOfSubsingleton f⟩

/-! ## Finite component and isotropy censuses -/

section Census

variable [Finite C]

/-- A finite structure on exact connected components, obtained only after
the quotient has been formed. -/
@[implicit_reducible]
noncomputable def connectedComponentsFintype :
    Fintype (ConnectedComponents C) := by
  letI : Finite (ConnectedComponents C) :=
    Quotient.finite (Zigzag.setoid C)
  exact Fintype.ofFinite (ConnectedComponents C)

/-- The exhaustive finite `π₀` census.  Its elements are exact quotient
classes, not chosen object representatives. -/
noncomputable def componentCensus :
    Finset (ConnectedComponents C) :=
  (connectedComponentsFintype (C := C)).elems

/-- The number of exact connected components.  Its use of
`Fintype.ofFinite` is intentionally noncomputable and does not participate
in `decideFiniteGroupoidStatus`. -/
noncomputable def componentCount : ℕ :=
  @Fintype.card (ConnectedComponents C)
    (connectedComponentsFintype (C := C))

@[simp]
theorem componentCensus_card :
    (componentCensus (C := C)).card =
      componentCount (C := C) :=
  rfl

/-- A one-component census is exactly `HasOneComponent`. -/
theorem componentCount_eq_one_iff_hasOneComponent :
    componentCount (C := C) = 1 ↔ HasOneComponent C := by
  letI : Fintype (ConnectedComponents C) :=
    connectedComponentsFintype (C := C)
  rw [componentCount, Fintype.card_eq_one_iff_nonempty_unique]
  constructor
  · rintro ⟨hUnique⟩
    have hC : Nonempty C := by
      rcases Quotient.exists_rep hUnique.default with ⟨X, hX⟩
      exact ⟨X⟩
    refine ⟨hC, fun X Y => ?_⟩
    exact connectedComponents_mk_eq_iff_nonempty_hom.mp <|
      (hUnique.uniq (ConnectedComponents.mk X)).trans
        (hUnique.uniq (ConnectedComponents.mk Y)).symm
  · rintro ⟨⟨X⟩, hhom⟩
    let defaultComponent : ConnectedComponents C :=
      ConnectedComponents.mk X
    have hsub :
        Subsingleton (ConnectedComponents C) := by
      constructor
      intro a b
      induction a using Quotient.inductionOn' with
      | _ A =>
          induction b using Quotient.inductionOn' with
          | _ B =>
              exact Quotient.sound' <|
                Zigzag.of_hom (hhom A B).some
    letI : Subsingleton (ConnectedComponents C) := hsub
    exact ⟨uniqueOfSubsingleton defaultComponent⟩

/-- Component ambiguity is exactly a component census of size greater than
one. -/
theorem componentAmbiguous_iff_one_lt_componentCount :
    ComponentAmbiguous C ↔
      1 < componentCount (C := C) := by
  letI : Fintype (ConnectedComponents C) :=
    connectedComponentsFintype (C := C)
  rw [componentCount, Fintype.one_lt_card_iff]
  constructor
  · rintro ⟨X, Y, hEmpty⟩
    refine ⟨ConnectedComponents.mk X, ConnectedComponents.mk Y, ?_⟩
    intro hEq
    exact hEmpty.false <|
      (connectedComponents_mk_eq_iff_nonempty_hom.mp hEq).some
  · rintro ⟨a, b, hab⟩
    rcases Quotient.exists_rep a with ⟨X, rfl⟩
    rcases Quotient.exists_rep b with ⟨Y, rfl⟩
    refine ⟨X, Y, ⟨fun f => ?_⟩⟩
    exact hab <| connectedComponents_mk_eq_iff_nonempty_hom.mpr ⟨f⟩

end Census

section IsotropyCensus

variable [∀ X Y : C, Fintype (X ⟶ Y)]

/-- The supplied exhaustive list of isotropy arrows at an object. -/
def isotropyCensus (X : C) : Finset (X ⟶ X) :=
  (inferInstance : Fintype (X ⟶ X)).elems

/-- The exhaustive isotropy-table cardinality at an object. -/
def isotropyCount (X : C) : ℕ :=
  Fintype.card (X ⟶ X)

@[simp]
theorem isotropyCensus_card (X : C) :
    (isotropyCensus X).card = isotropyCount X :=
  rfl

@[simp]
theorem mem_isotropyCensus
    [∀ X Y : C, DecidableEq (X ⟶ Y)]
    (X : C)
    (g : X ⟶ X) :
    g ∈ isotropyCensus X :=
  Fintype.complete g

/-- Every isotropy census entry is one exactly when all isotropy is
trivial. -/
theorem trivialIsotropy_iff_isotropyCount_eq_one :
    TrivialIsotropy C ↔
      ∀ X : C, isotropyCount X = 1 := by
  constructor
  · intro h X
    apply Fintype.card_eq_one_iff.mpr
    exact ⟨𝟙 X, fun g => h X g⟩
  · intro h X g
    rcases Fintype.card_eq_one_iff.mp (h X) with ⟨e, he⟩
    exact (he g).trans (he (𝟙 X)).symm

/-- Residual gauge is exactly an isotropy census entry larger than one. -/
theorem gaugePresent_iff_exists_one_lt_isotropyCount :
    GaugePresent C ↔
      ∃ X : C, 1 < isotropyCount X := by
  constructor
  · rintro ⟨X, g, hg⟩
    refine ⟨X, Fintype.one_lt_card_iff.mpr ?_⟩
    exact ⟨g, 𝟙 X, hg⟩
  · rintro ⟨X, hX⟩
    rcases Fintype.one_lt_card_iff.mp hX with ⟨g, h, gh⟩
    by_cases hg : g = 𝟙 X
    · exact ⟨X, h, fun hh => gh (hg.trans hh.symm)⟩
    · exact ⟨X, g, hg⟩

end IsotropyCensus

/-! ## Constructive finite status decision -/

/-- The mutually exclusive headline status.  Component and gauge predicates
remain available independently, so a component-ambiguous groupoid may still
be queried for gauge even though the headline status gives component
ambiguity precedence. -/
inductive FiniteGroupoidStatus
  | unformed
  | impossible
  | coherentlyForced
  | gaugeAmbiguous
  | componentAmbiguous
  deriving DecidableEq, Repr

section Decision

variable
    [Fintype C]
    [∀ X Y : C, Fintype (X ⟶ Y)]
    [∀ X Y : C, DecidableEq (X ⟶ Y)]

/-- Constructive nonemptiness decision extracted from an exhaustive
`Fintype`; no equality decision on the carrier is used. -/
def decidableNonemptyOfFintype (α : Type*) [Fintype α] :
    Decidable (Nonempty α) :=
  decidable_of_iff (0 < Fintype.card α) Fintype.card_pos_iff

local instance instDecidableNonemptyCarrier :
    Decidable (Nonempty C) :=
  decidableNonemptyOfFintype C

instance instDecidableComponentAmbiguous :
    Decidable (ComponentAmbiguous C) := by
  apply decidable_of_iff
    (∃ X Y : C, Fintype.card (X ⟶ Y) = 0)
  constructor
  · rintro ⟨X, Y, hcard⟩
    exact ⟨X, Y, Fintype.card_eq_zero_iff.mp hcard⟩
  · rintro ⟨X, Y, hEmpty⟩
    exact ⟨X, Y, Fintype.card_eq_zero_iff.mpr hEmpty⟩

instance instDecidableGaugePresent :
    Decidable (GaugePresent C) := by
  unfold GaugePresent
  infer_instance

/-- Decide the finite labeled groupoid status from supplied exhaustive
object/Hom tables and an independent formation guard.  No object equality is
needed, and arrow equality is an explicit input instance. -/
def decideFiniteGroupoidStatus
    (formed : Prop)
    [Decidable formed] :
    FiniteGroupoidStatus :=
  if ¬ formed then
    .unformed
  else if ¬ Nonempty C then
    .impossible
  else if ComponentAmbiguous C then
    .componentAmbiguous
  else if GaugePresent C then
    .gaugeAmbiguous
  else
    .coherentlyForced

theorem decideFiniteGroupoidStatus_eq_unformed_iff
    (formed : Prop)
    [Decidable formed] :
    decideFiniteGroupoidStatus (C := C) formed =
        .unformed ↔
      ¬ formed := by
  by_cases hf : formed <;>
  by_cases hC : Nonempty C <;>
  by_cases hComp : ComponentAmbiguous C <;>
  by_cases hGauge : GaugePresent C <;>
  simp_all [decideFiniteGroupoidStatus,
    componentAmbiguous_nonempty]

theorem decideFiniteGroupoidStatus_eq_impossible_iff
    (formed : Prop)
    [Decidable formed] :
    decideFiniteGroupoidStatus (C := C) formed =
        .impossible ↔
      formed ∧ ¬ Nonempty C := by
  by_cases hf : formed <;>
  by_cases hC : Nonempty C <;>
  by_cases hComp : ComponentAmbiguous C <;>
  by_cases hGauge : GaugePresent C <;>
  simp_all [decideFiniteGroupoidStatus,
    componentAmbiguous_nonempty]

theorem decideFiniteGroupoidStatus_eq_componentAmbiguous_iff
    (formed : Prop)
    [Decidable formed] :
    decideFiniteGroupoidStatus (C := C) formed =
        .componentAmbiguous ↔
      formed ∧ ComponentAmbiguous C := by
  by_cases hf : formed <;>
  by_cases hC : Nonempty C <;>
  by_cases hComp : ComponentAmbiguous C <;>
  by_cases hGauge : GaugePresent C <;>
  simp_all [decideFiniteGroupoidStatus,
    componentAmbiguous_nonempty]

theorem decideFiniteGroupoidStatus_eq_gaugeAmbiguous_iff
    (formed : Prop)
    [Decidable formed] :
    decideFiniteGroupoidStatus (C := C) formed =
        .gaugeAmbiguous ↔
      formed ∧ HasOneComponent C ∧ GaugePresent C := by
  by_cases hf : formed <;>
  by_cases hC : Nonempty C <;>
  by_cases hComp : ComponentAmbiguous C <;>
  by_cases hGauge : GaugePresent C <;>
  simp_all [decideFiniteGroupoidStatus,
    componentAmbiguous_nonempty,
    hasOneComponent_iff_nonempty_and_not_componentAmbiguous]

theorem decideFiniteGroupoidStatus_eq_coherentlyForced_iff
    (formed : Prop)
    [Decidable formed] :
    decideFiniteGroupoidStatus (C := C) formed =
        .coherentlyForced ↔
      formed ∧ CoherentlyContractible C := by
  by_cases hf : formed <;>
  by_cases hC : Nonempty C <;>
  by_cases hComp : ComponentAmbiguous C <;>
  by_cases hGauge : GaugePresent C <;>
  simp_all [decideFiniteGroupoidStatus,
    componentAmbiguous_nonempty,
    hasOneComponent_iff_nonempty_and_not_componentAmbiguous,
    coherentlyContractible_iff_oneComponent_and_trivialIsotropy,
    gaugePresent_iff_not_trivialIsotropy]

/-- A formed finite groupoid receives exactly one of the four formed
statuses; the external formation guard is not reconstructed internally. -/
theorem decideFiniteGroupoidStatus_ne_unformed_iff
    (formed : Prop)
    [Decidable formed] :
    decideFiniteGroupoidStatus (C := C) formed ≠
        .unformed ↔
      formed := by
  rw [ne_eq, decideFiniteGroupoidStatus_eq_unformed_iff]
  exact not_not

end Decision

/-! ## Discrete 0-truncation -/

section Discrete

variable {A : Type u}

/-- A discrete category has no residual gauge. -/
theorem discrete_not_gaugePresent :
    ¬ GaugePresent (Discrete A) := by
  rintro ⟨X, g, hg⟩
  exact hg (Subsingleton.elim g (𝟙 X))

/-- Component ambiguity of a discrete category is ordinary inequality of
two underlying values. -/
theorem discrete_componentAmbiguous_iff :
    ComponentAmbiguous (Discrete A) ↔
      ∃ x y : A, x ≠ y := by
  constructor
  · rintro ⟨X, Y, hEmpty⟩
    refine ⟨X.as, Y.as, ?_⟩
    intro h
    exact hEmpty.false (Discrete.eqToHom h)
  · rintro ⟨x, y, hxy⟩
    refine ⟨Discrete.mk x, Discrete.mk y, ⟨fun f => ?_⟩⟩
    exact hxy (Discrete.eq_of_hom f)

/-- Generic discrete 0-truncation: coherent forcedness reduces exactly to a
unique ordinary value. -/
theorem discrete_coherentlyContractible_iff_unique :
    CoherentlyContractible (Discrete A) ↔
      Nonempty (Unique A) := by
  rw [coherentlyContractible_iff_oneComponent_and_trivialIsotropy]
  constructor
  · rintro ⟨⟨hDisc, hhom⟩, _⟩
    have hsub : Subsingleton A := by
      constructor
      intro x y
      exact Discrete.eq_of_hom (hhom (Discrete.mk x) (Discrete.mk y)).some
    letI : Subsingleton A := hsub
    exact ⟨uniqueOfSubsingleton hDisc.some.as⟩
  · rintro ⟨hUnique⟩
    refine ⟨⟨⟨Discrete.mk hUnique.default⟩, fun X Y => ?_⟩, ?_⟩
    · exact ⟨Discrete.eqToHom <|
        (hUnique.uniq X.as).trans (hUnique.uniq Y.as).symm⟩
    · intro X g
      exact Subsingleton.elim g (𝟙 X)

end Discrete

end VerificationKernel.Mechanics.Groupoid

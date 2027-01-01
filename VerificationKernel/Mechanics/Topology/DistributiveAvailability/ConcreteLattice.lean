import VerificationKernel.Mechanics.Core.TaggedDescent
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Distributive Availability — ConcreteLattice

Concrete bounded distributive availability lattices and antisymmetrized availability states.
-/

noncomputable section

open Function Set Topology TopologicalSpace

universe uX uY uZ uL₀ uL₁ uL₂

namespace VerificationKernel.Mechanics.Topology

/-! ## Concrete bounded distributive availability lattices -/

/-- An extensional bounded distributive lattice of actual subsets of `X`.
Complement closure is intentionally absent. -/
structure ConcreteAvailabilityLattice (X : Type uX) where
  carrier : Set (Set X)
  bot_mem' : (∅ : Set X) ∈ carrier
  top_mem' : (Set.univ : Set X) ∈ carrier
  sup_mem' : ∀ {U V : Set X}, U ∈ carrier → V ∈ carrier → U ∪ V ∈ carrier
  inf_mem' : ∀ {U V : Set X}, U ∈ carrier → V ∈ carrier → U ∩ V ∈ carrier

namespace ConcreteAvailabilityLattice

variable {X : Type uX} {L M : ConcreteAvailabilityLattice X}

instance instSetLike : SetLike (ConcreteAvailabilityLattice X) (Set X) where
  coe L := L.carrier
  coe_injective L M h := by cases L; cases M; congr

instance instPartialOrder : PartialOrder (ConcreteAvailabilityLattice X) :=
  PartialOrder.lift ((↑) : ConcreteAvailabilityLattice X → Set (Set X)) SetLike.coe_injective

@[simp] theorem bot_mem (L : ConcreteAvailabilityLattice X) : (∅ : Set X) ∈ L := L.bot_mem'

@[simp] theorem top_mem (L : ConcreteAvailabilityLattice X) : (Set.univ : Set X) ∈ L := L.top_mem'

theorem sup_mem (L : ConcreteAvailabilityLattice X) {U V : Set X} (hU : U ∈ L) (hV : V ∈ L) :
    U ∪ V ∈ L :=
  L.sup_mem' hU hV

theorem inf_mem (L : ConcreteAvailabilityLattice X) {U V : Set X} (hU : U ∈ L) (hV : V ∈ L) :
    U ∩ V ∈ L :=
  L.inf_mem' hU hV

instance instBotCoe (L : ConcreteAvailabilityLattice X) : Bot L where
  bot := ⟨∅, L.bot_mem⟩

instance instTopCoe (L : ConcreteAvailabilityLattice X) : Top L where
  top := ⟨Set.univ, L.top_mem⟩

instance instSupCoe (L : ConcreteAvailabilityLattice X) : Max L where
  max U V := ⟨(U : Set X) ∪ (V : Set X), L.sup_mem U.2 V.2⟩

instance instInfCoe (L : ConcreteAvailabilityLattice X) : Min L where
  min U V := ⟨(U : Set X) ∩ (V : Set X), L.inf_mem U.2 V.2⟩

@[simp, norm_cast] theorem val_bot (L : ConcreteAvailabilityLattice X) :
    ((⊥ : L) : Set X) = ∅ := rfl

@[simp, norm_cast] theorem val_top (L : ConcreteAvailabilityLattice X) :
    ((⊤ : L) : Set X) = Set.univ := rfl

@[simp, norm_cast] theorem val_sup (L : ConcreteAvailabilityLattice X) (U V : L) :
    ((U ⊔ V : L) : Set X) = (U : Set X) ∪ (V : Set X) := rfl

@[simp, norm_cast] theorem val_inf (L : ConcreteAvailabilityLattice X) (U V : L) :
    ((U ⊓ V : L) : Set X) = (U : Set X) ∩ (V : Set X) := rfl

instance instPartialOrderCoe (L : ConcreteAvailabilityLattice X) : PartialOrder L :=
  PartialOrder.lift ((↑) : L → Set X) Subtype.coe_injective

instance instDistribLatticeCoe (L : ConcreteAvailabilityLattice X) : DistribLattice L :=
  Subtype.coe_injective.distribLattice ((↑) : L → Set X) Iff.rfl Iff.rfl (val_sup L) (val_inf L)

instance instBoundedOrderCoe (L : ConcreteAvailabilityLattice X) : BoundedOrder L :=
  BoundedOrder.lift ((↑) : L → Set X) (fun _ _ h => h) (val_top L) (val_bot L)

/-- The extensional inclusion into the powerset lattice. -/
def subtype (L : ConcreteAvailabilityLattice X) : BoundedLatticeHom L (Set X) where
  toFun U := (U : Set X)
  map_bot' := val_bot L
  map_top' := val_top L
  map_sup' := val_sup L
  map_inf' := val_inf L

@[simp] theorem subtype_apply (L : ConcreteAvailabilityLattice X) (U : L) :
    L.subtype U = (U : Set X) := rfl

theorem subtype_injective (L : ConcreteAvailabilityLattice X) : Function.Injective L.subtype :=
  Subtype.coe_injective

theorem subtype_orderReflection (L : ConcreteAvailabilityLattice X) {U V : L} :
    L.subtype U ≤ L.subtype V ↔ U ≤ V := Iff.rfl

/-- Pointwise membership in a finite meet in the concrete sublattice. -/
theorem mem_finset_inf_iff {ι : Type*} (L : ConcreteAvailabilityLattice X)
    (s : Finset ι) (f : ι → L) (x : X) :
    x ∈ ((s.inf f : L) : Set X) ↔ ∀ i ∈ s, x ∈ (f i : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih => simp [ih]

/-- Pointwise membership in a finite join in the concrete sublattice. -/
theorem mem_finset_sup_iff {ι : Type*} (L : ConcreteAvailabilityLattice X)
    (s : Finset ι) (f : ι → L) (x : X) :
    x ∈ ((s.sup f : L) : Set X) ↔ ∃ i ∈ s, x ∈ (f i : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih => simp [ih]

end ConcreteAvailabilityLattice

/-! ## The availability preorder and its antisymmetrization -/

/-- A dedicated carrier for the implication preorder selected by `L`. -/
structure AvailabilityState {X : Type uX} (L : ConcreteAvailabilityLattice X) where
  val : X

namespace AvailabilityState

variable {X : Type uX} (L : ConcreteAvailabilityLattice X)

@[ext] theorem ext {x y : AvailabilityState L} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

instance instLE : LE (AvailabilityState L) where
  le x y := ∀ U : L, x.val ∈ (U : Set X) → y.val ∈ (U : Set X)

@[simp] theorem le_iff (x y : AvailabilityState L) :
    x ≤ y ↔ ∀ U : L, x.val ∈ (U : Set X) → y.val ∈ (U : Set X) := Iff.rfl

instance instPreorder : Preorder (AvailabilityState L) where
  le := (· ≤ ·)
  le_refl _ _ := id
  le_trans _ _ _ hxy hyz U hx := hyz U (hxy U hx)

/-- The dedicated preorder carrier is still canonically equivalent to the
underlying set; the new type exists so its order cannot collide with another
order on `X`. -/
def equivCarrier : AvailabilityState L ≃ X where
  toFun := AvailabilityState.val
  invFun := AvailabilityState.mk
  left_inv _ := rfl
  right_inv _ := rfl

end AvailabilityState

/-- The realized ordered availability crystal.  Its order is Mathlib's
descended order on the antisymmetrization, not a separately hand-built
quotient order. -/
abbrev AvailabilityQuotient {X : Type uX} (L : ConcreteAvailabilityLattice X) :=
  Antisymmetrization (AvailabilityState L) (· ≤ ·)

/-- Canonical projection to the availability crystal. -/
def availabilityQuotientMap {X : Type uX} (L : ConcreteAvailabilityLattice X) :
    X → AvailabilityQuotient L :=
  fun x => toAntisymmetrization (· ≤ ·) (AvailabilityState.mk x)

/-- Membership of a quotient class in one selected availability predicate,
descended without choosing a representative. -/
def availabilityMembership {X : Type uX} (L : ConcreteAvailabilityLattice X) (U : L) :
    AvailabilityQuotient L → Prop :=
  Quotient.lift (fun x : AvailabilityState L => x.val ∈ (U : Set X))
    (fun _ _ h => propext ⟨h.1 U, h.2 U⟩)

@[simp] theorem availabilityMembership_mk {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (U : L) (x : X) :
    availabilityMembership L U (availabilityQuotientMap L x) ↔ x ∈ (U : Set X) := Iff.rfl

theorem availabilityQuotientMap_le_iff {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (x y : X) :
    availabilityQuotientMap L x ≤ availabilityQuotientMap L y ↔
      ∀ U : L, x ∈ (U : Set X) → y ∈ (U : Set X) := Iff.rfl

/-- Quotient order is exactly implication of all descended selected
memberships. -/
theorem availability_le_iff_membership {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (q r : AvailabilityQuotient L) :
    q ≤ r ↔ ∀ U : L, availabilityMembership L U q → availabilityMembership L U r := by
  induction q using Antisymmetrization.ind with
  | _ x => induction r using Antisymmetrization.ind with | _ y => rfl

/-- A selected concrete availability predicate descends to an upset of the
ordered crystal. -/
def availabilityUpperSet {X : Type uX} (L : ConcreteAvailabilityLattice X) (U : L) :
    UpperSet (AvailabilityQuotient L) where
  carrier := {q | availabilityMembership L U q}
  upper' q r hqr hq := (availability_le_iff_membership L q r).1 hqr U hq

@[simp] theorem mem_availabilityUpperSet {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (U : L) (q : AvailabilityQuotient L) :
    q ∈ availabilityUpperSet L U ↔ availabilityMembership L U q := Iff.rfl

/-- Conventional inclusion-ordered upset representation.  Mathlib's
`UpperSet` is reverse-inclusion ordered, hence the explicit order dual. -/
def availabilityRepresentation {X : Type uX} (L : ConcreteAvailabilityLattice X) :
    BoundedLatticeHom L ((UpperSet (AvailabilityQuotient L))ᵒᵈ) where
  toFun U := OrderDual.toDual (availabilityUpperSet L U)
  map_bot' := UpperSet.ext <| Set.ext fun q => by
    induction q using Antisymmetrization.ind with | _ x => exact Set.mem_empty_iff_false x.val
  map_top' := UpperSet.ext <| Set.ext fun q => by
    induction q using Antisymmetrization.ind with | _ x => exact iff_true_intro (Set.mem_univ x.val)
  map_sup' U V := UpperSet.ext <| Set.ext fun q => by
    induction q using Antisymmetrization.ind with
    | _ x => exact Set.mem_union x.val (U : Set X) (V : Set X)
  map_inf' U V := UpperSet.ext <| Set.ext fun q => by
    induction q using Antisymmetrization.ind with
    | _ x => exact Set.mem_inter_iff x.val (U : Set X) (V : Set X)

@[simp] theorem mem_availabilityRepresentation {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (U : L) (q : AvailabilityQuotient L) :
    q ∈ (OrderDual.ofDual (availabilityRepresentation L U) :
        UpperSet (AvailabilityQuotient L)) ↔
      availabilityMembership L U q := Iff.rfl

/-- Extensionality of the concrete lattice makes its quotient-upset
representation injective. -/
theorem availabilityRepresentation_injective {X : Type uX} (L : ConcreteAvailabilityLattice X) :
    Function.Injective (availabilityRepresentation L) := by
  intro U V h
  apply Subtype.ext; ext x
  simpa using congrArg (fun S => availabilityQuotientMap L x ∈
    (OrderDual.ofDual S : UpperSet (AvailabilityQuotient L))) h

/-- The representation reflects the concrete inclusion order. -/
theorem availabilityRepresentation_le_iff {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (U V : L) :
    availabilityRepresentation L U ≤ availabilityRepresentation L V ↔ U ≤ V := by
  constructor
  · intro h x hx
    exact @h (availabilityQuotientMap L x) hx
  · intro h q hq
    induction q using Antisymmetrization.ind with
    | _ x => exact h hq

end VerificationKernel.Mechanics.Topology

import VerificationKernel.Mechanics.Core.TaggedDescent
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Atoms
import Mathlib.Order.BooleanSubalgebra
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff

/-!
# Boolean Guard Stone — GuardQuotientAndPowerset

Concrete Boolean guard quotient, representative-free finite class cells,
and the finite powerset presentation.
-/

noncomputable section

open Function Set Topology TopologicalSpace

universe uX uY uZ uB₀ uB₁ uB₂

namespace VerificationKernel.Mechanics.Topology

/-! ## Concrete Boolean guard quotient -/

/-- An extensional Boolean algebra of actual subsets of `X`. -/
abbrev ConcreteGuardAlgebra (X : Type uX) :=
  BooleanSubalgebra (Set X)

/-- Equality of complete guard-membership profiles. -/
def GuardRel {X : Type uX} (B : ConcreteGuardAlgebra X) (x y : X) : Prop :=
  ∀ U : B, x ∈ (U : Set X) ↔ y ∈ (U : Set X)

theorem guardRel_refl {X : Type uX} (B : ConcreteGuardAlgebra X) (x : X) :
    GuardRel B x x :=
  fun _ => Iff.rfl

theorem guardRel_symm {X : Type uX} (B : ConcreteGuardAlgebra X) {x y : X} :
    GuardRel B x y → GuardRel B y x :=
  fun h U => (h U).symm

theorem guardRel_trans {X : Type uX} (B : ConcreteGuardAlgebra X) {x y z : X} :
    GuardRel B x y → GuardRel B y z → GuardRel B x z :=
  fun hxy hyz U => (hxy U).trans (hyz U)

/-- The effective setoid cut out by the complete guard profile. -/
def guardSetoid {X : Type uX} (B : ConcreteGuardAlgebra X) : Setoid X where
  r := GuardRel B
  iseqv := ⟨guardRel_refl B, guardRel_symm B, guardRel_trans B⟩

/-- The realized guard quotient. -/
abbrev GuardQuotient {X : Type uX} (B : ConcreteGuardAlgebra X) :=
  Quotient (guardSetoid B)

/-- Canonical projection to the guard quotient. -/
def guardQuotientMap {X : Type uX} (B : ConcreteGuardAlgebra X) : X → GuardQuotient B :=
  Quotient.mk (guardSetoid B)

/-- Membership of a quotient class in a guard, descended without choosing a
representative. -/
def quotientMembership {X : Type uX} (B : ConcreteGuardAlgebra X) (U : B) :
    GuardQuotient B → Prop :=
  Quotient.lift (fun x => x ∈ (U : Set X)) (fun _ _ h => propext (h U))

@[simp] theorem quotientMembership_mk {X : Type uX} (B : ConcreteGuardAlgebra X)
    (U : B) (x : X) :
    quotientMembership B U (guardQuotientMap B x) ↔ x ∈ (U : Set X) := Iff.rfl

/-- Every concrete guard descends to the set of quotient classes on which it
holds. -/
def guardRepresentation {X : Type uX} (B : ConcreteGuardAlgebra X) :
    BoundedLatticeHom B (Set (GuardQuotient B)) where
  toFun U := {q | quotientMembership B U q}
  map_bot' := Set.ext fun q => by induction q using Quotient.inductionOn with | _ x => simp [quotientMembership]
  map_top' := Set.ext fun q => by induction q using Quotient.inductionOn with | _ x => simp [quotientMembership]
  map_sup' U V := Set.ext fun q => by induction q using Quotient.inductionOn with | _ x => simp [quotientMembership]
  map_inf' U V := Set.ext fun q => by induction q using Quotient.inductionOn with | _ x => simp [quotientMembership]

@[simp] theorem mem_guardRepresentation {X : Type uX} (B : ConcreteGuardAlgebra X)
    (U : B) (q : GuardQuotient B) :
    q ∈ guardRepresentation B U ↔ quotientMembership B U q := Iff.rfl

/-- Extensionality of the concrete algebra makes the canonical guard
representation injective. -/
theorem guardRepresentation_injective {X : Type uX} (B : ConcreteGuardAlgebra X) :
    Function.Injective (guardRepresentation B) :=
  fun _ _ h => Subtype.ext <| Set.ext fun x => Set.ext_iff.mp h (guardQuotientMap B x)

/-- Every concrete guard is saturated for guard equivalence. -/
theorem guard_saturated {X : Type uX} (B : ConcreteGuardAlgebra X) (U : B) :
    VerificationKernel.Mechanics.Core.DeterministicSystem.Saturated (guardSetoid B) (fun x => x ∈ (U : Set X)) :=
  fun _ _ hxy hx => (hxy U).1 hx

/-- The F1 saturation theorem, specialized to a guard: quotient image pulls
back to exactly the original guard. -/
theorem guard_quotient_image_pullback {X : Type uX} (B : ConcreteGuardAlgebra X)
    (U : B) (x : X) :
    x ∈ (U : Set X) ↔
      ∃ y : X, y ∈ (U : Set X) ∧ guardQuotientMap B y = guardQuotientMap B x :=
  (VerificationKernel.Mechanics.Core.DeterministicSystem.saturated_iff_quotient_image_pullback
      (guardSetoid B) (fun x => x ∈ (U : Set X))).1 (guard_saturated B U) x

/-! ## Representative-free finite class cells -/

/-- Membership in a finite meet of concrete guard elements. -/
theorem mem_finset_inf_guard {X : Type uX} (B : ConcreteGuardAlgebra X)
    {ι : Type*} (s : Finset ι) (f : ι → B) (x : X) :
    x ∈ ((s.inf f : B) : Set X) ↔ ∀ i ∈ s, x ∈ ((f i : B) : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ s _ ih => simp [ih]

/-- The canonical class cell attached to a quotient class.  Its finite meet
uses only the quotient's descended membership profile, never a selected
carrier representative. -/
noncomputable def classCell {X : Type uX} (B : ConcreteGuardAlgebra X) [Finite B]
    (q : GuardQuotient B) : B := by
  classical
  letI : Fintype B := Fintype.ofFinite B
  exact Finset.univ.inf fun U : B => if quotientMembership B U q then U else Uᶜ

theorem mem_classCell_iff {X : Type uX} (B : ConcreteGuardAlgebra X) [Finite B]
    (q : GuardQuotient B) (x : X) :
    x ∈ (classCell B q : Set X) ↔ guardQuotientMap B x = q := by
  classical
  letI : Fintype B := Fintype.ofFinite B
  induction q using Quotient.inductionOn with
  | _ y =>
    change x ∈ (((Finset.univ.inf fun U : B => if y ∈ (U : Set X) then U else Uᶜ) : B) : Set X) ↔ _
    rw [mem_finset_inf_guard]
    simp only [Finset.mem_univ, true_implies]
    constructor
    · intro hx
      refine Quotient.sound fun U => ?_
      have hU := hx U
      by_cases hy : y ∈ (U : Set X) <;> simp [hy] at hU ⊢ <;> exact hU
    · intro hEq U
      have hRel := Quotient.exact hEq U
      by_cases hy : y ∈ (U : Set X) <;> simp [hy, hRel]

theorem classCell_nonempty {X : Type uX} (B : ConcreteGuardAlgebra X) [Finite B]
    (q : GuardQuotient B) :
    ((classCell B q : Set X)).Nonempty := by
  classical
  induction q using Quotient.inductionOn with
  | _ x => exact ⟨x, (mem_classCell_iff B _ x).2 rfl⟩

theorem classCell_ne_bot {X : Type uX} (B : ConcreteGuardAlgebra X) [Finite B]
    (q : GuardQuotient B) :
    classCell B q ≠ ⊥ := by
  intro hEq
  obtain ⟨x, hx⟩ := classCell_nonempty B q
  have : x ∈ ((⊥ : B) : Set X) := hEq ▸ hx
  simp at this

/-- Canonical cells are precisely minimal nonempty guard elements. -/
theorem classCell_isAtom {X : Type uX} (B : ConcreteGuardAlgebra X) [Finite B]
    (q : GuardQuotient B) :
    IsAtom (classCell B q) := by
  classical
  rw [isAtom_iff_le_of_ge]
  refine ⟨classCell_ne_bot B q, fun V hV hVle x hx => ?_⟩
  have hNe : ((V : B) : Set X).Nonempty := by
    by_contra hE; exact hV (Subtype.ext (not_nonempty_iff_eq_empty.mp hE))
  obtain ⟨y, hy⟩ := hNe
  have hRel : GuardRel B x y :=
    Quotient.exact (((mem_classCell_iff B q x).1 hx).trans ((mem_classCell_iff B q y).1 (hVle hy)).symm)
  exact (hRel V).2 hy

/-- Every atom is one canonical class cell.  Extracting a point from the
nonempty concrete atom is the explicitly classical step. -/
theorem atom_eq_classCell {X : Type uX} (B : ConcreteGuardAlgebra X) [Finite B]
    (A : B) (hA : IsAtom A) :
    ∃ q : GuardQuotient B, A = classCell B q := by
  classical
  have hNe : ((A : B) : Set X).Nonempty := by
    by_contra hE; exact hA.ne_bot (Subtype.ext (not_nonempty_iff_eq_empty.mp hE))
  obtain ⟨x, hx⟩ := hNe
  refine ⟨guardQuotientMap B x, le_antisymm ?_ ?_⟩
  · intro y hy
    refine (mem_classCell_iff B (guardQuotientMap B x) y).2 (Quotient.sound fun U => ?_)
    rcases hA.le_iff.mp (inf_le_left (a := A) (b := U)) with hbot | hall
    · have hd : Disjoint A U := disjoint_iff.mpr hbot
      exact ⟨fun hyU => (hd.le_bot ⟨hy, hyU⟩).elim, fun hxU => (hd.le_bot ⟨hx, hxU⟩).elim⟩
    · have hle : A ≤ U := inf_eq_left.mp hall
      exact ⟨fun _ => hle hx, fun _ => hle hy⟩
  · intro y hy
    exact (Quotient.exact ((mem_classCell_iff B _ y).1 hy) A).2 hx

/-- Quotient classes and nonempty Boolean atoms are canonically in bijection
in the finite case.  The forward map is representative free; the inverse is
packaged classically from atom realization. -/
noncomputable def guardQuotientAtomEquiv {X : Type uX} (B : ConcreteGuardAlgebra X) [Finite B] :
    GuardQuotient B ≃ {A : B // IsAtom A} := by
  classical
  refine Equiv.ofBijective (fun q => ⟨classCell B q, classCell_isAtom B q⟩) ⟨?_, ?_⟩
  · intro q r h
    have hCell : classCell B q = classCell B r := congrArg Subtype.val h
    obtain ⟨x, hx⟩ := classCell_nonempty B q
    have hxR : x ∈ (classCell B r : Set X) := hCell ▸ hx
    exact ((mem_classCell_iff B q x).1 hx).symm.trans ((mem_classCell_iff B r x).1 hxR)
  · rintro ⟨A, hA⟩
    obtain ⟨q, hq⟩ := atom_eq_classCell B A hA
    exact ⟨q, Subtype.ext hq.symm⟩

/-! ## Finiteness and the finite powerset presentation -/

/-- A quotient class is determined by its Boolean membership profile. -/
def guardProfile {X : Type uX} (B : ConcreteGuardAlgebra X) : GuardQuotient B → (B → Prop) :=
  fun q U => quotientMembership B U q

theorem guardProfile_injective {X : Type uX} (B : ConcreteGuardAlgebra X) :
    Function.Injective (guardProfile B) := by
  intro q r h
  induction q using Quotient.inductionOn with
  | _ x => induction r using Quotient.inductionOn with
    | _ y => exact Quotient.sound fun U => propext_iff.mp (congrFun h U)

/-- Exact one-carrier finiteness classification. -/
theorem finite_guardAlgebra_iff_guardQuotient {X : Type uX} (B : ConcreteGuardAlgebra X) :
    Finite B ↔ Finite (GuardQuotient B) := by
  classical
  exact ⟨fun _ => Finite.of_injective (guardProfile B) (guardProfile_injective B),
         fun _ => Finite.of_injective (guardRepresentation B) (guardRepresentation_injective B)⟩

/-- Classical finite inverse presentation: every subset of quotient classes
is a finite union of canonical class cells. -/
noncomputable def guardOfQuotientSet {X : Type uX} (B : ConcreteGuardAlgebra X) [Finite B]
    (S : Set (GuardQuotient B)) : B := by
  classical
  letI : Fintype B := Fintype.ofFinite B
  letI : Finite (GuardQuotient B) := (finite_guardAlgebra_iff_guardQuotient B).1 inferInstance
  letI : Fintype (GuardQuotient B) := Fintype.ofFinite _
  exact Finset.univ.sup fun q => if q ∈ S then classCell B q else ⊥

/-- Membership in a finite join of concrete guard elements. -/
theorem mem_finset_sup_guard {X : Type uX} (B : ConcreteGuardAlgebra X)
    {ι : Type*} (s : Finset ι) (f : ι → B) (x : X) :
    x ∈ ((s.sup f : B) : Set X) ↔ ∃ i ∈ s, x ∈ ((f i : B) : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ s _ ih => simp [ih]

theorem guardRepresentation_guardOfQuotientSet {X : Type uX} (B : ConcreteGuardAlgebra X)
    [Finite B] (S : Set (GuardQuotient B)) :
    guardRepresentation B (guardOfQuotientSet B S) = S := by
  classical
  letI : Fintype B := Fintype.ofFinite B
  letI : Finite (GuardQuotient B) := (finite_guardAlgebra_iff_guardQuotient B).1 inferInstance
  letI : Fintype (GuardQuotient B) := Fintype.ofFinite _
  ext q
  induction q using Quotient.inductionOn with
  | _ x =>
    change x ∈ ((guardOfQuotientSet B S : B) : Set X) ↔ guardQuotientMap B x ∈ S
    unfold guardOfQuotientSet
    rw [mem_finset_sup_guard]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      by_cases hqS : q ∈ S
      · rw [if_pos hqS] at hq
        exact (mem_classCell_iff B q x).1 hq ▸ hqS
      · simp [hqS] at hq
    · intro hxS
      exact ⟨guardQuotientMap B x, by simp [hxS, mem_classCell_iff]⟩

/-- The finite concrete guard algebra is exactly the full powerset algebra of
its realized quotient. -/
noncomputable def finiteGuardPowersetEquiv {X : Type uX} (B : ConcreteGuardAlgebra X) [Finite B] :
    B ≃ Set (GuardQuotient B) :=
  Equiv.ofBijective (guardRepresentation B)
    ⟨guardRepresentation_injective B,
     fun S => ⟨guardOfQuotientSet B S, guardRepresentation_guardOfQuotientSet B S⟩⟩

end VerificationKernel.Mechanics.Topology

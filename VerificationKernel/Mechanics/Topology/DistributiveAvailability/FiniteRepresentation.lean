import VerificationKernel.Mechanics.Topology.DistributiveAvailability.ConcreteLattice

/-!
# Distributive Availability — FiniteRepresentation

Finite semantic equivalence and all-upset representation for availability lattices.
-/

noncomputable section

open Function Set Topology TopologicalSpace

universe uX uY uZ uL₀ uL₁ uL₂

namespace VerificationKernel.Mechanics.Topology

/-! ## Finite semantic equivalence and all-upset representation -/

/-- Boolean-valued complete membership profile of one quotient class. -/
noncomputable def availabilityProfile {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (q : AvailabilityQuotient L) : L → Bool := by
  classical
  exact fun U => if availabilityMembership L U q then true else false

@[simp] theorem availabilityProfile_true_iff {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (q : AvailabilityQuotient L) (U : L) :
    availabilityProfile L q U = true ↔ availabilityMembership L U q := by
  classical
  simp [availabilityProfile]

theorem availabilityProfile_injective {X : Type uX} (L : ConcreteAvailabilityLattice X) :
    Function.Injective (availabilityProfile L) := by
  intro q r h
  apply le_antisymm <;> rw [availability_le_iff_membership] <;> intro U hU
  · exact (availabilityProfile_true_iff L r U).1 (h ▸ (availabilityProfile_true_iff L q U).2 hU)
  · exact (availabilityProfile_true_iff L q U).1 (h.symm ▸ (availabilityProfile_true_iff L r U).2 hU)

theorem finite_availabilityQuotient_of_finite_lattice {X : Type uX}
    (L : ConcreteAvailabilityLattice X) [Finite L] :
    Finite (AvailabilityQuotient L) :=
  Finite.of_injective (availabilityProfile L) (availabilityProfile_injective L)

theorem finite_lattice_of_finite_availabilityQuotient {X : Type uX}
    (L : ConcreteAvailabilityLattice X) [Finite (AvailabilityQuotient L)] :
    Finite L :=
  Finite.of_injective
    (fun U : L => ((availabilityUpperSet L U : UpperSet (AvailabilityQuotient L)) :
      Set (AvailabilityQuotient L)))
    (fun _ _ h => availabilityRepresentation_injective L (UpperSet.ext h))

/-- Semantic finiteness is exactly finiteness of the realized ordered
availability crystal. -/
theorem finite_lattice_iff_finite_availabilityQuotient {X : Type uX}
    (L : ConcreteAvailabilityLattice X) :
    Finite L ↔ Finite (AvailabilityQuotient L) :=
  ⟨fun _ => finite_availabilityQuotient_of_finite_lattice L,
   fun _ => finite_lattice_of_finite_availabilityQuotient L⟩

/-- Finite meet of every selected predicate containing `q`.  Its realized
upset is the principal upset `Ici q`. -/
noncomputable def principalAvailability {X : Type uX} (L : ConcreteAvailabilityLattice X)
    [Finite L] (q : AvailabilityQuotient L) : L := by
  classical
  letI := Fintype.ofFinite L
  exact Finset.univ.inf (fun U : L => if availabilityMembership L U q then U else ⊤)

theorem mem_principalAvailability_iff {X : Type uX} (L : ConcreteAvailabilityLattice X)
    [Finite L] (q r : AvailabilityQuotient L) :
    availabilityMembership L (principalAvailability L q) r ↔ q ≤ r := by
  classical
  letI := Fintype.ofFinite L
  induction r using Antisymmetrization.ind with
  | _ x =>
    rw [availability_le_iff_membership]
    change x.val ∈ ((Finset.univ.inf
      (fun U : L => if availabilityMembership L U q then U else ⊤) : L) : Set X) ↔
      ∀ U : L, availabilityMembership L U q → x.val ∈ (U : Set X)
    rw [ConcreteAvailabilityLattice.mem_finset_inf_iff]
    simp only [Finset.mem_univ, true_implies]
    refine ⟨fun h U hq => by simpa [hq] using h U, fun h U => ?_⟩
    by_cases hq : availabilityMembership L U q <;> simp [hq]
    exact h U hq

/-- Finite join of the principal upsets indexed by a conventional upset. -/
noncomputable def availabilityOfUpperSet {X : Type uX} (L : ConcreteAvailabilityLattice X)
    [Finite L] (S : (UpperSet (AvailabilityQuotient L))ᵒᵈ) : L := by
  classical
  letI := finite_availabilityQuotient_of_finite_lattice L
  letI := Fintype.ofFinite (AvailabilityQuotient L)
  exact Finset.univ.sup (fun q : AvailabilityQuotient L =>
    if q ∈ (OrderDual.ofDual S : UpperSet (AvailabilityQuotient L))
    then principalAvailability L q else ⊥)

theorem mem_availabilityOfUpperSet_iff {X : Type uX} (L : ConcreteAvailabilityLattice X)
    [Finite L] (S : (UpperSet (AvailabilityQuotient L))ᵒᵈ) (q : AvailabilityQuotient L) :
    availabilityMembership L (availabilityOfUpperSet L S) q ↔
      q ∈ (OrderDual.ofDual S : UpperSet (AvailabilityQuotient L)) := by
  classical
  letI := finite_availabilityQuotient_of_finite_lattice L
  letI := Fintype.ofFinite (AvailabilityQuotient L)
  let U : UpperSet (AvailabilityQuotient L) := OrderDual.ofDual S
  induction q using Antisymmetrization.ind with
  | _ x =>
    change x.val ∈ ((Finset.univ.sup
      (fun r : AvailabilityQuotient L => if r ∈ U then principalAvailability L r else ⊥) : L) : Set X) ↔ _
    rw [ConcreteAvailabilityLattice.mem_finset_sup_iff]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr⟩
      by_cases hS : r ∈ U
      · rw [if_pos hS] at hr
        exact U.upper ((mem_principalAvailability_iff L r _).1 hr) hS
      · simp [hS] at hr
    · intro hq
      refine ⟨availabilityQuotientMap L x.val, ?_⟩
      have hq' : availabilityQuotientMap L x.val ∈ U := hq
      rw [if_pos hq']
      exact (mem_principalAvailability_iff L _ (availabilityQuotientMap L x.val)).2 le_rfl

theorem availabilityRepresentation_surjective {X : Type uX} (L : ConcreteAvailabilityLattice X)
    [Finite L] :
    Function.Surjective (availabilityRepresentation L) :=
  fun S => ⟨availabilityOfUpperSet L S, UpperSet.ext <| Set.ext (mem_availabilityOfUpperSet_iff L S)⟩

/-- Under semantic finiteness, the concrete availability lattice is exactly
the conventional inclusion-ordered lattice of upsets of its realized ordered
crystal. -/
noncomputable def finiteAvailabilityOrderIso {X : Type uX} (L : ConcreteAvailabilityLattice X)
    [Finite L] :
    L ≃o (UpperSet (AvailabilityQuotient L))ᵒᵈ :=
  OrderIso.ofSurjective
    { toFun := availabilityRepresentation L
      inj' := availabilityRepresentation_injective L
      map_rel_iff' := fun {U V} => availabilityRepresentation_le_iff L U V }
    (availabilityRepresentation_surjective L)

@[simp] theorem finiteAvailabilityOrderIso_apply {X : Type uX} (L : ConcreteAvailabilityLattice X)
    [Finite L] (U : L) :
    finiteAvailabilityOrderIso L U = availabilityRepresentation L U :=
  OrderIso.ofSurjective_apply _ _ _

end VerificationKernel.Mechanics.Topology

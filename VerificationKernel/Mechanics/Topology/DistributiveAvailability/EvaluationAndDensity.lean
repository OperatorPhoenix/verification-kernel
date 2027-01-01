import VerificationKernel.Mechanics.Topology.DistributiveAvailability.PatchTopologyProperties

/-!
# Distributive Availability — EvaluationAndDensity

Concrete positive evaluation, quotient spectrum embedding, signed cells, and density.
-/

noncomputable section

open Function Set Topology TopologicalSpace

universe uX uY uZ uL₀ uL₁ uL₂

namespace VerificationKernel.Mechanics.Topology

/-! ## Concrete evaluation, signed cells, and density -/

/-- Concrete membership evaluation into the selected prime-filter spectrum. -/
noncomputable def positiveEvaluation {X : Type uX} (L : ConcreteAvailabilityLattice X) (x : X) :
    PositiveSpectrum L := by
  classical
  exact ⟨{
    toFun := fun U => if x ∈ (U : Set X) then true else false
    map_bot' := by simp
    map_top' := by simp
    map_sup' := fun U V => by by_cases hU : x ∈ (U : Set X) <;> by_cases hV : x ∈ (V : Set X) <;> simp [hU, hV]
    map_inf' := fun U V => by by_cases hU : x ∈ (U : Set X) <;> by_cases hV : x ∈ (V : Set X) <;> simp [hU, hV] }⟩

@[simp] theorem positiveEvaluation_true_iff {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (x : X) (U : L) :
    positiveEvaluation L x U = true ↔ x ∈ (U : Set X) := by
  classical
  change (if x ∈ (U : Set X) then true else false) = true ↔ x ∈ (U : Set X)
  simp

@[simp] theorem positiveEvaluation_false_iff {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (x : X) (U : L) :
    positiveEvaluation L x U = false ↔ x ∉ (U : Set X) := by
  classical
  change (if x ∈ (U : Set X) then true else false) = false ↔ x ∉ (U : Set X)
  simp

/-- Evaluation order is exactly the selected availability implication
preorder. -/
theorem positiveEvaluation_le_iff {X : Type uX} (L : ConcreteAvailabilityLattice X) (x y : X) :
    positiveEvaluation L x ≤ positiveEvaluation L y ↔
      availabilityQuotientMap L x ≤ availabilityQuotientMap L y := by
  rw [availabilityQuotientMap_le_iff]
  exact ⟨fun h U hx => (positiveEvaluation_true_iff L y U).1 (h U ((positiveEvaluation_true_iff L x U).2 hx)),
         fun h U hx => (positiveEvaluation_true_iff L y U).2 (h U ((positiveEvaluation_true_iff L x U).1 hx))⟩

/-- Equality of concrete evaluations is exactly the symmetric kernel of the
availability preorder. -/
theorem positiveEvaluation_eq_iff {X : Type uX} (L : ConcreteAvailabilityLattice X) (x y : X) :
    positiveEvaluation L x = positiveEvaluation L y ↔
      availabilityQuotientMap L x = availabilityQuotientMap L y :=
  ⟨fun h => le_antisymm ((positiveEvaluation_le_iff L x y).1 h.le)
      ((positiveEvaluation_le_iff L y x).1 h.symm.le),
   fun h => le_antisymm ((positiveEvaluation_le_iff L x y).2 h.le)
      ((positiveEvaluation_le_iff L y x).2 h.symm.le)⟩

/-- The realized ordered crystal embeds into the selected positive spectrum
without choosing quotient representatives. -/
def availabilityQuotientSpectrumEmbedding {X : Type uX} (L : ConcreteAvailabilityLattice X) :
    AvailabilityQuotient L ↪o PositiveSpectrum L where
  toFun := Quotient.lift (fun x : AvailabilityState L => positiveEvaluation L x.val)
    (fun x y h => (positiveEvaluation_eq_iff L x.val y.val).2 (Quotient.sound h))
  inj' := fun q r h => by
    induction q using Antisymmetrization.ind with
    | _ x => induction r using Antisymmetrization.ind with
      | _ y => exact (positiveEvaluation_eq_iff L x.val y.val).1 h
  map_rel_iff' := by
    intro q r
    induction q using Antisymmetrization.ind with
    | _ x => induction r using Antisymmetrization.ind with
      | _ y => exact positiveEvaluation_le_iff L x.val y.val

@[simp] theorem availabilityQuotientSpectrumEmbedding_mk {X : Type uX}
    (L : ConcreteAvailabilityLattice X) (x : X) :
    availabilityQuotientSpectrumEmbedding L (availabilityQuotientMap L x) =
      positiveEvaluation L x := rfl

def spectralEvaluation {X : Type uX} (L : ConcreteAvailabilityLattice X) (x : X) :
    SpectralView L :=
  ⟨positiveEvaluation L x⟩

def patchEvaluation {X : Type uX} (L : ConcreteAvailabilityLattice X) (x : X) :
    PatchView L :=
  ⟨positiveEvaluation L x⟩

/-- The concrete finite signed cell selected by positive and negative
coordinates. -/
def signedCell {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (positive negative : Finset L) : Set X :=
  (((positive.inf id : L) : Set X) \ ((negative.sup id : L) : Set X))

theorem patchEvaluation_mem_cylinder_iff {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (x : X) (positive negative : Finset L) :
    patchEvaluation L x ∈ patchCylinder positive negative ↔
      x ∈ signedCell L positive negative := by
  classical
  simp [patchEvaluation, patchCylinder, signedCell,
    ConcreteAvailabilityLattice.mem_finset_inf_iff,
    ConcreteAvailabilityLattice.mem_finset_sup_iff]

/-- A formal point satisfying a finite signed cylinder forces the
corresponding concrete set difference to be nonempty.  The proof uses
concrete order reflection: otherwise the positive meet would lie below the
negative join, contradicting the point's true/false values. -/
theorem signedCell_nonempty_of_patchPoint {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (p : PatchView L) (positive negative : Finset L)
    (hp : p ∈ patchCylinder positive negative) :
    (signedCell L positive negative).Nonempty := by
  classical
  have posTrue : p.point (positive.inf id) = true :=
    (PositiveSpectrum.map_finset_inf_true_iff p.point positive id).2 hp.1
  have negFalse : p.point (negative.sup id) = false :=
    (PositiveSpectrum.map_finset_sup_false_iff p.point negative id).2 hp.2
  by_contra hEmpty
  have hSub : (positive.inf id : L) ≤ negative.sup id :=
    fun x hx => by by_contra hneg; exact hEmpty ⟨x, hx, hneg⟩
  have := p.point.true_mono hSub posTrue
  simp_all

/-- Every nonempty finite signed formal cylinder contains a realized
evaluation point. -/
theorem patchCylinder_realized {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (positive negative : Finset L)
    (nonempty : (patchCylinder positive negative : Set (PatchView L)).Nonempty) :
    ∃ x : X, patchEvaluation L x ∈ patchCylinder positive negative :=
  let ⟨_, hp⟩ := nonempty
  let ⟨x, hx⟩ := signedCell_nonempty_of_patchPoint L _ positive negative hp
  ⟨x, (patchEvaluation_mem_cylinder_iff L x positive negative).2 hx⟩

/-- Realized evaluation is dense in the finite-signed patch topology. -/
theorem patchEvaluation_dense {X : Type uX} (L : ConcreteAvailabilityLattice X) :
    Dense (Set.range (patchEvaluation L)) := by
  rw [patchCylinder_isBasis.dense_iff]
  rintro _ ⟨⟨positive, negative⟩, rfl⟩ nonempty
  obtain ⟨x, hx⟩ := patchCylinder_realized L positive negative nonempty
  exact ⟨patchEvaluation L x, hx, x, rfl⟩

/-- Realized evaluation is dense in the selected positive topology. -/
theorem spectralEvaluation_dense {X : Type uX} (L : ConcreteAvailabilityLattice X) :
    Dense (Set.range (spectralEvaluation L)) := by
  rw [spectralBasic_isBasis.dense_iff]
  rintro _ ⟨U, rfl⟩ ⟨p, hp⟩
  obtain ⟨x, hx⟩ := patchCylinder_realized L {U} ∅
    ⟨⟨p.point⟩, by simpa [patchCylinder, spectralBasic] using hp⟩
  exact ⟨spectralEvaluation L x, hx.1 U (by simp), x, rfl⟩

/-- Complete signed cell of one formal point. -/
def completeSignedCell {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (p : PositiveSpectrum L) : Set X :=
  {x | ∀ U : L, (x ∈ (U : Set X) ↔ p U = true)}

theorem mem_completeSignedCell_iff_evaluation {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (p : PositiveSpectrum L) (x : X) :
    x ∈ completeSignedCell L p ↔ positiveEvaluation L x = p :=
  ⟨fun h => PositiveSpectrum.ext fun U =>
      Bool.eq_iff_iff.2 ((positiveEvaluation_true_iff L x U).trans (h U)),
   fun h U => by rw [← positiveEvaluation_true_iff L x U, h]⟩

theorem completeSignedCell_nonempty_iff_realized {X : Type uX} (L : ConcreteAvailabilityLattice X)
    (p : PositiveSpectrum L) :
    (completeSignedCell L p).Nonempty ↔ p ∈ Set.range (positiveEvaluation L) :=
  ⟨fun ⟨x, hx⟩ => ⟨x, (mem_completeSignedCell_iff_evaluation L p x).1 hx⟩,
   fun ⟨x, h⟩ => ⟨x, (mem_completeSignedCell_iff_evaluation L p x).2 h⟩⟩

end VerificationKernel.Mechanics.Topology

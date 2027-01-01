import VerificationKernel.Mechanics.Topology.DistributiveAvailability.PositiveSpectrumViews

/-!
# Distributive Availability — PatchTopologyProperties

Patch cylinder bases, compactness, and Hausdorff separation.
-/

noncomputable section

open Function Set Topology TopologicalSpace

universe uX uY uZ uL₀ uL₁ uL₂

namespace VerificationKernel.Mechanics.Topology

def spectralPatchEquiv (L : Type uL₀) [DistribLattice L] [BoundedOrder L] :
    SpectralView L ≃ PatchView L where
  toFun p := ⟨p.point⟩
  invFun p := ⟨p.point⟩
  left_inv _ := rfl
  right_inv _ := rfl

def spectralBasic {L : Type uL₀} [DistribLattice L] [BoundedOrder L] (U : L) :
    Set (SpectralView L) :=
  {p | p.point U = true}

def patchPositiveBasic {L : Type uL₀} [DistribLattice L] [BoundedOrder L] (U : L) :
    Set (PatchView L) :=
  {p | p.point U = true}

def patchNegativeBasic {L : Type uL₀} [DistribLattice L] [BoundedOrder L] (U : L) :
    Set (PatchView L) :=
  {p | p.point U = false}

theorem patchPositiveBasic_isUpperSet {L : Type uL₀} [DistribLattice L] [BoundedOrder L] (U : L) :
    IsUpperSet (patchPositiveBasic U) := fun _ _ hpq hp => hpq U hp

/-- A finite signed cylinder: all coordinates in `positive` are true and all
coordinates in `negative` are false. -/
def patchCylinder {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    (positive negative : Finset L) : Set (PatchView L) :=
  {p | (∀ U ∈ positive, p.point U = true) ∧ ∀ V ∈ negative, p.point V = false}

@[simp] theorem patchCylinder_empty {L : Type uL₀} [DistribLattice L] [BoundedOrder L] :
    patchCylinder (∅ : Finset L) ∅ = Set.univ := by ext p; simp [patchCylinder]

theorem patchCylinder_inter {L : Type uL₀} [DistribLattice L] [BoundedOrder L] [DecidableEq L]
    (P₁ N₁ P₂ N₂ : Finset L) :
    patchCylinder (P₁ ∪ P₂) (N₁ ∪ N₂) = patchCylinder P₁ N₁ ∩ patchCylinder P₂ N₂ := by
  ext p
  simp only [patchCylinder, Set.mem_setOf_eq, Set.mem_inter_iff, Finset.mem_union, or_imp,
    forall_and]
  tauto

@[simp] theorem patchPositiveBasic_eq_cylinder {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    (U : L) :
    patchPositiveBasic U = patchCylinder {U} ∅ := by
  ext p; simp [patchPositiveBasic, patchCylinder]

@[simp] theorem patchNegativeBasic_eq_cylinder {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    (U : L) :
    patchNegativeBasic U = patchCylinder ∅ {U} := by
  ext p; simp [patchNegativeBasic, patchCylinder]

@[simp] theorem patchPositiveBasic_compl {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    (U : L) :
    (patchPositiveBasic U)ᶜ = patchNegativeBasic U := by
  ext p; cases h : p.point U <;> simp [patchPositiveBasic, patchNegativeBasic, h]

@[reducible] def selectedSpectralTopology (L : Type uL₀) [DistribLattice L] [BoundedOrder L] :
    TopologicalSpace (SpectralView L) :=
  TopologicalSpace.generateFrom (Set.range spectralBasic)

instance spectralViewTopologicalSpace (L : Type uL₀) [DistribLattice L] [BoundedOrder L] :
    TopologicalSpace (SpectralView L) :=
  selectedSpectralTopology L

@[reducible] def selectedPatchTopology (L : Type uL₀) [DistribLattice L] [BoundedOrder L] :
    TopologicalSpace (PatchView L) :=
  TopologicalSpace.generateFrom
    (Set.range (fun pair : Finset L × Finset L => patchCylinder pair.1 pair.2))

instance patchViewTopologicalSpace (L : Type uL₀) [DistribLattice L] [BoundedOrder L] :
    TopologicalSpace (PatchView L) :=
  selectedPatchTopology L

theorem spectralBasic_isOpen {L : Type uL₀} [DistribLattice L] [BoundedOrder L] (U : L) :
    IsOpen (spectralBasic U) :=
  TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_range_self U)

theorem spectralBasic_isUpperSet {L : Type uL₀} [DistribLattice L] [BoundedOrder L] (U : L) :
    IsUpperSet (spectralBasic U) := fun _ _ hpq hp => hpq U hp

theorem patchCylinder_isOpen {L : Type uL₀} [DistribLattice L] [BoundedOrder L]
    (positive negative : Finset L) :
    IsOpen (patchCylinder positive negative) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨(positive, negative), rfl⟩

theorem patchPositiveBasic_isOpen {L : Type uL₀} [DistribLattice L] [BoundedOrder L] (U : L) :
    IsOpen (patchPositiveBasic U) := by
  rw [patchPositiveBasic_eq_cylinder]; exact patchCylinder_isOpen {U} ∅

theorem patchNegativeBasic_isOpen {L : Type uL₀} [DistribLattice L] [BoundedOrder L] (U : L) :
    IsOpen (patchNegativeBasic U) := by
  rw [patchNegativeBasic_eq_cylinder]; exact patchCylinder_isOpen ∅ {U}

theorem patchPositiveBasic_isClopen {L : Type uL₀} [DistribLattice L] [BoundedOrder L] (U : L) :
    IsClopen (patchPositiveBasic U) :=
  ⟨by rw [← isOpen_compl_iff, patchPositiveBasic_compl]; exact patchNegativeBasic_isOpen U,
   patchPositiveBasic_isOpen U⟩

theorem spectralBasic_finiteInter {L : Type uL₀} [DistribLattice L] [BoundedOrder L] :
    FiniteInter (Set.range (spectralBasic (L := L))) := by
  refine ⟨?_, ?_⟩
  · simpa [spectralBasic] using Set.mem_range_self (f := spectralBasic (L := L)) ⊤
  · rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩
    exact ⟨U ⊓ V, by ext p; simp [spectralBasic]⟩

theorem spectralBasic_isBasis {L : Type uL₀} [DistribLattice L] [BoundedOrder L] :
    IsTopologicalBasis (Set.range (spectralBasic (L := L))) :=
  TopologicalSpace.isTopologicalBasis_of_subbasis_of_finiteInter rfl
    (spectralBasic_finiteInter (L := L))

theorem patchCylinder_finiteInter {L : Type uL₀} [DistribLattice L] [BoundedOrder L] :
    FiniteInter (Set.range (fun pair : Finset L × Finset L => patchCylinder pair.1 pair.2)) := by
  refine ⟨⟨(∅, ∅), patchCylinder_empty⟩, ?_⟩
  rintro _ ⟨⟨P₁, N₁⟩, rfl⟩ _ ⟨⟨P₂, N₂⟩, rfl⟩
  classical
  exact ⟨(P₁ ∪ P₂, N₁ ∪ N₂), patchCylinder_inter P₁ N₁ P₂ N₂⟩

theorem patchCylinder_isBasis {L : Type uL₀} [DistribLattice L] [BoundedOrder L] :
    IsTopologicalBasis
      (Set.range (fun pair : Finset L × Finset L => patchCylinder pair.1 pair.2)) :=
  TopologicalSpace.isTopologicalBasis_of_subbasis_of_finiteInter rfl
    (patchCylinder_finiteInter (L := L))

instance spectralViewT0 (L : Type uL₀) [DistribLattice L] [BoundedOrder L] :
    T0Space (SpectralView L) where
  t0 _ _ inseparable :=
    SpectralView.ext <| PositiveSpectrum.ext fun U =>
      Bool.eq_iff_iff.2 (inseparable_iff_forall_isOpen.1 inseparable
        (spectralBasic U) (spectralBasic_isOpen U))

instance patchViewT2 (L : Type uL₀) [DistribLattice L] [BoundedOrder L] :
    T2Space (PatchView L) where
  t2 p q hpq := by
    have ⟨U, hU⟩ : ∃ U : L, p.point U ≠ q.point U := by
      by_contra h; push Not at h; exact hpq (PatchView.ext (PositiveSpectrum.ext h))
    cases hp : p.point U <;> cases hq : q.point U
    · exact absurd (hp.trans hq.symm) hU
    · exact ⟨patchNegativeBasic U, patchPositiveBasic U, patchNegativeBasic_isOpen U,
        patchPositiveBasic_isOpen U, hp, hq, by rw [← patchPositiveBasic_compl]; exact disjoint_compl_left⟩
    · exact ⟨patchPositiveBasic U, patchNegativeBasic U, patchPositiveBasic_isOpen U,
        patchNegativeBasic_isOpen U, hp, hq, by rw [← patchPositiveBasic_compl]; exact disjoint_compl_right⟩
    · exact absurd (hp.trans hq.symm) hU

end VerificationKernel.Mechanics.Topology

import VerificationKernel.Mechanics.Topology.DistributiveAvailability.FiniteRepresentation

/-!
# Distributive Availability — PositiveSpectrumViews

Raw selected prime-filter spectrum, spectral view, and patch view.
-/

noncomputable section

open Function Set Topology TopologicalSpace

universe uX uY uZ uL₀ uL₁ uL₂

namespace VerificationKernel.Mechanics.Topology

/-! ## Raw selected prime-filter spectrum -/

/-- A proper selected prime filter, packaged as a bounded-lattice
homomorphism to `Bool`.  This definition remains meaningful for a degenerate
lattice: in that case the type is empty because bottom and top cannot both be
preserved. -/
structure PositiveSpectrum (L : Type uL₀) [DistribLattice L] [BoundedOrder L] where
  hom : BoundedLatticeHom L Bool

namespace PositiveSpectrum

variable {L : Type uL₀} [DistribLattice L] [BoundedOrder L]

instance instFunLike : FunLike (PositiveSpectrum L) L Bool where
  coe p := p.hom
  coe_injective p q h := by
    cases p; cases q; congr; exact BoundedLatticeHom.ext (congrFun h)

@[ext] theorem ext {p q : PositiveSpectrum L} (h : ∀ U : L, p U = q U) : p = q := by
  cases p; cases q; congr; exact BoundedLatticeHom.ext h

@[simp] theorem map_bot (p : PositiveSpectrum L) : p (⊥ : L) = false := p.hom.map_bot'

@[simp] theorem map_top (p : PositiveSpectrum L) : p (⊤ : L) = true := p.hom.map_top'

@[simp] theorem map_inf (p : PositiveSpectrum L) (U V : L) : p (U ⊓ V) = (p U && p V) :=
  p.hom.map_inf' U V

@[simp] theorem map_sup (p : PositiveSpectrum L) (U V : L) : p (U ⊔ V) = (p U || p V) :=
  p.hom.map_sup' U V

/-- Prime-filter inclusion, expressed pointwise only on true coordinates. -/
instance instLE : LE (PositiveSpectrum L) where
  le p q := ∀ U : L, p U = true → q U = true

@[simp] theorem le_iff (p q : PositiveSpectrum L) :
    p ≤ q ↔ ∀ U : L, p U = true → q U = true := Iff.rfl

instance instPartialOrder : PartialOrder (PositiveSpectrum L) where
  le := (· ≤ ·)
  le_refl _ _ := id
  le_trans _ _ _ hpq hqr U hp := hqr U (hpq U hp)
  le_antisymm p q hpq hqp := PositiveSpectrum.ext fun U => Bool.eq_iff_iff.2 ⟨hpq U, hqp U⟩

/-- Every bounded-lattice homomorphism is monotone for prime-filter
inclusion, proved without relying on an unexposed bundled `.monotone` field. -/
theorem true_mono (p : PositiveSpectrum L) {U V : L} (hUV : U ≤ V) (hU : p U = true) :
    p V = true := by
  have h := p.map_inf U V
  rw [inf_eq_left.2 hUV, hU] at h
  simpa using h.symm

theorem map_finset_inf_true_iff (p : PositiveSpectrum L) {ι : Type*} (s : Finset ι) (f : ι → L) :
    p (s.inf f) = true ↔ ∀ i ∈ s, p (f i) = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ih]

theorem map_finset_sup_false_iff (p : PositiveSpectrum L) {ι : Type*} (s : Finset ι) (f : ι → L) :
    p (s.sup f) = false ↔ ∀ i ∈ s, p (f i) = false := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ih]

theorem map_finset_sup_true_iff (p : PositiveSpectrum L) {ι : Type*} (s : Finset ι) (f : ι → L) :
    p (s.sup f) = true ↔ ∃ i ∈ s, p (f i) = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ih]

end PositiveSpectrum

/-- One selected positive basic on the raw spectrum. -/
def positiveBasic {L : Type uL₀} [DistribLattice L] [BoundedOrder L] (U : L) :
    Set (PositiveSpectrum L) :=
  {p | p U = true}

@[simp] theorem positiveBasic_bot {L : Type uL₀} [DistribLattice L] [BoundedOrder L] :
    positiveBasic (⊥ : L) = ∅ := by ext p; simp [positiveBasic]

@[simp] theorem positiveBasic_top {L : Type uL₀} [DistribLattice L] [BoundedOrder L] :
    positiveBasic (⊤ : L) = Set.univ := by ext p; simp [positiveBasic]

@[simp] theorem positiveBasic_inf {L : Type uL₀} [DistribLattice L] [BoundedOrder L] (U V : L) :
    positiveBasic (U ⊓ V) = positiveBasic U ∩ positiveBasic V := by ext p; simp [positiveBasic]

@[simp] theorem positiveBasic_sup {L : Type uL₀} [DistribLattice L] [BoundedOrder L] (U V : L) :
    positiveBasic (U ⊔ V) = positiveBasic U ∪ positiveBasic V := by ext p; simp [positiveBasic]

theorem positiveBasic_isUpperSet {L : Type uL₀} [DistribLattice L] [BoundedOrder L] (U : L) :
    IsUpperSet (positiveBasic U) := fun _ _ hpq hp => hpq U hp

/-! ## Deliberately distinct topology views -/

/-- The carrier equipped with the selected positive/spectral topology. -/
structure SpectralView (L : Type uL₀) [DistribLattice L] [BoundedOrder L] where
  point : PositiveSpectrum L

/-- The same formal points equipped with the finite signed/patch topology.
This wrapper is intentionally not definitionally equal to `SpectralView`. -/
structure PatchView (L : Type uL₀) [DistribLattice L] [BoundedOrder L] where
  point : PositiveSpectrum L

namespace SpectralView

variable {L : Type uL₀} [DistribLattice L] [BoundedOrder L]

@[ext] theorem ext {p q : SpectralView L} (h : p.point = q.point) : p = q := by
  cases p; cases q; simp_all

instance instPartialOrder : PartialOrder (SpectralView L) :=
  PartialOrder.lift SpectralView.point (fun _ _ h => SpectralView.ext h)

end SpectralView

namespace PatchView

variable {L : Type uL₀} [DistribLattice L] [BoundedOrder L]

@[ext] theorem ext {p q : PatchView L} (h : p.point = q.point) : p = q := by
  cases p; cases q; simp_all

instance instPartialOrder : PartialOrder (PatchView L) :=
  PartialOrder.lift PatchView.point (fun _ _ h => PatchView.ext h)

end PatchView

end VerificationKernel.Mechanics.Topology

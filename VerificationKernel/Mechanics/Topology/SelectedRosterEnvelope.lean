import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Selected-roster compact envelopes

F4 Unit 1.  A raw family of coordinates into heterogeneous compact
Hausdorff targets determines the closure of its joint evaluation range.
That closure is the terminal, hence coarsest, compact Hausdorff
representation carrying continuous extensions of the selected coordinates.

The source `X` has no topology.  This file introduces no quotient, quotient
topology, roster refinement, future-law saturation, frame, packet, grammar,
or parameter data.
-/

noncomputable section

open Function Set Topology

universe uX uI uK uL

namespace VerificationKernel.Mechanics.Topology

/-- Joint evaluation of a heterogeneous raw coordinate roster. -/
def selectedRosterEvaluation
    {X : Type uX}
    {I : Type uI}
    {K : I → Type uK}
    (coord : (i : I) → X → K i)
    (x : X) :
    (i : I) → K i :=
  fun i => coord i x

/-- The compact envelope selected by a raw coordinate roster: the closure of
its realized joint evaluation range in the product of target spaces. -/
abbrev SelectedRosterEnvelope
    {X : Type uX}
    {I : Type uI}
    {K : I → Type uK}
    [∀ i, TopologicalSpace (K i)]
    (coord : (i : I) → X → K i) :
    Type (max uI uK) :=
  {p : (i : I) → K i //
    p ∈ closure (Set.range (selectedRosterEvaluation coord))}

namespace SelectedRosterEnvelope

variable
    {X : Type uX}
    {I : Type uI}
    {K : I → Type uK}
    [∀ i, TopologicalSpace (K i)]
    (coord : (i : I) → X → K i)

instance instCompactSpace
    [∀ i, CompactSpace (K i)] :
    CompactSpace (SelectedRosterEnvelope coord) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

instance instT2Space
    [∀ i, T2Space (K i)] :
    T2Space (SelectedRosterEnvelope coord) :=
  inferInstance

/-- The raw evaluation map corestricted to its range closure. -/
def denseMap (x : X) : SelectedRosterEnvelope coord :=
  ⟨selectedRosterEvaluation coord x, subset_closure ⟨x, rfl⟩⟩

@[simp]
theorem coe_denseMap (x : X) :
    ((denseMap coord x : SelectedRosterEnvelope coord) : (i : I) → K i) =
      selectedRosterEvaluation coord x :=
  rfl

@[simp]
theorem denseMap_apply (x : X) (i : I) :
    (denseMap coord x : (i : I) → K i) i = coord i x :=
  rfl

/-- The corestricted raw evaluation has dense range by construction. -/
theorem denseRange_denseMap :
    DenseRange (denseMap coord) := by
  change Dense (Set.range (denseMap coord))
  rw [Subtype.dense_iff]
  intro p hp
  have himage :
      Subtype.val '' Set.range (denseMap coord) =
        Set.range (selectedRosterEvaluation coord) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨denseMap coord x, ⟨x, rfl⟩, rfl⟩
  rwa [himage]

/-- A selected coordinate restricted to the compact envelope. -/
def projection (i : I) :
    SelectedRosterEnvelope coord → K i :=
  fun p => p.1 i

theorem continuous_projection (i : I) :
    Continuous (projection coord i) := by
  change Continuous
    (fun p : SelectedRosterEnvelope coord =>
      (p : (i : I) → K i) i)
  exact (continuous_apply i).comp continuous_subtype_val

/-- A compact Hausdorff representation of the raw roster.  Density is a
property of the raw map `eta`; the source carries no topology. -/
structure CompactRepresentation
    (L : Type uL)
    [TopologicalSpace L]
    [CompactSpace L]
    [T2Space L] where
  eta : X → L
  dense_eta : DenseRange eta
  extension : (i : I) → L → K i
  continuous_extension : ∀ i, Continuous (extension i)
  extension_eta : ∀ i x, extension i (eta x) = coord i x

variable
    {L : Type uL}
    [TopologicalSpace L]
    [CompactSpace L]
    [T2Space L]

/-- Joint map of the continuously extended roster on a representation. -/
def joint (R : CompactRepresentation coord L) :
    L → (i : I) → K i :=
  fun l i => R.extension i l

theorem continuous_joint (R : CompactRepresentation coord L) :
    Continuous (joint coord R) :=
  continuous_pi R.continuous_extension

theorem joint_comp_eta (R : CompactRepresentation coord L) :
    joint coord R ∘ R.eta = selectedRosterEvaluation coord := by
  funext x i
  exact R.extension_eta i x

/-- Density and continuity force every joint extension value into the
closure of the realized evaluation range. -/
theorem joint_mem_envelope
    (R : CompactRepresentation coord L)
    (l : L) :
    joint coord R l ∈
      closure (Set.range (selectedRosterEvaluation coord)) := by
  have hsubset :
      Set.range (joint coord R) ⊆
        closure (joint coord R '' Set.range R.eta) :=
    (continuous_joint coord R).range_subset_closure_image_dense R.dense_eta
  have himage :
      joint coord R '' Set.range R.eta =
        Set.range (selectedRosterEvaluation coord) := by
    rw [← Set.range_comp, joint_comp_eta coord R]
  rw [← himage]
  exact hsubset ⟨l, rfl⟩

/-- The canonical map from a compact representation to the selected-roster
envelope. -/
def terminalMap
    (R : CompactRepresentation coord L) :
    L → SelectedRosterEnvelope coord :=
  fun l => ⟨joint coord R l, joint_mem_envelope coord R l⟩

theorem continuous_terminalMap
    (R : CompactRepresentation coord L) :
    Continuous (terminalMap coord R) :=
  (continuous_joint coord R).subtype_mk (joint_mem_envelope coord R)

@[simp]
theorem terminalMap_apply
    (R : CompactRepresentation coord L)
    (l : L)
    (i : I) :
    (terminalMap coord R l : (i : I) → K i) i =
      R.extension i l :=
  rfl

@[simp]
theorem projection_terminalMap
    (R : CompactRepresentation coord L)
    (l : L)
    (i : I) :
    projection coord i (terminalMap coord R l) =
      R.extension i l :=
  rfl

@[simp]
theorem terminalMap_eta
    (R : CompactRepresentation coord L)
    (x : X) :
    terminalMap coord R (R.eta x) = denseMap coord x := by
  apply Subtype.ext
  funext i
  exact R.extension_eta i x

/-- The terminal map is onto: its joint image is compact and hence closed,
and it contains the dense realized evaluation range. -/
theorem terminalMap_surjective
    [∀ i, T2Space (K i)]
    (R : CompactRepresentation coord L) :
    Surjective (terminalMap coord R) := by
  have hclosed :
      IsClosed (Set.range (joint coord R)) :=
    (isCompact_range (continuous_joint coord R)).isClosed
  have hevaluation :
      Set.range (selectedRosterEvaluation coord) ⊆
        Set.range (joint coord R) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨R.eta x, ?_⟩
    funext i
    exact R.extension_eta i x
  intro p
  have hp :
      (p : (i : I) → K i) ∈ Set.range (joint coord R) :=
    closure_minimal hevaluation hclosed p.property
  rcases hp with ⟨l, hl⟩
  refine ⟨l, ?_⟩
  apply Subtype.ext
  exact hl

/-- Coordinate preservation determines the terminal map uniquely. -/
theorem terminalMap_unique
    (R : CompactRepresentation coord L)
    {q : L → SelectedRosterEnvelope coord}
    (_hq_continuous : Continuous q)
    (_hq_eta : ∀ x, q (R.eta x) = denseMap coord x)
    (hq_projection :
      ∀ i l, projection coord i (q l) = R.extension i l) :
    q = terminalMap coord R := by
  funext l
  apply Subtype.ext
  funext i
  exact hq_projection i l

/-- Explicit terminal universal property, including the forced
surjectivity. -/
theorem terminalMap_existsUnique
    [∀ i, T2Space (K i)]
    (R : CompactRepresentation coord L) :
    ∃! q : L → SelectedRosterEnvelope coord,
      Continuous q ∧
        Surjective q ∧
        (∀ x, q (R.eta x) = denseMap coord x) ∧
        (∀ i l, projection coord i (q l) = R.extension i l) := by
  refine ⟨terminalMap coord R, ?_, ?_⟩
  · exact ⟨continuous_terminalMap coord R,
      terminalMap_surjective coord R,
      terminalMap_eta coord R,
      fun i l => projection_terminalMap coord R l i⟩
  · intro q hq
    exact terminalMap_unique coord R hq.1 hq.2.2.1 hq.2.2.2

/-- The extended coordinate family separates points of a representation. -/
def SeparatesPoints (R : CompactRepresentation coord L) : Prop :=
  ∀ ⦃l₁ l₂ : L⦄,
    (∀ i, R.extension i l₁ = R.extension i l₂) →
      l₁ = l₂

theorem terminalMap_injective_iff_separates
    (R : CompactRepresentation coord L) :
    Injective (terminalMap coord R) ↔ SeparatesPoints coord R := by
  constructor
  · intro hinjective l₁ l₂ hcoord
    apply hinjective
    apply Subtype.ext
    funext i
    exact hcoord i
  · intro hseparates l₁ l₂ hmap
    apply hseparates
    intro i
    exact congrArg
      (fun p : SelectedRosterEnvelope coord =>
        (p : (i : I) → K i) i)
      hmap

/-- The terminal map is a homeomorphism exactly when the extended roster
separates points. -/
theorem terminalMap_isHomeomorph_iff_separates
    [∀ i, T2Space (K i)]
    (R : CompactRepresentation coord L) :
    IsHomeomorph (terminalMap coord R) ↔ SeparatesPoints coord R := by
  rw [isHomeomorph_iff_continuous_bijective]
  constructor
  · intro h
    exact (terminalMap_injective_iff_separates coord R).1 h.2.1
  · intro h
    exact ⟨continuous_terminalMap coord R,
      (terminalMap_injective_iff_separates coord R).2 h,
      terminalMap_surjective coord R⟩

/-- The raw coordinate roster separates points of the source set. -/
def RawRosterSeparates : Prop :=
  ∀ ⦃x y : X⦄,
    (∀ i, coord i x = coord i y) →
      x = y

theorem denseMap_eq_iff (x y : X) :
    denseMap coord x = denseMap coord y ↔
      ∀ i, coord i x = coord i y := by
  constructor
  · intro h i
    exact congrArg
      (fun p : SelectedRosterEnvelope coord =>
        (p : (i : I) → K i) i)
      h
  · intro h
    apply Subtype.ext
    funext i
    exact h i

/-- The canonical raw map is injective exactly when the selected raw roster
separates points. -/
theorem denseMap_injective_iff_separates :
    Injective (denseMap coord) ↔ RawRosterSeparates coord := by
  constructor
  · intro hinjective x y hcoord
    apply hinjective
    exact (denseMap_eq_iff coord x y).2 hcoord
  · intro hseparates x y hmap
    apply hseparates
    exact (denseMap_eq_iff coord x y).1 hmap

end SelectedRosterEnvelope

end VerificationKernel.Mechanics.Topology

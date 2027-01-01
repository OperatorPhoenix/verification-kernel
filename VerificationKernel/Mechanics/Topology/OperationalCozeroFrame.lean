import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Operational cozero frames

This file formalizes the value/domain entrance of Forward Mechanics.
Continuous real cozero sets generate the ambient topology of a completely
regular carrier; selected-product coordinate cylinders give the same topology
on a selected envelope; and a declared roster of ambient opens generates a
possibly coarser operational topology.

The operational frame is deliberately implemented as the opens of
`TopologicalSpace.generateFrom`, rather than as a complete sublattice of the
ambient opens.  This preserves the genuine arbitrary-union closure of a frame.
It is a law of admitted availability, not an inference from ambient value
continuity.
-/

open scoped Topology

namespace VerificationKernel.Mechanics.Topology

open Set TopologicalSpace

universe u v

/-! ## Continuous cozero sets and their exact countable threshold cover -/

section Cozero

variable {K : Type u} [TopologicalSpace K]

/-- The nonzero locus of a real-valued function. -/
def cozero (f : K → ℝ) : Set K :=
  f ⁻¹' ({0}ᶜ : Set ℝ)

@[simp]
theorem mem_cozero {f : K → ℝ} {x : K} :
    x ∈ cozero f ↔ f x ≠ 0 := by
  simp [cozero]

/-- The cozero locus of a continuous real-valued function, as an ambient open. -/
def cozeroOpen (f : C(K, ℝ)) : Opens K where
  carrier := cozero f
  is_open' :=
    IsOpen.preimage f.continuous
      (isOpen_compl_singleton : IsOpen ({0}ᶜ : Set ℝ))

@[simp]
theorem coe_cozeroOpen (f : C(K, ℝ)) :
    (cozeroOpen f : Set K) = cozero f :=
  rfl

@[simp]
theorem mem_cozeroOpen {f : C(K, ℝ)} {x : K} :
    x ∈ cozeroOpen f ↔ f x ≠ 0 := by
  simp [cozeroOpen, cozero]

/-- The `n`th positive lower-bound open, indexed so that its bound is
`1 / (n + 1)`. -/
def thresholdOpen (f : C(K, ℝ)) (n : ℕ) : Opens K where
  carrier := {x | (1 : ℝ) / (n + 1) < |f x|}
  is_open' := by
    exact isOpen_lt continuous_const f.continuous.abs

@[simp]
theorem mem_thresholdOpen {f : C(K, ℝ)} {n : ℕ} {x : K} :
    x ∈ thresholdOpen f n ↔
      (1 : ℝ) / (n + 1) < |f x| :=
  Iff.rfl

/-- Cozero sets turn multiplication into intersection. -/
theorem cozero_mul (f g : C(K, ℝ)) :
    cozeroOpen (f * g) = cozeroOpen f ⊓ cozeroOpen g := by
  ext x
  simp [cozeroOpen, cozero]

variable {L : Type v} [TopologicalSpace L]

/-- Cozero sets pull back exactly under continuous precomposition. -/
theorem cozero_comp (f : C(L, ℝ)) (g : C(K, L)) :
    cozeroOpen (f.comp g) =
      ⟨g ⁻¹' (cozero f), (cozeroOpen f).isOpen.preimage g.continuous⟩ := by
  rfl

/-- The exact Archimedean coverage law for a continuous denominator. -/
theorem cozero_eq_iSup_threshold (f : C(K, ℝ)) :
    cozeroOpen f = ⨆ n : ℕ, thresholdOpen f n := by
  apply Opens.ext
  ext x
  simp only [coe_cozeroOpen, Opens.coe_iSup, mem_cozero, Set.mem_iUnion]
  constructor
  · intro hx
    exact exists_nat_one_div_lt (abs_pos.mpr hx)
  · rintro ⟨n, hn⟩
    apply abs_pos.mp
    exact lt_trans (by positivity : (0 : ℝ) < 1 / (n + 1)) hn

/-- A frame point that admits a denominator cozero carries an explicit
positive lower-bound witness. -/
theorem framePoint_cozero_iff_exists_threshold
    (p : FrameHom (Opens K) Prop) (f : C(K, ℝ)) :
    p (cozeroOpen f) ↔ ∃ n : ℕ, p (thresholdOpen f n) := by
  rw [cozero_eq_iSup_threshold, map_iSup]
  simp

end Cozero

/-! ## Ambient topology generation -/

section AmbientGeneration

variable {K : Type u} [TopologicalSpace K]

/-- All cozero sets of ambient continuous real-valued functions. -/
def continuousCozeroGenerators (K : Type u) [TopologicalSpace K] :
    Set (Set K) :=
  Set.range fun f : C(K, ℝ) => cozero f

theorem continuousCozeroGenerator_isOpen
    {U : Set K} (hU : U ∈ continuousCozeroGenerators K) :
    IsOpen U := by
  rcases hU with ⟨f, rfl⟩
  exact (cozeroOpen f).isOpen

/-- On a completely regular space, continuous real cozero sets generate the
entire ambient topology.  Complete regularity is the exact separation input;
compactness and Hausdorffness are sufficient, but not built into the
statement. -/
theorem topology_eq_generateFrom_continuousCozero
    [CompletelyRegularSpace K] :
    (inferInstance : TopologicalSpace K) =
      TopologicalSpace.generateFrom (continuousCozeroGenerators K) := by
  apply le_antisymm
  · exact le_generateFrom fun U hU => continuousCozeroGenerator_isOpen hU
  · intro U hU
    rw [@isOpen_iff_forall_mem_open K
      (TopologicalSpace.generateFrom (continuousCozeroGenerators K)) U]
    intro x hxU
    obtain ⟨f, hf, hfx, hfout⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen x U hU hxU
    let g : C(K, ℝ) :=
      ⟨fun y => 1 - (f y : ℝ),
        continuous_const.sub (continuous_subtype_val.comp hf)⟩
    refine ⟨cozero g, ?_, ?_, ?_⟩
    · intro y hy
      by_contra hyU
      exact hy (by simp [g, hfout hyU])
    · exact TopologicalSpace.GenerateOpen.basic _
        ⟨g, rfl⟩
    · simp [g, hfx]

/-- Compact Hausdorff selected envelopes satisfy the preceding generation
theorem via their normal/completely-regular instance. -/
theorem compactT2_topology_eq_generateFrom_continuousCozero
    [CompactSpace K] [T2Space K] :
    (inferInstance : TopologicalSpace K) =
      TopologicalSpace.generateFrom (continuousCozeroGenerators K) :=
  topology_eq_generateFrom_continuousCozero

end AmbientGeneration

/-! ## Selected-product coordinate cylinders -/

section CoordinateGeneration

variable {ι : Type u} (T : ι → Type v)
variable [tT : ∀ i, TopologicalSpace (T i)]

/-- The single-coordinate open cylinders in a heterogeneous product. -/
def coordinateCylinders : Set (Set (∀ i, T i)) :=
  {U | ∃ (i : ι) (V : Set (T i)),
    IsOpen V ∧ U = (fun p : ∀ i, T i => p i) ⁻¹' V}

/-- The heterogeneous product topology is generated by its single-coordinate
open cylinders.  No separation or compactness hypothesis is needed. -/
theorem pi_topology_eq_generateFrom_coordinateCylinders :
    (inferInstance : TopologicalSpace (∀ i, T i)) =
      TopologicalSpace.generateFrom (coordinateCylinders T) := by
  apply le_antisymm
  · apply le_generateFrom
    rintro U ⟨i, V, hV, rfl⟩
    exact IsOpen.preimage (continuous_apply i) hV
  · change
      TopologicalSpace.generateFrom (coordinateCylinders T) ≤
        ⨅ i, TopologicalSpace.induced
          (fun p : ∀ i, T i => p i) (tT i)
    rw [le_iInf_iff]
    intro i
    rw [← TopologicalSpace.generateFrom_setOf_isOpen (tT i),
      induced_generateFrom_eq]
    apply TopologicalSpace.generateFrom_anti
    rintro U ⟨V, hV, rfl⟩
    exact ⟨i, V, hV, rfl⟩

/-- Coordinate cylinders restricted to a selected subspace of the product. -/
def selectedCoordinateCylinders (K : Set (∀ i, T i)) :
    Set (Set K) :=
  Set.preimage ((↑) : K → (∀ i, T i)) '' coordinateCylinders T

/-- A selected envelope carrying the inherited product topology is generated
by its restricted coordinate cylinders. -/
theorem selectedEnvelope_topology_eq_generateFrom_coordinateCylinders
    (K : Set (∀ i, T i)) :
    (inferInstance : TopologicalSpace K) =
      TopologicalSpace.generateFrom (selectedCoordinateCylinders T K) := by
  change
    TopologicalSpace.induced ((↑) : K → (∀ i, T i))
        (inferInstance : TopologicalSpace (∀ i, T i)) =
      TopologicalSpace.generateFrom (selectedCoordinateCylinders T K)
  rw [pi_topology_eq_generateFrom_coordinateCylinders T,
    induced_generateFrom_eq]
  rfl

end CoordinateGeneration

/-! ## The declared operational frame -/

section OperationalFrame

variable {K : Type u} [tK : TopologicalSpace K]

/-- The underlying sets of a declared roster of ambient open guards. -/
def operationalGenerators (Γ : Set (Opens K)) : Set (Set K) :=
  ((↑) : Opens K → Set K) '' Γ

/-- The topology generated by the declared operational guards.  Because
topologies are ordered finer-to-coarser in mathlib, this topology lies above
the ambient topology in the `TopologicalSpace` order. -/
@[implicit_reducible]
def operationalTopology (Γ : Set (Opens K)) : TopologicalSpace K :=
  TopologicalSpace.generateFrom (operationalGenerators Γ)

/-- The operational locale.  It is the frame of opens of the generated
topology, not a `CompleteSublattice (Opens K)`. -/
abbrev OperationalCozeroFrame (Γ : Set (Opens K)) :=
  @Opens K (operationalTopology Γ)

/-- Generated-open proofs are literally `GenerateOpen` derivations. -/
theorem operational_isOpen_iff_generateOpen
    {Γ : Set (Opens K)} {U : Set K} :
    @IsOpen K (operationalTopology Γ) U ↔
      TopologicalSpace.GenerateOpen (operationalGenerators Γ) U :=
  Iff.rfl

/-- Elimination for operational opens, retaining the genuine arbitrary-union
constructor of `generateFrom`. -/
theorem operational_isOpen_induction
    {Γ : Set (Opens K)} {P : Set K → Prop} {U : Set K}
    (hU : @IsOpen K (operationalTopology Γ) U)
    (hbasic : ∀ V ∈ operationalGenerators Γ, P V)
    (huniv : P Set.univ)
    (hinter : ∀ V W, P V → P W → P (V ∩ W))
    (hsUnion : ∀ S : Set (Set K), (∀ V ∈ S, P V) → P (⋃₀ S)) :
    P U :=
  hU.recOn hbasic huniv
    (fun V W _ _ hV hW => hinter V W hV hW)
    (fun S _ hS => hsUnion S hS)

/-- A declared ambient guard as an open of the operational topology. -/
def operationalGenerator
    (Γ : Set (Opens K)) (U : Opens K) (hU : U ∈ Γ) :
    @Opens K (@operationalTopology K tK Γ) :=
  @Opens.mk K (@operationalTopology K tK Γ) (U : Set K) (by
    change TopologicalSpace.GenerateOpen
      (@operationalGenerators K tK Γ) (U : Set K)
    exact TopologicalSpace.GenerateOpen.basic _ ⟨U, hU, rfl⟩)

/-- Every operational open is ambient-open.  The direction is easy to reverse
accidentally: mathlib orders finer topologies below coarser ones. -/
theorem ambient_le_operationalTopology (Γ : Set (Opens K)) :
    (inferInstance : TopologicalSpace K) ≤ operationalTopology Γ := by
  apply le_generateFrom
  rintro U ⟨V, hV, rfl⟩
  exact V.isOpen

/-- The concrete operational frame includes into the ambient open-set frame. -/
def operationalInclusion (Γ : Set (Opens K)) :
    FrameHom
      (@Opens K (@operationalTopology K tK Γ))
      (@Opens K tK) where
  toFun U :=
    @Opens.mk K tK
      (@Opens.carrier K (@operationalTopology K tK Γ) U)
      (@ambient_le_operationalTopology K tK Γ
        (@Opens.carrier K (@operationalTopology K tK Γ) U)
        (@Opens.is_open' K (@operationalTopology K tK Γ) U))
  map_inf' U V := by
    apply Opens.ext
    rfl
  map_top' := by
    apply Opens.ext
    rfl
  map_sSup' S := by
    apply Opens.ext
    ext x
    simp

@[simp]
theorem operationalInclusion_coe
    (Γ : Set (Opens K))
    (U : @Opens K (@operationalTopology K tK Γ)) :
    (operationalInclusion Γ U : Set K) = (U : Set K) :=
  rfl

@[simp]
theorem operationalInclusion_generator
    (Γ : Set (Opens K)) (U : Opens K) (hU : U ∈ Γ) :
    operationalInclusion Γ (operationalGenerator Γ U hU) = U := by
  apply Opens.ext
  simp [operationalInclusion, operationalGenerator]

/-- The operational-to-ambient frame homomorphism is a genuine inclusion. -/
theorem operationalInclusion_injective (Γ : Set (Opens K)) :
    Function.Injective (operationalInclusion Γ) := by
  intro U V hUV
  apply SetLike.coe_injective
  have hsets :=
    congrArg (fun W : Opens K => (W : Set K)) hUV
  simpa only [operationalInclusion_coe] using hsets

end OperationalFrame

end VerificationKernel.Mechanics.Topology

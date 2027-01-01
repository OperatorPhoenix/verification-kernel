import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Data.ZMod.Basic

/-!
# The fixed abelian band class in the connected one-object case

This file supplies the guarded abelian specialization of the F4 Unit 9
factor-set calculus.  The input is already one connected, flat, one-object
transport problem: a group `G`, a fixed commutative automorphism band `A`,
the declared (possibly nontrivial) action of `G` on `A`, and a multiplicative
two-cocycle.  The output is exactly the class of that cocycle under Mathlib's
low-degree quotient map

`H2π : Z²(G,A) → H²(G,A)`.

The class vanishes exactly when the factor is a multiplicative
two-coboundary, which is the neutralization condition in this specialization.
The finite controls use the trivial `C₂` action on a second copy of `C₂`.
The split factor is neutral; the nonsplit factor, nontrivial only on the
ordered generator pair, is not.

This is not a construction of a band from arbitrary groupoid transport, an
arbitrary-groupoid or full-Čech cohomology theory, an extension
classification theorem, an `RP²` comparison, a strictification theorem, or a
claim about nonabelian gerbes, `H³`, higher descent, maximal-time
cohomology, or `lim¹`.  Abelian coefficients do not force the declared
`G`-action to be trivial; triviality is used only in the explicit finite
controls.
-/

noncomputable section

namespace VerificationKernel.Mechanics.Obstruction

namespace ConnectedFlat

/-- A multiplicative factor set in one fixed transported abelian band.

The action is part of the surrounding typeclass context and may be
nontrivial.  The cocycle equation is retained as proof data rather than
reconstructed from a bare function.
-/
structure FixedAbelianBandCocycle
    (G : Type) (A : Type)
    [Group G] [CommGroup A] [MulDistribMulAction G A] where
  factor : G × G → A
  isCocycle : groupCohomology.IsMulCocycle₂ factor

namespace FixedAbelianBandCocycle

variable
    {G : Type} {A : Type}
    [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- The additive two-cocycle used by Mathlib's low-degree quotient. -/
def asCocycle
    (band : FixedAbelianBandCocycle G A) :
    groupCohomology.cocycles₂
      (Rep.ofMulDistribMulAction G A) :=
  groupCohomology.cocyclesOfIsMulCocycle₂ band.isCocycle

/-- The fixed-abelian-band obstruction class.

This is literally Mathlib's `H2π` image of the supplied multiplicative
factor set after passage to the induced representation on `Additive A`.
-/
def fixedAbelianBandClass
    (band : FixedAbelianBandCocycle G A) :
    groupCohomology.H2 (Rep.ofMulDistribMulAction G A) :=
  groupCohomology.H2π
    (Rep.ofMulDistribMulAction G A) band.asCocycle

/-- Neutralizability in the connected one-object fixed-band
specialization. -/
def Neutralizable
    (band : FixedAbelianBandCocycle G A) :
    Prop :=
  groupCohomology.IsMulCoboundary₂ band.factor

/-- The fixed-band class vanishes exactly when the factor set is a
multiplicative two-coboundary. -/
theorem fixedAbelianBandClass_eq_zero_iff
    (band : FixedAbelianBandCocycle G A) :
    band.fixedAbelianBandClass = 0 ↔
      groupCohomology.IsMulCoboundary₂ band.factor := by
  rw [fixedAbelianBandClass, groupCohomology.H2π_eq_zero_iff]
  constructor
  · intro h
    have hmul :=
      groupCohomology.isMulCoboundary₂_of_mem_coboundaries₂
        band.factor h
    have hfactor :
        (Additive.toMul ∘ band.factor) = band.factor := by
      rfl
    rw [hfactor] at hmul
    exact hmul
  · intro h
    change
      (Additive.ofMul ∘ band.factor) ∈
        groupCohomology.coboundaries₂
          (Rep.ofMulDistribMulAction G A)
    exact
      (groupCohomology.coboundariesOfIsMulCoboundary₂ h).property

/-- Neutralizability is exactly vanishing of the fixed-band class. -/
theorem neutralizable_iff_fixedAbelianBandClass_eq_zero
    (band : FixedAbelianBandCocycle G A) :
    band.Neutralizable ↔ band.fixedAbelianBandClass = 0 :=
  (band.fixedAbelianBandClass_eq_zero_iff).symm

end FixedAbelianBandCocycle

/-! ## Finite `C₂` controls with the trivial band action -/

namespace FixedAbelianBandC2Control

/-- The acting cyclic group of order two. -/
abbrev ActingC2 :=
  Multiplicative (ZMod 2)

/-- A type-distinct second copy of `C₂`, used as the fixed abelian band. -/
abbrev BandC2 :=
  ULift (Multiplicative (ZMod 2))

/-- The explicitly declared trivial action. -/
instance : SMul ActingC2 BandC2 where
  smul _ a := a

/-- The trivial action preserves the abelian-band multiplication. -/
instance : MulDistribMulAction ActingC2 BandC2 where
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

@[simp]
theorem smul_eq
    (g : ActingC2) (a : BandC2) :
    g • a = a :=
  rfl

/-- The nonidentity acting element. -/
def actingGenerator : ActingC2 :=
  Multiplicative.ofAdd (1 : ZMod 2)

/-- The nonidentity band element. -/
def bandGenerator : BandC2 :=
  ULift.up (Multiplicative.ofAdd (1 : ZMod 2))

theorem actingGenerator_ne_one :
    actingGenerator ≠ 1 := by
  decide

theorem bandGenerator_ne_one :
    bandGenerator ≠ 1 := by
  decide

theorem actingGenerator_mul_self :
    actingGenerator * actingGenerator = 1 := by
  decide

theorem band_mul_self
    (a : BandC2) :
    a * a = 1 := by
  fin_cases a <;> decide

/-! ### Split control -/

/-- The split factor is constantly the band identity. -/
def splitFactor : ActingC2 × ActingC2 → BandC2 :=
  fun _ => 1

theorem splitFactor_isCocycle :
    groupCohomology.IsMulCocycle₂ splitFactor := by
  intro g h j
  simp [splitFactor]

/-- The split fixed-band cocycle. -/
def splitCocycle :
    FixedAbelianBandCocycle ActingC2 BandC2 where
  factor := splitFactor
  isCocycle := splitFactor_isCocycle

theorem splitFactor_isCoboundary :
    groupCohomology.IsMulCoboundary₂ splitFactor := by
  refine ⟨fun _ => 1, ?_⟩
  intro g h
  simp [splitFactor]

/-- The split control has zero fixed-band class. -/
theorem split_fixedAbelianBandClass_eq_zero :
    splitCocycle.fixedAbelianBandClass = 0 :=
  (splitCocycle.fixedAbelianBandClass_eq_zero_iff).2
    splitFactor_isCoboundary

/-! ### Nonsplit control -/

/-- The normalized nonsplit factor: it is nontrivial exactly on the ordered
pair of nonidentity generators. -/
def nonsplitFactor
    (pair : ActingC2 × ActingC2) : BandC2 :=
  if pair.1 = actingGenerator ∧ pair.2 = actingGenerator then
    bandGenerator
  else
    1

@[simp]
theorem nonsplitFactor_generator_generator :
    nonsplitFactor (actingGenerator, actingGenerator) =
      bandGenerator := by
  simp [nonsplitFactor]

theorem nonsplitFactor_eq_one_of_not_generatorPair
    (pair : ActingC2 × ActingC2)
    (h :
      ¬ (pair.1 = actingGenerator ∧
        pair.2 = actingGenerator)) :
    nonsplitFactor pair = 1 := by
  simp [nonsplitFactor, h]

/-- The generator pair is the unique support point of the nonsplit
factor. -/
theorem nonsplitFactor_eq_bandGenerator_iff
    (pair : ActingC2 × ActingC2) :
    nonsplitFactor pair = bandGenerator ↔
      pair.1 = actingGenerator ∧
        pair.2 = actingGenerator := by
  by_cases h :
      pair.1 = actingGenerator ∧
        pair.2 = actingGenerator
  · simp [nonsplitFactor, h]
  · have hne :
        (1 : BandC2) ≠ bandGenerator :=
      bandGenerator_ne_one.symm
    rw [nonsplitFactor, if_neg h]
    exact
      ⟨fun heq => (hne heq).elim,
        fun hp => (h hp).elim⟩

/-- Exhaustive `C₂³` verification of the multiplicative cocycle equation. -/
theorem nonsplitFactor_isCocycle :
    groupCohomology.IsMulCocycle₂ nonsplitFactor := by
  intro g h j
  fin_cases g <;>
    fin_cases h <;>
      fin_cases j <;>
        decide

/-- The nonsplit fixed-band cocycle. -/
def nonsplitCocycle :
    FixedAbelianBandCocycle ActingC2 BandC2 where
  factor := nonsplitFactor
  isCocycle := nonsplitFactor_isCocycle

/-- Exhaustive verification over the four possible band-valued one-cochains:
the nonsplit factor is not a two-coboundary. -/
theorem nonsplitFactor_not_coboundary :
    ¬ groupCohomology.IsMulCoboundary₂ nonsplitFactor := by
  rintro ⟨cochain, hcochain⟩
  have hone : cochain 1 = 1 := by
    have hne :
        (1 : ActingC2) ≠ actingGenerator :=
      actingGenerator_ne_one.symm
    simpa [nonsplitFactor, hne] using
      hcochain 1 1
  have hgenerator :
      cochain actingGenerator * cochain actingGenerator =
        bandGenerator := by
    simpa [nonsplitFactor, actingGenerator_mul_self, hone] using
      hcochain actingGenerator actingGenerator
  exact bandGenerator_ne_one
    (hgenerator.symm.trans
      (band_mul_self (cochain actingGenerator)))

/-- The nonsplit control carries a nonzero fixed-band class. -/
theorem nonsplit_fixedAbelianBandClass_ne_zero :
    nonsplitCocycle.fixedAbelianBandClass ≠ 0 := by
  intro h
  exact nonsplitFactor_not_coboundary
    ((nonsplitCocycle.fixedAbelianBandClass_eq_zero_iff).1 h)

end FixedAbelianBandC2Control

end ConnectedFlat

end VerificationKernel.Mechanics.Obstruction

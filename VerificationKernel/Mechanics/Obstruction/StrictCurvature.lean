import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Strict curvature on one filled triangle

This file isolates the strict edge-curvature boundary used by F4 Unit 9.
For edge labels on the oriented triangle `i → j → k` and its diagonal
`i → k`, the raw curvature is

`gᵢⱼ * gⱼₖ * gᵢₖ⁻¹`.

Its being the identity is exactly the strict flatness equation.  In a
commutative coefficient band, however, that same raw value is literally the
degree-one coboundary of the three edge labels.  We record this with an
explicit primitive, not with a quotient or a purported cohomology class.
Consequently a nonidentity raw triangle value witnesses failed flatness, but
by itself cannot witness a nonzero `H²` class.

No general cochain complex, cohomology quotient, gerbe, or higher-descent
statement is constructed here.
-/

namespace VerificationKernel.Mechanics.Obstruction.StrictCurvature

/-- Strict curvature of three edge labels on an oriented filled triangle. -/
def strictCurvature
    {G : Type*} [Group G]
    (gᵢⱼ gⱼₖ gᵢₖ : G) : G :=
  gᵢⱼ * gⱼₖ * gᵢₖ⁻¹

/-- Raw strict curvature is the exact defect of the triangle flatness
equation. -/
theorem strictCurvature_is_flatnessDefect
    {G : Type*} [Group G]
    (gᵢⱼ gⱼₖ gᵢₖ : G) :
    strictCurvature gᵢⱼ gⱼₖ gᵢₖ = 1 ↔
      gᵢⱼ * gⱼₖ = gᵢₖ := by
  constructor
  · intro h
    have h' := congrArg (fun x => x * gᵢₖ) h
    simpa [strictCurvature, mul_assoc] using h'
  · intro h
    rw [strictCurvature, h]
    exact mul_inv_cancel gᵢₖ

/-! ## The minimal abelian exactness object -/

/-- A degree-one cochain on the three oriented edges of one filled triangle.

The commutative coefficient hypothesis is deliberately present here, where
the language of an abelian degree-one coboundary is used, rather than in the
general group-valued flatness theorem above.
-/
structure FilledTriangleOneCochain (A : Type*) [CommGroup A] where
  edgeᵢⱼ : A
  edgeⱼₖ : A
  edgeᵢₖ : A

namespace FilledTriangleOneCochain

/-- The degree-one coboundary evaluated on the unique oriented two-face. -/
def coboundary
    {A : Type*} [CommGroup A]
    (g : FilledTriangleOneCochain A) : A :=
  g.edgeᵢⱼ * g.edgeⱼₖ * g.edgeᵢₖ⁻¹

end FilledTriangleOneCochain

/-- Explicit exactness data for a raw two-face value.

This is intentionally only a value together with a supplied degree-one
primitive.  It is not a cohomology quotient and does not manufacture an
`H²` class.
-/
structure FilledTriangleExactnessWitness
    {A : Type*} [CommGroup A]
    (value : A) where
  primitive : FilledTriangleOneCochain A
  coboundary_eq :
    primitive.coboundary = value

/-- The edge labels themselves, viewed as the degree-one primitive of their
strict curvature. -/
def strictCurvaturePrimitive
    {A : Type*} [CommGroup A]
    (gᵢⱼ gⱼₖ gᵢₖ : A) :
    FilledTriangleOneCochain A where
  edgeᵢⱼ := gᵢⱼ
  edgeⱼₖ := gⱼₖ
  edgeᵢₖ := gᵢₖ

/-- On an abelian filled triangle, strict curvature is literally the
degree-one coboundary of the edge cochain. -/
theorem strictCurvature_is_degreeOneCoboundary
    {A : Type*} [CommGroup A]
    (gᵢⱼ gⱼₖ gᵢₖ : A) :
    (strictCurvaturePrimitive gᵢⱼ gⱼₖ gᵢₖ).coboundary =
      strictCurvature gᵢⱼ gⱼₖ gᵢₖ :=
  rfl

/-- The exactness object carried by every abelian strict-curvature value. -/
def strictCurvature_exactWitness
    {A : Type*} [CommGroup A]
    (gᵢⱼ gⱼₖ gᵢₖ : A) :
    FilledTriangleExactnessWitness
      (strictCurvature gᵢⱼ gⱼₖ gᵢₖ) where
  primitive := strictCurvaturePrimitive gᵢⱼ gⱼₖ gᵢₖ
  coboundary_eq :=
    strictCurvature_is_degreeOneCoboundary gᵢⱼ gⱼₖ gᵢₖ

/-! ## RED control: nonflat but still exact -/

namespace C2Control

/-- The cyclic group of order two, written multiplicatively. -/
abbrev C2 :=
  Multiplicative (ZMod 2)

/-- The nonidentity element of `C₂`. -/
def generator : C2 :=
  Multiplicative.ofAdd (1 : ZMod 2)

theorem generator_ne_one :
    generator ≠ 1 := by
  decide

/-- The RED edge cochain: the first edge is nontrivial and the other two are
identities. -/
def redEdgeCochain : FilledTriangleOneCochain C2 where
  edgeᵢⱼ := generator
  edgeⱼₖ := 1
  edgeᵢₖ := 1

/-- The RED raw curvature is the nonidentity element of `C₂`. -/
theorem red_strictCurvature_eq_generator :
    strictCurvature
        redEdgeCochain.edgeᵢⱼ
        redEdgeCochain.edgeⱼₖ
        redEdgeCochain.edgeᵢₖ =
      generator := by
  simp [strictCurvature, redEdgeCochain]

/-- The RED triangle has nonidentity curvature. -/
theorem red_strictCurvature_ne_one :
    strictCurvature
        redEdgeCochain.edgeᵢⱼ
        redEdgeCochain.edgeⱼₖ
        redEdgeCochain.edgeᵢₖ ≠
      1 := by
  simpa [red_strictCurvature_eq_generator] using generator_ne_one

/-- Hence the RED edge labels fail the strict flatness equation. -/
theorem red_flatness_fails :
    redEdgeCochain.edgeᵢⱼ * redEdgeCochain.edgeⱼₖ ≠
      redEdgeCochain.edgeᵢₖ := by
  intro h
  exact red_strictCurvature_ne_one
    ((strictCurvature_is_flatnessDefect
      redEdgeCochain.edgeᵢⱼ
      redEdgeCochain.edgeⱼₖ
      redEdgeCochain.edgeᵢₖ).2 h)

/-- Despite failed flatness, the RED value is literally the defined
degree-one coboundary.  This is the finite control preventing the false
inference from nonidentity raw curvature to a nonzero `H²` class. -/
theorem red_curvature_is_literal_coboundary :
    strictCurvature
        redEdgeCochain.edgeᵢⱼ
        redEdgeCochain.edgeⱼₖ
        redEdgeCochain.edgeᵢₖ =
      redEdgeCochain.coboundary :=
  rfl

/-- The RED control's explicit exactness object. -/
def red_exactWitness :
    FilledTriangleExactnessWitness
      (strictCurvature
        redEdgeCochain.edgeᵢⱼ
        redEdgeCochain.edgeⱼₖ
        redEdgeCochain.edgeᵢₖ) :=
  strictCurvature_exactWitness
    redEdgeCochain.edgeᵢⱼ
    redEdgeCochain.edgeⱼₖ
    redEdgeCochain.edgeᵢₖ

end C2Control

end VerificationKernel.Mechanics.Obstruction.StrictCurvature

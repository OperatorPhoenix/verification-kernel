import VerificationKernel.Mechanics.Obstruction.FixedAbelianBandBridge
import Mathlib.Algebra.Torsor.Basic

/-!
# Residual gauge for a fixed abelian band

This file continues the selected-nerve calculation after the fixed-band
degree-two obstruction has vanished.  For a declared contravariant
commutative band `A : Bᵒᵖ ⥤ CommGrpCat`, it constructs

* degree-zero cochains and their literal coboundary `δ⁰`;
* the groups `Z¹`, `B¹`, `H¹ = Z¹ / B¹`, and `H⁰ = ker δ⁰`;
* the simply transitive `Z¹`-action on the set of literal primitives
  `δ¹c = ω`;
* the quotient of primitives by degree-zero gauge and its resulting
  `H¹`-torsor; and
* the exact identification of the stabilizer of one primitive under
  degree-zero gauge with `H⁰`.

The convention is

`δ⁰a(f) = a(source f) * f*(a(target f))⁻¹`.

Thus `δ¹δ⁰ = 1`.  Primitive differences use the same left orientation:
the difference from `q` to `p` is `p * q⁻¹`.

All cochains are unnormalized, exactly as in `LocalCoefficientH2`.
The quotient is only the selected-nerve quotient for the declared category
and band.  No sheaf or cover independence, nonabelian `H¹`, comparison-choice
independence, or homotopy-fixed-point equivalence is claimed.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

namespace VerificationKernel.Mechanics.Obstruction.FixedAbelianBandResidualGauge

universe u v w uF vF

variable {B : Type u} [Category.{v} B]

open LocalCoefficientH2

variable (A : Bᵒᵖ ⥤ CommGrpCat.{w})

/-! ## Degree zero and degree one -/

/-- Unnormalized multiplicative degree-zero cochains. -/
abbrev ZeroCochain :=
  ∀ b : B, A.obj (Opposite.op b)

/-- The literal multiplicative degree-zero coboundary. -/
def coboundary₀ (a : ZeroCochain A) : OneCochain A :=
  fun {source target} f =>
    a source * (pullback A f (a target))⁻¹

/-- Degree-zero coboundary as a homomorphism of commutative cochain groups. -/
def coboundary₀Hom : ZeroCochain A →* OneCochain A where
  toFun := coboundary₀ A
  map_one' := by
    funext source target f
    simp [coboundary₀]
  map_mul' := by
    intro a b
    funext source target f
    simp only [coboundary₀, Pi.mul_apply, map_mul, mul_inv_rev]
    ac_rfl

/-- A degree-one cochain is a cocycle when its literal degree-one
coboundary is the identity two-cochain. -/
def IsOneCocycle (b : OneCochain A) : Prop :=
  ∀ {source middle target : B}
    (f : source ⟶ middle) (g : middle ⟶ target),
    b f * pullback A f (b g) = b (f ≫ g)

/-- The equation form of the degree-one cocycle condition. -/
theorem isOneCocycle_iff
    (b : OneCochain A) :
    IsOneCocycle A b ↔
      ∀ {source middle target : B}
        (f : source ⟶ middle) (g : middle ⟶ target),
        b f * pullback A f (b g) = b (f ≫ g) :=
  Iff.rfl

/-- A pointwise one-cocycle is exactly a cochain with literal coboundary
equal to the identity two-cochain. -/
theorem isOneCocycle_iff_coboundary₁_eq_one
    (b : OneCochain A) :
    IsOneCocycle A b ↔
      (coboundary₁ A b : TwoCochain A) =
        (1 : TwoCochain A) := by
  constructor
  · intro hb
    funext source middle target f g
    change
      b f * pullback A f (b g) * (b (f ≫ g))⁻¹ = 1
    rw [show b f * pullback A f (b g) = b (f ≫ g) from hb f g]
    simp
  · intro hb source middle target f g
    have hfg :=
      congrArg
        (fun c : TwoCochain A =>
          c (source := source) (middle := middle) (target := target) f g)
        hb
    change
      b f * pullback A f (b g) * (b (f ≫ g))⁻¹ = 1 at hfg
    exact mul_inv_eq_one.mp hfg

/-- The selected-nerve identity `δ¹δ⁰ = 1`. -/
theorem coboundary₀_isOneCocycle
    (a : ZeroCochain A) :
    IsOneCocycle A (coboundary₀ A a) := by
  rw [isOneCocycle_iff]
  intro source middle target f g
  simp only [coboundary₀, map_mul, map_inv]
  rw [pullback_comp A f g]
  simp [mul_left_comm, mul_assoc]

/-- The subgroup `Z¹ = ker δ¹`. -/
def OneCocycles : Subgroup (OneCochain A) where
  carrier := {b | IsOneCocycle A b}
  one_mem' := by
    intro source middle target f g
    simp
  mul_mem' := by
    intro b c hb hc source middle target f g
    change
      (b f * c f) *
          pullback A f (b g * c g) =
        b (f ≫ g) * c (f ≫ g)
    rw [map_mul]
    calc
      _ =
          (b f * pullback A f (b g)) *
            (c f * pullback A f (c g)) := by
              ac_rfl
      _ = _ := by
        rw [hb f g, hc f g]
  inv_mem' := by
    intro b hb source middle target f g
    change
      (b f)⁻¹ * pullback A f ((b g)⁻¹) =
        (b (f ≫ g))⁻¹
    rw [map_inv]
    simpa only [mul_inv_rev, mul_comm] using
      congrArg Inv.inv (hb f g)

/-- Membership in `Z¹` is the literal one-cocycle equation. -/
theorem mem_oneCocycles_iff
    (b : OneCochain A) :
    (b : OneCochain A) ∈ OneCocycles A ↔ IsOneCocycle A b :=
  Iff.rfl

/-- The pointwise presentation of `Z¹` is exactly the kernel of the literal
degree-one coboundary homomorphism. -/
theorem oneCocycles_eq_ker :
    OneCocycles A = (coboundary₁Hom A).ker := by
  ext b
  rw [mem_oneCocycles_iff]
  exact isOneCocycle_iff_coboundary₁_eq_one A b

/-- The degree-zero coboundary with codomain restricted to `Z¹`. -/
def coboundary₀IntoOneCocycles :
    ZeroCochain A →* OneCocycles A :=
  (coboundary₀Hom A).codRestrict
    (OneCocycles A)
    (fun a =>
      (mem_oneCocycles_iff A (coboundary₀ A a)).2
        (coboundary₀_isOneCocycle A a))

/-- The subgroup `B¹ ⊆ Z¹` of literal degree-zero coboundaries. -/
def OneCoboundaries : Subgroup (OneCocycles A) :=
  (coboundary₀IntoOneCocycles A).range

/-- The selected-nerve degree-one quotient `H¹ = Z¹ / B¹`. -/
abbrev SelectedNerveH1 :=
  OneCocycles A ⧸ OneCoboundaries A

/-- Projection of a degree-one cocycle to its selected-nerve `H¹` class. -/
def selectedNerveH1Class
    (z : OneCocycles A) :
    SelectedNerveH1 A :=
  QuotientGroup.mk' (OneCoboundaries A) z

/-- A selected-nerve degree-one class is the identity exactly when it has a
literal degree-zero primitive. -/
theorem selectedNerveH1Class_eq_one_iff
    (z : OneCocycles A) :
    selectedNerveH1Class A z = 1 ↔
      ∃ a : ZeroCochain A,
        coboundary₀IntoOneCocycles A a = z := by
  change
    (z : SelectedNerveH1 A) = 1 ↔
      ∃ a : ZeroCochain A,
        coboundary₀IntoOneCocycles A a = z
  rw [QuotientGroup.eq_one_iff]
  exact MonoidHom.mem_range

/-- The degree-zero invariant group `H⁰ = ker δ⁰`. -/
def ZeroInvariants : Subgroup (ZeroCochain A) :=
  (coboundary₀Hom A).ker

/-- Selected-nerve notation for the degree-zero invariant group. -/
abbrev SelectedNerveH0 :=
  ZeroInvariants A

/-- Exact transport-invariance form of membership in `H⁰`. -/
theorem mem_zeroInvariants_iff
    (a : ZeroCochain A) :
    a ∈ ZeroInvariants A ↔
      ∀ {source target : B} (f : source ⟶ target),
        a source = pullback A f (a target) := by
  constructor
  · intro ha source target f
    change
      (coboundary₀Hom A a : OneCochain A) =
        (1 : OneCochain A) at ha
    have hf :=
      congrArg
        (fun c : OneCochain A =>
          c (source := source) (target := target) f)
        ha
    change
      a source * (pullback A f (a target))⁻¹ = 1 at hf
    exact mul_inv_eq_one.mp hf
  · intro ha
    change
      (coboundary₀Hom A a : OneCochain A) =
        (1 : OneCochain A)
    funext source target f
    change a source * (pullback A f (a target))⁻¹ = 1
    rw [ha f]
    simp

/-! ## Literal primitives and their residual `Z¹`-torsor -/

/-- Literal degree-one primitives of a fixed two-cochain `ω`. -/
def IsPrimitive
    (ω : TwoCochain A) (c : OneCochain A) : Prop :=
  ∀ {source middle target : B}
    (f : source ⟶ middle) (g : middle ⟶ target),
    coboundary₁ A c f g = ω f g

/-- Literal degree-one primitives of a fixed two-cochain `ω`. -/
def Primitive (ω : TwoCochain A) :=
  {c : OneCochain A // IsPrimitive A ω c}

/-- The pointwise primitive predicate is equivalent to literal cochain
equality `δ¹c = ω`. -/
theorem isPrimitive_iff_coboundary₁_eq
    (ω : TwoCochain A) (c : OneCochain A) :
    IsPrimitive A ω c ↔
      (coboundary₁ A c : TwoCochain A) =
        (ω : TwoCochain A) := by
  constructor
  · intro hc
    funext source middle target f g
    exact hc f g
  · intro hc source middle target f g
    exact
      congrArg
        (fun d : TwoCochain A =>
          d (source := source) (middle := middle) (target := target) f g)
        hc

/-- Multiplying a primitive on the left by a one-cocycle gives another
primitive. -/
def actOnPrimitive
    {ω : TwoCochain A}
    (z : OneCocycles A) (p : Primitive A ω) :
    Primitive A ω := by
  refine ⟨fun f => z.1 f * p.1 f, ?_⟩
  intro source middle target f g
  change
    (z.1 f * p.1 f) *
          pullback A f (z.1 g * p.1 g) *
        (z.1 (f ≫ g) * p.1 (f ≫ g))⁻¹ =
      ω f g
  rw [map_mul, mul_inv_rev]
  have hzδ :
      z.1 f * pullback A f (z.1 g) *
          (z.1 (f ≫ g))⁻¹ = 1 := by
    rw [z.property f g]
    simp
  have hpδ :
      p.1 f * pullback A f (p.1 g) *
          (p.1 (f ≫ g))⁻¹ = ω f g := by
    simpa only [coboundary₁] using p.property f g
  calc
    _ =
        (z.1 f * pullback A f (z.1 g) *
            (z.1 (f ≫ g))⁻¹) *
          (p.1 f * pullback A f (p.1 g) *
            (p.1 (f ≫ g))⁻¹) := by
              ac_rfl
    _ = 1 * ω f g := by
      rw [hzδ, hpδ]
    _ = ω f g := one_mul _

@[simp]
theorem actOnPrimitive_apply
    {ω : TwoCochain A}
    (z : OneCocycles A) (p : Primitive A ω)
    {source target : B} (f : source ⟶ target) :
    (actOnPrimitive A z p).1 f =
      z.1 f * p.1 f :=
  by
    simp [actOnPrimitive]

instance primitiveSMul
    {ω : TwoCochain A} :
    SMul (OneCocycles A) (Primitive A ω) where
  smul := actOnPrimitive A

instance primitiveMulAction
    {ω : TwoCochain A} :
    MulAction (OneCocycles A) (Primitive A ω) where
  one_smul p := by
    change actOnPrimitive A 1 p = p
    apply Subtype.ext
    funext source target f
    simp
  mul_smul z t p := by
    change
      actOnPrimitive A (z * t) p =
        actOnPrimitive A z (actOnPrimitive A t p)
    apply Subtype.ext
    funext source target f
    simp [mul_assoc]

/-- The residual one-cocycle difference from `q` to `p`. -/
def primitiveDifference
    {ω : TwoCochain A}
    (p q : Primitive A ω) :
    OneCocycles A := by
  refine ⟨fun f => p.1 f * (q.1 f)⁻¹, ?_⟩
  intro source middle target f g
  change
    (p.1 f * (q.1 f)⁻¹) *
        pullback A f (p.1 g * (q.1 g)⁻¹) =
      p.1 (f ≫ g) * (q.1 (f ≫ g))⁻¹
  rw [map_mul, map_inv]
  have hpδ :
      p.1 f * pullback A f (p.1 g) *
          (p.1 (f ≫ g))⁻¹ = ω f g := by
    simpa only [coboundary₁] using p.property f g
  have hqδ :
      q.1 f * pullback A f (q.1 g) *
          (q.1 (f ≫ g))⁻¹ = ω f g := by
    simpa only [coboundary₁] using q.property f g
  have hp :
      p.1 f * pullback A f (p.1 g) =
        ω f g * p.1 (f ≫ g) := by
    calc
      _ =
          (p.1 f * pullback A f (p.1 g) *
              (p.1 (f ≫ g))⁻¹) *
            p.1 (f ≫ g) := by simp
      _ = _ := by rw [hpδ]
  have hq :
      q.1 f * pullback A f (q.1 g) =
        ω f g * q.1 (f ≫ g) := by
    calc
      _ =
          (q.1 f * pullback A f (q.1 g) *
              (q.1 (f ≫ g))⁻¹) *
            q.1 (f ≫ g) := by simp
      _ = _ := by rw [hqδ]
  calc
    _ =
        (p.1 f * pullback A f (p.1 g)) *
          (q.1 f * pullback A f (q.1 g))⁻¹ := by
            rw [mul_inv_rev]
            ac_rfl
    _ =
        (ω f g * p.1 (f ≫ g)) *
          (ω f g * q.1 (f ≫ g))⁻¹ := by
            rw [hp, hq]
    _ =
        p.1 (f ≫ g) * (q.1 (f ≫ g))⁻¹ := by
          simp [mul_comm, mul_left_comm, mul_assoc]

@[simp]
theorem primitiveDifference_apply
    {ω : TwoCochain A}
    (p q : Primitive A ω)
    {source target : B} (f : source ⟶ target) :
    (primitiveDifference A p q).1 f =
      p.1 f * (q.1 f)⁻¹ :=
  by
    simp [primitiveDifference]

instance primitiveSDiv
    {ω : TwoCochain A} :
    SDiv (OneCocycles A) (Primitive A ω) where
  sdiv := primitiveDifference A

/-- Whenever one primitive is chosen, all primitives form a torsor under
`Z¹`.  The base primitive supplies only nonemptiness; the action and
difference are canonical. -/
@[reducible]
def primitiveTorsor
    {ω : TwoCochain A}
    (base : Primitive A ω) :
    Torsor (OneCocycles A) (Primitive A ω) where
  toMulAction := inferInstance
  toSDiv := inferInstance
  nonempty := ⟨base⟩
  sdiv_smul' p q := by
    change
      actOnPrimitive A (primitiveDifference A p q) q = p
    apply Subtype.ext
    funext source target f
    simp
  smul_sdiv' z p := by
    change
      primitiveDifference A (actOnPrimitive A z p) p = z
    apply Subtype.ext
    funext source target f
    simp

/-! ## Degree-zero gauge and the `H¹` torsor -/

/-- Acting by the difference from `q` to `p` carries `q` to `p`. -/
theorem primitiveDifference_smul
    {ω : TwoCochain A}
    (p q : Primitive A ω) :
    primitiveDifference A p q • q = p := by
  change
    actOnPrimitive A (primitiveDifference A p q) q = p
  apply Subtype.ext
  funext source target f
  simp

/-- Taking the difference of `z • p` from `p` recovers `z`. -/
theorem primitiveDifference_act
    {ω : TwoCochain A}
    (z : OneCocycles A) (p : Primitive A ω) :
    primitiveDifference A (z • p) p = z := by
  change
    primitiveDifference A (actOnPrimitive A z p) p = z
  apply Subtype.ext
  funext source target f
  simp

/-- The chosen-base `H¹` coordinate of a primitive. -/
def primitiveH1Coordinate
    {ω : TwoCochain A}
    (base p : Primitive A ω) :
    SelectedNerveH1 A :=
  selectedNerveH1Class A (primitiveDifference A p base)

/-- Every `H¹` class occurs as the coordinate of a primitive. -/
theorem primitiveH1Coordinate_surjective
    {ω : TwoCochain A}
    (base : Primitive A ω) :
    Function.Surjective (primitiveH1Coordinate A base) := by
  intro h
  obtain ⟨z, hz⟩ :=
    QuotientGroup.mk'_surjective (OneCoboundaries A) h
  refine ⟨z • base, ?_⟩
  change
    selectedNerveH1Class A
        (primitiveDifference A (z • base) base) = h
  rw [primitiveDifference_act A z base]
  exact hz

/-- Two primitives are degree-zero gauge equivalent when they have the same
chosen-base `H¹` coordinate.  The theorem
`primitiveGaugeRel_iff_exists_zeroGauge` below proves that this kernel
relation is independent of the chosen base and is exactly the `δ⁰` orbit
relation. -/
def PrimitiveGaugeSetoid
    {ω : TwoCochain A}
    (base : Primitive A ω) :
    Setoid (Primitive A ω) :=
  Setoid.ker (primitiveH1Coordinate A base)

/-- Primitives modulo literal degree-zero gauge. -/
abbrev PrimitiveGaugeClasses
    {ω : TwoCochain A}
    (base : Primitive A ω) :=
  Quotient (PrimitiveGaugeSetoid A base)

/-- Cancellation of a common base in primitive differences. -/
theorem primitiveDifference_div_base
    {ω : TwoCochain A}
    (p q base : Primitive A ω) :
    primitiveDifference A p base /
        primitiveDifference A q base =
      primitiveDifference A p q := by
  apply Subtype.ext
  funext source target f
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- The kernel relation of the `H¹` coordinate is exactly membership of the
primitive difference in `B¹`. -/
theorem primitiveGaugeRel_iff_difference_mem
    {ω : TwoCochain A}
    (base p q : Primitive A ω) :
    (PrimitiveGaugeSetoid A base).r p q ↔
      primitiveDifference A p q ∈ OneCoboundaries A := by
  change
    selectedNerveH1Class A (primitiveDifference A p base) =
        selectedNerveH1Class A (primitiveDifference A q base) ↔
      primitiveDifference A p q ∈ OneCoboundaries A
  change
    ((primitiveDifference A p base : OneCocycles A) :
        SelectedNerveH1 A) =
          (primitiveDifference A q base : OneCocycles A) ↔
      primitiveDifference A p q ∈ OneCoboundaries A
  rw [QuotientGroup.eq_iff_div_mem,
    primitiveDifference_div_base A p q base]

/-- Gauge equivalence is literally the orbit relation generated by
degree-zero coboundaries.  This is the exact meaning of "modulo `δ⁰`". -/
theorem primitiveGaugeRel_iff_exists_zeroGauge
    {ω : TwoCochain A}
    (base p q : Primitive A ω) :
    (PrimitiveGaugeSetoid A base).r p q ↔
      ∃ a : ZeroCochain A,
        coboundary₀IntoOneCocycles A a • q = p := by
  rw [primitiveGaugeRel_iff_difference_mem A base p q]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h
    refine ⟨a, ?_⟩
    rw [ha]
    exact primitiveDifference_smul A p q
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [← primitiveDifference_act A
      (coboundary₀IntoOneCocycles A a) q]
    exact congrArg (fun r : Primitive A ω =>
      primitiveDifference A r q) ha

/-- The quotient of primitives by degree-zero gauge is canonically
equivalent, after choosing a base primitive, to `H¹`. -/
noncomputable def primitiveGaugeClassesEquivH1
    {ω : TwoCochain A}
    (base : Primitive A ω) :
    PrimitiveGaugeClasses A base ≃ SelectedNerveH1 A :=
  Setoid.quotientKerEquivOfSurjective
    (primitiveH1Coordinate A base)
    (primitiveH1Coordinate_surjective A base)

noncomputable instance primitiveGaugeClassesSMul
    {ω : TwoCochain A}
    (base : Primitive A ω) :
    SMul (SelectedNerveH1 A) (PrimitiveGaugeClasses A base) where
  smul h q :=
    (primitiveGaugeClassesEquivH1 A base).symm
      (h * primitiveGaugeClassesEquivH1 A base q)

noncomputable instance primitiveGaugeClassesMulAction
    {ω : TwoCochain A}
    (base : Primitive A ω) :
    MulAction (SelectedNerveH1 A) (PrimitiveGaugeClasses A base) where
  one_smul q := by
    change
      (primitiveGaugeClassesEquivH1 A base).symm
          (1 * primitiveGaugeClassesEquivH1 A base q) = q
    simp
  mul_smul h k q := by
    change
      (primitiveGaugeClassesEquivH1 A base).symm
          ((h * k) * primitiveGaugeClassesEquivH1 A base q) =
        (primitiveGaugeClassesEquivH1 A base).symm
          (h * primitiveGaugeClassesEquivH1 A base
            ((primitiveGaugeClassesEquivH1 A base).symm
              (k * primitiveGaugeClassesEquivH1 A base q)))
    apply (primitiveGaugeClassesEquivH1 A base).injective
    simp [mul_assoc]

noncomputable instance primitiveGaugeClassesSDiv
    {ω : TwoCochain A}
    (base : Primitive A ω) :
    SDiv (SelectedNerveH1 A) (PrimitiveGaugeClasses A base) where
  sdiv p q :=
    primitiveGaugeClassesEquivH1 A base p /
      primitiveGaugeClassesEquivH1 A base q

/-- Modulo `δ⁰`, primitive classes form a torsor under `H¹`. -/
@[reducible]
noncomputable def primitiveGaugeClassesTorsor
    {ω : TwoCochain A}
    (base : Primitive A ω) :
    Torsor (SelectedNerveH1 A) (PrimitiveGaugeClasses A base) where
  toMulAction := inferInstance
  toSDiv := inferInstance
  nonempty := ⟨Quotient.mk'' base⟩
  sdiv_smul' p q := by
    change
      (primitiveGaugeClassesEquivH1 A base).symm
          ((primitiveGaugeClassesEquivH1 A base p /
              primitiveGaugeClassesEquivH1 A base q) *
            primitiveGaugeClassesEquivH1 A base q) = p
    apply (primitiveGaugeClassesEquivH1 A base).injective
    simp
  smul_sdiv' h q := by
    change
      primitiveGaugeClassesEquivH1 A base
            ((primitiveGaugeClassesEquivH1 A base).symm
              (h * primitiveGaugeClassesEquivH1 A base q)) /
          primitiveGaugeClassesEquivH1 A base q = h
    simp

/-! ## Residual automorphisms and `H⁰` -/

/-- The action of a degree-zero gauge on a fixed primitive, through its
literal coboundary. -/
def zeroGaugeOnPrimitive
    {ω : TwoCochain A}
    (a : ZeroCochain A) (p : Primitive A ω) :
    Primitive A ω :=
  coboundary₀IntoOneCocycles A a • p

@[simp]
theorem zeroGaugeOnPrimitive_apply
    {ω : TwoCochain A}
    (a : ZeroCochain A) (p : Primitive A ω)
    {source target : B} (f : source ⟶ target) :
    (zeroGaugeOnPrimitive A a p).1 f =
      coboundary₀ A a f * p.1 f := by
  change
    (actOnPrimitive A
      (coboundary₀IntoOneCocycles A a) p).1 f =
        coboundary₀ A a f * p.1 f
  rw [actOnPrimitive_apply]
  rfl

/-- Degree-zero gauges fixing one chosen primitive. -/
def PrimitiveAutomorphisms
    {ω : TwoCochain A}
    (p : Primitive A ω) :
    Subgroup (ZeroCochain A) :=
  (MulAction.stabilizer (OneCocycles A) p).comap
    (coboundary₀IntoOneCocycles A)

/-- Membership in the residual automorphism group is exact stabilization of
the primitive under the degree-zero gauge action. -/
theorem mem_primitiveAutomorphisms_iff
    {ω : TwoCochain A}
    (p : Primitive A ω) (a : ZeroCochain A) :
    a ∈ PrimitiveAutomorphisms A p ↔
      zeroGaugeOnPrimitive A a p = p := by
  change
    coboundary₀IntoOneCocycles A a ∈
        MulAction.stabilizer (OneCocycles A) p ↔
      coboundary₀IntoOneCocycles A a • p = p
  exact MulAction.mem_stabilizer_iff

/-- The automorphisms of a fixed primitive are exactly the degree-zero
invariants.  This is an equality of concrete cochain subgroups, not merely
an abstract cardinality or existence statement. -/
theorem primitiveAutomorphisms_eq_zeroInvariants
    {ω : TwoCochain A}
    (p : Primitive A ω) :
    PrimitiveAutomorphisms A p = ZeroInvariants A := by
  ext a
  constructor
  · intro ha
    have hfix :
        coboundary₀IntoOneCocycles A a • p = p :=
      (mem_primitiveAutomorphisms_iff A p a).1 ha
    letI : Torsor (OneCocycles A) (Primitive A ω) :=
      primitiveTorsor A p
    have hb :
        coboundary₀IntoOneCocycles A a = 1 :=
      smul_right_cancel p
        (hfix.trans (one_smul (OneCocycles A) p).symm)
    change
      (coboundary₀Hom A a : OneCochain A) =
        (1 : OneCochain A)
    exact congrArg
      (fun z : OneCocycles A => (z.1 : OneCochain A)) hb
  · intro ha
    change
      (coboundary₀Hom A a : OneCochain A) =
        (1 : OneCochain A) at ha
    have hb :
        coboundary₀IntoOneCocycles A a = 1 := by
      apply Subtype.ext
      exact ha
    apply (mem_primitiveAutomorphisms_iff A p a).2
    change coboundary₀IntoOneCocycles A a • p = p
    rw [hb]
    exact one_smul (OneCocycles A) p

/-- Multiplicative identification of residual primitive automorphisms with
the selected-nerve invariant group `H⁰`. -/
noncomputable def primitiveAutomorphismsEquivH0
    {ω : TwoCochain A}
    (p : Primitive A ω) :
    PrimitiveAutomorphisms A p ≃*
      SelectedNerveH0 A :=
  MulEquiv.subgroupCongr
    (primitiveAutomorphisms_eq_zeroInvariants A p)

/-! ## The fixed-band factor set -/

open VerificationKernel.Mechanics.Descent

variable
  {E : NormalizedGroupoidTransport.{u, v, uF, vF} B}
  {component : CompatibleComponent E}
  {presentation : ComponentPresentation E component}

/-- Literal primitives of the fixed-band factor two-cocycle. -/
abbrev FactorPrimitives
    (band : FixedAbelianBand presentation) :=
  Primitive band.coefficients band.factorSetTwoCochain

/-- Vanishing of the fixed-band obstruction class is exactly nonemptiness of
the literal factor-primitive torsor. -/
theorem fixedAbelianBandClass_eq_one_iff_nonempty_factorPrimitives
    (band : FixedAbelianBand presentation) :
    fixedAbelianBandClass band = 1 ↔
      Nonempty (FactorPrimitives band) := by
  rw [fixedAbelianBandClass_eq_one_iff_exists_primitive]
  constructor
  · rintro ⟨c, hc⟩
    exact
      ⟨⟨c,
        (isPrimitive_iff_coboundary₁_eq
          band.coefficients band.factorSetTwoCochain c).2 hc⟩⟩
  · rintro ⟨⟨c, hc⟩⟩
    exact
      ⟨c,
        (isPrimitive_iff_coboundary₁_eq
          band.coefficients band.factorSetTwoCochain c).1 hc⟩

/-- A chosen factor primitive extracted from vanishing of the obstruction
class. -/
noncomputable def factorPrimitiveOfVanishing
    (band : FixedAbelianBand presentation)
    (h : fixedAbelianBandClass band = 1) :
    FactorPrimitives band :=
  Classical.choice
    ((fixedAbelianBandClass_eq_one_iff_nonempty_factorPrimitives band).1 h)

/-- When the factor class vanishes, its literal primitives form a `Z¹`
torsor. -/
@[reducible]
noncomputable def factorPrimitiveTorsor
    (band : FixedAbelianBand presentation)
    (h : fixedAbelianBandClass band = 1) :
    Torsor (OneCocycles band.coefficients)
      (FactorPrimitives band) :=
  primitiveTorsor band.coefficients
    (factorPrimitiveOfVanishing band h)

/-- Factor primitives modulo degree-zero gauge, based at the primitive
chosen from the vanishing witness. -/
abbrev FactorPrimitiveGaugeClasses
    (band : FixedAbelianBand presentation)
    (h : fixedAbelianBandClass band = 1) :=
  PrimitiveGaugeClasses band.coefficients
    (factorPrimitiveOfVanishing band h)

/-- When the factor class vanishes, degree-zero gauge classes of factor
primitives form an `H¹` torsor. -/
@[reducible]
noncomputable def factorPrimitiveGaugeClassesTorsor
    (band : FixedAbelianBand presentation)
    (h : fixedAbelianBandClass band = 1) :
    Torsor (SelectedNerveH1 band.coefficients)
      (FactorPrimitiveGaugeClasses band h) :=
  primitiveGaugeClassesTorsor band.coefficients
    (factorPrimitiveOfVanishing band h)

/-- Exact cochain-level identification of automorphisms of the chosen
fixed-band neutralization primitive with `H⁰`.  Under the inverse-gauge
orientation recorded in `FixedAbelianBandBridge`, this is the residual
automorphism group of the corresponding neutralizing gauge. -/
noncomputable def factorNeutralizationAutomorphismsEquivH0
    (band : FixedAbelianBand presentation)
    (h : fixedAbelianBandClass band = 1) :
    PrimitiveAutomorphisms band.coefficients
        (factorPrimitiveOfVanishing band h) ≃*
      SelectedNerveH0 band.coefficients :=
  primitiveAutomorphismsEquivH0 band.coefficients
    (factorPrimitiveOfVanishing band h)

end VerificationKernel.Mechanics.Obstruction.FixedAbelianBandResidualGauge

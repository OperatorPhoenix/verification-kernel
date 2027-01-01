import VerificationKernel.Mechanics.Descent.CechDescentGroupoid
import VerificationKernel.Mechanics.Indexed.VaryingFlatPacketFieldCoherence
import Mathlib.CategoryTheory.Groupoid

/-!
# Contravariant adapter for selected complete-packet fields

F4 Unit 10, packet-row variance adapter.  Unit 7 supplies a covariant
pseudofunctor of selected complete-packet groupoids on a groupoid base.
Unit 8 consumes a contravariant `NormalizedGroupoidTransport`.  The
groupoid inverse equivalence gives the exact bridge: pullback along
`f : a ⟶ b` is Unit 7 packet transport along `inv f : b ⟶ a`.

The adapter is pseudofunctor composition

```
LocallyDiscrete (Pᵒᵖ)
  -- inverse --> LocallyDiscrete P
  -- packet --> Cat.
```

Consequently its unitors, compositors, left and right triangle laws, and
pentagon law are those of the existing Unit 7 pseudofunctor composed with
the functorial groupoid inverse.  No strictification or endpoint-equality
argument is used.

This file constructs only the variance adapter.  It proves no packet-return
effectivity, cover return, row equivalence, or Unit 10 capstone.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category
open CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

universe
  vP vCandidate vPacket
  uP uCandidate uPacket uCompleteArrow
  uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Descent.CompletePacketContravariantAdapter

open VerificationKernel.Mechanics.Indexed

variable
    {P : Type uP} [Groupoid.{vP} P]
    {F :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P}
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]

/-- The base variance reversal.  On objects it forgets `op`; on an opposite
arrow it applies the groupoid inverse of the corresponding original arrow.
-/
def inverseBaseFunctor : Pᵒᵖ ⥤ P :=
  (Groupoid.invEquivalence P).inverse

@[simp]
theorem inverseBaseFunctor_obj (p : Pᵒᵖ) :
    (inverseBaseFunctor (P := P)).obj p = p.unop :=
  rfl

@[simp]
theorem inverseBaseFunctor_map
    {a b : Pᵒᵖ} (f : a ⟶ b) :
    (inverseBaseFunctor (P := P)).map f = inv f.unop :=
  by
    simp [inverseBaseFunctor, Groupoid.invEquivalence]

/-- The inverse-base functor promoted to a pseudofunctor between the two
locally discrete bicategories.  Its coherence is generated from the
functor laws of groupoid inversion. -/
def inverseBasePseudofunctor :
    Pseudofunctor
      (LocallyDiscrete Pᵒᵖ)
      (LocallyDiscrete P) :=
  (inverseBaseFunctor (P := P)).toPseudofunctor

/-- On Unit 8's opposite base arrow, the inverse pseudofunctor produces the
locally discrete arrow represented by the literal groupoid inverse. -/
theorem inverseBasePseudofunctor_map_baseArrow
    {a b : P} (f : a ⟶ b) :
    (inverseBasePseudofunctor (P := P)).map
        (NormalizedGroupoidTransport.baseArrow f) =
      Discrete.mk (inv f) := by
  change
    Discrete.mk ((inverseBaseFunctor (P := P)).map f.op) =
      Discrete.mk (inv f)
  rw [inverseBaseFunctor_map]
  simp

/-- Unit 7's authored selected-packet pseudofunctor precomposed with
groupoid inversion.  This is the whole inverse/op adapter. -/
def contravariantPacketPseudofunctor
    (field :
      FlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k) :
    Pseudofunctor
      (LocallyDiscrete Pᵒᵖ)
      CategoryTheory.Cat :=
  (inverseBasePseudofunctor (P := P)).comp
    field.packetPseudofunctor

/-- The selected complete-packet fibers, now in Unit 8's contravariant
transport interface. -/
def toNormalizedGroupoidTransport
    (field :
      FlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k) :
    NormalizedGroupoidTransport.{
      uP, vP, uPacket, vPacket} P where
  pseudofunctor := contravariantPacketPseudofunctor field
  fiberIsGroupoid := by
    intro p
    change IsGroupoid (F.packet p)
    infer_instance

variable
    (field :
      FlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k)

/-- The adapter retains the actual Unit 7
`SelectedCompletePacketGroupoid` fiber at every base object. -/
@[simp]
theorem fiber_eq_selectedCompletePacketGroupoid
    (p : P) :
    (toNormalizedGroupoidTransport field).Fiber p =
      F.packet p :=
  rfl

/-- Exact arrow direction: Unit 8 pullback along `f : a ⟶ b` is the
selected Unit 7 packet functor attached to `inv f : b ⟶ a`. -/
theorem transport_eq_packetTransport_inv
    {a b : P} (f : a ⟶ b) :
    (toNormalizedGroupoidTransport field).transport f =
      (field.skeleton.transport (inv f)).packetTransport :=
  by
    change
      ((field.packetPseudofunctor.map
        ((inverseBasePseudofunctor (P := P)).map
          (NormalizedGroupoidTransport.baseArrow f))).toFunctor) =
        (field.skeleton.transport (inv f)).packetTransport
    rw [inverseBasePseudofunctor_map_baseArrow]
    rfl

/-- The normalized identity comparison exposed through Unit 8's interface.
It is inherited from pseudofunctor composition. -/
def normalizedUnitor (p : P) :
    (toNormalizedGroupoidTransport field).transport (𝟙 p) ≅
      𝟭 ((toNormalizedGroupoidTransport field).Fiber p) :=
  (toNormalizedGroupoidTransport field).unitor p

/-- The normalized contravariant composition comparison.  For
`f : a ⟶ b` and `g : b ⟶ c`, its right side is transport along `inv g`
followed by transport along `inv f`. -/
def normalizedCompositor
    {a b c₀ : P} (f : a ⟶ b) (g : b ⟶ c₀) :
    (toNormalizedGroupoidTransport field).transport (f ≫ g) ≅
      (toNormalizedGroupoidTransport field).transport g ⋙
        (toNormalizedGroupoidTransport field).transport f :=
  (toNormalizedGroupoidTransport field).compositor f g

/-! ## Inherited pseudofunctor coherence -/

/-- The left triangle law of the inverse/op adapter.  This is a direct
specialization of the checked pseudofunctor law of the composed Unit 7
field, not a new endpoint-equality proof. -/
theorem leftTriangle
    {a b : LocallyDiscrete Pᵒᵖ} (f : a ⟶ b) :
    ((contravariantPacketPseudofunctor field).mapComp (𝟙 a) f).hom =
      (contravariantPacketPseudofunctor field).map₂ (λ_ f).hom ≫
        (λ_ ((contravariantPacketPseudofunctor field).map f)).inv ≫
        ((contravariantPacketPseudofunctor field).mapId a).inv ▷
          (contravariantPacketPseudofunctor field).map f :=
  (contravariantPacketPseudofunctor field).mapComp_id_left_hom f

/-- The right triangle law of the inverse/op adapter. -/
theorem rightTriangle
    {a b : LocallyDiscrete Pᵒᵖ} (f : a ⟶ b) :
    ((contravariantPacketPseudofunctor field).mapComp f (𝟙 b)).hom =
      (contravariantPacketPseudofunctor field).map₂ (ρ_ f).hom ≫
        (ρ_ ((contravariantPacketPseudofunctor field).map f)).inv ≫
        (contravariantPacketPseudofunctor field).map f ◁
          ((contravariantPacketPseudofunctor field).mapId b).inv :=
  (contravariantPacketPseudofunctor field).mapComp_id_right_hom f

/-- The pentagon/compositor associativity law of the inverse/op adapter. -/
theorem pentagon
    {a b c₀ d : LocallyDiscrete Pᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c₀) (h : c₀ ⟶ d) :
    ((contravariantPacketPseudofunctor field).mapComp (f ≫ g) h).hom ≫
        ((contravariantPacketPseudofunctor field).mapComp f g).hom ▷
          (contravariantPacketPseudofunctor field).map h =
      (contravariantPacketPseudofunctor field).map₂ (α_ f g h).hom ≫
        ((contravariantPacketPseudofunctor field).mapComp f (g ≫ h)).hom ≫
        (contravariantPacketPseudofunctor field).map f ◁
          ((contravariantPacketPseudofunctor field).mapComp g h).hom ≫
        (α_
          ((contravariantPacketPseudofunctor field).map f)
          ((contravariantPacketPseudofunctor field).map g)
          ((contravariantPacketPseudofunctor field).map h)).inv :=
  (contravariantPacketPseudofunctor field).mapComp_assoc_left_hom f g h

/-!
## Scope boundary

The construction is only the inverse/op variance adapter.  It does not
strictify Unit 7, identify packet objects merely from endpoint equality,
prove packet restriction effective, return a packet across a cover,
construct a row equivalence, or prove any Unit 10 capstone statement.
-/

end VerificationKernel.Mechanics.Descent.CompletePacketContravariantAdapter

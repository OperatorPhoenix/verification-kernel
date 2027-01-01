import VerificationKernel.Mechanics.Indexed.FlatPacketField.PacketGroupoidsAndFamilies

/-!
# Flat packet field: strict flat transport skeleton and pseudofunctor

Strict flat transport over a parameter groupoid (`FlatPacketFieldSkeleton`),
its realization as an actual pseudofunctor, and transport-invariant observable
value preservation.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

universe
  vP vCandidate vPacket
  uP uCandidate uPacket uCompleteArrow uValue

namespace VerificationKernel.Mechanics.Indexed

open VerificationKernel.Mechanics.Packet

/-! ## Strict flat transport -/

/-- The declaration attached to one parameter arrow.

The natural isomorphism is the typed comparison between transporting an
interpreted packet and interpreting the transported candidate. -/
structure FlatPacketTransportDeclaration
    {P : Type uP} [Groupoid.{vP} P]
    (F :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P)
    {source target : P} (f : source ⟶ target) where
  candidateTransport :
    F.candidate source ⥤ F.candidate target
  packetTransport :
    F.packet source ⥤ F.packet target
  interpretationMate :
    F.asPacket source ⋙ packetTransport ≅
      candidateTransport ⋙ F.asPacket target

/-- Strict representatives for a flat field of complete packets.

Every parameter arrow must first carry its selected
`TransportDeclared` witness.  The separately stored transport declaration
then supplies the actual candidate and packet functors and their mate.

The `HEq` coherence fields compare morphisms after the preceding strict
functor equalities identify their sources and targets.  They are exact
component equations, not proof-irrelevant placeholders.

This is a strict 1-groupoid model.  It is not a construction or
strictification of a weak bicategorical pseudofunctor. -/
structure FlatPacketFieldSkeleton
    {P : Type uP} [Groupoid.{vP} P]
    (F :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P) where
  transportDeclared :
    ∀ {source target : P} (f : source ⟶ target),
      F.TransportDeclared f
  transport :
    ∀ {source target : P} (f : source ⟶ target),
      FlatPacketTransportDeclaration F f
  candidateTransport_id :
    ∀ p : P,
      (transport (𝟙 p)).candidateTransport =
        𝟭 (F.candidate p)
  candidateTransport_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r),
      (transport (f ≫ g)).candidateTransport =
        (transport f).candidateTransport ⋙
          (transport g).candidateTransport
  packetTransport_id :
    ∀ p : P,
      (transport (𝟙 p)).packetTransport =
        𝟭 (F.packet p)
  packetTransport_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r),
      (transport (f ≫ g)).packetTransport =
        (transport f).packetTransport ⋙
          (transport g).packetTransport
  interpretationMate_id :
    ∀ (p : P) (x : F.candidate p),
      HEq
        ((transport (𝟙 p)).interpretationMate.hom.app x)
        (𝟙 ((F.asPacket p).obj x))
  interpretationMate_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
      (x : F.candidate p),
      HEq
        ((transport (f ≫ g)).interpretationMate.hom.app x)
        ((transport g).packetTransport.map
            ((transport f).interpretationMate.hom.app x) ≫
          (transport g).interpretationMate.hom.app
            ((transport f).candidateTransport.obj x))

namespace FlatPacketFieldSkeleton

variable
    {P : Type uP} [Groupoid.{vP} P]
    {F :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P}

/-! ## The strict field as an actual pseudofunctor

The strict equations above are not merely suggestive pseudofunctor data.
They assemble the packet and candidate transports into ordinary functors to
`Cat`; Mathlib's locally-discrete construction then promotes those functors
to genuine pseudofunctors.  Their unitors, compositors, triangle, and
pentagon laws are therefore the checked bicategorical laws of
`Pseudofunctor`, specialized to equality-induced comparison 2-cells.

This construction does not turn the later fixed-endpoint denotation into a
normal-form theorem for an arbitrary varying packet field.  It establishes
only the exact coherence carried by the strict skeleton. -/

/-- The packet-groupoid transport underlying a strict flat field. -/
def packetFunctor
    (field : FlatPacketFieldSkeleton F) :
    P ⥤ CategoryTheory.Cat where
  obj p := CategoryTheory.Cat.of (F.packet p)
  map f := (field.transport f).packetTransport.toCatHom
  map_id p := by
    apply CategoryTheory.Cat.ext
    exact field.packetTransport_id p
  map_comp f g := by
    apply CategoryTheory.Cat.ext
    exact field.packetTransport_comp f g

/-- The candidate-groupoid transport underlying a strict flat field. -/
def candidateFunctor
    (field : FlatPacketFieldSkeleton F) :
    P ⥤ CategoryTheory.Cat where
  obj p := CategoryTheory.Cat.of (F.candidate p)
  map f := (field.transport f).candidateTransport.toCatHom
  map_id p := by
    apply CategoryTheory.Cat.ext
    exact field.candidateTransport_id p
  map_comp f g := by
    apply CategoryTheory.Cat.ext
    exact field.candidateTransport_comp f g

/-- The strict packet skeleton promoted to a genuine pseudofunctor from the
locally discrete parameter bicategory. -/
def packetPseudofunctor
    (field : FlatPacketFieldSkeleton F) :
    CategoryTheory.Pseudofunctor
      (CategoryTheory.LocallyDiscrete P)
      CategoryTheory.Cat :=
  (packetFunctor field).toPseudofunctor'

/-- The strict candidate skeleton promoted to a genuine pseudofunctor from
the locally discrete parameter bicategory. -/
def candidatePseudofunctor
    (field : FlatPacketFieldSkeleton F) :
    CategoryTheory.Pseudofunctor
      (CategoryTheory.LocallyDiscrete P)
      CategoryTheory.Cat :=
  (candidateFunctor field).toPseudofunctor'

/-- Formation means that all transport declarations and all strict
coherences have actually been supplied. -/
def Formed : Prop :=
  Nonempty (FlatPacketFieldSkeleton F)

/-- If one parameter arrow is absent from the selected transport roster,
flat-field formation fails.

This theorem concerns declaration, not mathematical existence of an
underlying functor or mate. -/
theorem not_formed_of_undeclared_transport
    {source target : P} (f : source ⟶ target)
    (undeclared : ¬ F.TransportDeclared f) :
    ¬ Formed (F := F) := by
  rintro ⟨field⟩
  exact undeclared (field.transportDeclared f)

/-- An underlying transport declaration may exist even though the selected
roster omits its arrow.  The omission still prevents formation.

This is the exact same-fibers/missing-declaration boundary: it preserves the
positive existence receipt instead of converting roster absence into a
nonexistence claim. -/
theorem underlying_transport_exists_but_not_formed_of_undeclared
    {source target : P} (f : source ⟶ target)
    (underlying :
      Nonempty (FlatPacketTransportDeclaration F f))
    (undeclared : ¬ F.TransportDeclared f) :
    Nonempty (FlatPacketTransportDeclaration F f) ∧
      ¬ Formed (F := F) :=
  ⟨underlying, not_formed_of_undeclared_transport f undeclared⟩

/-- Mathematical nonexistence of the underlying typed transport data for
even one parameter arrow prevents a flat packet field from forming.

This is stronger than roster omission above.  The absence is not represented
by an empty candidate fiber or a vacuous truth value. -/
theorem not_formed_of_missing_transport
    {source target : P} (f : source ⟶ target)
    (missing :
      ¬ Nonempty (FlatPacketTransportDeclaration F f)) :
    ¬ Formed (F := F) := by
  rintro ⟨field⟩
  exact missing ⟨field.transport f⟩

variable
    (field : FlatPacketFieldSkeleton F)
    (Value : Type uValue)

/-- A selector-free observable whose value is invariant under every
declared parameter transport. -/
structure InvariantObservable where
  value :
    (p : P) → F.candidate p → Value
  transport_invariant :
    ∀ {source target : P} (f : source ⟶ target)
      (x : F.candidate source),
      value target ((field.transport f).candidateTransport.obj x) =
        value source x

variable {Value}

/-- The possible values at one parameter are the values on *all* candidate
objects.  No candidate or packet section is selected. -/
def possibleValues
    (observable : InvariantObservable field Value)
    (p : P) : Set Value :=
  { value |
    ∃ candidate : F.candidate p,
      observable.value p candidate = value }

/-- Flat transport preserves the selector-free possible-value set exactly.

The forward implication transports a candidate along `f`; the reverse
implication transports a candidate along the groupoid inverse `inv f`.
There is no use of choice. -/
theorem transportPossibleValues
    (observable : InvariantObservable field Value)
    {source target : P} (f : source ⟶ target) :
    possibleValues field observable source =
      possibleValues field observable target := by
  ext value
  constructor
  · rintro ⟨candidate, rfl⟩
    refine
      ⟨(field.transport f).candidateTransport.obj candidate, ?_⟩
    exact observable.transport_invariant f candidate
  · rintro ⟨candidate, hvalue⟩
    refine
      ⟨(field.transport (inv f)).candidateTransport.obj candidate, ?_⟩
    calc
      observable.value source
          ((field.transport (inv f)).candidateTransport.obj candidate) =
          observable.value target candidate :=
        observable.transport_invariant (inv f) candidate
      _ = value := hvalue

end FlatPacketFieldSkeleton

end VerificationKernel.Mechanics.Indexed

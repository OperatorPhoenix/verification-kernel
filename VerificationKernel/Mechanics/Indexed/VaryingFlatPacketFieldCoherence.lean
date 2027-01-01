import VerificationKernel.Mechanics.Indexed.VaryingFlatPacketField
import Mathlib.CategoryTheory.Category.Cat.Adjunction

/-!
# Coherence and component rosters for varying flat packet fields

This file gives the varying Unit 7 field an explicit internal presentation of
the promised pseudofunctor into complete-packet equivalences.  It deliberately
does not manufacture a global heterogeneous category of every packet doctrine:
the ordinary pseudofunctor records the typed selected-packet groupoids, while
`actual` decodes its selected arrows and parameter transports as literal
`CompletePacketEquivalence` values.

The semantic 2-cell layer is locally thin only after its boundary has been
fixed.  Accordingly, this file proves normalized triangle and pentagon
uniqueness for actual complete-packet rectangles.  It does not claim that the
pairwise rectangles in `VaryingPacketFieldDenotation` alone construct the
required outer pastings: `CompletePacketRectangle` intentionally has no
arbitrary CPE composition or whiskering constructor.

Finally, candidate transport is descended to an honest functor of connected
components.  Component observables explicitly require invariance under arrows
inside each candidate fiber as well as under parameter transport, so the
resulting possible-value field is genuinely defined on `pi_0` before any
global selector is chosen.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category
open CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

universe
  vP vCandidate vPacket
  uP uCandidate uPacket uCompleteArrow uValue
  uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Indexed

open VerificationKernel.Mechanics.Packet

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

/-! ## Internalized pseudofunctor into complete-packet equivalences -/

/-- The exact internal data of a pseudofunctor into complete-packet
equivalences, without postulating a global heterogeneous `PktEq` category.

`packetGroupoids` and `candidateGroupoids` carry the checked bicategorical
unitors, compositors, triangle, and pentagon supplied by Mathlib's
`Pseudofunctor`.  `actual` assigns a varying complete-packet presentation to
each selected object and interprets every selected arrow and parameter arrow
as a literal complete-packet equivalence, with direct rectangle laws.
-/
structure InternalizedPktEqPseudofunctor where
  skeleton : FlatPacketFieldSkeleton F
  packetGroupoids :
    CategoryTheory.Pseudofunctor
      (CategoryTheory.LocallyDiscrete P)
      CategoryTheory.Cat
  packetGroupoids_eq :
    packetGroupoids = skeleton.packetPseudofunctor
  candidateGroupoids :
    CategoryTheory.Pseudofunctor
      (CategoryTheory.LocallyDiscrete P)
      CategoryTheory.Cat
  candidateGroupoids_eq :
    candidateGroupoids = skeleton.candidatePseudofunctor
  actual :
    VaryingPacketFieldDenotation.{
      vP, vCandidate, vPacket,
      uP, uCandidate, uPacket, uCompleteArrow,
      uDoctrine, uState, uScalar, uOpen, uData, uAttach}
      (G := G) (O := O) F skeleton c k

namespace RawFlatPacketField

/-- Expose a full varying flat packet field as the internalized
`P -> PktEq` datum carried by the implementation.

This is an identification of the already checked data, not a strictification
or a construction of a heterogeneous global category.
-/
def toInternalizedPktEqRawData
    (field :
      RawFlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k) :
    InternalizedPktEqPseudofunctor.{
      vP, vCandidate, vPacket,
      uP, uCandidate, uPacket, uCompleteArrow,
      uDoctrine, uState, uScalar, uOpen, uData, uAttach}
      (F := F) (G := G) (O := O) (c := c) (k := k) where
  skeleton := field.skeleton
  packetGroupoids := field.packetPseudofunctor
  packetGroupoids_eq := rfl
  candidateGroupoids := field.candidatePseudofunctor
  candidateGroupoids_eq := rfl
  actual := field.denotation

end RawFlatPacketField

namespace InternalizedPktEqPseudofunctor

variable
    (field :
      InternalizedPktEqPseudofunctor.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (F := F) (G := G) (O := O) (c := c) (k := k))

/-- The actual complete packet at one selected parameter-fiber object. -/
abbrev objectPresentation
    (p : P) (selected : F.packet p) :
    CompletePacketPresentation.{
      uDoctrine, uState, uScalar, uOpen, uData, uAttach}
      (G := G) (O := O) c k :=
  field.actual.presentation p selected

/-- Literal complete-packet transport carried by one parameter arrow. -/
def arrowTransport
    {source target : P} (f : source ⟶ target)
    (selected : F.packet source) :
    (field.objectPresentation source selected).Equivalence
      (field.objectPresentation target
        ((field.skeleton.transport f).packetTransport.obj selected)) :=
  field.actual.packetTransport f selected

/-- The selected-packet pseudofunctor's associator coherence witness.

The inferred type is Mathlib's full `map₂_associator` equation; retaining it
here makes clear which checked strict-skeleton law underlies semantic boundary
normalization.
-/
theorem packetGroupoidAssociatorWitness
    {p q r s : CategoryTheory.LocallyDiscrete P}
    (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s) :
    field.packetGroupoids.map₂ (α_ f g h).hom =
      (field.packetGroupoids.mapComp (f ≫ g) h).hom ≫
        (field.packetGroupoids.mapComp f g).hom ▷
          field.packetGroupoids.map h ≫
        (α_
          (field.packetGroupoids.map f)
          (field.packetGroupoids.map g)
          (field.packetGroupoids.map h)).hom ≫
        field.packetGroupoids.map f ◁
          (field.packetGroupoids.mapComp g h).inv ≫
        (field.packetGroupoids.mapComp f (g ≫ h)).inv :=
  field.packetGroupoids.map₂_associator f g h

/-- The selected-packet pseudofunctor's left-unitor coherence witness. -/
theorem packetGroupoidLeftUnitorWitness
    {p q : CategoryTheory.LocallyDiscrete P} (f : p ⟶ q) :
    field.packetGroupoids.map₂ (λ_ f).hom =
      (field.packetGroupoids.mapComp (𝟙 p) f).hom ≫
        (field.packetGroupoids.mapId p).hom ▷
          field.packetGroupoids.map f ≫
        (λ_ (field.packetGroupoids.map f)).hom :=
  field.packetGroupoids.map₂_left_unitor f

/-- The selected-packet pseudofunctor's right-unitor coherence witness. -/
theorem packetGroupoidRightUnitorWitness
    {p q : CategoryTheory.LocallyDiscrete P} (f : p ⟶ q) :
    field.packetGroupoids.map₂ (ρ_ f).hom =
      (field.packetGroupoids.mapComp f (𝟙 q)).hom ≫
        field.packetGroupoids.map f ◁
          (field.packetGroupoids.mapId q).hom ≫
        (ρ_ (field.packetGroupoids.map f)).hom :=
  field.packetGroupoids.map₂_right_unitor f

/-! ## Honest locally thin semantic coherence -/

/-- Two semantic triangle pastings after strict normalization to the same
four literal complete-packet boundary.

The hypotheses intentionally retain both actual rectangle proofs.  They do
not infer existence of either outer pasting from endpoint equality.
-/
structure NormalizedSemanticTriangle
    {A B C D' :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    (top : A.Equivalence B)
    (right : B.Equivalence D')
    (left : A.Equivalence C)
    (bottom : C.Equivalence D') : Prop where
  unitThenComposite :
    CompletePacketRectangle top right left bottom
  directComposite :
    CompletePacketRectangle top right left bottom

/-- Once both semantic triangle routes have been normalized to the same
literal CPE boundary, local thinness proves their equality.
-/
theorem normalizedSemanticTriangle_coherent
    {A B C D' :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    {top : A.Equivalence B}
    {right : B.Equivalence D'}
    {left : A.Equivalence C}
    {bottom : C.Equivalence D'}
    (triangle :
      NormalizedSemanticTriangle
        (G := G) (O := O) (c := c) (k := k)
        top right left bottom) :
    triangle.unitThenComposite = triangle.directComposite :=
  CompletePacketRectangle.certificate_unique _ _

/-- Two semantic pentagon routes after strict normalization to the same four
literal complete-packet boundary.

As with the triangle bundle, this records the actual outer rectangles rather
than replacing them with equality of endpoint records.
-/
structure NormalizedSemanticPentagon
    {A B C D' :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    (top : A.Equivalence B)
    (right : B.Equivalence D')
    (left : A.Equivalence C)
    (bottom : C.Equivalence D') : Prop where
  leftAssociated :
    CompletePacketRectangle top right left bottom
  rightAssociated :
    CompletePacketRectangle top right left bottom

/-- Once both semantic pentagon routes have been normalized to the same
literal CPE boundary, local thinness proves their equality.
-/
theorem normalizedSemanticPentagon_coherent
    {A B C D' :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    {top : A.Equivalence B}
    {right : B.Equivalence D'}
    {left : A.Equivalence C}
    {bottom : C.Equivalence D'}
    (pentagon :
      NormalizedSemanticPentagon
        (G := G) (O := O) (c := c) (k := k)
        top right left bottom) :
    pentagon.leftAssociated = pentagon.rightAssociated :=
  CompletePacketRectangle.certificate_unique _ _

/-- The authored semantic unitor rectangle is unique among proofs with its
actual literal CPE boundary.
-/
theorem packetTransport_unitor_unique
    (p : P) (selected : F.packet p)
    (alternative :
      CompletePacketRectangle
        (field.actual.packetTransport (𝟙 p) selected)
        (field.actual.decode p
          (field.skeleton.packetUnitorCompleteArrow p selected))
        (field.actual.identity p selected)
        (field.actual.identity p selected)) :
    alternative =
      field.actual.packetTransport_unitor p selected :=
  CompletePacketRectangle.certificate_unique _ _

/-- The authored semantic compositor rectangle is unique among proofs with
its actual literal CPE boundary.
-/
theorem packetTransport_compositor_unique
    {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
    (selected : F.packet p)
    (alternative :
      CompletePacketRectangle
        (field.actual.packetTransport (f ≫ g) selected)
        (field.actual.decode r
          (field.skeleton.packetCompositorCompleteArrow f g selected))
        (field.actual.packetTransport f selected)
        (field.actual.packetTransport g
          ((field.skeleton.transport f).packetTransport.obj selected))) :
    alternative =
      field.actual.packetTransport_compositor f g selected :=
  CompletePacketRectangle.certificate_unique _ _

/-! ## Exact additional higher-coherence datum -/

/-- The authored left-unit route: the compositor for `(identity, f)` followed
by transport of the authored packet unitor. -/
def leftTrianglePath
    {p q : P} (f : p ⟶ q) (selected : F.packet p) :
    (F.packet q).CompleteArrow
      ((field.skeleton.transport (𝟙 p ≫ f)).packetTransport.obj selected)
      ((field.skeleton.transport f).packetTransport.obj selected) :=
  (F.packet q).compose
    (field.skeleton.packetCompositorCompleteArrow (𝟙 p) f selected)
    ((F.packet q).completeArrow
      ((field.skeleton.transport f).packetTransport.map
        (field.skeleton.packetUnitorHom p selected)))

/-- The authored right-unit route: the compositor for `(f, identity)`
followed by the authored packet unitor at the transported object. -/
def rightTrianglePath
    {p q : P} (f : p ⟶ q) (selected : F.packet p) :
    (F.packet q).CompleteArrow
      ((field.skeleton.transport (f ≫ 𝟙 q)).packetTransport.obj selected)
      ((field.skeleton.transport f).packetTransport.obj selected) :=
  (F.packet q).compose
    (field.skeleton.packetCompositorCompleteArrow f (𝟙 q) selected)
    (field.skeleton.packetUnitorCompleteArrow q
      ((field.skeleton.transport f).packetTransport.obj selected))

/-- The left-associated compositor route for three parameter arrows:
`c_(fg,h)` followed by `T_h(c_(f,g))`. -/
def pentagonLeftPath
    {p q r s : P}
    (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s)
    (selected : F.packet p) :
    (F.packet s).CompleteArrow
      ((field.skeleton.transport ((f ≫ g) ≫ h)).packetTransport.obj selected)
      ((field.skeleton.transport h).packetTransport.obj
        ((field.skeleton.transport g).packetTransport.obj
          ((field.skeleton.transport f).packetTransport.obj selected))) :=
  (F.packet s).compose
    (field.skeleton.packetCompositorCompleteArrow (f ≫ g) h selected)
    ((F.packet s).completeArrow
      ((field.skeleton.transport h).packetTransport.map
        (field.skeleton.packetCompositorHom f g selected)))

/-- The right-associated compositor tail:
`c_(f,gh)` followed by `c_(g,h)` at `T_f(selected)`. -/
def pentagonRightPath
    {p q r s : P}
    (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s)
    (selected : F.packet p) :
    (F.packet s).CompleteArrow
      ((field.skeleton.transport (f ≫ (g ≫ h))).packetTransport.obj selected)
      ((field.skeleton.transport h).packetTransport.obj
        ((field.skeleton.transport g).packetTransport.obj
          ((field.skeleton.transport f).packetTransport.obj selected))) :=
  (F.packet s).compose
    (field.skeleton.packetCompositorCompleteArrow f (g ≫ h) selected)
    (field.skeleton.packetCompositorCompleteArrow g h
      ((field.skeleton.transport f).packetTransport.obj selected))

/-- The actual normalized left-triangle boundary.  Its right edge is the
decoded composite of the authored compositor and unitor, so pasting
provenance is retained in the type. -/
abbrev LeftTriangleLaw
    {p q : P} (f : p ⟶ q) (selected : F.packet p) : Prop :=
  CompletePacketRectangle
    (field.actual.packetTransport (𝟙 p ≫ f) selected)
    (field.actual.decode q (field.leftTrianglePath f selected))
    (field.actual.packetTransport f selected)
    (field.actual.identity q
      ((field.skeleton.transport f).packetTransport.obj selected))

/-- The actual normalized right-triangle boundary with its authored
compositor/unitor path retained. -/
abbrev RightTriangleLaw
    {p q : P} (f : p ⟶ q) (selected : F.packet p) : Prop :=
  CompletePacketRectangle
    (field.actual.packetTransport (f ≫ 𝟙 q) selected)
    (field.actual.decode q (field.rightTrianglePath f selected))
    (field.actual.packetTransport f selected)
    (field.actual.identity q
      ((field.skeleton.transport f).packetTransport.obj selected))

/-- The actual pseudofunctor pentagon/compositor-associativity boundary.

The top/right route uses `pentagonLeftPath`; the left/bottom route uses
`pentagonRightPath`.  Both are explicit compositions of the authored
compositor complete arrows, rather than two bare proofs carrying route labels.
-/
abbrev PentagonLaw
    {p q r s : P}
    (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s)
    (selected : F.packet p) : Prop :=
  CompletePacketRectangle
    (field.actual.packetTransport ((f ≫ g) ≫ h) selected)
    (field.actual.decode s (field.pentagonLeftPath f g h selected))
    (field.actual.packetTransport (f ≫ (g ≫ h)) selected)
    (field.actual.decode s (field.pentagonRightPath f g h selected))

/-- The decoded left-unit path is certified as the composite of its authored
compositor and transported-unitor steps. -/
theorem leftTrianglePath_decodeComposition
    {p q : P} (f : p ⟶ q) (selected : F.packet p) :
    CompletePacketPresentationCompositionLaw
      (field.actual.identity q
        ((field.skeleton.transport (𝟙 p ≫ f)).packetTransport.obj selected))
      (field.actual.decode q
        (field.skeleton.packetCompositorCompleteArrow (𝟙 p) f selected))
      (field.actual.decode q
        ((F.packet q).completeArrow
          ((field.skeleton.transport f).packetTransport.map
            (field.skeleton.packetUnitorHom p selected))))
      (field.actual.decode q (field.leftTrianglePath f selected)) :=
  field.actual.decode_compose q
    (field.skeleton.packetCompositorCompleteArrow (𝟙 p) f selected)
    ((F.packet q).completeArrow
      ((field.skeleton.transport f).packetTransport.map
        (field.skeleton.packetUnitorHom p selected)))

/-- The decoded right-unit path is certified as the composite of its authored
compositor and unitor steps. -/
theorem rightTrianglePath_decodeComposition
    {p q : P} (f : p ⟶ q) (selected : F.packet p) :
    CompletePacketPresentationCompositionLaw
      (field.actual.identity q
        ((field.skeleton.transport (f ≫ 𝟙 q)).packetTransport.obj selected))
      (field.actual.decode q
        (field.skeleton.packetCompositorCompleteArrow f (𝟙 q) selected))
      (field.actual.decode q
        (field.skeleton.packetUnitorCompleteArrow q
          ((field.skeleton.transport f).packetTransport.obj selected)))
      (field.actual.decode q (field.rightTrianglePath f selected)) :=
  field.actual.decode_compose q
    (field.skeleton.packetCompositorCompleteArrow f (𝟙 q) selected)
    (field.skeleton.packetUnitorCompleteArrow q
      ((field.skeleton.transport f).packetTransport.obj selected))

/-- The decoded left pentagon edge retains the two authored compositor
steps through the selected composition law. -/
theorem pentagonLeftPath_decodeComposition
    {p q r s : P}
    (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s)
    (selected : F.packet p) :
    CompletePacketPresentationCompositionLaw
      (field.actual.identity s
        ((field.skeleton.transport ((f ≫ g) ≫ h)).packetTransport.obj selected))
      (field.actual.decode s
        (field.skeleton.packetCompositorCompleteArrow (f ≫ g) h selected))
      (field.actual.decode s
        ((F.packet s).completeArrow
          ((field.skeleton.transport h).packetTransport.map
            (field.skeleton.packetCompositorHom f g selected))))
      (field.actual.decode s (field.pentagonLeftPath f g h selected)) :=
  field.actual.decode_compose s
    (field.skeleton.packetCompositorCompleteArrow (f ≫ g) h selected)
    ((F.packet s).completeArrow
      ((field.skeleton.transport h).packetTransport.map
        (field.skeleton.packetCompositorHom f g selected)))

/-- The decoded right pentagon edge retains the two authored compositor
steps through the selected composition law. -/
theorem pentagonRightPath_decodeComposition
    {p q r s : P}
    (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s)
    (selected : F.packet p) :
    CompletePacketPresentationCompositionLaw
      (field.actual.identity s
        ((field.skeleton.transport (f ≫ (g ≫ h))).packetTransport.obj selected))
      (field.actual.decode s
        (field.skeleton.packetCompositorCompleteArrow f (g ≫ h) selected))
      (field.actual.decode s
        (field.skeleton.packetCompositorCompleteArrow g h
          ((field.skeleton.transport f).packetTransport.obj selected)))
      (field.actual.decode s (field.pentagonRightPath f g h selected)) :=
  field.actual.decode_compose s
    (field.skeleton.packetCompositorCompleteArrow f (g ≫ h) selected)
    (field.skeleton.packetCompositorCompleteArrow g h
      ((field.skeleton.transport f).packetTransport.obj selected))

/-- The exact higher-coherence datum missing from the pairwise raw field.

Each law is a direct full-CPE rectangle whose route edges are decoded
compositions of the authored unitor/compositor complete arrows.  No label is
used in place of pasting provenance.
-/
structure PacketTransportHigherCoherence : Prop where
  left_triangle :
    ∀ {p q : P} (f : p ⟶ q) (selected : F.packet p),
      field.LeftTriangleLaw f selected
  right_triangle :
    ∀ {p q : P} (f : p ⟶ q) (selected : F.packet p),
      field.RightTriangleLaw f selected
  pentagon :
    ∀ {p q r s : P}
      (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s)
      (selected : F.packet p),
      field.PentagonLaw f g h selected

/-- Parallel certificates for the same authored pentagon routes are equal by
local thinness. -/
theorem PacketTransportHigherCoherence.pentagon_unique
    (coherence : field.PacketTransportHigherCoherence)
    {p q r s : P}
    (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s)
    (selected : F.packet p)
    (alternative : field.PentagonLaw f g h selected) :
    alternative = coherence.pentagon f g h selected :=
  CompletePacketRectangle.certificate_unique _ _

/-- The full internalized packet-equivalence pseudofunctor surface.

Unlike the raw pairing, formation of this structure requires the exact
semantic triangle and pentagon existence data which the current rectangle API
cannot derive by pasting.
-/
structure CoherentInternalizedPktEqPseudofunctor where
  raw :
    InternalizedPktEqPseudofunctor.{
      vP, vCandidate, vPacket,
      uP, uCandidate, uPacket, uCompleteArrow,
      uDoctrine, uState, uScalar, uOpen, uData, uAttach}
      (F := F) (G := G) (O := O) (c := c) (k := k)
  coherence : raw.PacketTransportHigherCoherence

/-! ## The transported branch roster on connected components -/

/-- The branch roster on `pi_0`, functorially transported over the parameter
groupoid. -/
def componentRosterFunctor :
    P ⥤ Type uCandidate :=
  field.skeleton.candidateFunctor ⋙
    CategoryTheory.Cat.connectedComponents

/-- The component roster at one parameter. -/
abbrev ComponentRoster (p : P) : Type uCandidate :=
  (field.componentRosterFunctor).obj p

/-- Transport of one branch component along a parameter arrow. -/
def componentTransport
    {source target : P} (f : source ⟶ target) :
    field.ComponentRoster source ⟶ field.ComponentRoster target :=
  (field.componentRosterFunctor).map f

@[simp]
theorem componentTransport_mk
    {source target : P} (f : source ⟶ target)
    (x : F.candidate source) :
    field.componentTransport f
        (ConnectedComponents.mk x) =
      ConnectedComponents.mk
        ((field.skeleton.transport f).candidateTransport.obj x) :=
  rfl

theorem componentTransport_id (p : P) :
    field.componentTransport (𝟙 p) =
      𝟙 (field.ComponentRoster p) :=
  (field.componentRosterFunctor).map_id p

theorem componentTransport_comp
    {p q r : P} (f : p ⟶ q) (g : q ⟶ r) :
    field.componentTransport (f ≫ g) =
      field.componentTransport f ≫ field.componentTransport g :=
  (field.componentRosterFunctor).map_comp f g

/-- A selector-free observable which genuinely descends to the branch
component roster.

`fiber_invariant` is the missing isomorphism-invariance condition: values
cannot distinguish objects joined by a candidate arrow.  The separate
`transport_invariant` field carries the descended value across parameters.
-/
structure ComponentInvariantObservable (Value : Type uValue) where
  value :
    (p : P) → F.candidate p → Value
  fiber_invariant :
    ∀ (p : P) {x y : F.candidate p} (_h : x ⟶ y),
      value p x = value p y
  transport_invariant :
    ∀ {source target : P} (f : source ⟶ target)
      (x : F.candidate source),
      value target
          ((field.skeleton.transport f).candidateTransport.obj x) =
        value source x

namespace ComponentInvariantObservable

variable
    {field :
      InternalizedPktEqPseudofunctor.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (F := F) (G := G) (O := O) (c := c) (k := k)}
    {Value : Type uValue}
    (observable : ComponentInvariantObservable field Value)

/-- The fiberwise packet invariant as a functor to a discrete value type. -/
def fiberFunctor (p : P) :
    F.candidate p ⥤ Discrete Value where
  obj x := Discrete.mk (observable.value p x)
  map h := Discrete.eqToHom (observable.fiber_invariant p h)
  map_id := by
    intro x
    apply Subsingleton.elim
  map_comp := by
    intro x y z f g
    apply Subsingleton.elim

/-- The value descended from candidate objects to their connected
components. -/
def componentValue (p : P) :
    field.ComponentRoster p → Value :=
  ConnectedComponents.liftFunctor
    (F.candidate p) (observable.fiberFunctor p)

@[simp]
theorem componentValue_mk
    (p : P) (x : F.candidate p) :
    observable.componentValue p (ConnectedComponents.mk x) =
      observable.value p x :=
  rfl

/-- The descended component value is invariant under component transport. -/
theorem componentValue_transport
    {source target : P} (f : source ⟶ target)
    (component : field.ComponentRoster source) :
    observable.componentValue target
        (field.componentTransport f component) =
      observable.componentValue source component := by
  induction component using Quotient.inductionOn'
  exact observable.transport_invariant f _

/-- Selector-free possible values, now quantified over the actual component
roster rather than over unquotiented candidate objects. -/
def componentPossibleValues (p : P) : Set Value :=
  { value |
    ∃ component : field.ComponentRoster p,
      observable.componentValue p component = value }

/-- Parameter transport preserves the component-level possible-value field
exactly.  The reverse direction uses the inverse parameter arrow; no component
or branch is selected globally.
-/
theorem transportComponentPossibleValues
    {source target : P} (f : source ⟶ target) :
    observable.componentPossibleValues source =
      observable.componentPossibleValues target := by
  ext value
  constructor
  · rintro ⟨component, hvalue⟩
    refine ⟨field.componentTransport f component, ?_⟩
    calc
      observable.componentValue target
          (field.componentTransport f component) =
          observable.componentValue source component :=
        observable.componentValue_transport f component
      _ = value := hvalue
  · rintro ⟨component, hvalue⟩
    refine ⟨field.componentTransport (inv f) component, ?_⟩
    calc
      observable.componentValue source
          (field.componentTransport (inv f) component) =
          observable.componentValue target component :=
        observable.componentValue_transport (inv f) component
      _ = value := hvalue

/-- Forgetting fiber-arrow invariance recovers the earlier object-level
transport-invariant observable. -/
def toObjectObservable :
    FlatPacketFieldSkeleton.InvariantObservable
      field.skeleton Value where
  value := observable.value
  transport_invariant := observable.transport_invariant

/-- Quotienting by candidate isomorphism changes the indexing roster, not the
selector-free set of values of a genuinely component-invariant observable. -/
theorem componentPossibleValues_eq_objectPossibleValues
    (p : P) :
    observable.componentPossibleValues p =
      FlatPacketFieldSkeleton.possibleValues
        field.skeleton observable.toObjectObservable p := by
  ext value
  constructor
  · rintro ⟨component, hvalue⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep component
    exact ⟨x, hvalue⟩
  · rintro ⟨x, hvalue⟩
    exact ⟨ConnectedComponents.mk x, hvalue⟩

end ComponentInvariantObservable

end InternalizedPktEqPseudofunctor

/-! ## Reserved coherent flat-field surface -/

/-- A complete flat packet field is raw varying CPE transport together with
the actual normalized semantic triangle and pentagon existence data.

This is the reserved Unit 7 name.  Merely objectwise or pairwise-coherent raw
transport remains available as `RawFlatPacketField`, but does not form this
structure.
-/
structure FlatPacketField
    (F :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P)
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k] where
  raw :
    RawFlatPacketField.{
      vP, vCandidate, vPacket,
      uP, uCandidate, uPacket, uCompleteArrow,
      uDoctrine, uState, uScalar, uOpen, uData, uAttach}
      (G := G) (O := O) F c k
  coherence :
    raw.toInternalizedPktEqRawData.PacketTransportHigherCoherence

namespace FlatPacketField

variable
    (field :
      FlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) F c k)

/-- The strict selected-packet transport skeleton retained by the coherent
field. -/
abbrev skeleton : FlatPacketFieldSkeleton F :=
  field.raw.skeleton

/-- The varying actual complete-packet denotation retained by the coherent
field. -/
abbrev denotation :
    VaryingPacketFieldDenotation
      (G := G) (O := O) F field.raw.skeleton c k :=
  field.raw.denotation

/-- The selected packet groupoids and all checked strict pseudofunctor
coherences. -/
def packetPseudofunctor :
    CategoryTheory.Pseudofunctor
      (CategoryTheory.LocallyDiscrete P)
      CategoryTheory.Cat :=
  field.raw.packetPseudofunctor

/-- The candidate groupoids and their checked strict pseudofunctor
coherences. -/
def candidatePseudofunctor :
    CategoryTheory.Pseudofunctor
      (CategoryTheory.LocallyDiscrete P)
      CategoryTheory.Cat :=
  field.raw.candidatePseudofunctor

/-- The reserved field converts to a coherent internalized
packet-equivalence pseudofunctor without any additional premise. -/
def toInternalizedPktEqPseudofunctor :
    InternalizedPktEqPseudofunctor.CoherentInternalizedPktEqPseudofunctor.{
      vP, vCandidate, vPacket,
      uP, uCandidate, uPacket, uCompleteArrow,
      uDoctrine, uState, uScalar, uOpen, uData, uAttach}
      (F := F) (G := G) (O := O) (c := c) (k := k) where
  raw := field.raw.toInternalizedPktEqRawData
  coherence := field.coherence

/-- The transported branch roster on connected components. -/
def componentRosterFunctor :
    P ⥤ Type uCandidate :=
  field.raw.toInternalizedPktEqRawData.componentRosterFunctor

/-- A selector-free packet observable which is invariant both inside each
candidate fiber and under parameter transport. -/
abbrev ComponentInvariantObservable (Value : Type uValue) :=
  InternalizedPktEqPseudofunctor.ComponentInvariantObservable
    field.raw.toInternalizedPktEqRawData Value

/-- Possible values at one parameter, quantified over the component roster
rather than over a selected branch. -/
def possibleValues
    {Value : Type uValue}
    (observable : field.ComponentInvariantObservable Value)
    (p : P) : Set Value :=
  observable.componentPossibleValues p

/-- Reserved selector-free possible-value transport for a complete varying
flat packet field.

Unlike the earlier object-level helper (now named
`transportObjectPossibleValues`), this theorem requires invariance under
candidate-fiber arrows and therefore transports a field genuinely defined on
the component roster.
-/
theorem transportPossibleValues
    {Value : Type uValue}
    (observable : field.ComponentInvariantObservable Value)
    {source target : P} (f : source ⟶ target) :
    field.possibleValues observable source =
      field.possibleValues observable target :=
  observable.transportComponentPossibleValues f

include field

/-- Formation of a coherent field implies formation of its complete declared
transport skeleton. -/
theorem skeleton_formed :
    FlatPacketFieldSkeleton.Formed (F := F) :=
  Nonempty.intro field.raw.skeleton

omit field

/-- The coherent cartesian pseudonaturality helper before exact-origin
refinement.

Both endpoint fields must already carry semantic triangle and pentagon
coherence.  The actual closure squares and mates are reused from the raw
varying-field theorem without re-proving F3 interchange.  The public reserved
Unit 7 theorem in `VaryingExactInterchange` additionally requires each
objectwise closure edge to retain its literal finite-clopen exact origin.
-/
noncomputable def packetInterchange_pseudonatural
    {Raw Closed :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P}
    (rawField :
      FlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) Raw c k)
    (closedField :
      FlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) Closed c k)
    (diagram :
      VaryingTransportedInterchangeCandidate
        Raw Closed c k rawField.raw closedField.raw) :
    VaryingPacketInterchangePseudonatural diagram :=
  rawPacketInterchange_pseudonatural diagram

end FlatPacketField

end VerificationKernel.Mechanics.Indexed

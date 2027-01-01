import VerificationKernel.Mechanics.Indexed.FlatPacketField
import VerificationKernel.Mechanics.Packet.CompletePacketRectangle

/-!
# Varying flat fields of actual complete packets

This is the semantic F4 Unit 7 layer.  `FlatPacketFieldSkeleton` supplies the
candidate and selected-packet groupoids, declared parameter transport, and a
genuine pseudofunctor into `Cat`.  The structures below give every selected
packet object an actual, possibly varying `CompletePacketPresentation` and
interpret every selected arrow and every parameter transport by a literal
`CompletePacketEquivalence`.

Unit and composition are not asserted by equality of presentation-sensitive
records.  They are certified by `CompletePacketRectangle`, which compares the
two routes on every primitive packet and F3 attachment map.  The strict
skeleton supplies the unitor and compositor arrows; the semantic layer
decodes those arrows and requires the corresponding direct rectangles.

`RawFlatPacketField` denotes the conjunction of the skeleton and this varying
denotation.  The reserved coherent name `FlatPacketField` is supplied by the
coherence layer after the actual triangle and pentagon rectangles have also
been retained.  The earlier fixed-endpoint denotation remains a useful chosen
trivialization, but is not used as a normal-form theorem here.

No branch object is selected.  Possible values remain sets over the entire
candidate fiber, and their transport theorem is inherited without choice.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Category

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

/-! ## Canonical unitor and compositor arrows in the selected packet fibers -/

/-- The strict packet-transport identity equation, read as an actual arrow
from the transported packet object back to the original packet object. -/
def FlatPacketFieldSkeleton.packetUnitorHom
    (field : FlatPacketFieldSkeleton F)
    (p : P) (selected : F.packet p) :
    (field.transport (𝟙 p)).packetTransport.obj selected ⟶
      selected := by
  rw [field.packetTransport_id p]
  exact 𝟙 selected

/-- The packet-groupoid unitor equipped with its selected complete-arrow
witness. -/
def FlatPacketFieldSkeleton.packetUnitorCompleteArrow
    (field : FlatPacketFieldSkeleton F)
    (p : P) (selected : F.packet p) :
    (F.packet p).CompleteArrow
      ((field.transport (𝟙 p)).packetTransport.obj selected)
      selected :=
  (F.packet p).completeArrow (field.packetUnitorHom p selected)

/-- The strict packet-transport composition equation, read as an actual
arrow from one-step composite transport to successive transport. -/
def FlatPacketFieldSkeleton.packetCompositorHom
    (field : FlatPacketFieldSkeleton F)
    {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
    (selected : F.packet p) :
    (field.transport (f ≫ g)).packetTransport.obj selected ⟶
      (field.transport g).packetTransport.obj
        ((field.transport f).packetTransport.obj selected) := by
  rw [field.packetTransport_comp f g]
  exact 𝟙 _

/-- The packet-groupoid compositor equipped with its selected complete-arrow
witness. -/
def FlatPacketFieldSkeleton.packetCompositorCompleteArrow
    (field : FlatPacketFieldSkeleton F)
    {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
    (selected : F.packet p) :
    (F.packet r).CompleteArrow
      ((field.transport (f ≫ g)).packetTransport.obj selected)
      ((field.transport g).packetTransport.obj
        ((field.transport f).packetTransport.obj selected)) :=
  (F.packet r).completeArrow
    (field.packetCompositorHom f g selected)

/-- Candidate transport has the same canonical strict unitor arrow. -/
def FlatPacketFieldSkeleton.candidateUnitorHom
    (field : FlatPacketFieldSkeleton F)
    (p : P) (x : F.candidate p) :
    (field.transport (𝟙 p)).candidateTransport.obj x ⟶ x := by
  rw [field.candidateTransport_id p]
  exact 𝟙 x

/-- Candidate transport has the same canonical strict compositor arrow. -/
def FlatPacketFieldSkeleton.candidateCompositorHom
    (field : FlatPacketFieldSkeleton F)
    {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
    (x : F.candidate p) :
    (field.transport (f ≫ g)).candidateTransport.obj x ⟶
      (field.transport g).candidateTransport.obj
        ((field.transport f).candidateTransport.obj x) := by
  rw [field.candidateTransport_comp f g]
  exact 𝟙 _

/-! ## Varying semantic denotation -/

/-- Actual complete-packet meaning of a strict parameterized packet
skeleton.

`presentation` is allowed to vary with both the parameter and the selected
packet object.  `decode` interprets every selected fiber arrow as a literal
complete-packet equivalence.  `packetTransport` interprets every parameter
arrow.  The unitor, compositor, and naturality fields are direct
four-corner packet rectangles.

Candidate transport is not identified with packet transport.  Its semantic
vertical is related to packet transport followed by the decoded
interpretation mate, retaining the branch-versus-packet distinction.
-/
structure VaryingPacketFieldDenotation
    (F :
      IndexedPacketFamily.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow} P)
    (field : FlatPacketFieldSkeleton F)
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    (c : D.Color)
    (k : Type uScalar)
    [CommSemiring k] where
  presentation :
    (p : P) → F.packet p →
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k
  decode :
    ∀ (p : P) {source target : F.packet p},
      (F.packet p).CompleteArrow source target →
        (presentation p source).Equivalence
          (presentation p target)
  decode_injective :
    ∀ (p : P) {source target : F.packet p},
      Function.Injective
        (decode p :
          (F.packet p).CompleteArrow source target →
            (presentation p source).Equivalence
              (presentation p target))
  identity :
    ∀ (p : P) (selected : F.packet p),
      (presentation p selected).Equivalence
        (presentation p selected)
  identityLaw :
    ∀ (p : P) (selected : F.packet p),
      CompletePacketPresentationIdentityLaw
        (identity p selected)
  decode_identity :
    ∀ (p : P) (selected : F.packet p),
      CompletePacketPresentationIdentityLaw
        (decode p ((F.packet p).identity selected))
  decode_compose :
    ∀ (p : P) {source middle target : F.packet p}
      (first : (F.packet p).CompleteArrow source middle)
      (second : (F.packet p).CompleteArrow middle target),
      CompletePacketPresentationCompositionLaw
        (identity p source)
        (decode p first)
        (decode p second)
        (decode p ((F.packet p).compose first second))
  packetTransport :
    ∀ {source target : P} (f : source ⟶ target)
      (selected : F.packet source),
      (presentation source selected).Equivalence
        (presentation target
          ((field.transport f).packetTransport.obj selected))
  packetTransport_unitor :
    ∀ (p : P) (selected : F.packet p),
      CompletePacketRectangle
        (packetTransport (𝟙 p) selected)
        (decode p (field.packetUnitorCompleteArrow p selected))
        (identity p selected)
        (identity p selected)
  packetTransport_compositor :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
      (selected : F.packet p),
      CompletePacketRectangle
        (packetTransport (f ≫ g) selected)
        (decode r
          (field.packetCompositorCompleteArrow f g selected))
        (packetTransport f selected)
        (packetTransport g
          ((field.transport f).packetTransport.obj selected))
  packetTransport_naturality :
    ∀ {source target : P} (f : source ⟶ target)
      {left right : F.packet source}
      (arrow : (F.packet source).CompleteArrow left right),
      CompletePacketRectangle
        (decode source arrow)
        (packetTransport f right)
        (packetTransport f left)
        (decode target
          ((F.packet target).completeArrow
            ((field.transport f).packetTransport.map
              ((F.packet source).denote arrow))))
  candidateTransport :
    ∀ {source target : P} (f : source ⟶ target)
      (x : F.candidate source),
      (presentation source ((F.asPacket source).obj x)).Equivalence
        (presentation target
          ((F.asPacket target).obj
            ((field.transport f).candidateTransport.obj x)))
  candidate_factorization :
    ∀ {source target : P} (f : source ⟶ target)
      (x : F.candidate source),
      CompletePacketRectangle
        (packetTransport f ((F.asPacket source).obj x))
        (decode target
          ((F.packet target).completeArrow
            ((field.transport f).interpretationMate.hom.app x)))
        (identity source ((F.asPacket source).obj x))
        (candidateTransport f x)
  candidate_naturality :
    ∀ {source target : P} (f : source ⟶ target)
      {x y : F.candidate source} (arrow : x ⟶ y),
      CompletePacketRectangle
        (decode source (F.completeArrowOfCandidate arrow))
        (candidateTransport f y)
        (candidateTransport f x)
        (decode target
          (F.completeArrowOfCandidate
            ((field.transport f).candidateTransport.map arrow)))

/-! ## Raw complete flat-field data -/

/-- Raw flat-field data is a declared pseudofunctorial skeleton together with
its varying actual complete-packet semantics.

Semantic triangle and pentagon existence are added by the coherent wrapper;
this raw structure is kept public so controls can distinguish missing higher
coherence from missing transport.
-/
structure RawFlatPacketField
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
  skeleton : FlatPacketFieldSkeleton F
  denotation :
    VaryingPacketFieldDenotation.{
      vP, vCandidate, vPacket,
      uP, uCandidate, uPacket, uCompleteArrow,
      uDoctrine, uState, uScalar, uOpen, uData, uAttach}
      (G := G) (O := O) F skeleton c k

/-! ## Cartesian operation closure between varying packet fields -/

/-- Selected operation closure between two varying flat packet fields.

The objectwise closure edges are actual complete-packet equivalences.
`horizontal_naturality` is naturality inside each candidate fiber.
`mateComponent` supplies the usual pseudonaturality correction between raw
and closed candidate transport.  The closed corrected vertical is certified
as closed transport followed by the inverse decoded mate, and
`packet_pasting` is the resulting direct cartesian packet rectangle.

The existing fixed finite-clopen wrapper remains the proof that the selected
objectwise closure edges can arise from the F3 `ExactInterchange`.  This
structure isolates exactly the new varying-field obligation: their
cartesian pseudonaturality.
-/
structure VaryingTransportedInterchangeCandidate
    (Raw Closed :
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
    [CommSemiring k]
    (rawField :
      RawFlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) Raw c k)
    (closedField :
      RawFlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) Closed c k) where
  interchange :
    (p : P) → Raw.candidate p ⥤ Closed.candidate p
  closure :
    ∀ (p : P) (x : Raw.candidate p),
      (rawField.denotation.presentation p
          ((Raw.asPacket p).obj x)).Equivalence
        (closedField.denotation.presentation p
          ((Closed.asPacket p).obj ((interchange p).obj x)))
  horizontal_naturality :
    ∀ (p : P) {x y : Raw.candidate p} (arrow : x ⟶ y),
      CompletePacketRectangle
        (rawField.denotation.decode p
          (Raw.completeArrowOfCandidate arrow))
        (closure p y)
        (closure p x)
        (closedField.denotation.decode p
          (Closed.completeArrowOfCandidate
            ((interchange p).map arrow)))
  mateComponent :
    ∀ {source target : P} (f : source ⟶ target)
      (x : Raw.candidate source),
      ((rawField.skeleton.transport f).candidateTransport ⋙
          interchange target).obj x ≅
        (interchange source ⋙
          (closedField.skeleton.transport f).candidateTransport).obj x
  mate_naturality :
    ∀ {source target : P} (f : source ⟶ target)
      {x y : Raw.candidate source} (arrow : x ⟶ y),
      ((rawField.skeleton.transport f).candidateTransport ⋙
          interchange target).map arrow ≫
            (mateComponent f y).hom =
        (mateComponent f x).hom ≫
          (interchange source ⋙
            (closedField.skeleton.transport f).candidateTransport).map
              arrow
  mate_id :
    ∀ (p : P) (x : Raw.candidate p),
      HEq
        (mateComponent (𝟙 p) x).hom
        (𝟙 ((interchange p).obj x))
  mate_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
      (x : Raw.candidate p),
      HEq
        (mateComponent (f ≫ g) x).hom
        ((mateComponent g
              ((rawField.skeleton.transport f).candidateTransport.obj
                x)).hom ≫
          (closedField.skeleton.transport g).candidateTransport.map
            (mateComponent f x).hom)
  closedCorrectedVertical :
    ∀ {source target : P} (f : source ⟶ target)
      (x : Raw.candidate source),
      (closedField.denotation.presentation source
          ((Closed.asPacket source).obj
            ((interchange source).obj x))).Equivalence
        (closedField.denotation.presentation target
          ((Closed.asPacket target).obj
            ((interchange target).obj
              ((rawField.skeleton.transport f).candidateTransport.obj
                x))))
  closedCorrection_composition :
    ∀ {source target : P} (f : source ⟶ target)
      (x : Raw.candidate source),
      CompletePacketPresentationCompositionLaw
        (closedField.denotation.identity source
          ((Closed.asPacket source).obj
            ((interchange source).obj x)))
        (closedField.denotation.candidateTransport f
          ((interchange source).obj x))
        (closedField.denotation.decode target
          (Closed.completeArrowOfCandidate
            (mateComponent f x).inv))
        (closedCorrectedVertical f x)
  packet_pasting :
    ∀ {source target : P} (f : source ⟶ target)
      (x : Raw.candidate source),
      CompletePacketRectangle
        (rawField.denotation.candidateTransport f x)
        (closure target
          ((rawField.skeleton.transport f).candidateTransport.obj x))
        (closure source x)
        (closedCorrectedVertical f x)

/-- The all-arrow cartesian pseudonaturality certificate for varying actual
complete packets. -/
structure VaryingPacketInterchangePseudonatural
    {Raw Closed :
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
    {rawField :
      RawFlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) Raw c k}
    {closedField :
      RawFlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) Closed c k}
    (diagram :
      VaryingTransportedInterchangeCandidate
        Raw Closed c k rawField closedField) where
  mate :
    ∀ {source target : P} (f : source ⟶ target),
      (rawField.skeleton.transport f).candidateTransport ⋙
          diagram.interchange target ≅
        diagram.interchange source ⋙
          (closedField.skeleton.transport f).candidateTransport
  mate_component :
    ∀ {source target : P} (f : source ⟶ target)
      (x : Raw.candidate source),
      (mate f).hom.app x = (diagram.mateComponent f x).hom
  mate_naturality :
    ∀ {source target : P} (f : source ⟶ target)
      {x y : Raw.candidate source} (arrow : x ⟶ y),
      ((rawField.skeleton.transport f).candidateTransport ⋙
          diagram.interchange target).map arrow ≫
            (mate f).hom.app y =
        (mate f).hom.app x ≫
          (diagram.interchange source ⋙
            (closedField.skeleton.transport f).candidateTransport).map
              arrow
  mate_id :
    ∀ (p : P) (x : Raw.candidate p),
      HEq
        ((mate (𝟙 p)).hom.app x)
        (𝟙 ((diagram.interchange p).obj x))
  mate_comp :
    ∀ {p q r : P} (f : p ⟶ q) (g : q ⟶ r)
      (x : Raw.candidate p),
      HEq
        ((mate (f ≫ g)).hom.app x)
        ((mate g).hom.app
              ((rawField.skeleton.transport f).candidateTransport.obj
                x) ≫
          (closedField.skeleton.transport g).candidateTransport.map
            ((mate f).hom.app x))
  horizontal_naturality :
    ∀ (p : P) {x y : Raw.candidate p} (arrow : x ⟶ y),
      CompletePacketRectangle
        (rawField.denotation.decode p
          (Raw.completeArrowOfCandidate arrow))
        (diagram.closure p y)
        (diagram.closure p x)
        (closedField.denotation.decode p
          (Closed.completeArrowOfCandidate
            ((diagram.interchange p).map arrow)))
  closedCorrection_composition :
    ∀ {source target : P} (f : source ⟶ target)
      (x : Raw.candidate source),
      CompletePacketPresentationCompositionLaw
        (closedField.denotation.identity source
          ((Closed.asPacket source).obj
            ((diagram.interchange source).obj x)))
        (closedField.denotation.candidateTransport f
          ((diagram.interchange source).obj x))
        (closedField.denotation.decode target
          (Closed.completeArrowOfCandidate
            (diagram.mateComponent f x).inv))
        (diagram.closedCorrectedVertical f x)
  packet_pasting :
    ∀ {source target : P} (f : source ⟶ target)
      (x : Raw.candidate source),
      CompletePacketRectangle
        (rawField.denotation.candidateTransport f x)
        (diagram.closure target
          ((rawField.skeleton.transport f).candidateTransport.obj x))
        (diagram.closure source x)
        (diagram.closedCorrectedVertical f x)

/-- Assemble the exact varying-field cartesian pseudonaturality certificate
from the selected mate components and direct complete-packet rectangles. -/
noncomputable def rawPacketInterchange_pseudonatural
    {Raw Closed :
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
    {rawField :
      RawFlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) Raw c k}
    {closedField :
      RawFlatPacketField.{
        vP, vCandidate, vPacket,
        uP, uCandidate, uPacket, uCompleteArrow,
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) Closed c k}
    (diagram :
      VaryingTransportedInterchangeCandidate
        Raw Closed c k rawField closedField) :
    VaryingPacketInterchangePseudonatural diagram where
  mate := fun f =>
    NatIso.ofComponents
      (diagram.mateComponent f)
      (by
        intro x y arrow
        exact diagram.mate_naturality f arrow)
  mate_component := by
    intro source target f x
    rfl
  mate_naturality := by
    intro source target f x y arrow
    exact diagram.mate_naturality f arrow
  mate_id := by
    intro p x
    exact diagram.mate_id p x
  mate_comp := by
    intro p q r f g x
    exact diagram.mate_comp f g x
  horizontal_naturality := diagram.horizontal_naturality
  closedCorrection_composition :=
    diagram.closedCorrection_composition
  packet_pasting := diagram.packet_pasting

namespace RawFlatPacketField

variable
    {D : VerificationKernel.Mechanics.Core.OutcomeDoctrine.{uDoctrine}}
    {G : VerificationKernel.Mechanics.Core.GeneratorRoster D}
    {O :
      VerificationKernel.Mechanics.Core.ObservationDoctrine.{
        uDoctrine, uDoctrine} D}
    {c : D.Color}
    {k : Type uScalar}
    [CommSemiring k]
    (field :
      RawFlatPacketField (G := G) (O := O) F c k)

/-- The selected packet groupoids and their checked unitors, compositors,
triangle, and pentagon are the genuine pseudofunctor carried by the
skeleton. -/
def packetPseudofunctor :
    CategoryTheory.Pseudofunctor
      (CategoryTheory.LocallyDiscrete P)
      CategoryTheory.Cat :=
  field.skeleton.packetPseudofunctor

/-- The branch/candidate groupoids form the companion pseudofunctor. -/
def candidatePseudofunctor :
    CategoryTheory.Pseudofunctor
      (CategoryTheory.LocallyDiscrete P)
      CategoryTheory.Cat :=
  field.skeleton.candidatePseudofunctor

/-- Selector-free observables are exactly observables invariant under the
candidate pseudofunctor carried by the field. -/
abbrev InvariantObservable (Value : Type uValue) :=
  FlatPacketFieldSkeleton.InvariantObservable field.skeleton Value

/-- Possible values at one parameter are taken over the whole candidate
fiber. -/
def possibleValues
    {Value : Type uValue}
    (observable : field.InvariantObservable Value)
    (p : P) : Set Value :=
  FlatPacketFieldSkeleton.possibleValues
    field.skeleton observable p

/-- Parameter transport preserves selector-free object-level possible-value
sets.  The reserved component-level theorem
`FlatPacketField.transportPossibleValues` is supplied after the candidate
roster has been descended to connected components. -/
theorem transportObjectPossibleValues
    {Value : Type uValue}
    (observable : field.InvariantObservable Value)
    {source target : P} (f : source ⟶ target) :
    field.possibleValues observable source =
      field.possibleValues observable target :=
  FlatPacketFieldSkeleton.transportPossibleValues
    field.skeleton observable f

include field

/-- Formation of the full field implies formation of its declared transport
skeleton. -/
theorem skeleton_formed :
    FlatPacketFieldSkeleton.Formed (F := F) :=
  Nonempty.intro field.skeleton

end RawFlatPacketField

end VerificationKernel.Mechanics.Indexed

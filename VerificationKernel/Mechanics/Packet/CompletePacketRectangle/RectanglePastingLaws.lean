import VerificationKernel.Mechanics.Packet.CompletePacketRectangle.AttachmentRectangleLaw

/-!
# Complete-packet rectangle: rectangle proposition, thinness, and pasting laws

The combined `CompletePacketRectangle` proposition, local thinness, presentation
identity/unitor/composition laws, and horizontal/vertical rectangle pasting.
-/

noncomputable section

universe uDoctrine uState uScalar uOpen uData uAttach

namespace VerificationKernel.Mechanics.Packet

open VerificationKernel.Mechanics.Core

variable
  {D : OutcomeDoctrine.{uDoctrine}} {G : GeneratorRoster D} {O : ObservationDoctrine.{uDoctrine, uDoctrine} D}
  {c : D.Color} {k : Type uScalar} [CommSemiring k]
  {A B C D' : CompletePacketPresentation.{uDoctrine, uState, uScalar, uOpen, uData, uAttach} (G := G) (O := O) c k}

/-- One direct two-route comparison between four genuinely varying complete
packet presentations.

All four edges are literal `CompletePacketEquivalence` values.  The structure
does not compare proof terms stored inside those values: it compares every
primitive cell and attachment map from which the two semantic routes are
formed.
-/
structure CompletePacketRectangle
    (top : A.Equivalence B)
    (right : B.Equivalence D')
    (left : A.Equivalence C)
    (bottom : C.Equivalence D') : Prop where
  cellwise : CellwisePacketRectangleLaw top right left bottom
  attachment : AttachmentPacketRectangleLaw top right left bottom

namespace CompletePacketRectangle

/-- Parallel certificates for the same four literal boundary edges are
propositionally unique.

This is only local thinness of the direct-agreement proposition.  It does not
identify different boundary edges and it is not a strictification theorem.
-/
theorem certificate_unique
    {top : A.Equivalence B}
    {right : B.Equivalence D'}
    {left : A.Equivalence C}
    {bottom : C.Equivalence D'}
    (first second :
      CompletePacketRectangle top right left bottom) :
    first = second :=
  Subsingleton.elim first second

end CompletePacketRectangle

/-- A selected complete-packet equivalence is the literal identity on every
packet cell and attachment map.

This is the bundled-presentation form of the existing fixed-endpoint identity
law; it introduces no identity constructor.
-/
abbrev CompletePacketPresentationIdentityLaw
    (identity : A.Equivalence A) : Prop :=
  CompletePacketIdentityLaw identity

/-- Direct unitor data comparing a selected identity-arrow transport with an
authored literal identity.

The rectangle states

```text
transportIdentity ; identity = identity ; identity
```

on every primitive map.  Together with `identityLaw`, this is the locally thin
unitor comparison without equality of presentation-sensitive CPE records.
-/
structure CompletePacketPresentationUnitorLaw
    (identity transportIdentity : A.Equivalence A) : Prop where
  identityLaw : CompletePacketPresentationIdentityLaw identity
  rectangle :
    CompletePacketRectangle
      transportIdentity identity identity identity

/-- A selected CPE is the semantic composite of two composable CPEs between
three genuinely varying packet presentations.

The left boundary is an authored identity.  Thus the direct rectangle states
`first ; second = composite` on every primitive packet and attachment map
without postulating a global composition operation.
-/
structure CompletePacketPresentationCompositionLaw
    {E :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    (identity : A.Equivalence A)
    (first : A.Equivalence B)
    (second : B.Equivalence E)
    (composite : A.Equivalence E) : Prop where
  identityLaw : CompletePacketPresentationIdentityLaw identity
  rectangle :
    CompletePacketRectangle first second identity composite

/-- Selected horizontal pasting data for two adjacent packet rectangles.

Because no global CPE composition is available, the top and bottom composite
edges and their direct composition laws are explicit data.  `outerRectangle`
is likewise a direct primitive-map certificate, not an equality inferred from
the endpoint objects alone.
-/
structure CompletePacketHorizontalRectanglePasting
    {E F :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    (identityA : A.Equivalence A)
    (identityC : C.Equivalence C)
    (topLeft : A.Equivalence B)
    (topRight : B.Equivalence E)
    (left : A.Equivalence C)
    (middle : B.Equivalence D')
    (right : E.Equivalence F)
    (bottomLeft : C.Equivalence D')
    (bottomRight : D'.Equivalence F)
    (topComposite : A.Equivalence E)
    (bottomComposite : C.Equivalence F) : Prop where
  topComposition :
    CompletePacketPresentationCompositionLaw
      identityA topLeft topRight topComposite
  bottomComposition :
    CompletePacketPresentationCompositionLaw
      identityC bottomLeft bottomRight bottomComposite
  leftRectangle :
    CompletePacketRectangle topLeft middle left bottomLeft
  rightRectangle :
    CompletePacketRectangle topRight right middle bottomRight
  outerRectangle :
    CompletePacketRectangle topComposite right left bottomComposite

/-- Selected vertical pasting data for two stacked packet rectangles.

The left and right composite edges are certified directly.  Parallel outer
rectangle certificates are unique by
`CompletePacketRectangle.certificate_unique`, which is the exact locally
thin coherence used by normalized triangle and pentagon laws.
-/
structure CompletePacketVerticalRectanglePasting
    {E F :
      CompletePacketPresentation.{
        uDoctrine, uState, uScalar, uOpen, uData, uAttach}
        (G := G) (O := O) c k}
    (identityA : A.Equivalence A)
    (identityB : B.Equivalence B)
    (top : A.Equivalence B)
    (upperLeft : A.Equivalence C)
    (upperRight : B.Equivalence D')
    (middle : C.Equivalence D')
    (lowerLeft : C.Equivalence E)
    (lowerRight : D'.Equivalence F)
    (bottom : E.Equivalence F)
    (leftComposite : A.Equivalence E)
    (rightComposite : B.Equivalence F) : Prop where
  leftComposition :
    CompletePacketPresentationCompositionLaw
      identityA upperLeft lowerLeft leftComposite
  rightComposition :
    CompletePacketPresentationCompositionLaw
      identityB upperRight lowerRight rightComposite
  upperRectangle :
    CompletePacketRectangle top upperRight upperLeft middle
  lowerRectangle :
    CompletePacketRectangle middle lowerRight lowerLeft bottom
  outerRectangle :
    CompletePacketRectangle top rightComposite leftComposite bottom

end VerificationKernel.Mechanics.Packet

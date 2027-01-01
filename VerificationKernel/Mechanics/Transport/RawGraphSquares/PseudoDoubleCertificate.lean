import VerificationKernel.Mechanics.Transport.RawGraphSquares.CoherenceNaturality

universe uTag uPayload uColor uCarrier uReceipt uWitness uPacket uVertical

namespace VerificationKernel.Mechanics.Transport

namespace RawGraphSquare

variable {N : NonliveSignature.{uTag, uPayload}} {Color : Type uColor}
  {R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color}
  {X : Color → Type uCarrier}
  {D : FixedCarrierVerticalDoctrine.{uColor, uPacket, uVertical} Color}
  {c d e f : Color}
  {P P' P'' P''' : D.Packet c} {Q Q' Q'' Q''' : D.Packet d} {S S' S'' S''' : D.Packet e}
  {a a' a'' a''' : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness} N R X c d}
  {b b' b'' b''' : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness} N R X d e}

/-! ## Scoped pointwise law certificate -/

/-- A proposition-valued certificate that the selected raw set/thread laws
coexist.

The formed-square fields record equations between supplied witness functions,
paired with the boundary equalities already carried by `D`.  The coherence
fields record exact-map equations on the explicitly selected carrier-sized
witness stratum.  This is not equality of `RawGraphSquare` terms, transport
along boundary equalities, a constructed pseudo-double-category object, a
quotient double category, an equipment, a carrier-changing doctrine, or a
packet-cell transport theorem. -/
structure RawSetThreadPseudoDoubleLawCertificate
    (N : NonliveSignature.{uTag, uPayload})
    (Color : Type uColor)
    (R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color)
    (X : Color → Type uCarrier)
    (D : FixedCarrierVerticalDoctrine.{uColor, uPacket, uVertical} Color) :
    Prop where
  boundaryIdentityLeft :
    ∀ {c : Color} {P Q : D.Packet c} (v : D.Hom P Q),
      D.comp (D.id Q) v = v
  boundaryIdentityRight :
    ∀ {c : Color} {P Q : D.Packet c} (v : D.Hom P Q),
      D.comp v (D.id P) = v
  boundaryAssociativity :
    ∀ {c : Color} {P Q S T : D.Packet c}
      (u : D.Hom S T) (v : D.Hom Q S) (w : D.Hom P Q),
      D.comp (D.comp u v) w = D.comp u (D.comp v w)
  verticalIdentityLeft :
    ∀ {c d : Color}
      {P P' : D.Packet c} {Q Q' : D.Packet d}
      {a a' :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X c d}
      {u : D.Hom P P'} {v : D.Hom Q Q'}
      (F : RawGraphSquare D u v a a')
      (gamma : a.Witness),
      (verticalComp (identitySquare P' Q' a') F).map gamma =
        F.map gamma
  verticalIdentityRight :
    ∀ {c d : Color}
      {P P' : D.Packet c} {Q Q' : D.Packet d}
      {a a' :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X c d}
      {u : D.Hom P P'} {v : D.Hom Q Q'}
      (F : RawGraphSquare D u v a a')
      (gamma : a.Witness),
      (verticalComp F (identitySquare P Q a)).map gamma =
        F.map gamma
  verticalAssociativity :
    ∀ {c d : Color}
      {P P' P'' P''' : D.Packet c}
      {Q Q' Q'' Q''' : D.Packet d}
      {a a' a'' a''' :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X c d}
      {u₁ : D.Hom P P'} {u₂ : D.Hom P' P''}
      {u₃ : D.Hom P'' P'''}
      {v₁ : D.Hom Q Q'} {v₂ : D.Hom Q' Q''}
      {v₃ : D.Hom Q'' Q'''}
      (H : RawGraphSquare D u₃ v₃ a'' a''')
      (G : RawGraphSquare D u₂ v₂ a' a'')
      (F : RawGraphSquare D u₁ v₁ a a')
      (gamma : a.Witness),
      (verticalComp (verticalComp H G) F).map gamma =
        (verticalComp H (verticalComp G F)).map gamma
  unitSquareComposition :
    ∀ {c : Color} {P P' P'' : D.Packet c}
      (v : D.Hom P' P'') (u : D.Hom P P')
      (gamma : (RealizedGraph.identity R X c).Witness),
      (unitSquare (D.comp v u)).map gamma =
        (verticalComp (unitSquare v) (unitSquare u)).map gamma
  unitSquareIdentity :
    ∀ {c : Color} (P : D.Packet c)
      (gamma : (RealizedGraph.identity R X c).Witness),
      (unitSquare (D.id P)).map gamma =
        (identitySquare P P (RealizedGraph.identity R X c)).map gamma
  horizontalIdentity :
    ∀ {c d e : Color}
      (P : D.Packet c) (Q : D.Packet d) (S : D.Packet e)
      (a :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X c d)
      (b :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X d e)
      (gamma : (RealizedGraph.comp b a).Witness),
      (horizontal
        (identitySquare P Q a)
        (identitySquare Q S b)).map gamma =
        (identitySquare P S (RealizedGraph.comp b a)).map gamma
  interchangePointwise :
    ∀ {c d e : Color}
      {P P' P'' : D.Packet c}
      {Q Q' Q'' : D.Packet d}
      {S S' S'' : D.Packet e}
      {a a' a'' :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X c d}
      {b b' b'' :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X d e}
      {u₁ : D.Hom P P'} {u₂ : D.Hom P' P''}
      {v₁ : D.Hom Q Q'} {v₂ : D.Hom Q' Q''}
      {w₁ : D.Hom S S'} {w₂ : D.Hom S' S''}
      (F₁ : RawGraphSquare D u₁ v₁ a a')
      (F₂ : RawGraphSquare D u₂ v₂ a' a'')
      (G₁ : RawGraphSquare D v₁ w₁ b b')
      (G₂ : RawGraphSquare D v₂ w₂ b' b'')
      (gamma : (RealizedGraph.comp b a).Witness),
      (horizontal
        (verticalComp F₂ F₁)
        (verticalComp G₂ G₁)).map gamma =
        (verticalComp
          (horizontal F₂ G₂)
          (horizontal F₁ G₁)).map gamma
  leftUnitorNaturality :
    ∀ {c d : Color}
      {a a' :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X c d}
      (F : ExactMap a a')
      (gamma :
        (RealizedGraph.comp
          a (RealizedGraph.identity R X c)).Witness),
      F.map ((leftUnitorIso a).equiv gamma) =
        (leftUnitorIso a').equiv
          ((sourceUnitWhisker F).map gamma)
  rightUnitorNaturality :
    ∀ {c d : Color}
      {a a' :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X c d}
      (F : ExactMap a a')
      (gamma :
        (RealizedGraph.comp
          (RealizedGraph.identity R X d) a).Witness),
      F.map ((rightUnitorIso a).equiv gamma) =
        (rightUnitorIso a').equiv
          ((targetUnitWhisker F).map gamma)
  associatorNaturality :
    ∀ {c d e f : Color}
      {a₀ a₁ :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X c d}
      {b₀ b₁ :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X d e}
      {g₀ g₁ :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X e f}
      (F : ExactMap a₀ a₁)
      (G : ExactMap b₀ b₁)
      (H : ExactMap g₀ g₁)
      (gamma :
        (RealizedGraph.comp
          (RealizedGraph.comp g₀ b₀) a₀).Witness),
      (associatorIso a₁ b₁ g₁).equiv
          ((leftAssociatedWhisker F G H).map gamma) =
        (rightAssociatedWhisker F G H).map
          ((associatorIso a₀ b₀ g₀).equiv gamma)
  trianglePointwise :
    ∀ {c d e : Color}
      (a :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X c d)
      (b :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X d e)
      (gamma :
        (RealizedGraph.comp
          (RealizedGraph.comp
            b (RealizedGraph.identity R X d)) a).Witness),
      (triangleAssociatorRoute a b).map gamma =
        (triangleUnitorRoute a b).map gamma
  pentagonPointwise :
    ∀ {c d e f k : Color}
      (a :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X c d)
      (b :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X d e)
      (g :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X e f)
      (h :
        RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier}
          N R X f k)
      (gamma :
        (RealizedGraph.comp
          (RealizedGraph.comp
            (RealizedGraph.comp h g) b) a).Witness),
      (pentagonShortRoute a b g h).map gamma =
        (pentagonLongRoute a b g h).map gamma

/-- The named Unit 4 laws populate the scoped pointwise certificate. -/
theorem rawSetThreadPseudoDoubleLawCertificate
    (N : NonliveSignature.{uTag, uPayload})
    (Color : Type uColor)
    (R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color)
    (X : Color → Type uCarrier)
    (D : FixedCarrierVerticalDoctrine.{uColor, uPacket, uVertical} Color) :
    RawSetThreadPseudoDoubleLawCertificate N Color R X D where
  boundaryIdentityLeft := D.comp_id_left
  boundaryIdentityRight := D.comp_id_right
  boundaryAssociativity := D.comp_assoc
  verticalIdentityLeft := vertical_identity_left
  verticalIdentityRight := vertical_identity_right
  verticalAssociativity := vertical_assoc
  unitSquareComposition := unitSquare_comp
  unitSquareIdentity := unitSquare_identity
  horizontalIdentity := horizontal_identity
  interchangePointwise := interchange
  leftUnitorNaturality := leftUnitor_naturality
  rightUnitorNaturality := rightUnitor_naturality
  associatorNaturality := associator_naturality
  trianglePointwise := triangle_coherence
  pentagonPointwise := pentagon_coherence

end RawGraphSquare

end VerificationKernel.Mechanics.Transport

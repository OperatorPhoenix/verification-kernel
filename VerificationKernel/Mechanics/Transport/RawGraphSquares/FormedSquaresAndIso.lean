import VerificationKernel.Mechanics.Transport.RawGraphSquares.HorizontalPasting

universe uTag uPayload uColor uCarrier uReceipt uWitness uPacket uVertical

namespace VerificationKernel.Mechanics.Transport

/-! ## Formed squares over selected vertical boundaries -/

/-- A raw graph square attaches an exact supplied witness map to selected
vertical boundaries.  Because the doctrine is fixed-carrier, those boundaries
act as the identity on raw carrier values; no carrier map is hidden here. -/
structure RawGraphSquare
    {N : NonliveSignature.{uTag, uPayload}}
    {Color : Type uColor}
    {R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color}
    {X : Color → Type uCarrier}
    (D : FixedCarrierVerticalDoctrine.{uColor, uPacket, uVertical} Color)
    {c d : Color}
    {P P' : D.Packet c}
    {Q Q' : D.Packet d}
    (left : D.Hom P P')
    (right : D.Hom Q Q')
    (a a' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X c d) where
  exactMap : RawGraphSquare.ExactMap a a'

namespace RawGraphSquare

variable
    {N : NonliveSignature.{uTag, uPayload}}
    {Color : Type uColor}
    {R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color}
    {X : Color → Type uCarrier}
    {D : FixedCarrierVerticalDoctrine.{uColor, uPacket, uVertical} Color}
    {c d e f : Color}

variable
    {P P' P'' P''' : D.Packet c}
    {Q Q' Q'' Q''' : D.Packet d}
    {S S' S'' S''' : D.Packet e}

variable
    {a a' a'' a''' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X c d}
    {b b' b'' b''' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X d e}

/-- Underlying supplied witness function of a formed square. -/
abbrev map
    {u : D.Hom P P'}
    {v : D.Hom Q Q'}
    (F : RawGraphSquare D u v a a') :
    a.Witness → a'.Witness :=
  F.exactMap.map

@[simp] theorem source
    {u : D.Hom P P'}
    {v : D.Hom Q Q'}
    (F : RawGraphSquare D u v a a')
    (w : a.Witness) :
    a'.source (F.map w) = a.source w :=
  F.exactMap.source w

@[simp] theorem result
    {u : D.Hom P P'}
    {v : D.Hom Q Q'}
    (F : RawGraphSquare D u v a a')
    (w : a.Witness) :
    a'.result (F.map w) = a.result w :=
  F.exactMap.result w

theorem receipt
    {u : D.Hom P P'}
    {v : D.Hom Q Q'}
    (F : RawGraphSquare D u v a a')
    (w : a.Witness) :
    HEq (a'.receipt (F.map w)) (a.receipt w) :=
  F.exactMap.receipt w

/-- Identity square on a horizontal raw graph. -/
def identitySquare
    (P : D.Packet c)
    (Q : D.Packet d)
    (a : RealizedGraph N R X c d) :
    RawGraphSquare D (D.id P) (D.id Q) a a :=
  ⟨ExactMap.identity a⟩

/-- Vertical composition of formed squares. -/
def verticalComp
    {u₁ : D.Hom P P'}
    {u₂ : D.Hom P' P''}
    {v₁ : D.Hom Q Q'}
    {v₂ : D.Hom Q' Q''}
    (G : RawGraphSquare D u₂ v₂ a' a'')
    (F : RawGraphSquare D u₁ v₁ a a') :
    RawGraphSquare D (D.comp u₂ u₁) (D.comp v₂ v₁) a a'' :=
  ⟨ExactMap.comp G.exactMap F.exactMap⟩

/-- Horizontal pasting of formed squares with a literally shared middle
vertical boundary. -/
def horizontal
    {u : D.Hom P P'}
    {v : D.Hom Q Q'}
    {w : D.Hom S S'}
    (F : RawGraphSquare D u v a a')
    (G : RawGraphSquare D v w b b') :
    RawGraphSquare D u w
      (RealizedGraph.comp b a)
      (RealizedGraph.comp b' a') :=
  ⟨ExactMap.horizontal F.exactMap G.exactMap⟩

/-- The horizontal unit square carried by any selected vertical arrow.  Its
raw witness map is the identity because verticals are fixed-carrier. -/
def unitSquare
    (u : D.Hom P P') :
    RawGraphSquare D u u
      (RealizedGraph.identity R X c)
      (RealizedGraph.identity R X c) :=
  ⟨ExactMap.identity (RealizedGraph.identity R X c)⟩

@[simp] theorem identitySquare_map
    (P : D.Packet c)
    (Q : D.Packet d)
    (a : RealizedGraph N R X c d)
    (w : a.Witness) :
    (identitySquare P Q a).map w = w :=
  rfl

@[simp] theorem verticalComp_map
    {u₁ : D.Hom P P'}
    {u₂ : D.Hom P' P''}
    {v₁ : D.Hom Q Q'}
    {v₂ : D.Hom Q' Q''}
    (G : RawGraphSquare D u₂ v₂ a' a'')
    (F : RawGraphSquare D u₁ v₁ a a')
    (w : a.Witness) :
    (verticalComp G F).map w = G.map (F.map w) :=
  rfl

@[simp] theorem unitSquare_map
    (u : D.Hom P P')
    (w : (RealizedGraph.identity R X c).Witness) :
    (unitSquare u).map w = w :=
  rfl

/-- Vertical left identity on supplied square maps.  The corresponding
boundary equality is `D.comp_id_left`. -/
theorem vertical_identity_left
    {u : D.Hom P P'}
    {v : D.Hom Q Q'}
    (F : RawGraphSquare D u v a a')
    (w : a.Witness) :
    (verticalComp (identitySquare P' Q' a') F).map w =
      F.map w :=
  rfl

/-- Vertical right identity on supplied square maps. -/
theorem vertical_identity_right
    {u : D.Hom P P'}
    {v : D.Hom Q Q'}
    (F : RawGraphSquare D u v a a')
    (w : a.Witness) :
    (verticalComp F (identitySquare P Q a)).map w =
      F.map w :=
  rfl

/-- Vertical associativity on supplied square maps. -/
theorem vertical_assoc
    {u₁ : D.Hom P P'}
    {u₂ : D.Hom P' P''}
    {u₃ : D.Hom P'' P'''}
    {v₁ : D.Hom Q Q'}
    {v₂ : D.Hom Q' Q''}
    {v₃ : D.Hom Q'' Q'''}
    (H : RawGraphSquare D u₃ v₃ a'' a''')
    (G : RawGraphSquare D u₂ v₂ a' a'')
    (F : RawGraphSquare D u₁ v₁ a a')
    (w : a.Witness) :
    (verticalComp (verticalComp H G) F).map w =
      (verticalComp H (verticalComp G F)).map w :=
  rfl

/-- Unit squares preserve vertical identity pointwise. -/
theorem unitSquare_identity
    (P : D.Packet c)
    (w : (RealizedGraph.identity R X c).Witness) :
    (unitSquare (D.id P)).map w =
      (identitySquare P P (RealizedGraph.identity R X c)).map w :=
  rfl

/-- Unit squares preserve vertical composition pointwise. -/
theorem unitSquare_comp
    (v : D.Hom P' P'')
    (u : D.Hom P P')
    (w : (RealizedGraph.identity R X c).Witness) :
    (unitSquare (D.comp v u)).map w =
      (verticalComp (unitSquare v) (unitSquare u)).map w :=
  rfl

/-- Horizontal identity-square composition is the identity on a composite
raw graph. -/
theorem horizontal_identity
    (P : D.Packet c)
    (Q : D.Packet d)
    (S : D.Packet e)
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (w : (RealizedGraph.comp b a).Witness) :
    (horizontal
      (identitySquare P Q a)
      (identitySquare Q S b)).map w =
      (identitySquare P S (RealizedGraph.comp b a)).map w :=
  ExactMap.horizontal_identity w

/-- Interchange for selected formed squares. -/
theorem interchange
    {u₁ : D.Hom P P'}
    {u₂ : D.Hom P' P''}
    {v₁ : D.Hom Q Q'}
    {v₂ : D.Hom Q' Q''}
    {w₁ : D.Hom S S'}
    {w₂ : D.Hom S' S''}
    (F₁ : RawGraphSquare D u₁ v₁ a a')
    (F₂ : RawGraphSquare D u₂ v₂ a' a'')
    (G₁ : RawGraphSquare D v₁ w₁ b b')
    (G₂ : RawGraphSquare D v₂ w₂ b' b'')
    (gamma : (RealizedGraph.comp b a).Witness) :
    (horizontal
      (verticalComp F₂ F₁)
      (verticalComp G₂ G₁)).map gamma =
      (verticalComp
        (horizontal F₂ G₂)
        (horizontal F₁ G₁)).map gamma :=
  ExactMap.interchange
    F₁.exactMap F₂.exactMap G₁.exactMap G₂.exactMap gamma

/-! ## Canonical horizontal coherence isomorphisms -/

/-- An invertible exact raw graph map.  General squares need not be
invertible; this structure is used only for the canonical unitors and
associator. -/
structure Iso
    (a a' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X c d) where
  equiv : a.Witness ≃ a'.Witness
  exact : IsExact ⟨equiv⟩

namespace Iso

/-- Forward exact map of an invertible square. -/
def toExactMap
    {a a' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X c d}
    (i : Iso a a') :
    ExactMap a a' :=
  ⟨⟨i.equiv⟩, i.exact⟩

/-- Inverse exact map. -/
def invExactMap
    {a a' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X c d}
    (i : Iso a a') :
    ExactMap a' a where
  candidate := ⟨i.equiv.symm⟩
  exact := by
    refine ⟨?_, ?_, ?_⟩
    · intro w
      exact
        (i.exact.source (i.equiv.symm w)).symm.trans
          (congrArg a'.source (i.equiv.apply_symm_apply w))
    · intro w
      exact
        (i.exact.result (i.equiv.symm w)).symm.trans
          (congrArg a'.result (i.equiv.apply_symm_apply w))
    · intro w
      have h := (i.exact.receipt (i.equiv.symm w)).symm
      exact h.trans
        (dependentApply_heq
          a'.receipt (i.equiv.apply_symm_apply w))

@[simp] theorem toExactMap_map
    {a a' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X c d}
    (i : Iso a a')
    (w : a.Witness) :
    i.toExactMap.map w = i.equiv w :=
  rfl

@[simp] theorem invExactMap_map
    {a a' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X c d}
    (i : Iso a a')
    (w : a'.Witness) :
    i.invExactMap.map w = i.equiv.symm w :=
  rfl

end Iso

/-- Lift the existing source unitor and all three of its exact preservation
laws. -/
def leftUnitorIso
    (a : RealizedGraph N R X c d) :
    Iso
      (RealizedGraph.comp a (RealizedGraph.identity R X c))
      a where
  equiv := RealizedGraph.leftUnitor a
  exact := by
    refine ⟨?_, ?_, ?_⟩
    · intro w
      exact (RealizedGraph.leftUnitor_source a w).symm
    · intro w
      exact (RealizedGraph.leftUnitor_result a w).symm
    · intro w
      exact (RealizedGraph.leftUnitor_receipt a w).symm

/-- Lift the existing target unitor. -/
def rightUnitorIso
    (a : RealizedGraph N R X c d) :
    Iso
      (RealizedGraph.comp (RealizedGraph.identity R X d) a)
      a where
  equiv := RealizedGraph.rightUnitor a
  exact := by
    refine ⟨?_, ?_, ?_⟩
    · intro w
      exact (RealizedGraph.rightUnitor_source a w).symm
    · intro w
      exact (RealizedGraph.rightUnitor_result a w).symm
    · intro w
      exact (RealizedGraph.rightUnitor_receipt a w).symm

/-- Lift the existing reassociation equivalence. -/
def associatorIso
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (g : RealizedGraph N R X e f) :
    Iso
      (RealizedGraph.comp (RealizedGraph.comp g b) a)
      (RealizedGraph.comp g (RealizedGraph.comp b a)) where
  equiv := RealizedGraph.associator a b g
  exact := by
    refine ⟨?_, ?_, ?_⟩
    · intro w
      exact (RealizedGraph.associator_source a b g w).symm
    · intro w
      exact (RealizedGraph.associator_result a b g w).symm
    · intro w
      exact (RealizedGraph.associator_receipt a b g w).symm

end RawGraphSquare
end VerificationKernel.Mechanics.Transport

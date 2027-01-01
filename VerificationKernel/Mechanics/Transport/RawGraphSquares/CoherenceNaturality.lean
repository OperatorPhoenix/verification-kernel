import VerificationKernel.Mechanics.Transport.RawGraphSquares.FormedSquaresAndIso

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

/-! ### Naturality of the canonical isomorphisms

The graph constructor uses one witness universe for both horizontal factors, so
the mixed unit and associativity laws are stated on the uniform carrier-sized
witness stratum.
-/

/-- Horizontal action of an exact map beside the source identity graph. -/
def sourceUnitWhisker
    {h h' : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d}
    (F : ExactMap h h') :
    ExactMap (RealizedGraph.comp h (RealizedGraph.identity R X c))
      (RealizedGraph.comp h' (RealizedGraph.identity R X c)) :=
  ExactMap.horizontal (ExactMap.identity (RealizedGraph.identity R X c)) F

/-- Horizontal action of an exact map beside the target identity graph. -/
def targetUnitWhisker
    {h h' : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d}
    (F : ExactMap h h') :
    ExactMap (RealizedGraph.comp (RealizedGraph.identity R X d) h)
      (RealizedGraph.comp (RealizedGraph.identity R X d) h') :=
  ExactMap.horizontal F (ExactMap.identity (RealizedGraph.identity R X d))

/-- Source-unitor naturality for every exact supplied map. -/
theorem leftUnitor_naturality
    {h h' : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d}
    (F : ExactMap h h')
    (w : (RealizedGraph.comp h (RealizedGraph.identity R X c)).Witness) :
    F.map ((leftUnitorIso h).equiv w) =
      (leftUnitorIso h').equiv ((sourceUnitWhisker F).map w) := by
  rcases w with ⟨x, wa, h⟩ | impossible | ⟨x, wa, h⟩
  · cases h; exact ExactMap.map_live F wa
  · exact nomatch impossible
  · cases h; exact ExactMap.map_nonlive F wa

/-- Target-unitor naturality for every exact supplied map. -/
theorem rightUnitor_naturality
    {h h' : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d}
    (F : ExactMap h h')
    (w : (RealizedGraph.comp (RealizedGraph.identity R X d) h).Witness) :
    F.map ((rightUnitorIso h).equiv w) =
      (rightUnitorIso h').equiv ((targetUnitWhisker F).map w) := by
  rcases w with ⟨wa, y, h⟩ | earlier | impossible
  · cases h; exact ExactMap.map_live F wa
  · exact ExactMap.map_nonlive F earlier
  · exact nomatch impossible.second

/-- Map a left-associated triple componentwise. -/
def leftAssociatedWhisker
    {a₀ a₁ : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d}
    {b₀ b₁ : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e}
    {g₀ g₁ : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X e f}
    (F : ExactMap a₀ a₁) (G : ExactMap b₀ b₁) (H : ExactMap g₀ g₁) :
    ExactMap (RealizedGraph.comp (RealizedGraph.comp g₀ b₀) a₀)
      (RealizedGraph.comp (RealizedGraph.comp g₁ b₁) a₁) :=
  ExactMap.horizontal F (ExactMap.horizontal G H)

/-- Map a right-associated triple componentwise. -/
def rightAssociatedWhisker
    {a₀ a₁ : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d}
    {b₀ b₁ : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e}
    {g₀ g₁ : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X e f}
    (F : ExactMap a₀ a₁) (G : ExactMap b₀ b₁) (H : ExactMap g₀ g₁) :
    ExactMap (RealizedGraph.comp g₀ (RealizedGraph.comp b₀ a₀))
      (RealizedGraph.comp g₁ (RealizedGraph.comp b₁ a₁)) :=
  ExactMap.horizontal (ExactMap.horizontal F G) H

/-- Naturality of the canonical witness associator. -/
theorem associator_naturality
    {a₀ a₁ : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d}
    {b₀ b₁ : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e}
    {g₀ g₁ : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X e f}
    (F : ExactMap a₀ a₁) (G : ExactMap b₀ b₁) (H : ExactMap g₀ g₁)
    (w : (RealizedGraph.comp (RealizedGraph.comp g₀ b₀) a₀).Witness) :
    (associatorIso a₁ b₁ g₁).equiv ((leftAssociatedWhisker F G H).map w) =
      (rightAssociatedWhisker F G H).map ((associatorIso a₀ b₀ g₀).equiv w) := by
  rcases w with ⟨wa, ⟨wb, wg, h₂⟩, h₁⟩ | earlier | ⟨wa, middle | final, h₁⟩ <;>
    simp [leftAssociatedWhisker, rightAssociatedWhisker, associatorIso,
      RealizedGraph.associator, RealizedGraph.associatorTo]

/-! ### Triangle and pentagon coherence -/

@[simp] theorem leftUnitorIso_mapLive
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (w : RealizedGraph.LivePullback (RealizedGraph.identity R X c) a) :
    (leftUnitorIso a).toExactMap.mapLive w = w.second := by
  apply Sum.inl.inj; rw [← ExactMap.map_live]; rfl

@[simp] theorem leftUnitorIso_mapNonlive
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (w : RealizedGraph.LiveNonlivePullback (RealizedGraph.identity R X c) a) :
    (leftUnitorIso a).toExactMap.mapNonlive (Sum.inr w) = w.second := by
  apply Sum.inr.inj; rw [← ExactMap.map_nonlive]; rfl

@[simp] theorem rightUnitorIso_mapLive
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (w : RealizedGraph.LivePullback a (RealizedGraph.identity R X d)) :
    (rightUnitorIso a).toExactMap.mapLive w = w.first := by
  apply Sum.inl.inj; rw [← ExactMap.map_live]; rfl

@[simp] theorem rightUnitorIso_mapNonlive
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (w : a.NonliveWitness) :
    (rightUnitorIso a).toExactMap.mapNonlive (Sum.inl w) = w := by
  apply Sum.inr.inj; rw [← ExactMap.map_nonlive]; rfl

@[simp] theorem associatorIso_mapLive
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (b : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e)
    (g : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X e f)
    (w : RealizedGraph.LivePullback a (RealizedGraph.comp g b)) :
    (associatorIso a b g).toExactMap.mapLive w =
      ⟨⟨w.first, w.second.first, w.middle_eq⟩, w.second.second, w.second.middle_eq⟩ := by
  apply Sum.inl.inj; rw [← ExactMap.map_live]; rfl

@[simp] theorem associatorIso_mapNonlive_earlier
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (b : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e)
    (g : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X e f)
    (w : a.NonliveWitness) :
    (associatorIso a b g).toExactMap.mapNonlive (Sum.inl w) = Sum.inl (Sum.inl w) := by
  apply Sum.inr.inj; rw [← ExactMap.map_nonlive]; rfl

@[simp] theorem associatorIso_mapNonlive_middle
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (b : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e)
    (g : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X e f)
    (w : RealizedGraph.LiveNonlivePullback a b) :
    (associatorIso a b g).toExactMap.mapNonlive
        (Sum.inr ⟨w.first, Sum.inl w.second, w.middle_eq⟩) =
      Sum.inl (Sum.inr w) := by
  apply Sum.inr.inj; rw [← ExactMap.map_nonlive]; rfl

@[simp] theorem associatorIso_mapNonlive_final
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (b : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e)
    (g : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X e f)
    (wa : a.LiveWitness) (wbg : RealizedGraph.LiveNonlivePullback b g)
    (h : a.liveTarget wa = b.liveSource wbg.first) :
    (associatorIso a b g).toExactMap.mapNonlive (Sum.inr ⟨wa, Sum.inr wbg, h⟩) =
      Sum.inr ⟨⟨wa, wbg.first, h⟩, wbg.second, wbg.middle_eq⟩ := by
  apply Sum.inr.inj; rw [← ExactMap.map_nonlive]; rfl

@[simp] theorem associatorIso_apply_live
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (b : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e)
    (g : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X e f)
    (w : RealizedGraph.LivePullback a (RealizedGraph.comp g b)) :
    (associatorIso a b g).equiv (Sum.inl w) =
      Sum.inl ⟨⟨w.first, w.second.first, w.middle_eq⟩, w.second.second, w.second.middle_eq⟩ := rfl

@[simp] theorem associatorIso_apply_earlier
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (b : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e)
    (g : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X e f)
    (w : a.NonliveWitness) :
    (associatorIso a b g).equiv (Sum.inr (Sum.inl w)) = Sum.inr (Sum.inl (Sum.inl w)) := rfl

@[simp] theorem associatorIso_apply_middle
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (b : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e)
    (g : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X e f)
    (w : RealizedGraph.LiveNonlivePullback a b) :
    (associatorIso a b g).equiv (Sum.inr (Sum.inr ⟨w.first, Sum.inl w.second, w.middle_eq⟩)) =
      Sum.inr (Sum.inl (Sum.inr w)) := rfl

@[simp] theorem associatorIso_apply_final
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (b : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e)
    (g : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X e f)
    (wa : a.LiveWitness) (wbg : RealizedGraph.LiveNonlivePullback b g)
    (h : a.liveTarget wa = b.liveSource wbg.first) :
    (associatorIso a b g).equiv (Sum.inr (Sum.inr ⟨wa, Sum.inr wbg, h⟩)) =
      Sum.inr (Sum.inr ⟨⟨wa, wbg.first, h⟩, wbg.second, wbg.middle_eq⟩) := rfl

/-- Triangle route through the associator and target unitor. -/
def triangleAssociatorRoute
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (b : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e) :
    ExactMap (RealizedGraph.comp (RealizedGraph.comp b (RealizedGraph.identity R X d)) a)
      (RealizedGraph.comp b a) :=
  ExactMap.comp (ExactMap.horizontal (rightUnitorIso a).toExactMap (ExactMap.identity b))
    (associatorIso a (RealizedGraph.identity R X d) b).toExactMap

/-- Triangle route through the source unitor. -/
def triangleUnitorRoute
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (b : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e) :
    ExactMap (RealizedGraph.comp (RealizedGraph.comp b (RealizedGraph.identity R X d)) a)
      (RealizedGraph.comp b a) :=
  ExactMap.horizontal (ExactMap.identity a) (leftUnitorIso b).toExactMap

/-- General unit triangle on the selected uniform witness stratum. -/
theorem triangle_coherence
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (b : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e)
    (w : (RealizedGraph.comp (RealizedGraph.comp b (RealizedGraph.identity R X d)) a).Witness) :
    (triangleAssociatorRoute a b).map w = (triangleUnitorRoute a b).map w := by
  rcases w with ⟨wa, ⟨x, wb, h₂⟩, h₁⟩ | earlier | ⟨wa, impossible | ⟨x, wb, h₂⟩, h₁⟩
  · cases h₂; simp [triangleAssociatorRoute, triangleUnitorRoute, associatorIso,
      RealizedGraph.associator, RealizedGraph.associatorTo, ExactMap.comp_map]
  · simp [triangleAssociatorRoute, triangleUnitorRoute, associatorIso,
      RealizedGraph.associator, RealizedGraph.associatorTo, ExactMap.comp_map]
  · exact nomatch impossible
  · cases h₂; simp [triangleAssociatorRoute, triangleUnitorRoute, associatorIso,
      RealizedGraph.associator, RealizedGraph.associatorTo, ExactMap.comp_map]

/-- Two-associator route around the four-arrow pentagon. -/
def pentagonShortRoute {k : Color}
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (b : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e)
    (g : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X e f)
    (h : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X f k) :
    ExactMap (RealizedGraph.comp (RealizedGraph.comp (RealizedGraph.comp h g) b) a)
      (RealizedGraph.comp h (RealizedGraph.comp g (RealizedGraph.comp b a))) :=
  ExactMap.comp (associatorIso (RealizedGraph.comp b a) g h).toExactMap
    (associatorIso a b (RealizedGraph.comp h g)).toExactMap

/-- Three-associator route around the four-arrow pentagon. -/
def pentagonLongRoute {k : Color}
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (b : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e)
    (g : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X e f)
    (h : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X f k) :
    ExactMap (RealizedGraph.comp (RealizedGraph.comp (RealizedGraph.comp h g) b) a)
      (RealizedGraph.comp h (RealizedGraph.comp g (RealizedGraph.comp b a))) :=
  ExactMap.comp (ExactMap.horizontal (associatorIso a b g).toExactMap (ExactMap.identity h))
    (ExactMap.comp (associatorIso a (RealizedGraph.comp g b) h).toExactMap
      (ExactMap.horizontal (ExactMap.identity a) (associatorIso b g h).toExactMap))

/-- General four-arrow pentagon on the selected uniform witness stratum. -/
theorem pentagon_coherence {k : Color}
    (a : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X c d)
    (b : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X d e)
    (g : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X e f)
    (h : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uCarrier} N R X f k)
    (w : (RealizedGraph.comp (RealizedGraph.comp (RealizedGraph.comp h g) b) a).Witness) :
    (pentagonShortRoute a b g h).map w = (pentagonLongRoute a b g h).map w := by
  rcases w with ⟨wa, ⟨wb, ⟨wg, wh, h₃⟩, h₂⟩, h₁⟩ | stopA |
    ⟨wa, stopB | ⟨wb, stopG | ⟨wg, stopH, h₃⟩, h₂⟩, h₁⟩ <;> rfl

end RawGraphSquare
end VerificationKernel.Mechanics.Transport

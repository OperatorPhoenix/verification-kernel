import VerificationKernel.Mechanics.Transport.RawGraphSquares.VerticalDoctrineAndExactMaps

universe uTag uPayload uColor uCarrier uReceipt uWitness uPacket uVertical

namespace VerificationKernel.Mechanics.Transport

namespace RawGraphSquare

variable {N : NonliveSignature.{uTag, uPayload}} {Color : Type uColor}
  {R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color}
  {X : Color → Type uCarrier} {c d e f : Color}

namespace ExactMap
variable {a a' a'' : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness} N R X c d}

/-! ## Horizontal pasting -/

/-- Extensionality for LIVE pullback witnesses, with proof fields discharged
by proof irrelevance. -/
theorem livePullback_ext
    {b :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X d e}
    (w w' : RealizedGraph.LivePullback a b)
    (hfirst : w.first = w'.first)
    (hsecond : w.second = w'.second) :
    w = w' := by
  cases w
  cases w'
  cases hfirst
  cases hsecond
  rfl

/-- Extensionality for LIVE-then-nonlive pullback witnesses. -/
theorem liveNonlivePullback_ext
    {b :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X d e}
    (w w' : RealizedGraph.LiveNonlivePullback a b)
    (hfirst : w.first = w'.first)
    (hsecond : w.second = w'.second) :
    w = w' := by
  cases w
  cases w'
  cases hfirst
  cases hsecond
  rfl

theorem receiptComp_heq
    {z z' : Endpoint N Color}
    {r r' : R.Receipt c (.live d)}
    {s : R.Receipt d z}
    {s' : R.Receipt d z'}
    (hz : z' = z)
    (hr : HEq r' r)
    (hs : HEq s' s) :
    HEq (R.comp r' s') (R.comp r s) := by
  cases hz
  cases hr
  cases hs
  rfl

/-- Convert a typed result to its literal receipt endpoint at a fixed target
color. -/
def resultEndpoint
    (d : Color) :
    TypedResult N (X d) → Endpoint N Color
  | .live _ => .live d
  | .nonlive tag payload => .nonlive tag payload

/-- The universal witness map between the short-circuit pullbacks. -/
def horizontalCandidate
    {b b' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X d e}
    (F : ExactMap a a')
    (G : ExactMap b b') :
    Candidate (RealizedGraph.comp b a) (RealizedGraph.comp b' a') where
  map
    | .inl w =>
        .inl
          ⟨F.mapLive w.first,
            G.mapLive w.second,
            (F.mapLive_target w.first).trans
              (w.middle_eq.trans
                (G.mapLive_source w.second).symm)⟩
    | .inr (.inl w) =>
        .inr (.inl (F.mapNonlive w))
    | .inr (.inr w) =>
        .inr
          (.inr
            ⟨F.mapLive w.first,
              G.mapNonlive w.second,
              (F.mapLive_target w.first).trans
                (w.middle_eq.trans
                  (G.mapNonlive_source w.second).symm)⟩)

/-- Horizontal pasting of exact raw graph maps. -/
def horizontal
    {b b' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X d e}
    (F : ExactMap a a')
    (G : ExactMap b b') :
    ExactMap (RealizedGraph.comp b a) (RealizedGraph.comp b' a') where
  candidate := horizontalCandidate F G
  exact := by
    refine ⟨?_, ?_, ?_⟩
    · intro w
      cases w with
      | inl w =>
          exact F.mapLive_source w.first
      | inr w =>
          cases w with
          | inl earlier =>
              exact F.mapNonlive_source earlier
          | inr later =>
              exact F.mapLive_source later.first
    · intro w
      cases w with
      | inl w =>
          exact congrArg TypedResult.live
            (G.mapLive_target w.second)
      | inr w =>
          cases w with
          | inl earlier =>
              simpa [
                RealizedGraph.result, RealizedGraph.comp,
                horizontalCandidate
              ] using
                F.mapNonlive_result earlier
          | inr later =>
              simpa [
                RealizedGraph.result, RealizedGraph.comp,
                horizontalCandidate
              ] using
                G.mapNonlive_result later.second
    · intro w
      cases w with
      | inl w =>
          exact receiptComp_heq
            rfl
            (F.mapLive_receipt w.first)
            (G.mapLive_receipt w.second)
      | inr w =>
          cases w with
          | inl earlier =>
              exact F.mapNonlive_receipt earlier
          | inr later =>
              have hresult := G.mapNonlive_result later.second
              have hendpoint :=
                congrArg (resultEndpoint (X := X) e) hresult
              exact receiptComp_heq
                hendpoint
                (F.mapLive_receipt later.first)
                (G.mapNonlive_receipt later.second)

@[simp] theorem horizontal_live
    {b b' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X d e}
    (F : ExactMap a a')
    (G : ExactMap b b')
    (w : RealizedGraph.LivePullback a b) :
    (horizontal F G).map (Sum.inl w) =
      Sum.inl
        ⟨F.mapLive w.first,
          G.mapLive w.second,
          (F.mapLive_target w.first).trans
            (w.middle_eq.trans
              (G.mapLive_source w.second).symm)⟩ :=
  rfl

@[simp] theorem horizontal_earlierNonlive
    {b b' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X d e}
    (F : ExactMap a a')
    (G : ExactMap b b')
    (w : a.NonliveWitness) :
    (horizontal F G).map (Sum.inr (Sum.inl w)) =
      Sum.inr (Sum.inl (F.mapNonlive w)) :=
  rfl

@[simp] theorem horizontal_laterNonlive
    {b b' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X d e}
    (F : ExactMap a a')
    (G : ExactMap b b')
    (w : RealizedGraph.LiveNonlivePullback a b) :
    (horizontal F G).map (Sum.inr (Sum.inr w)) =
      Sum.inr
        (Sum.inr
          ⟨F.mapLive w.first,
            G.mapNonlive w.second,
            (F.mapLive_target w.first).trans
              (w.middle_eq.trans
                (G.mapNonlive_source w.second).symm)⟩) :=
  rfl

@[simp] theorem horizontal_mapLive
    {b b' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X d e}
    (F : ExactMap a a')
    (G : ExactMap b b')
    (w : RealizedGraph.LivePullback a b) :
    (horizontal F G).mapLive w =
      ⟨F.mapLive w.first,
        G.mapLive w.second,
        (F.mapLive_target w.first).trans
          (w.middle_eq.trans
            (G.mapLive_source w.second).symm)⟩ := by
  apply Sum.inl.inj
  rw [← map_live, horizontal_live]

@[simp] theorem horizontal_mapNonlive_earlier
    {b b' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X d e}
    (F : ExactMap a a')
    (G : ExactMap b b')
    (w : a.NonliveWitness) :
    (horizontal F G).mapNonlive (Sum.inl w) =
      Sum.inl (F.mapNonlive w) := by
  apply Sum.inr.inj
  rw [← map_nonlive, horizontal_earlierNonlive]
  rfl

@[simp] theorem horizontal_mapNonlive_later
    {b b' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X d e}
    (F : ExactMap a a')
    (G : ExactMap b b')
    (w : RealizedGraph.LiveNonlivePullback a b) :
    (horizontal F G).mapNonlive (Sum.inr w) =
      Sum.inr
        ⟨F.mapLive w.first,
          G.mapNonlive w.second,
          (F.mapLive_target w.first).trans
            (w.middle_eq.trans
              (G.mapNonlive_source w.second).symm)⟩ := by
  apply Sum.inr.inj
  rw [← map_nonlive, horizontal_laterNonlive]
  rfl

/-- Horizontal pasting preserves identity maps pointwise. -/
theorem horizontal_identity
    {b :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X d e}
    (w : (RealizedGraph.comp b a).Witness) :
    (horizontal (identity a) (identity b)).map w = w := by
  cases w with
  | inl w =>
      rcases w with ⟨wa, wb, h⟩
      rfl
  | inr w =>
      cases w with
      | inl earlier => rfl
      | inr later =>
          rcases later with ⟨wa, wb, h⟩
          rfl

/-- Raw interchange: horizontal pasting commutes with vertical composition
on every realized witness. -/
theorem interchange
    {b b' b'' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X d e}
    (F₁ : ExactMap a a')
    (F₂ : ExactMap a' a'')
    (G₁ : ExactMap b b')
    (G₂ : ExactMap b' b'')
    (w : (RealizedGraph.comp b a).Witness) :
    (horizontal (comp F₂ F₁) (comp G₂ G₁)).map w =
      (comp (horizontal F₂ G₂) (horizontal F₁ G₁)).map w := by
  cases w with
  | inl w =>
      rcases w with ⟨wa, wb, h⟩
      simp only [horizontal_live, comp_mapLive, comp_map]
  | inr w =>
      cases w with
      | inl earlier =>
          exact congrArg (fun x => Sum.inr (Sum.inl x)) (comp_mapNonlive F₂ F₁ earlier)
      | inr later =>
          rcases later with ⟨wa, wb, h⟩
          refine congrArg (fun x => Sum.inr (Sum.inr x)) ?_
          apply liveNonlivePullback_ext
          · exact comp_mapLive F₂ F₁ wa
          · exact comp_mapNonlive G₂ G₁ wb

end ExactMap

end RawGraphSquare

end VerificationKernel.Mechanics.Transport

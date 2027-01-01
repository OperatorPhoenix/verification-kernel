import VerificationKernel.Mechanics.Transport.ReceiptGraph

/-!
# Selected fixed-carrier verticals and raw graph squares

F3 Unit 4.  This file forms the raw set/receipt square calculus over an
abstract composition-closed doctrine of packet presentations whose vertical
arrows do not change the underlying carrier.  A candidate square is merely a
supplied witness map.  It becomes an exact square only after preserving the
raw source, the complete `TypedResult`, and the dependent receipt.

The construction is deliberately raw and selected.  It does not form a
quotient-level double category, compose arbitrary F2 comparison records,
transport nonlive payloads, or assert equipment, companion, conjoint, or
packet-cell structure.
-/

universe
  uTag uPayload uColor uCarrier uReceipt uWitness
  uPacket uVertical

namespace VerificationKernel.Mechanics.Transport

/-! ## A selected fixed-carrier vertical doctrine -/

set_option linter.checkUnivs false in
/-- Packet presentations are indexed by the color of their unchanged raw
carrier.  Vertical arrows exist only inside one color and are supplied with
strictly associative composition and identities. -/
structure FixedCarrierVerticalDoctrine
    (Color : Type uColor) where
  Packet : Color → Type uPacket
  Hom : {c : Color} → Packet c → Packet c → Type uVertical
  id : {c : Color} → (P : Packet c) → Hom P P
  comp :
    {c : Color} → {P Q S : Packet c} →
      Hom Q S → Hom P Q → Hom P S
  comp_id_left :
    ∀ {c : Color} {P Q : Packet c} (v : Hom P Q),
      comp (id Q) v = v
  comp_id_right :
    ∀ {c : Color} {P Q : Packet c} (v : Hom P Q),
      comp v (id P) = v
  comp_assoc :
    ∀ {c : Color} {P Q S T : Packet c}
      (u : Hom S T) (v : Hom Q S) (w : Hom P Q),
      comp (comp u v) w = comp u (comp v w)

namespace RawGraphSquare

variable
    {N : NonliveSignature.{uTag, uPayload}}
    {Color : Type uColor}
    {R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color}
    {X : Color → Type uCarrier}
    {c d e f : Color}

/-- Heterogeneous congruence for a dependent function. -/
theorem dependentApply_heq
    {A : Sort uCarrier}
    {B : A → Sort uReceipt}
    (f : (x : A) → B x)
    {x y : A}
    (h : x = y) :
    HEq (f x) (f y) := by
  cases h
  exact HEq.rfl

/-! ## Candidate maps and exactness -/

/-- A square candidate contains only the supplied map on realized witnesses.
No commuting law is inferred from its endpoints. -/
structure Candidate
    (a a' : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
      N R X c d) where
  map : a.Witness → a'.Witness

/-- Exactness of a supplied candidate.  The target is the full typed result,
not merely its LIVE value, and receipt preservation is dependent. -/
structure IsExact
    {a a' : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
      N R X c d}
    (F : Candidate a a') : Prop where
  source :
    ∀ w, a'.source (F.map w) = a.source w
  result :
    ∀ w, a'.result (F.map w) = a.result w
  receipt :
    ∀ w, HEq (a'.receipt (F.map w)) (a.receipt w)

/-- A formed raw graph map: supplied witness data together with all three
exact square laws. -/
structure ExactMap
    (a a' : RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
      N R X c d) where
  candidate : Candidate a a'
  exact : IsExact candidate

namespace ExactMap

variable
    {a a' a'' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X c d}

/-- The witness function underlying an exact map. -/
abbrev map (F : ExactMap a a') : a.Witness → a'.Witness :=
  F.candidate.map

@[simp] theorem source
    (F : ExactMap a a') (w : a.Witness) :
    a'.source (F.map w) = a.source w :=
  F.exact.source w

@[simp] theorem result
    (F : ExactMap a a') (w : a.Witness) :
    a'.result (F.map w) = a.result w :=
  F.exact.result w

theorem receipt
    (F : ExactMap a a') (w : a.Witness) :
    HEq (a'.receipt (F.map w)) (a.receipt w) :=
  F.exact.receipt w

/-- Exact identity map. -/
def identity (a : RealizedGraph N R X c d) : ExactMap a a where
  candidate := ⟨id⟩
  exact := by
    refine ⟨?_, ?_, ?_⟩
    · intro w
      rfl
    · intro w
      rfl
    · intro w
      exact HEq.rfl

/-- Vertical composition of exact maps. -/
def comp (G : ExactMap a' a'') (F : ExactMap a a') :
    ExactMap a a'' where
  candidate := ⟨G.map ∘ F.map⟩
  exact := by
    refine ⟨?_, ?_, ?_⟩
    · intro w
      exact (G.source (F.map w)).trans (F.source w)
    · intro w
      exact (G.result (F.map w)).trans (F.result w)
    · intro w
      exact (G.receipt (F.map w)).trans (F.receipt w)

@[simp] theorem identity_map
    (a : RealizedGraph N R X c d) (w : a.Witness) :
    (identity a).map w = w :=
  rfl

@[simp] theorem comp_map
    (G : ExactMap a' a'') (F : ExactMap a a') (w : a.Witness) :
    (comp G F).map w = G.map (F.map w) :=
  rfl

/-- Exact maps obey vertical left identity pointwise. -/
theorem comp_identity_left
    (F : ExactMap a a') (w : a.Witness) :
    (comp (identity a') F).map w = F.map w :=
  rfl

/-- Exact maps obey vertical right identity pointwise. -/
theorem comp_identity_right
    (F : ExactMap a a') (w : a.Witness) :
    (comp F (identity a)).map w = F.map w :=
  rfl

/-- Exact-map vertical composition is strictly associative on witnesses. -/
theorem comp_assoc
    {a''' :
      RealizedGraph.{uTag, uPayload, uColor, uCarrier, uReceipt, uWitness}
        N R X c d}
    (H : ExactMap a'' a''')
    (G : ExactMap a' a'')
    (F : ExactMap a a')
    (w : a.Witness) :
    (comp (comp H G) F).map w =
      (comp H (comp G F)).map w :=
  rfl

/-! ### LIVE/nonlive reflection -/

/-- Exact full-result preservation forces a LIVE witness to remain LIVE. -/
def mapLive
    (F : ExactMap a a') (w : a.LiveWitness) :
    a'.LiveWitness :=
  match h : F.map (Sum.inl w) with
  | .inl w' => w'
  | .inr w' => by
      have hr := F.result (Sum.inl w)
      rw [h] at hr
      cases hr

/-- Exact full-result preservation forces a nonlive witness to remain
nonlive. -/
def mapNonlive
    (F : ExactMap a a') (w : a.NonliveWitness) :
    a'.NonliveWitness :=
  match h : F.map (Sum.inr w) with
  | .inl w' => by
      have hr := F.result (Sum.inr w)
      rw [h] at hr
      cases hr
  | .inr w' => w'

@[simp] theorem map_live
    (F : ExactMap a a') (w : a.LiveWitness) :
    F.map (Sum.inl w) = Sum.inl (F.mapLive w) := by
  unfold mapLive
  split
  · assumption
  · rename_i h
    have hr := F.result (Sum.inl w)
    rw [h] at hr
    cases hr

@[simp] theorem map_nonlive
    (F : ExactMap a a') (w : a.NonliveWitness) :
    F.map (Sum.inr w) = Sum.inr (F.mapNonlive w) := by
  unfold mapNonlive
  split
  · rename_i h
    have hr := F.result (Sum.inr w)
    rw [h] at hr
    cases hr
  · assumption

@[simp] theorem mapLive_source
    (F : ExactMap a a') (w : a.LiveWitness) :
    a'.liveSource (F.mapLive w) = a.liveSource w := by
  simpa [RealizedGraph.source] using F.source (Sum.inl w)

@[simp] theorem mapLive_target
    (F : ExactMap a a') (w : a.LiveWitness) :
    a'.liveTarget (F.mapLive w) = a.liveTarget w := by
  have h := F.result (Sum.inl w)
  rw [map_live] at h
  exact TypedResult.live.inj h

theorem mapLive_receipt
    (F : ExactMap a a') (w : a.LiveWitness) :
    HEq (a'.liveReceipt (F.mapLive w)) (a.liveReceipt w) := by
  have h := F.receipt (Sum.inl w)
  rw [map_live] at h
  exact h

@[simp] theorem mapNonlive_source
    (F : ExactMap a a') (w : a.NonliveWitness) :
    a'.nonliveSource (F.mapNonlive w) = a.nonliveSource w := by
  simpa [RealizedGraph.source] using F.source (Sum.inr w)

theorem mapNonlive_result
    (F : ExactMap a a') (w : a.NonliveWitness) :
    (TypedResult.nonlive
        (a'.nonliveTag (F.mapNonlive w))
        (a'.nonlivePayload (F.mapNonlive w)) :
      TypedResult N (X d)) =
      TypedResult.nonlive
        (a.nonliveTag w)
        (a.nonlivePayload w) := by
  have h := F.result (Sum.inr w)
  rw [map_nonlive] at h
  exact h

theorem mapNonlive_receipt
    (F : ExactMap a a') (w : a.NonliveWitness) :
    HEq
      (a'.nonliveReceipt (F.mapNonlive w))
      (a.nonliveReceipt w) := by
  have h := F.receipt (Sum.inr w)
  rw [map_nonlive] at h
  exact h

@[simp] theorem identity_mapLive
    (a : RealizedGraph N R X c d) (w : a.LiveWitness) :
    (identity a).mapLive w = w :=
  rfl

@[simp] theorem identity_mapNonlive
    (a : RealizedGraph N R X c d) (w : a.NonliveWitness) :
    (identity a).mapNonlive w = w :=
  rfl

@[simp] theorem comp_mapLive
    (G : ExactMap a' a'') (F : ExactMap a a') (w : a.LiveWitness) :
    (comp G F).mapLive w = G.mapLive (F.mapLive w) := by
  apply Sum.inl.inj
  rw [← map_live, comp_map, map_live, map_live]

@[simp] theorem comp_mapNonlive
    (G : ExactMap a' a'') (F : ExactMap a a') (w : a.NonliveWitness) :
    (comp G F).mapNonlive w =
      G.mapNonlive (F.mapNonlive w) := by
  apply Sum.inr.inj
  rw [← map_nonlive, comp_map, map_nonlive, map_nonlive]

end ExactMap
end RawGraphSquare
end VerificationKernel.Mechanics.Transport

import VerificationKernel.Mechanics.Transport.ReceiptGraph.TypedResultAndReceiptAlgebra

/-!
# Receipt graph: split realized graphs, composition, and semantic determinism

Split realized graphs (`RealizedGraph`), short-circuit raw composition (`comp`),
source totality and semantic determinism preservation, and the induced total
semantic outcome (`semanticOutcome`).
-/

universe uTag uPayload uColor uCarrier uSource uTarget uReceipt uWitness

namespace VerificationKernel.Mechanics.Transport

/-! ## Split realized graphs and exact raw composition -/

/-- A receipt-bearing raw graph with LIVE and nonlive witnesses stored in
separate fibers.  Dependent receipt fields make source/end typing part of
formation rather than a later proposition. -/
structure RealizedGraph
    (N : NonliveSignature.{uTag, uPayload})
    {Color : Type uColor}
    (R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color)
    (X : Color → Type uCarrier)
    (c d : Color) where
  LiveWitness : Type uWitness
  liveSource : LiveWitness → X c
  liveTarget : LiveWitness → X d
  liveReceipt : (w : LiveWitness) → R.Receipt c (.live d)
  NonliveWitness : Type uWitness
  nonliveSource : NonliveWitness → X c
  nonliveTag : NonliveWitness → N.Tag
  nonlivePayload :
    (w : NonliveWitness) → N.Payload (nonliveTag w)
  nonliveReceipt :
    (w : NonliveWitness) →
      R.Receipt c (.nonlive (nonliveTag w) (nonlivePayload w))

namespace RealizedGraph

variable
    {N : NonliveSignature.{uTag, uPayload}}
    {Color : Type uColor}
    {R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color}
    {X : Color → Type uCarrier}
    {c d e f : Color}

/-- The total witness roster, retaining the LIVE/nonlive split. -/
abbrev Witness
    (a : RealizedGraph N R X c d) :=
  Sum a.LiveWitness a.NonliveWitness

/-- Total attempted-source view. -/
def source
    (a : RealizedGraph N R X c d) :
    a.Witness → X c
  | .inl w => a.liveSource w
  | .inr w => a.nonliveSource w

/-- Total typed semantic-result view. -/
def result
    (a : RealizedGraph N R X c d) :
    a.Witness → TypedResult N (X d)
  | .inl w => .live (a.liveTarget w)
  | .inr w => .nonlive (a.nonliveTag w) (a.nonlivePayload w)

/-- Total literal receipt-endpoint view. -/
def endpoint
    (a : RealizedGraph N R X c d) :
    a.Witness → Endpoint N Color
  | .inl _ => .live d
  | .inr w => .nonlive (a.nonliveTag w) (a.nonlivePayload w)

/-- Total dependent receipt view. -/
def receipt
    (a : RealizedGraph N R X c d) :
    (w : a.Witness) → R.Receipt c (a.endpoint w)
  | .inl w => a.liveReceipt w
  | .inr w => a.nonliveReceipt w

/-- LIVE pullback witnesses for `b` after `a`. -/
structure LivePullback
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e) where
  first : a.LiveWitness
  second : b.LiveWitness
  middle_eq : a.liveTarget first = b.liveSource second

/-- LIVE-then-nonlive pullback witnesses for `b` after `a`. -/
structure LiveNonlivePullback
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e) where
  first : a.LiveWitness
  second : b.NonliveWitness
  middle_eq : a.liveTarget first = b.nonliveSource second

/-- Raw short-circuit composition.  Earlier nonlive witnesses are carried
unchanged; only a LIVE first witness admits a second witness and receipt
concatenation. -/
def comp
    (b : RealizedGraph N R X d e)
    (a : RealizedGraph N R X c d) :
    RealizedGraph N R X c e where
  LiveWitness := LivePullback a b
  liveSource w := a.liveSource w.first
  liveTarget w := b.liveTarget w.second
  liveReceipt w :=
    R.comp (a.liveReceipt w.first) (b.liveReceipt w.second)
  NonliveWitness :=
    Sum a.NonliveWitness (LiveNonlivePullback a b)
  nonliveSource
    | .inl w => a.nonliveSource w
    | .inr w => a.liveSource w.first
  nonliveTag
    | .inl w => a.nonliveTag w
    | .inr w => b.nonliveTag w.second
  nonlivePayload
    | .inl w => a.nonlivePayload w
    | .inr w => b.nonlivePayload w.second
  nonliveReceipt
    | .inl w => a.nonliveReceipt w
    | .inr w =>
        R.comp (a.liveReceipt w.first) (b.nonliveReceipt w.second)

@[simp] theorem comp_earlierNonlive_source
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (w : a.NonliveWitness) :
    (comp b a).source (Sum.inr (Sum.inl w)) =
      a.source (Sum.inr w) :=
  rfl

@[simp] theorem comp_earlierNonlive_result
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (w : a.NonliveWitness) :
    (comp b a).result (Sum.inr (Sum.inl w)) =
      TypedResult.nonlive
        (a.nonliveTag w) (a.nonlivePayload w) :=
  rfl

/-- An earlier nonlive receipt is literally retained; no receipt from `b`
is executed or appended. -/
@[simp] theorem comp_earlierNonlive_receipt
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (w : a.NonliveWitness) :
    (comp b a).receipt (Sum.inr (Sum.inl w)) =
      a.receipt (Sum.inr w) :=
  rfl

@[simp] theorem comp_live_receipt
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (w : LivePullback a b) :
    (comp b a).receipt (Sum.inl w) =
      R.comp (a.liveReceipt w.first) (b.liveReceipt w.second) :=
  rfl

@[simp] theorem comp_laterNonlive_receipt
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (w : LiveNonlivePullback a b) :
    (comp b a).receipt (Sum.inr (Sum.inr w)) =
      R.comp (a.liveReceipt w.first) (b.nonliveReceipt w.second) :=
  rfl

/-! ## Source totality and semantic determinism -/

/-- Every attempted source has at least one raw witness. -/
def SourceTotal
    (a : RealizedGraph N R X c d) : Prop :=
  Function.Surjective a.source

/-- All witnesses over one source have the same exact typed semantic
outcome, while their receipts may remain nonthin. -/
def SemanticDeterministic
    (a : RealizedGraph N R X c d) : Prop :=
  ∀ w w' : a.Witness,
    a.source w = a.source w' →
      a.result w = a.result w'

/-- Short-circuit composition preserves attempted-source totality. -/
theorem comp_sourceTotal
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (ha : a.SourceTotal)
    (hb : b.SourceTotal) :
    (comp b a).SourceTotal := by
  intro x
  obtain ⟨wa, hwa⟩ := ha x
  cases wa with
  | inl la =>
      obtain ⟨wb, hwb⟩ := hb (a.liveTarget la)
      cases wb with
      | inl lb =>
          refine ⟨Sum.inl ⟨la, lb, hwb.symm⟩, ?_⟩
          exact hwa
      | inr nb =>
          refine
            ⟨Sum.inr (Sum.inr ⟨la, nb, hwb.symm⟩), ?_⟩
          exact hwa
  | inr na =>
      refine ⟨Sum.inr (Sum.inl na), ?_⟩
      exact hwa

/-- Short-circuit composition preserves raw semantic determinism. -/
theorem comp_semanticDeterministic
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (ha : a.SemanticDeterministic)
    (hb : b.SemanticDeterministic) :
    (comp b a).SemanticDeterministic := by
  rintro (l | e | l) (l' | e' | l') hsource
  · exact hb (.inl l.second) (.inl l'.second)
      (l.middle_eq.symm.trans ((TypedResult.live.inj (ha (.inl l.first) (.inl l'.first) hsource)).trans l'.middle_eq))
  · cases ha (.inl l.first) (.inr e') hsource
  · cases hb (.inl l.second) (.inr l'.second)
      (l.middle_eq.symm.trans ((TypedResult.live.inj (ha (.inl l.first) (.inl l'.first) hsource)).trans l'.middle_eq))
  · cases ha (.inr e) (.inl l'.first) hsource
  · simpa [result, comp] using ha (.inr e) (.inr e') hsource
  · cases ha (.inr e) (.inl l'.first) hsource
  · cases hb (.inr l.second) (.inl l'.second)
      (l.middle_eq.symm.trans ((TypedResult.live.inj (ha (.inl l.first) (.inl l'.first) hsource)).trans l'.middle_eq))
  · cases ha (.inl l.first) (.inr e') hsource
  · simpa [result, comp] using hb (.inr l.second) (.inr l'.second)
      (l.middle_eq.symm.trans ((TypedResult.live.inj (ha (.inl l.first) (.inl l'.first) hsource)).trans l'.middle_eq))

/-! ## Induced total semantic outcome -/

/-- The unique semantic outcome selected from an explicit source-surjectivity
witness.  This is the only choice-bearing construction in Unit 1. -/
noncomputable def semanticOutcome
    (a : RealizedGraph N R X c d)
    (htotal : a.SourceTotal)
    (_hdet : a.SemanticDeterministic) :
    X c → TypedResult N (X d) :=
  fun x => a.result (Classical.choose (htotal x))

/-- Every raw witness computes the induced semantic outcome at its source. -/
theorem semanticOutcome_source
    (a : RealizedGraph N R X c d)
    (htotal : a.SourceTotal)
    (hdet : a.SemanticDeterministic)
    (w : a.Witness) :
    semanticOutcome a htotal hdet (a.source w) =
      a.result w := by
  apply hdet
  exact Classical.choose_spec (htotal (a.source w))

/-- Source-reindexed form of `semanticOutcome_source`. -/
theorem semanticOutcome_of_source_eq
    (a : RealizedGraph N R X c d)
    (htotal : a.SourceTotal)
    (hdet : a.SemanticDeterministic)
    (w : a.Witness)
    {x : X c}
    (hsource : a.source w = x) :
    semanticOutcome a htotal hdet x = a.result w := by
  rw [← hsource]
  exact semanticOutcome_source a htotal hdet w

/-- The semantic outcome of raw graph composition is exactly absorbing
Kleisli composition. -/
theorem comp_semanticOutcome
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (haTotal : a.SourceTotal)
    (haDet : a.SemanticDeterministic)
    (hbTotal : b.SourceTotal)
    (hbDet : b.SemanticDeterministic)
    (x : X c) :
    semanticOutcome
        (comp b a)
        (comp_sourceTotal a b haTotal hbTotal)
        (comp_semanticDeterministic a b haDet hbDet)
        x =
      TypedResult.bind
        (semanticOutcome a haTotal haDet x)
        (semanticOutcome b hbTotal hbDet) := by
  obtain ⟨wa, hwa⟩ := haTotal x
  rw [semanticOutcome_of_source_eq a haTotal haDet wa hwa]
  cases wa with
  | inl la =>
      simp only [result, TypedResult.bind]
      obtain ⟨wb, hwb⟩ := hbTotal (a.liveTarget la)
      rw [semanticOutcome_of_source_eq b hbTotal hbDet wb hwb]
      cases wb with
      | inl lb =>
          rw [semanticOutcome_of_source_eq (comp b a) (comp_sourceTotal a b haTotal hbTotal)
            (comp_semanticDeterministic a b haDet hbDet) (.inl ⟨la, lb, hwb.symm⟩) hwa]; rfl
      | inr nb =>
          rw [semanticOutcome_of_source_eq (comp b a) (comp_sourceTotal a b haTotal hbTotal)
            (comp_semanticDeterministic a b haDet hbDet) (.inr (.inr ⟨la, nb, hwb.symm⟩)) hwa]; rfl
  | inr na =>
      simp only [result, TypedResult.bind]
      rw [semanticOutcome_of_source_eq (comp b a) (comp_sourceTotal a b haTotal hbTotal)
        (comp_semanticDeterministic a b haDet hbDet) (.inr (.inl na)) hwa]; rfl

end RealizedGraph

end VerificationKernel.Mechanics.Transport

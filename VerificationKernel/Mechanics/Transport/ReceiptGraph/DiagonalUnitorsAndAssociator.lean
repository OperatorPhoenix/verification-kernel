import VerificationKernel.Mechanics.Transport.ReceiptGraph.RealizedGraphAndSemantics

/-!
# Receipt graph: LIVE diagonal, canonical unitors, and associator

The full LIVE diagonal identity graph, canonical left/right unitor witness
equivalences, and the canonical associator with receipt coherence.
-/

universe uTag uPayload uColor uCarrier uSource uTarget uReceipt uWitness

namespace VerificationKernel.Mechanics.Transport

namespace RealizedGraph

variable
    {N : NonliveSignature.{uTag, uPayload}}
    {Color : Type uColor}
    {R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color}
    {X : Color → Type uCarrier}
    {c d e f : Color}

/-! ## Full LIVE diagonal and canonical unitors -/

/-- The full LIVE diagonal.  It contains one LIVE witness at every source
and no nonlive witness. -/
def identity
    (R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color)
    (X : Color → Type uCarrier)
    (c : Color) :
    RealizedGraph N R X c c where
  LiveWitness := X c
  liveSource x := x
  liveTarget x := x
  liveReceipt _ := R.id c
  NonliveWitness := NoWitness
  nonliveSource w := nomatch w
  nonliveTag w := nomatch w
  nonlivePayload w := nomatch w
  nonliveReceipt w := nomatch w

theorem identity_sourceTotal
    (R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color)
    (X : Color → Type uCarrier)
    (c : Color) :
    (identity R X c).SourceTotal := by
  intro x
  exact ⟨Sum.inl x, rfl⟩

theorem identity_semanticDeterministic
    (R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color)
    (X : Color → Type uCarrier)
    (c : Color) :
    (identity R X c).SemanticDeterministic := by
  intro w w' hsource
  cases w with
  | inl x =>
      cases w' with
      | inl y =>
          exact congrArg TypedResult.live hsource
      | inr impossible =>
          exact nomatch impossible
  | inr impossible =>
      exact nomatch impossible

theorem identity_semanticOutcome
    (R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color)
    (X : Color → Type uCarrier)
    (c : Color)
    (x : X c) :
    semanticOutcome
        (identity R X c)
        (identity_sourceTotal R X c)
        (identity_semanticDeterministic R X c)
        x =
      TypedResult.live x := by
  exact
    semanticOutcome_of_source_eq
      (identity R X c)
      (identity_sourceTotal R X c)
      (identity_semanticDeterministic R X c)
      (Sum.inl x)
      rfl

/-- Canonical source-unit witness map:
`a ⋆ 1_c → a`. -/
def leftUnitorTo
    (a : RealizedGraph N R X c d) :
    (comp a (identity R X c)).Witness → a.Witness
  | .inl w => .inl w.second
  | .inr (.inl impossible) => nomatch impossible
  | .inr (.inr w) => .inr w.second

/-- Inverse source-unit witness map. -/
def leftUnitorInv
    (a : RealizedGraph N R X c d) :
    a.Witness → (comp a (identity R X c)).Witness
  | .inl w =>
      .inl ⟨a.liveSource w, w, rfl⟩
  | .inr w =>
      .inr (.inr ⟨a.nonliveSource w, w, rfl⟩)

/-- Canonical source unitor. -/
def leftUnitor
    (a : RealizedGraph N R X c d) :
    (comp a (identity R X c)).Witness ≃ a.Witness where
  toFun := leftUnitorTo a
  invFun := leftUnitorInv a
  left_inv := by
    intro w
    cases w with
    | inl w =>
        rcases w with ⟨x, w, h⟩
        cases h
        rfl
    | inr w =>
        cases w with
        | inl impossible => exact nomatch impossible
        | inr w =>
            rcases w with ⟨x, w, h⟩
            cases h
            rfl
  right_inv := by
    intro w
    cases w <;> rfl

theorem leftUnitor_source
    (a : RealizedGraph N R X c d)
    (w : (comp a (identity R X c)).Witness) :
    (comp a (identity R X c)).source w =
      a.source (leftUnitor a w) := by
  cases w with
  | inl w => exact w.middle_eq
  | inr w =>
      cases w with
      | inl impossible => exact nomatch impossible
      | inr w => exact w.middle_eq

theorem leftUnitor_result
    (a : RealizedGraph N R X c d)
    (w : (comp a (identity R X c)).Witness) :
    (comp a (identity R X c)).result w =
      a.result (leftUnitor a w) := by
  cases w with
  | inl _ => rfl
  | inr w =>
      cases w with
      | inl impossible => exact nomatch impossible
      | inr _ => rfl

theorem leftUnitor_receipt
    (a : RealizedGraph N R X c d)
    (w : (comp a (identity R X c)).Witness) :
    HEq
      ((comp a (identity R X c)).receipt w)
      (a.receipt (leftUnitor a w)) := by
  cases w with
  | inl w =>
      exact heq_of_eq (R.comp_id_left (a.liveReceipt w.second))
  | inr w =>
      cases w with
      | inl impossible => exact nomatch impossible
      | inr w =>
          exact heq_of_eq
            (R.comp_id_left (a.nonliveReceipt w.second))

/-- Canonical target-unit witness map:
`1_d ⋆ a → a`. -/
def rightUnitorTo
    (a : RealizedGraph N R X c d) :
    (comp (identity R X d) a).Witness → a.Witness
  | .inl w => .inl w.first
  | .inr (.inl w) => .inr w
  | .inr (.inr impossible) => nomatch impossible.second

/-- Inverse target-unit witness map. -/
def rightUnitorInv
    (a : RealizedGraph N R X c d) :
    a.Witness → (comp (identity R X d) a).Witness
  | .inl w =>
      .inl ⟨w, a.liveTarget w, rfl⟩
  | .inr w =>
      .inr (.inl w)

/-- Canonical target unitor. -/
def rightUnitor
    (a : RealizedGraph N R X c d) :
    (comp (identity R X d) a).Witness ≃ a.Witness where
  toFun := rightUnitorTo a
  invFun := rightUnitorInv a
  left_inv := by
    intro w
    cases w with
    | inl w =>
        rcases w with ⟨w, y, h⟩
        cases h
        rfl
    | inr w =>
        cases w with
        | inl w => rfl
        | inr impossible => exact nomatch impossible.second
  right_inv := by
    intro w
    cases w <;> rfl

theorem rightUnitor_source
    (a : RealizedGraph N R X c d)
    (w : (comp (identity R X d) a).Witness) :
    (comp (identity R X d) a).source w =
      a.source (rightUnitor a w) := by
  cases w with
  | inl _ => rfl
  | inr w =>
      cases w with
      | inl _ => rfl
      | inr impossible => exact nomatch impossible.second

theorem rightUnitor_result
    (a : RealizedGraph N R X c d)
    (w : (comp (identity R X d) a).Witness) :
    (comp (identity R X d) a).result w =
      a.result (rightUnitor a w) := by
  cases w with
  | inl w =>
      exact congrArg TypedResult.live w.middle_eq.symm
  | inr w =>
      cases w with
      | inl _ => rfl
      | inr impossible => exact nomatch impossible.second

theorem rightUnitor_receipt
    (a : RealizedGraph N R X c d)
    (w : (comp (identity R X d) a).Witness) :
    HEq
      ((comp (identity R X d) a).receipt w)
      (a.receipt (rightUnitor a w)) := by
  cases w with
  | inl w =>
      exact heq_of_eq (R.comp_id_right (a.liveReceipt w.first))
  | inr w =>
      cases w with
      | inl _ => exact HEq.rfl
      | inr impossible => exact nomatch impossible.second

/-! ## Canonical associator -/

/-- Reassociate a three-stage witness by preserving its flattened case:
earlier nonlive, LIVE-then-nonlive, or two LIVE stages followed by the final
outcome. -/
def associatorTo
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (g : RealizedGraph N R X e f) :
    (comp (comp g b) a).Witness →
      (comp g (comp b a)).Witness
  | .inl w =>
      .inl
        ⟨⟨w.first, w.second.first, w.middle_eq⟩,
          w.second.second,
          w.second.middle_eq⟩
  | .inr (.inl earlier) =>
      .inr (.inl (.inl earlier))
  | .inr (.inr ⟨first, .inl middleNonlive, middle_eq⟩) =>
      .inr
        (.inl
          (.inr
            ⟨first, middleNonlive, middle_eq⟩))
  | .inr (.inr ⟨first, .inr finalNonlive, middle_eq⟩) =>
      .inr
        (.inr
          ⟨⟨first, finalNonlive.first, middle_eq⟩,
            finalNonlive.second,
            finalNonlive.middle_eq⟩)

/-- Inverse reassociation of a three-stage witness. -/
def associatorInv
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (g : RealizedGraph N R X e f) :
    (comp g (comp b a)).Witness →
      (comp (comp g b) a).Witness
  | .inl w =>
      .inl
        ⟨w.first.first,
          ⟨w.first.second, w.second, w.middle_eq⟩,
          w.first.middle_eq⟩
  | .inr (.inl (.inl earlier)) =>
      .inr (.inl earlier)
  | .inr (.inl (.inr middleNonlive)) =>
      .inr
        (.inr
          ⟨middleNonlive.first,
            .inl middleNonlive.second,
            middleNonlive.middle_eq⟩)
  | .inr (.inr finalNonlive) =>
      .inr
        (.inr
          ⟨finalNonlive.first.first,
            .inr
              ⟨finalNonlive.first.second,
                finalNonlive.second,
                finalNonlive.middle_eq⟩,
            finalNonlive.first.middle_eq⟩)

/-- Canonical witness associator.  Pentagon and triangle coherence are
deliberately deferred beyond Unit 1. -/
def associator
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (g : RealizedGraph N R X e f) :
    (comp (comp g b) a).Witness ≃
      (comp g (comp b a)).Witness where
  toFun := associatorTo a b g
  invFun := associatorInv a b g
  left_inv := by
    intro w
    cases w with
    | inl _ => rfl
    | inr w =>
        cases w with
        | inl _ => rfl
        | inr w =>
            rcases w with ⟨first, second, middle_eq⟩
            cases second <;> rfl
  right_inv := by
    intro w
    cases w with
    | inl _ => rfl
    | inr w =>
        cases w with
        | inl w =>
            cases w <;> rfl
        | inr _ => rfl

theorem associator_source
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (g : RealizedGraph N R X e f)
    (w : (comp (comp g b) a).Witness) :
    (comp (comp g b) a).source w =
      (comp g (comp b a)).source (associator a b g w) := by
  cases w with
  | inl _ => rfl
    | inr w =>
        cases w with
        | inl _ => rfl
        | inr w =>
          rcases w with ⟨first, second, middle_eq⟩
          cases second <;> rfl

theorem associator_result
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (g : RealizedGraph N R X e f)
    (w : (comp (comp g b) a).Witness) :
    (comp (comp g b) a).result w =
      (comp g (comp b a)).result (associator a b g w) := by
  cases w with
  | inl _ => rfl
    | inr w =>
        cases w with
        | inl _ => rfl
        | inr w =>
          rcases w with ⟨first, second, middle_eq⟩
          cases second <;> rfl

theorem associator_receipt
    (a : RealizedGraph N R X c d)
    (b : RealizedGraph N R X d e)
    (g : RealizedGraph N R X e f)
    (w : (comp (comp g b) a).Witness) :
    HEq
      ((comp (comp g b) a).receipt w)
      ((comp g (comp b a)).receipt (associator a b g w)) := by
  cases w with
  | inl w =>
      exact heq_of_eq
        (R.comp_assoc
          (a.liveReceipt w.first)
          (b.liveReceipt w.second.first)
          (g.liveReceipt w.second.second)).symm
  | inr w =>
      cases w with
      | inl _ => exact HEq.rfl
      | inr w =>
          rcases w with ⟨first, second, middle_eq⟩
          cases second with
          | inl _ => exact HEq.rfl
          | inr finalNonlive =>
              exact heq_of_eq
                (R.comp_assoc
                  (a.liveReceipt first)
                  (b.liveReceipt finalNonlive.first)
                  (g.nonliveReceipt finalNonlive.second)).symm

end RealizedGraph

end VerificationKernel.Mechanics.Transport

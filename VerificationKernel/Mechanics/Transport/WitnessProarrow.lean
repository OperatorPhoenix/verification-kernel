import VerificationKernel.Mechanics.Transport.GraphDescent

/-!
# Discrete witness proarrows and thin support

F3 Unit 3.  A witness matrix retains literal graph witnesses, while its thin
support remembers only whether a fiber is inhabited.  The two companion
criteria are proved separately: thin representation sees source coverage and
target constancy, whereas witness representation also sees multiplicity.

This file introduces no categorical proarrow machinery, witness quotient,
graph square, vertical comparison, equipment, support birth, or F3 Unit 4
structure.
-/

universe uWitness uSource uTarget
  uTag uPayload uColor uCarrier uReceipt uGraphWitness

namespace VerificationKernel.Mechanics.Transport

/-! ## Generic discrete witness matrices -/

/-- The literal witness fiber of a span of functions `source` and `target`. -/
abbrev WitnessFiber
    {W : Type uWitness}
    {S : Type uSource}
    {T : Type uTarget}
    (source : W → S)
    (target : W → T)
    (x : S)
    (z : T) :=
  {w : W // source w = x ∧ target w = z}

/-- Truth-valued support is the mere inhabitation reflection of a witness
fiber.  It deliberately forgets witness multiplicity. -/
def TruthSupport
    {W : Type uWitness}
    {S : Type uSource}
    {T : Type uTarget}
    (source : W → S)
    (target : W → T)
    (x : S)
    (z : T) : Prop :=
  Nonempty (WitnessFiber source target x z)

/-- A truth-valued matrix is the graph relation of a total function. -/
def ThinCompanion
    {S : Type uSource}
    {T : Type uTarget}
    (support : S → T → Prop) : Prop :=
  ∃ represented : S → T,
    ∀ x z, support x z ↔ represented x = z

/-- A Set-valued witness matrix is a discrete companion when its truth
support is a function graph and every literal witness fiber is subsingleton.
Empty off-graph entries are therefore allowed and remain defined. -/
def WitnessCompanion
    {S : Type uSource}
    {T : Type uTarget}
    (fiber : S → T → Type uWitness) : Prop :=
  ∃ represented : S → T,
    (∀ x z, Nonempty (fiber x z) ↔ represented x = z) ∧
      ∀ x z, Subsingleton (fiber x z)

/-- Thin representation of a literal witness matrix is exactly source
coverage plus constancy of the target on source fibers. -/
theorem truthSupport_companion_iff
    {W : Type uWitness}
    {S : Type uSource}
    {T : Type uTarget}
    (source : W → S)
    (target : W → T) :
    ThinCompanion (TruthSupport source target) ↔
      Function.Surjective source ∧
        ∀ ⦃w w' : W⦄,
          source w = source w' →
            target w = target w' := by
  constructor
  · rintro ⟨represented, represents⟩
    constructor
    · intro x
      obtain ⟨fiber⟩ :=
        (represents x (represented x)).2 rfl
      exact ⟨fiber.1, fiber.2.1⟩
    · intro w w' hsource
      have left :
          represented (source w) = target w :=
        (represents (source w) (target w)).1
          ⟨⟨w, rfl, rfl⟩⟩
      have right :
          represented (source w') = target w' :=
        (represents (source w') (target w')).1
          ⟨⟨w', rfl, rfl⟩⟩
      rw [hsource] at left
      exact left.symm.trans right
  · rintro ⟨surjective, constant⟩
    classical
    let selected : S → W :=
      fun x => Classical.choose (surjective x)
    have selected_source (x : S) :
        source (selected x) = x :=
      Classical.choose_spec (surjective x)
    refine
      ⟨fun x => target (selected x), ?_⟩
    intro x z
    constructor
    · rintro ⟨fiber⟩
      have targetEq :
          target fiber.1 = target (selected x) :=
        constant (fiber.2.1.trans (selected_source x).symm)
      exact targetEq.symm.trans fiber.2.2
    · intro representedEq
      exact
        ⟨⟨selected x,
          selected_source x,
          representedEq⟩⟩

/-- A literal witness matrix is a companion exactly when its source leg is
bijective.  The target determines the represented function after the unique
source witness has been selected. -/
theorem witnessFiber_companion_iff
    {W : Type uWitness}
    {S : Type uSource}
    {T : Type uTarget}
    (source : W → S)
    (target : W → T) :
    WitnessCompanion (WitnessFiber source target) ↔
      Function.Bijective source := by
  constructor
  · rintro ⟨represented, represents, fibersSubsingleton⟩
    constructor
    · intro w w' hsource
      have leftTarget :
          represented (source w) = target w :=
        (represents (source w) (target w)).1
          ⟨⟨w, rfl, rfl⟩⟩
      have rightTarget :
          represented (source w') = target w' :=
        (represents (source w') (target w')).1
          ⟨⟨w', rfl, rfl⟩⟩
      have targetEq : target w = target w' := by
        rw [hsource] at leftTarget
        exact leftTarget.symm.trans rightTarget
      let left :
          WitnessFiber source target (source w) (target w) :=
        ⟨w, rfl, rfl⟩
      let right :
          WitnessFiber source target (source w) (target w) :=
        ⟨w', hsource.symm, targetEq.symm⟩
      letI :=
        fibersSubsingleton (source w) (target w)
      exact congrArg Subtype.val
        (Subsingleton.elim left right)
    · intro x
      obtain ⟨fiber⟩ :=
        (represents x (represented x)).2 rfl
      exact ⟨fiber.1, fiber.2.1⟩
  · rintro ⟨injective, surjective⟩
    classical
    let selected : S → W :=
      fun x => Classical.choose (surjective x)
    have selected_source (x : S) :
        source (selected x) = x :=
      Classical.choose_spec (surjective x)
    refine
      ⟨fun x => target (selected x), ?_, ?_⟩
    · intro x z
      constructor
      · rintro ⟨fiber⟩
        have witnessEq : fiber.1 = selected x :=
          injective
            (fiber.2.1.trans (selected_source x).symm)
        exact
          (congrArg target witnessEq).symm.trans
            fiber.2.2
      · intro representedEq
        exact
          ⟨⟨selected x,
            selected_source x,
            representedEq⟩⟩
    · intro x z
      constructor
      intro left right
      apply Subtype.ext
      exact injective (left.2.1.trans right.2.1.symm)

/-- A truth-valued matrix is a companion exactly when every source row has
one and only one occupied target. -/
theorem thinCompanion_iff_unique_occupied
    {S : Type uSource}
    {T : Type uTarget}
    (support : S → T → Prop) :
    ThinCompanion support ↔
      ∀ x : S, ∃! z : T, support x z := by
  constructor
  · rintro ⟨represented, represents⟩ x
    refine ⟨represented x, (represents _ _).2 rfl, ?_⟩
    intro z hz
    exact (represents x z).1 hz |>.symm
  · intro uniqueRows
    classical
    let represented : S → T :=
      fun x => Classical.choose (uniqueRows x)
    refine ⟨represented, ?_⟩
    intro x z
    have selected :
        support x (represented x) :=
      (Classical.choose_spec (uniqueRows x)).1
    have unique :
        ∀ z, support x z → z = represented x :=
      (Classical.choose_spec (uniqueRows x)).2
    constructor
    · intro hz
      exact (unique z hz).symm
    · intro h
      rw [← h]
      exact selected

/-- Witness representation is thin representation together with literal
subsingleton fibers.  It is enough to check occupied fibers: empty entries
are automatically subsingleton. -/
theorem witnessCompanion_iff_thin_and_occupied_subsingleton
    {S : Type uSource}
    {T : Type uTarget}
    (fiber : S → T → Type uWitness) :
    WitnessCompanion fiber ↔
      ThinCompanion (fun x z => Nonempty (fiber x z)) ∧
        ∀ x z,
          Nonempty (fiber x z) →
            Subsingleton (fiber x z) := by
  constructor
  · rintro ⟨represented, represents, subsingleton⟩
    exact
      ⟨⟨represented, represents⟩,
        fun x z _ => subsingleton x z⟩
  · rintro ⟨⟨represented, represents⟩, occupiedSubsingleton⟩
    refine ⟨represented, represents, ?_⟩
    intro x z
    constructor
    intro left right
    exact
      @Subsingleton.elim _
        (occupiedSubsingleton x z ⟨left⟩)
        left right

/-! ## Receipt-bearing graph specializations -/

namespace RealizedGraph

variable
    {N : NonliveSignature.{uTag, uPayload}}
    {Color : Type uColor}
    {R : ReceiptAlgebra.{uTag, uPayload, uColor, uReceipt} N Color}
    {X : Color → Type uCarrier}
    {c d : Color}

/-- Raw graph witnesses indexed by literal source and full typed result. -/
abbrev RawWitnessFiber
    (a : RealizedGraph N R X c d)
    (x : X c)
    (z : TypedResult N (X d)) :=
  WitnessFiber a.source a.result x z

/-- Truth-valued raw support, obtained only by forgetting witness
multiplicity. -/
def RawThinSupport
    (a : RealizedGraph N R X c d)
    (x : X c)
    (z : TypedResult N (X d)) : Prop :=
  TruthSupport a.source a.result x z

/-- The attempted source carrier of a raw graph. -/
abbrev AttemptedDomain
    (a : RealizedGraph N R X c d) :=
  {x : X c // a.Attempted x}

/-- Choice-free reindexing of every raw witness by its attempted source. -/
def attemptedSource
    (a : RealizedGraph N R X c d)
    (w : a.Witness) :
    AttemptedDomain a :=
  ⟨a.source w, ⟨w, rfl⟩⟩

/-- Raw witnesses indexed over the attempted source carrier. -/
abbrev AttemptedWitnessFiber
    (a : RealizedGraph N R X c d)
    (x : AttemptedDomain a)
    (z : TypedResult N (X d)) :=
  WitnessFiber a.attemptedSource a.result x z

/-- Choice-free quotient-domain source of one raw witness. -/
def quotientSource
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (w : a.Witness) :
    QuotientDomain a sourceSetoid :=
  ⟨Quotient.mk sourceSetoid (a.source w),
    ⟨a.source w, ⟨w, rfl⟩, rfl⟩⟩

/-- Full mapped typed target of one quotient-indexed raw witness. -/
def quotientTarget
    (a : RealizedGraph N R X c d)
    (targetSetoid : Setoid (X d))
    (w : a.Witness) :
    TypedResult N (Quotient targetSetoid) :=
  mappedResult a targetSetoid w

/-- Literal quotient-indexed witness fiber.  Witnesses and their dependent
receipts are not quotiented. -/
abbrev QuotientWitnessFiber
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d))
    (q : QuotientDomain a sourceSetoid)
    (z : TypedResult N (Quotient targetSetoid)) :=
  WitnessFiber
    (a.quotientSource sourceSetoid)
    (a.quotientTarget targetSetoid)
    q z

/-- Truth-valued quotient support is mere nonemptiness of the literal
quotient witness fiber. -/
def QuotientThinSupport
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d))
    (q : QuotientDomain a sourceSetoid)
    (z : TypedResult N (Quotient targetSetoid)) : Prop :=
  Nonempty
    (QuotientWitnessFiber
      a sourceSetoid targetSetoid q z)

/-- Raw witness representation sees exactly bijectivity of the source leg. -/
theorem rawWitnessCompanion_iff_source_bijective
    (a : RealizedGraph N R X c d) :
    WitnessCompanion (RawWitnessFiber a) ↔
      Function.Bijective a.source :=
  witnessFiber_companion_iff a.source a.result

theorem attemptedSource_surjective
    (a : RealizedGraph N R X c d) :
    Function.Surjective a.attemptedSource := by
  rintro ⟨x, ⟨w, hsource⟩⟩
  refine ⟨w, ?_⟩
  apply Subtype.ext
  exact hsource

theorem attemptedSource_injective_iff
    (a : RealizedGraph N R X c d) :
    Function.Injective a.attemptedSource ↔
      Function.Injective a.source := by
  constructor
  · intro attemptedInjective w w' hsource
    apply attemptedInjective
    apply Subtype.ext
    exact hsource
  · intro sourceInjective w w' hattempted
    apply sourceInjective
    exact congrArg Subtype.val hattempted

/-- Restricting to the attempted domain removes only the source-coverage
condition.  Witness representation there is exactly source injectivity. -/
theorem attemptedWitnessCompanion_iff_source_injective
    (a : RealizedGraph N R X c d) :
    WitnessCompanion (AttemptedWitnessFiber a) ↔
      Function.Injective a.source := by
  rw [witnessFiber_companion_iff]
  constructor
  · intro bijective
    exact
      (attemptedSource_injective_iff a).1
        bijective.1
  · intro injective
    exact
      ⟨(attemptedSource_injective_iff a).2 injective,
        attemptedSource_surjective a⟩

theorem quotientSource_surjective
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c)) :
    Function.Surjective (a.quotientSource sourceSetoid) := by
  rintro ⟨q, hq⟩
  rcases hq with ⟨x, ⟨w, hsource⟩, hxq⟩
  refine ⟨w, ?_⟩
  apply Subtype.ext
  change Quotient.mk sourceSetoid (a.source w) = q
  rw [hsource]
  exact hxq

/-- Quotient thin support is a function graph exactly when every realized
quotient-domain row has one and only one occupied full typed target. -/
theorem quotientThinCompanion_iff_unique_occupied
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d)) :
    ThinCompanion
        (QuotientThinSupport
          a sourceSetoid targetSetoid) ↔
      ∀ q : QuotientDomain a sourceSetoid,
        ∃! z : TypedResult N (Quotient targetSetoid),
          QuotientThinSupport
            a sourceSetoid targetSetoid q z :=
  thinCompanion_iff_unique_occupied
    (QuotientThinSupport a sourceSetoid targetSetoid)

/-- The existing Unit 2 mapped-outcome condition is precisely quotient thin
representability.  Neither domain exactness nor raw semantic determinism is
needed for this realized-domain statement. -/
theorem quotientThinCompanion_iff_outcomeCompatible
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d)) :
    ThinCompanion
        (QuotientThinSupport
          a sourceSetoid targetSetoid) ↔
      OutcomeCompatible a sourceSetoid targetSetoid := by
  change
    ThinCompanion
        (TruthSupport
          (a.quotientSource sourceSetoid)
          (a.quotientTarget targetSetoid)) ↔
      OutcomeCompatible a sourceSetoid targetSetoid
  rw [truthSupport_companion_iff]
  constructor
  · rintro ⟨_, constant⟩
    intro w w' hrelated
    apply constant
    apply Subtype.ext
    exact Quotient.sound hrelated
  · intro compatible
    exact
      ⟨quotientSource_surjective a sourceSetoid,
        fun {w w'} hsource =>
          compatible w w'
            (Quotient.exact
              (congrArg Subtype.val hsource))⟩

/-- Quotient witness representation requires the represented thin behavior
and, independently, literal subsingleton occupied witness fibers. -/
theorem quotientWitnessCompanion_iff
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d)) :
    WitnessCompanion
        (QuotientWitnessFiber
          a sourceSetoid targetSetoid) ↔
      ThinCompanion
          (QuotientThinSupport
            a sourceSetoid targetSetoid) ∧
        ∀ q z,
          QuotientThinSupport
              a sourceSetoid targetSetoid q z →
            Subsingleton
              (QuotientWitnessFiber
                a sourceSetoid targetSetoid q z) :=
  witnessCompanion_iff_thin_and_occupied_subsingleton
    (QuotientWitnessFiber
      a sourceSetoid targetSetoid)

/-- Equivalent quotient witness criterion stated directly with the existing
mapped-outcome compatibility predicate. -/
theorem quotientWitnessCompanion_iff_outcomeCompatible
    (a : RealizedGraph N R X c d)
    (sourceSetoid : Setoid (X c))
    (targetSetoid : Setoid (X d)) :
    WitnessCompanion
        (QuotientWitnessFiber
          a sourceSetoid targetSetoid) ↔
      OutcomeCompatible a sourceSetoid targetSetoid ∧
        ∀ q z,
          QuotientThinSupport
              a sourceSetoid targetSetoid q z →
            Subsingleton
              (QuotientWitnessFiber
                a sourceSetoid targetSetoid q z) := by
  rw [
    quotientWitnessCompanion_iff,
    quotientThinCompanion_iff_outcomeCompatible
  ]

end RealizedGraph
end VerificationKernel.Mechanics.Transport

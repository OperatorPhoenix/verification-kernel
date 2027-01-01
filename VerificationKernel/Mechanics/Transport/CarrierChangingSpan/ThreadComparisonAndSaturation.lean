import VerificationKernel.Mechanics.Transport.CarrierChangingSpan.SelectedCarrierEmbedding

/-!
# Carrier-changing span: generic three-stage thread comparison and saturation

The generic `ThreadComparison` diagram, comparator `kappa`, saturation
characterization, and the exact thread-lifting surjectivity criterion.
-/

universe uA uB uC

namespace VerificationKernel.Mechanics.Transport

/-! ## The generic three-stage thread comparison

The load-bearing comparison depends only on a map `i : I → J`, a fine
equivalence `F` refining a coarse equivalence `E` on `J`, and the two exact
pullbacks along `i`.  Isolating that data makes clear that neither
injectivity of `i` nor a representative choice proves the theorem.
-/

/-- The setoid data underlying a strict three-stage carrier comparison. -/
structure ThreadComparison
    (I : Type uA)
    (J : Type uB) where
  map : I → J
  fine : Setoid J
  coarse : Setoid J
  refines :
    ∀ ⦃y y' : J⦄,
      fine.r y y' →
        coarse.r y y'

namespace ThreadComparison

variable
    {I : Type uA}
    {J : Type uB}
    (T : ThreadComparison I J)

/-- The lower comparison relation `G = i*E`. -/
def lowerSetoid : Setoid I :=
  pullbackSetoid T.map T.coarse

/-- The direct strict-composite relation `H = i*F`. -/
def directSetoid : Setoid I :=
  pullbackSetoid T.map T.fine

/-- Upper restriction apex `J/F`. -/
abbrev UpperApex := Quotient T.fine

/-- Lower restriction apex `I/G`. -/
abbrev LowerApex := Quotient T.lowerSetoid

/-- Direct restriction apex `I/H`. -/
abbrev DirectApex := Quotient T.directSetoid

/-- Intermediate coarse quotient `J/E`. -/
abbrev MiddleQuotient := Quotient T.coarse

/-- Forget the upper fine distinction. -/
def upperCoarseLeg :
    T.UpperApex → T.MiddleQuotient :=
  Quotient.lift
    (fun y => Quotient.mk T.coarse y)
    (fun _ _ h => Quotient.sound (T.refines h))

/-- Embed the old coarse quotient in the intermediate coarse quotient. -/
def lowerFineLeg :
    T.LowerApex → T.MiddleQuotient :=
  Quotient.lift
    (fun x => Quotient.mk T.coarse (T.map x))
    (fun _ _ h => Quotient.sound h)

@[simp]
theorem upperCoarseLeg_mk
    (y : J) :
    T.upperCoarseLeg (Quotient.mk T.fine y) =
      Quotient.mk T.coarse y :=
  rfl

@[simp]
theorem lowerFineLeg_mk
    (x : I) :
    T.lowerFineLeg (Quotient.mk T.lowerSetoid x) =
      Quotient.mk T.coarse (T.map x) :=
  rfl

/-- The lower fine leg is injective because `G` is the exact pullback of
`E`; no injectivity hypothesis on `map` is involved. -/
theorem lowerFineLeg_injective :
    Function.Injective T.lowerFineLeg := by
  intro q q'
  induction q using Quotient.inductionOn with
  | _ x =>
      induction q' using Quotient.inductionOn with
      | _ x' =>
          intro h
          change
            Quotient.mk T.coarse (T.map x) =
              Quotient.mk T.coarse (T.map x') at h
          apply Quotient.sound
          exact @Quotient.exact _ T.coarse _ _ h

/-- Ordinary span composition by pullback. -/
abbrev PullbackApex :=
  {
    pair : T.UpperApex × T.LowerApex //
      T.upperCoarseLeg pair.1 =
        T.lowerFineLeg pair.2
  }

/-- The representative-level compatible thread supplied by an old state. -/
def kappaPoint
    (x : I) :
    T.PullbackApex :=
  ⟨(Quotient.mk T.fine (T.map x),
      Quotient.mk T.lowerSetoid x),
    rfl⟩

/-- The direct-to-pullback comparator
`[x]_H ↦ ([i x]_F,[x]_G)`. -/
def kappa :
    T.DirectApex → T.PullbackApex :=
  Quotient.lift T.kappaPoint (by
    intro x x' h
    apply Subtype.ext
    apply Prod.ext
    · exact Quotient.sound h
    · exact Quotient.sound (T.refines h))

@[simp]
theorem kappa_mk
    (x : I) :
    T.kappa (Quotient.mk T.directSetoid x) =
      T.kappaPoint x :=
  rfl

@[simp]
theorem kappa_mk_fst
    (x : I) :
    (T.kappa (Quotient.mk T.directSetoid x)).1.1 =
      Quotient.mk T.fine (T.map x) :=
  rfl

@[simp]
theorem kappa_mk_snd
    (x : I) :
    (T.kappa (Quotient.mk T.directSetoid x)).1.2 =
      Quotient.mk T.lowerSetoid x :=
  rfl

/-- The comparator is always injective.  A failure can therefore only add a
formal compatible thread, never identify two directly realized classes. -/
theorem kappa_injective :
    Function.Injective T.kappa := by
  intro q q'
  induction q using Quotient.inductionOn with
  | _ x =>
      induction q' using Quotient.inductionOn with
      | _ x' =>
          intro h
          have hfst :
              Quotient.mk T.fine (T.map x) =
                Quotient.mk T.fine (T.map x') :=
            congrArg (fun p : T.PullbackApex => p.1.1) h
          apply Quotient.sound
          exact @Quotient.exact _ T.fine _ _ hfst

/-! ## Saturation and the exact thread-lifting criterion -/

/-- Saturation of a subset under a setoid. -/
def SetoidSaturation
    {X : Type uA}
    (E : Setoid X)
    (S : Set X) : Set X :=
  {y | ∃ x, x ∈ S ∧ E.r y x}

@[simp]
theorem mem_setoidSaturation
    {X : Type uA}
    (E : Setoid X)
    (S : Set X)
    (y : X) :
    y ∈ SetoidSaturation E S ↔
      ∃ x, x ∈ S ∧ E.r y x :=
  Iff.rfl

/-- The selected old-carrier image in the intermediate carrier. -/
def OldImage : Set J :=
  Set.range T.map

/-- Every coarse-compatible intermediate point admits a possibly different
old representative in its upper fine class. -/
def ThreadLift : Prop :=
  ∀ (y : J) (x : I),
    T.coarse.r y (T.map x) →
      ∃ x' : I, T.fine.r y (T.map x')

/-- Surjectivity of the comparator gives the pointwise thread lift. -/
theorem threadLift_of_kappa_surjective
    (surjective : Function.Surjective T.kappa) :
    T.ThreadLift := by
  intro y x hcoarse
  let p : T.PullbackApex :=
    ⟨(Quotient.mk T.fine y,
        Quotient.mk T.lowerSetoid x),
      Quotient.sound hcoarse⟩
  obtain ⟨q, hq⟩ := surjective p
  induction q using Quotient.inductionOn with
  | _ x' =>
      have hfst :
          Quotient.mk T.fine (T.map x') =
            Quotient.mk T.fine y :=
        congrArg (fun z : T.PullbackApex => z.1.1) hq
      exact
        ⟨x',
          T.fine.symm
            (@Quotient.exact _ T.fine _ _ hfst)⟩

/-- A pointwise thread lift realizes every formally compatible pullback
thread. -/
theorem kappa_surjective_of_threadLift
    (lift : T.ThreadLift) :
    Function.Surjective T.kappa := by
  intro p
  obtain ⟨y, hy⟩ := Quotient.exists_rep p.1.1
  obtain ⟨x, hx⟩ := Quotient.exists_rep p.1.2
  have hmiddle : Quotient.mk T.coarse y = Quotient.mk T.coarse (T.map x) := by
    have h1 : T.upperCoarseLeg p.1.1 = Quotient.mk T.coarse y := by rw [← hy]; rfl
    have h2 : T.lowerFineLeg p.1.2 = Quotient.mk T.coarse (T.map x) := by rw [← hx]; rfl
    exact h1.symm.trans (p.2.trans h2)
  have hcoarse : T.coarse.r y (T.map x) := @Quotient.exact _ T.coarse _ _ hmiddle
  obtain ⟨x', hfine⟩ := lift y x hcoarse
  refine ⟨Quotient.mk T.directSetoid x', Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact (Quotient.sound (T.fine.symm hfine)).trans hy
  · exact (@Quotient.sound _ T.lowerSetoid _ _ (T.coarse.trans (T.refines (T.fine.symm hfine)) hcoarse)).trans hx

/-- Comparator surjectivity is exactly the pointwise thread-lifting law. -/
theorem kappa_surjective_iff_threadLift :
    Function.Surjective T.kappa ↔
      T.ThreadLift :=
  ⟨T.threadLift_of_kappa_surjective,
    T.kappa_surjective_of_threadLift⟩

/-- The pointwise thread lift is exactly equality of coarse and fine
saturations of the selected old image. -/
theorem threadLift_iff_saturation_eq :
    T.ThreadLift ↔
      SetoidSaturation T.coarse T.OldImage =
        SetoidSaturation T.fine T.OldImage := by
  constructor
  · intro lift
    apply Set.ext
    intro y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hcoarse⟩
      obtain ⟨x', hfine⟩ := lift y x hcoarse
      exact ⟨T.map x', ⟨x', rfl⟩, hfine⟩
    · rintro ⟨a, ha, hfine⟩
      exact ⟨a, ha, T.refines hfine⟩
  · intro hsaturation y x hcoarse
    have hyCoarse :
        y ∈ SetoidSaturation T.coarse T.OldImage :=
      ⟨T.map x, ⟨x, rfl⟩, hcoarse⟩
    have hyFine :
        y ∈ SetoidSaturation T.fine T.OldImage := by
      rw [← hsaturation]
      exact hyCoarse
    rcases hyFine with ⟨_, ⟨x', rfl⟩, hfine⟩
    exact ⟨x', hfine⟩

/-- The carrier-changing Beck--Chevalley theorem in its three equivalent
forms. -/
theorem kappa_surjective_iff_saturation_eq :
    Function.Surjective T.kappa ↔
      SetoidSaturation T.coarse T.OldImage =
        SetoidSaturation T.fine T.OldImage :=
  T.kappa_surjective_iff_threadLift.trans
    T.threadLift_iff_saturation_eq

/-- Since the canonical comparator is automatically injective, it is
bijective exactly when the two realized saturations agree. -/
theorem kappa_bijective_iff_saturation_eq :
    Function.Bijective T.kappa ↔
      SetoidSaturation T.coarse T.OldImage =
        SetoidSaturation T.fine T.OldImage := by
  constructor
  · exact fun h =>
      T.kappa_surjective_iff_saturation_eq.mp h.2
  · intro h
    exact
      ⟨T.kappa_injective,
        T.kappa_surjective_iff_saturation_eq.mpr h⟩

end ThreadComparison

end VerificationKernel.Mechanics.Transport

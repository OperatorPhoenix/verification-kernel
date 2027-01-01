import VerificationKernel.Mechanics.Transport.CarrierChangingSpan.MissingThreadRoster

/-!
# Carrier-changing span: strict carrier chain instantiation

Instantiates the generic three-stage thread comparison on a strict composite
`StrictCarrierChain` of two `SelectedCarrierEmbedding` steps.
-/

universe uA uB uC

namespace VerificationKernel.Mechanics.Transport

/-! ## Instantiation by a strict composite of selected embeddings -/

/-- Two selected carrier embeddings whose direct witness is, by declaration,
their strict composite. -/
structure StrictCarrierChain
    (A : Type uA)
    (B : Type uB)
    (C : Type uC)
    (E_A : Setoid A)
    (E_B : Setoid B)
    (E_C : Setoid C) where
  lower : SelectedCarrierEmbedding A B E_A E_B
  upper : SelectedCarrierEmbedding B C E_B E_C

namespace StrictCarrierChain

variable
    {A : Type uA}
    {B : Type uB}
    {C : Type uC}
    {E_A : Setoid A}
    {E_B : Setoid B}
    {E_C : Setoid C}
    (S : StrictCarrierChain A B C E_A E_B E_C)

/-- The generic thread core selected by a strict carrier chain:
`F = i_KJ*E_K`, `E = E_J`, and `i = i_JI`. -/
def threadComparison : ThreadComparison A B where
  map := S.lower.embedding
  fine := S.upper.pulled
  coarse := E_B
  refines := S.upper.refines

/-- The declared direct selected witness. -/
def directEmbedding :
    SelectedCarrierEmbedding A C E_A E_C :=
  S.upper.comp S.lower

/-- Upper span apex `C_KJ`. -/
abbrev UpperApex :=
  S.threadComparison.UpperApex

/-- Lower span apex `C_JI`. -/
abbrev LowerApex :=
  S.threadComparison.LowerApex

/-- Direct strict-composite apex `C_KI`, presented as `A / i_JI*F`. -/
abbrev DirectApex :=
  S.threadComparison.DirectApex

/-- Ordinary pullback apex `C_KJ ×_{Q_J} C_JI`. -/
abbrev PullbackApex :=
  S.threadComparison.PullbackApex

/-- Strict-chain direct fine-class roster. -/
abbrev DirectClassRoster :=
  S.threadComparison.DirectClassRoster

/-- Strict-chain formally compatible fine-class roster. -/
abbrev PullbackClassRoster :=
  S.threadComparison.PullbackClassRoster

/-- The strict direct relation is exactly the iterated pullback relation and
agrees pointwise with the relation pulled back along the declared composite
embedding. -/
theorem directSetoid_apply_iff_composite_pulled
    (x x' : A) :
    S.threadComparison.directSetoid.r x x' ↔
      S.directEmbedding.pulled.r x x' := by
  rfl

/-- The two direct setoid presentations are extensionally equal. -/
theorem directSetoid_eq_composite_pulled :
    S.threadComparison.directSetoid =
      S.directEmbedding.pulled := by
  apply Setoid.ext
  intro x x'
  exact S.directSetoid_apply_iff_composite_pulled x x'

/-- Canonical strict-composite comparison. -/
abbrev kappa :
    S.DirectApex → S.PullbackApex :=
  S.threadComparison.kappa

@[simp]
theorem kappa_mk
    (x : A) :
    S.kappa
        (Quotient.mk S.threadComparison.directSetoid x) =
      S.threadComparison.kappaPoint x :=
  rfl

/-- Canonical strict direct-apex class description. -/
noncomputable def directApexClassEquiv :
    S.DirectApex ≃ S.DirectClassRoster :=
  S.threadComparison.directApexClassEquiv

/-- Canonical strict pullback-apex class description. -/
noncomputable def pullbackApexClassEquiv :
    S.PullbackApex ≃ S.PullbackClassRoster :=
  S.threadComparison.pullbackApexClassEquiv

/-- Under the strict class descriptions, `κ` is the roster inclusion. -/
theorem kappa_identified_with_classRosterInclusion
    (q : S.DirectApex) :
    S.pullbackApexClassEquiv (S.kappa q) =
      S.threadComparison.classRosterInclusion
        (S.directApexClassEquiv q) :=
  S.threadComparison.kappa_identified_with_classRosterInclusion q

/-- Fine endpoint leg of the directly realized composite span. -/
def directFineLeg :
    S.DirectApex → Quotient E_C :=
  Quotient.lift
    (fun x =>
      Quotient.mk E_C
        (S.upper.embedding (S.lower.embedding x)))
    (fun _ _ h => Quotient.sound h)

/-- Coarse endpoint leg of the directly realized composite span. -/
def directCoarseLeg :
    S.DirectApex → Quotient E_A :=
  Quotient.lift
    (fun x => Quotient.mk E_A x)
    (fun _ _ h =>
      Quotient.sound
        (S.lower.refines (S.upper.refines h)))

@[simp]
theorem directFineLeg_mk
    (x : A) :
    S.directFineLeg
        (Quotient.mk S.threadComparison.directSetoid x) =
      Quotient.mk E_C
        (S.upper.embedding (S.lower.embedding x)) :=
  rfl

@[simp]
theorem directCoarseLeg_mk
    (x : A) :
    S.directCoarseLeg
        (Quotient.mk S.threadComparison.directSetoid x) =
      Quotient.mk E_A x :=
  rfl

/-- The strict direct span's fine leg is injective for the same exact-pullback
reason as every one-stage fine leg. -/
theorem directFineLeg_injective :
    Function.Injective S.directFineLeg := by
  intro q q'
  induction q using Quotient.inductionOn with
  | _ x =>
      induction q' using Quotient.inductionOn with
      | _ x' =>
          intro h
          change
            Quotient.mk E_C
                (S.upper.embedding (S.lower.embedding x)) =
              Quotient.mk E_C
                (S.upper.embedding (S.lower.embedding x')) at h
          apply Quotient.sound
          exact @Quotient.exact _ E_C _ _ h

/-- The strict direct span's coarse leg is surjective. -/
theorem directCoarseLeg_surjective :
    Function.Surjective S.directCoarseLeg := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
      exact
        ⟨Quotient.mk S.threadComparison.directSetoid x,
          rfl⟩

/-- First span triangle:
`j_KJ ∘ pr₁ ∘ κ = j_KI`. -/
theorem kappa_fine_triangle
    (q : S.DirectApex) :
    S.upper.fineLeg (S.kappa q).1.1 =
      S.directFineLeg q := by
  induction q using Quotient.inductionOn with
  | _ x =>
      rfl

/-- Second span triangle:
`π_JI ∘ pr₂ ∘ κ = π_KI`. -/
theorem kappa_coarse_triangle
    (q : S.DirectApex) :
    S.lower.coarseLeg (S.kappa q).1.2 =
      S.directCoarseLeg q := by
  induction q using Quotient.inductionOn with
  | _ x =>
      rfl

/-- Strict-composite comparator injectivity. -/
theorem kappa_injective :
    Function.Injective S.kappa :=
  S.threadComparison.kappa_injective

/-- Strict-composite Beck--Chevalley criterion. -/
theorem kappa_bijective_iff_saturation_eq :
    Function.Bijective S.kappa ↔
      ThreadComparison.SetoidSaturation
          E_B S.threadComparison.OldImage =
        ThreadComparison.SetoidSaturation
          S.upper.pulled S.threadComparison.OldImage :=
  S.threadComparison.kappa_bijective_iff_saturation_eq

/-- Strict-composite comparator surjectivity is the pointwise thread-lifting
law. -/
theorem kappa_surjective_iff_threadLift :
    Function.Surjective S.kappa ↔
      S.threadComparison.ThreadLift :=
  S.threadComparison.kappa_surjective_iff_threadLift

/-- Cartesianness of the formed strict comparison square. -/
abbrev Cartesian : Prop :=
  S.threadComparison.Cartesian

/-- Strict-composite exact missing roster. -/
abbrev MissingThreads : Set S.PullbackApex :=
  S.threadComparison.MissingThreads

/-- A strict formal thread is missing precisely by the coarse-meets/fine-
misses criterion. -/
theorem not_mem_range_kappa_iff_missing
    (p : S.PullbackApex) :
    p ∉ Set.range S.kappa ↔
      S.threadComparison.PullbackCoarseClassMeetsOld p ∧
        ¬ S.threadComparison.PullbackFineClassMeetsOld p :=
  S.threadComparison.not_mem_range_kappa_iff_missing p

/-- The strict missing roster vanishes exactly when every formal pullback
thread is directly realized. -/
theorem missingThreads_eq_empty_iff_kappa_surjective :
    S.MissingThreads = ∅ ↔
      Function.Surjective S.kappa :=
  S.threadComparison.missingThreads_eq_empty_iff_kappa_surjective

/-- Strict selected-composite exactness is equivalently the vanishing of the
roster or equality of the two realized saturations. -/
theorem missingThreads_eq_empty_iff_saturation_eq :
    S.MissingThreads = ∅ ↔
      ThreadComparison.SetoidSaturation
          E_B S.threadComparison.OldImage =
        ThreadComparison.SetoidSaturation
          S.upper.pulled S.threadComparison.OldImage :=
  S.threadComparison.missingThreads_eq_empty_iff_saturation_eq

/-- The strict formed square is cartesian exactly when its missing roster
vanishes. -/
theorem cartesian_iff_missingThreads_empty :
    S.Cartesian ↔ S.MissingThreads = ∅ :=
  S.threadComparison.cartesian_iff_missingThreads_empty

/-- The strict formed square is cartesian exactly when the pointwise thread
lift exists. -/
theorem cartesian_iff_threadLift :
    S.Cartesian ↔ S.threadComparison.ThreadLift :=
  S.threadComparison.cartesian_iff_threadLift

/-- The strict formed square is cartesian exactly when the two realized
saturations agree. -/
theorem cartesian_iff_saturation_eq :
    S.Cartesian ↔
      ThreadComparison.SetoidSaturation
          E_B S.threadComparison.OldImage =
        ThreadComparison.SetoidSaturation
          S.upper.pulled S.threadComparison.OldImage :=
  S.threadComparison.cartesian_iff_saturation_eq

/-- Finite strict-chain defect formula, inherited from the exact
complement/injection theorem. -/
theorem finite_missingThreads_cardinality
    [Finite S.PullbackApex]
    [Finite S.DirectApex] :
    S.MissingThreads.ncard =
      Nat.card S.PullbackApex -
        Nat.card S.DirectApex :=
  S.threadComparison.finite_missingThreads_cardinality

end StrictCarrierChain

end VerificationKernel.Mechanics.Transport

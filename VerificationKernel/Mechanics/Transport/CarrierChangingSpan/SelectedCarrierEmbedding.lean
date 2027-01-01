import Mathlib.Data.Quot
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Disjoint
import Mathlib.Logic.Embedding.Basic

/-!
# Carrier-changing span: selected carrier embeddings

Pullback setoids and the single-step `SelectedCarrierEmbedding` span with its
canonical quotient legs and induced pullback apex.
-/

universe uA uB uC

namespace VerificationKernel.Mechanics.Transport

/-! ## One selected carrier change -/

/-- Pull an equivalence relation back along a function. -/
def pullbackSetoid
    {A : Type uA}
    {B : Type uB}
    (f : A → B)
    (E : Setoid B) : Setoid A where
  r x y := E.r (f x) (f y)
  iseqv := {
    refl := fun x => E.refl (f x)
    symm := fun h => E.symm h
    trans := fun h₁ h₂ => E.trans h₁ h₂
  }

/-- A selected carrier inclusion together with the exact refinement needed
for the pulled fine quotient to map to the old coarse quotient.

The embedding is selected carrier data.  Fine-leg injectivity below comes
from quotienting by the exact pullback relation and does not use injectivity
of this field as a hidden proof hypothesis. -/
structure SelectedCarrierEmbedding
    (A : Type uA)
    (B : Type uB)
    (E_A : Setoid A)
    (E_B : Setoid B) where
  embedding : A ↪ B
  refines :
    ∀ ⦃x y : A⦄,
      E_B.r (embedding x) (embedding y) →
        E_A.r x y

namespace SelectedCarrierEmbedding

variable
    {A : Type uA}
    {B : Type uB}
    {C : Type uC}
    {E_A : Setoid A}
    {E_B : Setoid B}
    {E_C : Setoid C}

/-- The exact fine equivalence induced on the old carrier. -/
def pulled
    (ρ : SelectedCarrierEmbedding A B E_A E_B) :
    Setoid A :=
  pullbackSetoid ρ.embedding E_B

/-- The common-carrier apex `C_{BA} = A / i*E_B`. -/
abbrev Apex
    (ρ : SelectedCarrierEmbedding A B E_A E_B) :=
  Quotient ρ.pulled

/-- The fine leg sends a pulled class to the fine class containing its
selected embedded representative. -/
def fineLeg
    (ρ : SelectedCarrierEmbedding A B E_A E_B) :
    ρ.Apex → Quotient E_B :=
  Quotient.lift
    (fun x => Quotient.mk E_B (ρ.embedding x))
    (fun _ _ h => Quotient.sound h)

/-- The coarse leg forgets the pulled fine distinction. -/
def coarseLeg
    (ρ : SelectedCarrierEmbedding A B E_A E_B) :
    ρ.Apex → Quotient E_A :=
  Quotient.lift
    (fun x => Quotient.mk E_A x)
    (fun _ _ h => Quotient.sound (ρ.refines h))

@[simp]
theorem fineLeg_mk
    (ρ : SelectedCarrierEmbedding A B E_A E_B)
    (x : A) :
    ρ.fineLeg (Quotient.mk ρ.pulled x) =
      Quotient.mk E_B (ρ.embedding x) :=
  rfl

@[simp]
theorem coarseLeg_mk
    (ρ : SelectedCarrierEmbedding A B E_A E_B)
    (x : A) :
    ρ.coarseLeg (Quotient.mk ρ.pulled x) =
      Quotient.mk E_A x :=
  rfl

/-- Exact pullback, rather than injectivity of the carrier embedding, makes
the fine quotient leg injective. -/
theorem fineLeg_injective
    (ρ : SelectedCarrierEmbedding A B E_A E_B) :
    Function.Injective ρ.fineLeg := by
  intro q q'
  induction q using Quotient.inductionOn with
  | _ x =>
      induction q' using Quotient.inductionOn with
      | _ y =>
          intro h
          change
            Quotient.mk E_B (ρ.embedding x) =
              Quotient.mk E_B (ρ.embedding y) at h
          apply Quotient.sound
          exact @Quotient.exact _ E_B _ _ h

/-- Every old coarse class has a representative in the pulled-fine apex. -/
theorem coarseLeg_surjective
    (ρ : SelectedCarrierEmbedding A B E_A E_B) :
    Function.Surjective ρ.coarseLeg := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
      exact ⟨Quotient.mk ρ.pulled x, rfl⟩

/-- Strict composition of the selected carrier embeddings. -/
def comp
    (upper : SelectedCarrierEmbedding B C E_B E_C)
    (lower : SelectedCarrierEmbedding A B E_A E_B) :
    SelectedCarrierEmbedding A C E_A E_C where
  embedding := {
    toFun := fun x => upper.embedding (lower.embedding x)
    inj' := by
      intro x y h
      exact lower.embedding.injective
        (upper.embedding.injective h)
  }
  refines := by
    intro x y h
    exact lower.refines (upper.refines h)

@[simp]
theorem comp_embedding_apply
    (upper : SelectedCarrierEmbedding B C E_B E_C)
    (lower : SelectedCarrierEmbedding A B E_A E_B)
    (x : A) :
    (upper.comp lower).embedding x =
      upper.embedding (lower.embedding x) :=
  by
    simp [comp]

end SelectedCarrierEmbedding

end VerificationKernel.Mechanics.Transport

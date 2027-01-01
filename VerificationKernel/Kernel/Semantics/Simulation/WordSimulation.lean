import VerificationKernel.Kernel.Semantics.Transducer
import Mathlib.Data.List.Forall2

/-!
# Event transducers and word simulation

Commuting-image and relational-invariant simulation for arbitrary deterministic transducers.
Each constructed event maps to a reference word (covering both lockstep and stuttering steps),
carrying protected outputs and observations through arbitrary finite event words.
-/

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

namespace VerificationKernel.Mechanics.Recovered

open Transducer

section WordSimulation

variable {S₁ : Type u₁} {E₁ : Type u₂} {O₁ : Type u₃} {P₁ : Type u₄}
variable {S₂ : Type u₅} {E₂ : Type u₆} {O₂ : Type u₇} {P₂ : Type u₈}

/-- A word simulation of a reference transducer `R` by a constructed transducer `C` on an
invariant `Inv`. Each constructed event `e` maps to a reference word `word e` (possibly empty),
commuting with state evolution and preserving protected step traces. -/
structure WordSimulation
    (C : Transducer S₁ E₁ O₁ P₁) (R : Transducer S₂ E₂ O₂ P₂) where
  Inv : S₁ → Prop
  image : S₁ → S₂
  word : E₁ → List E₂
  protect : O₁ × P₁ → List (O₂ × P₂)
  inv_step : ∀ s e, Inv s → Inv (C.step s e)
  image_step : ∀ s e, Inv s → image (C.step s e) = R.run (image s) (word e)
  protect_step :
    ∀ s e, Inv s → protect (C.out s e, C.obs (C.step s e)) = R.trace (image s) (word e)

namespace WordSimulation

variable {C : Transducer S₁ E₁ O₁ P₁} {R : Transducer S₂ E₂ O₂ P₂}

theorem inv_run (W : WordSimulation C R) (s : S₁) (w : List E₁) (hs : W.Inv s) :
    W.Inv (C.run s w) := by
  induction w generalizing s with
  | nil => exact hs
  | cons e w ih => exact ih (C.step s e) (W.inv_step s e hs)

/-- The state image of a constructed run is the reference run along the concatenated image word. -/
theorem image_run (W : WordSimulation C R) (s : S₁) (w : List E₁) (hs : W.Inv s) :
    W.image (C.run s w) = R.run (W.image s) (w.flatMap W.word) := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih =>
      rw [run_cons, ih (C.step s e) (W.inv_step s e hs), W.image_step s e hs,
        List.flatMap_cons, run_append]

/-- **Word simulation determines the whole protected future.** The protected projection of the
constructed trace equals the reference trace of the concatenated image word. -/
theorem trace (W : WordSimulation C R) (s : S₁) (w : List E₁) (hs : W.Inv s) :
    (C.trace s w).flatMap W.protect = R.trace (W.image s) (w.flatMap W.word) := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih =>
      rw [trace_cons, List.flatMap_cons, List.flatMap_cons, trace_append,
        W.protect_step s e hs, ← W.image_step s e hs, ih (C.step s e) (W.inv_step s e hs)]

/-- With the present observation protected as well, the complete observation traces agree. -/
theorem fullTrace (W : WordSimulation C R) (protectObs : P₁ → P₂)
    (hobs : ∀ s, W.Inv s → protectObs (C.obs s) = R.obs (W.image s))
    (s : S₁) (w : List E₁) (hs : W.Inv s) :
    (protectObs (C.obs s), (C.trace s w).flatMap W.protect) =
      R.fullTrace (W.image s) (w.flatMap W.word) := by
  rw [Transducer.fullTrace, hobs s hs, W.trace s w hs]

end WordSimulation

/-- **Lockstep commuting image.** When each reference event `e` is realized by `embed e` and the
state image commutes with steps, outputs, and observations, protected constructed traces match
reference traces on every word. -/
theorem lockstep_trace
    (C : Transducer S₁ E₁ O₁ P₁) (R : Transducer S₂ E₂ O₂ P₂)
    (Inv : S₁ → Prop) (image : S₁ → S₂) (embed : E₂ → E₁)
    (protectOut : O₁ → O₂) (protectObs : P₁ → P₂)
    (inv_step : ∀ s e, Inv s → Inv (C.step s (embed e)))
    (image_step : ∀ s e, Inv s → image (C.step s (embed e)) = R.step (image s) e)
    (out_step : ∀ s e, Inv s → protectOut (C.out s (embed e)) = R.out (image s) e)
    (obs_image : ∀ s, Inv s → protectObs (C.obs s) = R.obs (image s))
    (s : S₁) (w : List E₂) (hs : Inv s) :
    (C.trace s (w.map embed)).map (fun p => (protectOut p.1, protectObs p.2)) =
      R.trace (image s) w := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih =>
      simp only [List.map_cons, trace_cons]
      rw [ih (C.step s (embed e)) (inv_step s e hs), out_step s e hs,
        obs_image _ (inv_step s e hs), image_step s e hs]

end WordSimulation

section Relational

variable {S₁ : Type u₁} {E₁ : Type u₂} {O₁ : Type u₃} {P₁ : Type u₄}
variable {S₂ : Type u₅} {E₂ : Type u₆} {O₂ : Type u₇} {P₂ : Type u₈}

/-- **Relational invariant theorem.** A step-preserved state relation that relates outputs and
observations relates the constructed and reference traces pointwise. -/
theorem relational_trace
    (C : Transducer S₁ E₁ O₁ P₁) (R : Transducer S₂ E₂ O₂ P₂)
    (embed : E₂ → E₁) (Rel : S₁ → S₂ → Prop)
    (OutRel : O₁ → O₂ → Prop) (ObsRel : P₁ → P₂ → Prop)
    (step_rel : ∀ s t e, Rel s t → Rel (C.step s (embed e)) (R.step t e))
    (out_rel : ∀ s t e, Rel s t → OutRel (C.out s (embed e)) (R.out t e))
    (obs_rel : ∀ s t, Rel s t → ObsRel (C.obs s) (R.obs t))
    (s : S₁) (t : S₂) (w : List E₂) (h : Rel s t) :
    List.Forall₂ (fun p q => OutRel p.1 q.1 ∧ ObsRel p.2 q.2)
      (C.trace s (w.map embed)) (R.trace t w) := by
  induction w generalizing s t with
  | nil => exact List.Forall₂.nil
  | cons e w ih =>
      simp only [List.map_cons, trace_cons]
      exact List.Forall₂.cons
        ⟨out_rel s t e h, obs_rel _ _ (step_rel s t e h)⟩
        (ih _ _ (step_rel s t e h))

end Relational

end VerificationKernel.Mechanics.Recovered

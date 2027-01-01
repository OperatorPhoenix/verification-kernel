import VerificationKernel.Kernel.Semantics.Factorization
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-!
# Action quotients, the first-max selector, and deterministic cycles

Factorization of policy actions through `(image, legal set)` and non-factorization witnesses,
the lowest-index tie-breaking selector `firstMax`, and finite-state / finite-image orbit periodicity.
-/

namespace VerificationKernel.Mechanics.Recovered

open Finset

section Quotient

universe uS uI uC uA uB uT uK

variable {S : Type uS} {I : Type uI} {C : Type uC} {α : Type uA} {B : Type uB} {T : Type uT}

/-- **The action factors through the pair** `(input image, legal set)`. -/
theorem action_factors_through_pair (ι : S → I) (σ : I → C) (L : S → Finset α)
    (select : C → Finset α → B) :
    ∃ G : I × Finset α → B, ∀ s, select (σ (ι s)) (L s) = G (ι s, L s) :=
  ⟨fun p => select (σ p.1) p.2, fun _ => rfl⟩

/-- The scores factor through the input image. -/
theorem scores_factor_through_image (ι : S → I) (σ : I → C) :
    ∃ G : I → C, ∀ s, σ (ι s) = G (ι s) :=
  ⟨σ, fun _ => rfl⟩

/-- **The action does not factor through the image alone**, given two states with equal images
and distinct selected actions. -/
theorem action_no_factor_of_witness (ι : S → I) (σ : I → C) (L : S → Finset α)
    (select : C → Finset α → B) {s t : S} (hι : ι s = ι t)
    (hA : select (σ (ι s)) (L s) ≠ select (σ (ι t)) (L t)) :
    ¬ ∃ G : I → B, ∀ x, select (σ (ι x)) (L x) = G (ι x) :=
  no_factor_of_witness ι (fun x => select (σ (ι x)) (L x)) hι hA

/-- **Termination need not factor through the image**: two states with one image and two
dispositions refute every law of `τ` through `ι`. -/
theorem term_no_factor_of_witness (ι : S → I) (τ : S → T) {s t : S} (hι : ι s = ι t)
    (hτ : τ s ≠ τ t) : ¬ ∃ G : I → T, ∀ x, τ x = G (ι x) :=
  no_factor_of_witness ι τ hι hτ

/-- A witness against a finer image `κ` refutes factorization through any coarser image `h ∘ κ`. -/
theorem no_factor_of_coarser {K' : Type uK} (κ : S → K') (h : K' → I) (P : S → T)
    (hno : ¬ ∃ G : K' → T, ∀ x, P x = G (κ x)) : ¬ ∃ G : I → T, ∀ x, P x = G (h (κ x)) := by
  rintro ⟨G, hG⟩
  exact hno ⟨G ∘ h, hG⟩

end Quotient

section FirstMax

variable {ι K : Type*} [LinearOrder ι] [LinearOrder K]

omit [LinearOrder ι] in
/-- A nonempty legal set has a nonempty set of maximal-score ties. -/
theorem maxTies_nonempty (σ : ι → K) {L : Finset ι} (h : L.Nonempty) :
    (L.filter fun i => σ i = L.sup' h σ).Nonempty := by
  obtain ⟨i, hi, he⟩ := L.exists_mem_eq_sup' h σ
  exact ⟨i, mem_filter.2 ⟨hi, he.symm⟩⟩

/-- **The first-max selector**: among the legal indices attaining the greatest score, the least
index; `none` on an empty legal set. -/
def firstMax (σ : ι → K) (L : Finset ι) : Option ι :=
  if h : L.Nonempty then
    some ((L.filter fun i => σ i = L.sup' h σ).min' (maxTies_nonempty σ h))
  else none

@[simp] theorem firstMax_empty (σ : ι → K) : firstMax σ (∅ : Finset ι) = none := by
  simp [firstMax]

@[simp] theorem firstMax_singleton (σ : ι → K) (a : ι) : firstMax σ {a} = some a := by
  simp only [firstMax, singleton_nonempty, dif_pos, Option.some.injEq]
  exact mem_singleton.1 (mem_filter.1 (min'_mem _ _)).1

/-- The first-max is legal, attains the maximum score, and is the least index among ties. -/
theorem firstMax_spec {σ : ι → K} {L : Finset ι} {a : ι} (h : firstMax σ L = some a) :
    a ∈ L ∧ (∀ b ∈ L, σ b ≤ σ a) ∧ ∀ b ∈ L, σ b = σ a → a ≤ b := by
  unfold firstMax at h
  split_ifs at h with hne
  have ha := Option.some.inj h
  have hmem := ha ▸ min'_mem _ (maxTies_nonempty σ hne)
  obtain ⟨haL, hσa⟩ := mem_filter.1 hmem
  refine ⟨haL, fun b hb => hσa ▸ L.le_sup' σ hb, fun b hb hσ => ?_⟩
  exact ha ▸ min'_le _ b (mem_filter.2 ⟨hb, hσ.trans hσa⟩)

/-- `firstMax` returns `none` exactly on the empty legal set. -/
theorem firstMax_eq_none_iff {σ : ι → K} {L : Finset ι} : firstMax σ L = none ↔ L = ∅ := by
  unfold firstMax
  split_ifs with hne
  · simpa using hne.ne_empty
  · simpa using not_nonempty_iff_eq_empty.1 hne

/-- A singleton legal set versus an empty one witnesses non-factorization of `firstMax` through
the image for arbitrary scores. -/
theorem firstMax_action_no_factor {S I : Type*} (img : S → I) (σ : I → ι → K)
    (L : S → Finset ι) {s t : S} {a : ι} (hι : img s = img t) (hs : L s = {a}) (ht : L t = ∅) :
    ¬ ∃ G : I → Option ι, ∀ x, firstMax (σ (img x)) (L x) = G (img x) :=
  action_no_factor_of_witness img σ L firstMax hι (by rw [hs, ht]; simp)

end FirstMax

section Cycle

variable {S : Type*} (f : S → S)

/-- **Every orbit revisits a state within `card S` steps**: there exist a tail `m` and period
`p > 0` with `m + p ≤ card S` and `f^[m] x = f^[m + p] x`. -/
theorem exists_orbit_repeat [Fintype S] (x : S) :
    ∃ m p : ℕ, 0 < p ∧ m + p ≤ Fintype.card S ∧ f^[m] x = f^[m + p] x := by
  have hcard : Fintype.card S < Fintype.card (Fin (Fintype.card S + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card S + 1) => f^[i] x) hcard
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
  · exact ⟨i, j - i, by omega, by omega, by rwa [Nat.add_sub_cancel' h.le]⟩
  · exact ⟨j, i - j, by omega, by omega, by rw [Nat.add_sub_cancel' h.le]; exact heq.symm⟩

/-- **A repeated state repeats the whole continuation.** -/
theorem orbit_repeat_continuation {x : S} {m n : ℕ} (h : f^[m] x = f^[n] x) (k : ℕ) :
    f^[m + k] x = f^[n + k] x := by
  rw [add_comm m, add_comm n, Function.iterate_add_apply, Function.iterate_add_apply, h]

/-- **The orbit is periodic from the first repeat on.** -/
theorem orbit_periodic {x : S} {m p : ℕ} (h : f^[m] x = f^[m + p] x) (k : ℕ) :
    f^[m + k] x = f^[m + p + k] x :=
  orbit_repeat_continuation f h k

/-- Every whole number of periods returns to the same point of the cycle. -/
theorem orbit_periodic_mul {x : S} {m p : ℕ} (h : f^[m] x = f^[m + p] x) (q k : ℕ) :
    f^[m + q * p + k] x = f^[m + k] x := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [show m + (q + 1) * p + k = m + p + (q * p + k) by ring, ← orbit_periodic f h,
        ← add_assoc, ih]

/-- **A repeated state repeats every later action** of a policy on states. -/
theorem policy_repeat {B : Type*} (A : S → B) {x : S} {m n : ℕ} (h : f^[m] x = f^[n] x)
    (k : ℕ) : A (f^[m + k] x) = A (f^[n + k] x) := by
  rw [orbit_repeat_continuation f h k]

/-- A policy reading only the image acts identically at equal images along an orbit. -/
theorem policy_eq_of_image_eq {I B : Type*} (ι : S → I) (A' : I → B) {x : S} {m n : ℕ}
    (h : ι (f^[m] x) = ι (f^[n] x)) : A' (ι (f^[m] x)) = A' (ι (f^[n] x)) := by
  rw [h]

/-- **History blindness.** If the step is closed on an image (`ι (f s) = F (ι s)`) and the policy
reads only the image, then equal images repeat both future images and future actions. -/
theorem policy_repeat_of_image_repeat {I B : Type*} (ι : S → I) (F : I → I)
    (hF : ∀ s, ι (f s) = F (ι s)) (A' : I → B) {x : S} {m n : ℕ}
    (h : ι (f^[m] x) = ι (f^[n] x)) (k : ℕ) :
    ι (f^[m + k] x) = ι (f^[n + k] x) ∧ A' (ι (f^[m + k] x)) = A' (ι (f^[n + k] x)) := by
  have closed : Function.Semiconj ι f F := hF
  have himg : ι (f^[m + k] x) = ι (f^[n + k] x) := by
    rw [add_comm m, add_comm n, Function.iterate_add_apply, Function.iterate_add_apply,
      closed.iterate_right k (f^[m] x), closed.iterate_right k (f^[n] x), h]
  exact ⟨himg, by rw [himg]⟩

/-- With a finite image, the image orbit repeats within `card I` steps even for infinite `S`. -/
theorem image_orbit_repeat {I : Type*} [Fintype I] (ι : S → I) (F : I → I)
    (hF : ∀ s, ι (f s) = F (ι s)) (x : S) :
    ∃ m p : ℕ, 0 < p ∧ m + p ≤ Fintype.card I ∧ ι (f^[m] x) = ι (f^[m + p] x) := by
  have closed : Function.Semiconj ι f F := hF
  obtain ⟨m, p, hp, hle, heq⟩ := exists_orbit_repeat F (ι x)
  exact ⟨m, p, hp, hle, by rw [closed.iterate_right m x, closed.iterate_right (m + p) x, heq]⟩

end Cycle

end VerificationKernel.Mechanics.Recovered

import Mathlib.Logic.Function.Basic

/-!
# Factorization

An observer can recover a quantity from a summary precisely when it is constant on each attained fiber, with a total extension under the stated inhabitance premise.
-/

section

namespace VerificationKernel.Mechanics.Recovered
universe u₁ u₂ u₃
section Fiber

variable {S : Type u₁} {K : Type u₂} {B : Type u₃}

/-- **Fiber factorization** (the release's equation `eq:fiber`; appendix A20
P3; A13 W6).  A protected behavior factors through an authorized image exactly
when it is constant on that image's fibers.  The behavior `B` may itself be a
function of the typed future, so this covers "for every typed future `w`". -/
theorem factors_iff_fiber_constant [Nonempty B] (img : S → K) (P : S → B) :
    (∃ G : K → B, ∀ s, P s = G (img s)) ↔ ∀ s t, img s = img t → P s = P t := by
  simpa only [Function.FactorsThrough, funext_iff, Function.comp_apply] using
    (Function.factorsThrough_iff P (f := img)).symm

/-- A single decoder answers every query when equal summaries give equal
answers to each query. The reply type may depend on the query. -/
theorem responses_factor_iff {E : Type*} {Reply : E → Type*} [Nonempty ((e : E) → Reply e)]
    (img : S → K) (response : S → (e : E) → Reply e) :
    (∃ read : K → (e : E) → Reply e, ∀ x e, response x e = read (img x) e) ↔
      ∀ x y, img x = img y → ∀ e, response x e = response y e := by
  simpa only [funext_iff] using factors_iff_fiber_constant img response

/-- The exact incompatibility witness (the release's §erasure): if two states
with the same authorized image differ in a protected behavior, no reduced law
through that image exists. -/
theorem no_factor_of_witness (img : S → K) (P : S → B) {s t : S}
    (himg : img s = img t) (hP : P s ≠ P t) :
    ¬ ∃ G : K → B, ∀ x, P x = G (img x) := by
  rintro ⟨G, hG⟩
  exact hP (by rw [hG s, hG t, himg])

end Fiber
end VerificationKernel.Mechanics.Recovered

end

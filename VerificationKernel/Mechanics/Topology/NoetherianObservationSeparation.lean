import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Lattice.Fold

/-! # Finite separation for arbitrary families of polynomial observations

This formalizes the diagonal-difference argument of Theorem 2.1 in
`mechanics/developments/NOETHERIAN_FINITE_SEPARATION_AND_DEFINABLE_CORE.md`.
Hilbert's basis theorem selects finitely many original polynomial observations.
Their equations on pairs imply every omitted equation, uniformly over every
commutative target ring and every coefficient homomorphism. The set of
realized response profiles need not be finite.
-/

namespace VerificationKernel.Mechanics.Topology.NoetherianObservationSeparation

open MvPolynomial

variable {R σ I : Type*} [CommRing R]

/-- The relation of equal readings is imposed on pairs of points
by evaluating this polynomial on the two copies of the variable set. -/
noncomputable def diagonalDifference (p : MvPolynomial σ R) : MvPolynomial (σ ⊕ σ) R :=
  rename Sum.inl p - rename Sum.inr p

private theorem finite_original_span {B : Type*} [CommRing B] [IsNoetherianRing B]
    (d : I → B) :
    ∃ s : Finset I, Ideal.span (d '' (s : Set I)) = Ideal.span (Set.range d) := by
  classical
  obtain ⟨t, ht, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := B) (Set.range d)).mp
      (IsNoetherian.noetherian _)
  have hex (b : t) : ∃ i, d i = b.val := ht b.property
  choose index hind using hex
  let s := t.attach.image index
  refine ⟨s, le_antisymm (Ideal.span_mono (Set.image_subset_range ..)) ?_⟩
  change Ideal.span (Set.range d) = Ideal.span (t : Set B) at hspan
  rw [hspan]
  apply Ideal.span_mono
  intro b hb
  let z : t := ⟨b, hb⟩
  exact ⟨index z, Finset.mem_image_of_mem index (Finset.mem_attach t z), hind z⟩

/-- A finite set of original observations generates the entire ideal of
diagonal differences in the doubled polynomial ring. -/
theorem finite_diagonal_ideal [Finite σ] [IsNoetherianRing R] (p : I → MvPolynomial σ R) :
    ∃ s : Finset I, Ideal.span ((fun i => diagonalDifference (p i)) '' (s : Set I)) =
      Ideal.span (Set.range (fun i => diagonalDifference (p i))) :=
  finite_original_span _

/-- A diagonal-ideal certificate transports to any commutative target ring.
The same selected indices work for all points and coefficient maps. -/
theorem separation_of_diagonal_ideal {S : Type*} [CommRing S]
    (p : I → MvPolynomial σ R) (s : Finset I)
    (hspan : Ideal.span ((fun i => diagonalDifference (p i)) '' (s : Set I)) =
      Ideal.span (Set.range (fun i => diagonalDifference (p i))))
    (f : R →+* S) (x y : σ → S) :
    (∀ i ∈ s, eval₂Hom f x (p i) = eval₂Hom f y (p i)) ↔
      ∀ i, eval₂Hom f x (p i) = eval₂Hom f y (p i) := by
  let ev := eval₂Hom f (Sum.elim x y)
  have heval (i : I) : ev (diagonalDifference (p i)) =
      eval₂Hom f x (p i) - eval₂Hom f y (p i) := by
    change eval₂Hom f (Sum.elim x y) _ = _
    rw [diagonalDifference, map_sub, eval₂Hom_rename, eval₂Hom_rename]
    rfl
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  have hker : Ideal.span ((fun j => diagonalDifference (p j)) '' (s : Set I)) ≤
      RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact (heval j).trans (sub_eq_zero.mpr (h j hj))
  rw [hspan] at hker
  have hz := hker (Ideal.subset_span (Set.mem_range_self i))
  exact sub_eq_zero.mp ((heval i).symm.trans hz)

/-- Finite original coordinates characterize equal readings on all pairs of
points over the coefficient ring. -/
theorem finite_polynomial_separation [Finite σ] [IsNoetherianRing R] (p : I → MvPolynomial σ R) :
    ∃ s : Finset I, ∀ x y : σ → R,
      (∀ i ∈ s, eval x (p i) = eval y (p i)) ↔ ∀ i, eval x (p i) = eval y (p i) := by
  obtain ⟨s, hs⟩ := finite_diagonal_ideal p
  exact ⟨s, fun x y => separation_of_diagonal_ideal p s hs (RingHom.id R) x y⟩

/-- Pulling an output polynomial back along a word of substitutions. The head
of the word executes first, as in the extensional mechanics word map. -/
noncomputable def wordObservation {Act : Type*} (step : Act → σ → MvPolynomial σ R)
    (out : MvPolynomial σ R) : List Act → MvPolynomial σ R
  | [] => out
  | a :: w => bind₁ (step a) (wordObservation step out w)

/-- Evaluating the pulled-back polynomial agrees with running the actual
coordinate updates in word order and reading the output at the last state. -/
theorem wordObservation_eval {S Act : Type*} [CommRing S] (f : R →+* S)
    (step : Act → σ → MvPolynomial σ R) (out : MvPolynomial σ R) (w : List Act) (x : σ → S) :
    eval₂Hom f x (wordObservation step out w) =
      eval₂Hom f (w.foldl (fun z a j => eval₂Hom f z (step a j)) x) out := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact (eval₂Hom_bind₁ f x (step a) _).trans (ih _)

/-- Some finite word depth determines every observed future of a polynomial
transition system. The alphabet and the output roster may both be infinite. -/
theorem polynomial_word_horizon [Finite σ] [IsNoetherianRing R]
    {Act Out : Type*} (step : Act → σ → MvPolynomial σ R) (obs : Out → MvPolynomial σ R) :
    ∃ H : ℕ, ∀ x y : σ → R,
      (∀ w : List Act, w.length ≤ H → ∀ o : Out,
        eval x (wordObservation step (obs o) w) = eval y (wordObservation step (obs o) w)) ↔
      ∀ (w : List Act) (o : Out),
        eval x (wordObservation step (obs o) w) = eval y (wordObservation step (obs o) w) := by
  classical
  let p (i : List Act × Out) := wordObservation step (obs i.2) i.1
  obtain ⟨s, hs⟩ := finite_polynomial_separation p
  refine ⟨s.sup (fun i => i.1.length), fun x y => ⟨fun h w o => ?_, fun h w _ o => h w o⟩⟩
  exact (hs x y).1 (fun i hi => h i.1 (Finset.le_sup (f := fun j => j.1.length) hi) i.2) (w, o)

end VerificationKernel.Mechanics.Topology.NoetherianObservationSeparation

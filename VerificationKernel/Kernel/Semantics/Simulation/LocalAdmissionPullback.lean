import VerificationKernel.Kernel.Semantics.Factorization
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Function.Iterate

/-!
# Local admission transport and decision pullback

Chart-level boundary bridges, piecewise-valid local chart composition across changing summary
types (`chartRun`), observation coherence at shared endpoints, and natural-rank hitting times.
-/

namespace VerificationKernel.Mechanics.Recovered.LocalAdmissionTransport
variable {X Q : Type*}

/-- A total bridge between chart summaries exists exactly when the next summary is constant on
the old summary's boundary fibers. -/
theorem boundary_bridge_exists_iff {Q' : Type*} [Nonempty Q']
    (q : X → Q) (r : X → Q') (boundary : Set X) :
    (∃ bridge : Q → Q', ∀ x ∈ boundary, r x = bridge (q x)) ↔
      ∀ x ∈ boundary, ∀ y ∈ boundary, q x = q y → r x = r y := by
  simpa only [Subtype.forall] using
    factors_iff_fiber_constant (fun x : boundary => q x) (fun x : boundary => r x)

/-- A constructive section supplies an exact original-region membership test. -/
theorem constructor_image_iff (make : Q → X) (read : X → Q)
    (section_law : ∀ q, read (make q) = q) (x : X) :
    x ∈ Set.range make ↔ make (read x) = x :=
  ⟨fun ⟨q, hq⟩ => hq ▸ by rw [section_law], fun h => ⟨read x, h⟩⟩

/-- On the section's image, the bridge is executable by reconstruction followed by the next read. -/
theorem constructor_image_bridge {Q' : Type*}
    (make : Q → X) (read : X → Q) (section_law : ∀ q, read (make q) = q)
    (next : X → Q') (x : X) (admitted : x ∈ Set.range make) :
    next x = (next ∘ make) (read x) := by
  rw [Function.comp_apply, (constructor_image_iff make read section_law x).mp admitted]

/-- A boundary collision rules out every bridge using only the old summary. -/
theorem no_boundary_bridge_of_witness {Q' : Type*}
    (q : X → Q) (r : X → Q') (boundary : Set X) {x y : X}
    (hx : x ∈ boundary) (hy : y ∈ boundary) (same : q x = q y) (different : r x ≠ r y) :
    ¬ ∃ bridge : Q → Q', ∀ z ∈ boundary, r z = bridge (q z) := fun ⟨b, hb⟩ =>
  no_factor_of_witness (fun z : boundary => q z) (fun z : boundary => r z)
    (s := ⟨x, hx⟩) (t := ⟨y, hy⟩) same different ⟨b, fun z => hb z z.property⟩

/-- Local chart iteration: only states prior to step `n` need lie in the chart domain `C`. -/
theorem local_iterate_image (F : X → X) (U : Q → Q) (q : X → Q) (C : Set X)
    (hstep : ∀ x ∈ C, q (F x) = U (q x)) (x : X) (n : ℕ)
    (hprefix : ∀ k, k < n → F^[k] x ∈ C) : q (F^[n] x) = U^[n] (q x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    exact (ih (F x) fun k hk => hprefix (k + 1) (Nat.succ_lt_succ hk)).trans
      (congrArg (U^[n]) (hstep x (hprefix 0 (Nat.zero_lt_succ n))))

/-- Two locally valid charts compose through their actual boundary state. -/
theorem local_handoff_image {Q' : Type*} (F : X → X) (U : Q → Q) (V : Q' → Q')
    (q : X → Q) (r : X → Q') (bridge : Q → Q') (C D : Set X)
    (first : ∀ x ∈ C, q (F x) = U (q x))
    (second : ∀ x ∈ D, r (F x) = V (r x))
    (x : X) (n m : ℕ) (hprefix : ∀ k < n, F^[k] x ∈ C)
    (hsuffix : ∀ k < m, F^[k] (F^[n] x) ∈ D)
    (at_boundary : r (F^[n] x) = bridge (q (F^[n] x))) :
    r (F^[n+m] x) = V^[m] (bridge (U^[n] (q x))) := by
  calc
    _ = r (F^[m] (F^[n] x)) := by rw [Nat.add_comm n m, Function.iterate_add_apply]
    _ = V^[m] (r (F^[n] x)) := local_iterate_image F V r D second _ m hsuffix
    _ = _ := by rw [at_boundary, local_iterate_image F U q C first x n hprefix]

/-- Original elapsed time at each chart boundary. Zero-length charts are allowed. -/
def chartTime (length : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => chartTime length n + length n

/-- Execute each admitted segment and apply its boundary representation change. -/
def chartRun {State : ℕ → Type*} (update : (j : ℕ) → State j → State j)
    (bridge : (j : ℕ) → State j → State (j+1)) (length : ℕ → ℕ)
    (initial : State 0) : (n : ℕ) → State n
  | 0 => initial
  | n+1 => bridge n ((update n)^[length n] (chartRun update bridge length initial n))

/-- Any finite atlas word preserves its final source image under per-chart admission and
boundary agreement. -/
theorem finite_chart_image {State : ℕ → Type*} (F : X → X)
    (q : (j : ℕ) → X → State j) (update : (j : ℕ) → State j → State j)
    (bridge : (j : ℕ) → State j → State (j+1)) (length : ℕ → ℕ) (C : ℕ → Set X)
    (x : X) (n : ℕ)
    (steps : ∀ j < n, ∀ y ∈ C j, q j (F y) = update j (q j y))
    (prefixes : ∀ j < n, ∀ k < length j, F^[k] (F^[chartTime length j] x) ∈ C j)
    (boundaries : ∀ j < n, q (j+1) (F^[chartTime length (j+1)] x) =
      bridge j (q j (F^[chartTime length (j+1)] x))) :
    q n (F^[chartTime length n] x) = chartRun update bridge length (q 0 x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have previous := ih (fun j hj => steps j (by omega))
      (fun j hj => prefixes j (by omega)) (fun j hj => boundaries j (by omega))
    rw [boundaries n (by omega)]
    change bridge n (q n (F^[chartTime length n + length n] x)) = _
    rw [Nat.add_comm (chartTime length n) (length n), Function.iterate_add_apply,
      local_iterate_image F (update n) (q n) (C n) (steps n (by omega)) _
        (length n) (prefixes n (by omega)), previous]
    rfl

/-- Two admitted chart decompositions agree through their declared observers at a common actual
source endpoint. -/
theorem finite_chart_observation_coherence {State Other : ℕ → Type*} {O : Type*}
    (F : X → X) (q : (j : ℕ) → X → State j) (r : (j : ℕ) → X → Other j)
    (U : (j : ℕ) → State j → State j) (V : (j : ℕ) → Other j → Other j)
    (bridge : (j : ℕ) → State j → State (j+1))
    (otherBridge : (j : ℕ) → Other j → Other (j+1))
    (length duration : ℕ → ℕ) (C D : ℕ → Set X) (x : X) (n m : ℕ)
    (steps : ∀ j < n, ∀ y ∈ C j, q j (F y) = U j (q j y))
    (otherSteps : ∀ j < m, ∀ y ∈ D j, r j (F y) = V j (r j y))
    (prefixes : ∀ j < n, ∀ k < length j, F^[k] (F^[chartTime length j] x) ∈ C j)
    (otherPrefixes : ∀ j < m, ∀ k < duration j, F^[k] (F^[chartTime duration j] x) ∈ D j)
    (boundaries : ∀ j < n, q (j+1) (F^[chartTime length (j+1)] x) =
      bridge j (q j (F^[chartTime length (j+1)] x)))
    (otherBoundaries : ∀ j < m, r (j+1) (F^[chartTime duration (j+1)] x) =
      otherBridge j (r j (F^[chartTime duration (j+1)] x)))
    (endpoint : F^[chartTime length n] x = F^[chartTime duration m] x)
    (observe : X → O) (read : State n → O) (otherRead : Other m → O)
    (observed : observe (F^[chartTime length n] x) = read (q n (F^[chartTime length n] x)))
    (otherObserved : observe (F^[chartTime duration m] x) =
      otherRead (r m (F^[chartTime duration m] x))) :
    read (chartRun U bridge length (q 0 x) n) =
      otherRead (chartRun V otherBridge duration (r 0 x) m) := by
  rw [← finite_chart_image F q U bridge length C x n steps prefixes boundaries,
    ← finite_chart_image F r V otherBridge duration D x m otherSteps otherPrefixes otherBoundaries]
  exact observed.symm.trans ((congrArg observe endpoint).trans otherObserved)

/-- A zero-time cycle of representation changes closes back to the attained initial summary. -/
theorem zero_time_chart_cycle {State : ℕ → Type*} (q : (j : ℕ) → X → State j)
    (update : (j : ℕ) → State j → State j)
    (bridge : (j : ℕ) → State j → State (j+1)) (length : ℕ → ℕ)
    (x : X) (n : ℕ) (zero : ∀ j < n, length j = 0)
    (boundaries : ∀ j < n, q (j+1) x = bridge j (q j x))
    (back : State n → State 0) (closes : back (q n x) = q 0 x) :
    back (chartRun update bridge length (q 0 x) n) = q 0 x := by
  have image := finite_chart_image (id : X → X) q update bridge length (fun _ => ∅) x n
    (fun _ _ _ hy => hy.elim)
    (fun j hj k hk => by rw [zero j hj] at hk; omega)
    (by simpa using boundaries)
  have same : q n x = chartRun update bridge length (q 0 x) n := by simpa using image
  exact (congrArg back same.symm).trans closes

end VerificationKernel.Mechanics.Recovered.LocalAdmissionTransport

namespace VerificationKernel.Mechanics.Recovered.DecisionPullback
variable {X Q : Type*}

theorem iterate_mem (F : X → X) (I : Set X) (hinv : ∀ x ∈ I, F x ∈ I)
    (x : X) (hx : x ∈ I) (n : ℕ) : F^[n] x ∈ I := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (F x) (hinv x hx)

theorem iterate_image (F : X → X) (U : Q → Q) (I : Set X) (q : X → Q)
    (hinv : ∀ x ∈ I, F x ∈ I) (hstep : ∀ x ∈ I, q (F x) = U (q x))
    (x : X) (hx : x ∈ I) (n : ℕ) : q (F^[n] x) = U^[n] (q x) :=
  LocalAdmissionTransport.local_iterate_image F U q I hstep x n
    (fun k _ => iterate_mem F I hinv x hx k)

/-- A supplied halt-or-descent witness constructs a finite hitting time. -/
theorem reaches_of_rank_progress (F : X → X) (I H : Set X) (ρ : X → ℕ)
    (hinv : ∀ x ∈ I, F x ∈ I) (progress : ∀ x ∈ I, x ∈ H ∨ ρ (F x) < ρ x)
    (x : X) (hx : x ∈ I) : ∃ n, n ≤ ρ x ∧ F^[n] x ∈ H := by
  generalize hk : ρ x = k
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    rcases progress x hx with done | drop
    · exact ⟨0, Nat.zero_le _, done⟩
    · obtain ⟨n, hn, reached⟩ := ih (ρ (F x)) (hk ▸ drop) (F x) (hinv x hx) rfl
      exact ⟨n + 1, by omega, reached⟩

/-- A strictly decreasing natural rank supplies a finite hitting time into `H`. -/
theorem rank_reaches_halt (F : X → X) (I H : Set X) (ρ : X → ℕ)
    (hinv : ∀ x ∈ I, F x ∈ I)
    (hdec : ∀ x ∈ I, x ∉ H → ρ (F x) < ρ x) (x : X) (hx : x ∈ I) :
    ∃ n, n ≤ ρ x ∧ F^[n] x ∈ H :=
  reaches_of_rank_progress F I H ρ hinv
    (fun q hq => (Classical.em (q ∈ H)).imp_right (hdec q hq)) x hx

end VerificationKernel.Mechanics.Recovered.DecisionPullback

import VerificationKernel.Kernel.Semantics.Factorization
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic

/-!
# Observation

A witnessed collision disproves a coarse explanation. A source-bound face and complete native-order rival comparison can recover the two distinct answers.
-/

section

namespace VerificationKernel.Mechanics.Recovered.DiscoveredObservation
open Function Finset
noncomputable section

/-- A genuine source collision rules out any decoder depending only on the current explanation. -/
theorem coarse_insufficient {X K O : Type*} (code : X → K) (obs : X → O) (a b : X)
    (same : code a = code b) (changed : obs a ≠ obs b) :
    ¬ ∃ read : K → O, ∀ x, read (code x) = obs x := by
  rintro ⟨read, h⟩
  exact no_factor_of_witness code obs same changed ⟨read, fun x => (h x).symm⟩

/-- An actual finite path with different endpoint observations has a changed
edge. No monotonicity, binary output or interpolation of internal ports is
required. Original admission and one-factor adjacency belong to the path. -/
theorem changed_path_has_edge {O : Type*} (f : ℕ → O) (n : ℕ)
    (changed : f 0 ≠ f n) : ∃ i < n, f i ≠ f (i+1) := by
  classical
  induction n with
  | zero => exact False.elim (changed rfl)
  | succ n ih =>
    by_cases same : f 0 = f n
    · exact ⟨n, Nat.lt_succ_self n, fun h => changed (same.trans h)⟩
    · obtain ⟨i, hi, h⟩ := ih same
      exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n), h⟩

/-- The unchanged source order is important. Each step may be rounded;
only monotonicity in the running sum and this row's two-sided term bound are needed. -/
theorem ordered_enclosure {A : Type*} [Preorder A]
    (advance : ℕ → A → A) (lower upper : ℕ → A → A)
    (f lo hi : ℕ → A) (n : ℕ) (start : lo 0 ≤ f 0 ∧ f 0 ≤ hi 0)
    (run : ∀ i < n, f (i+1) = advance i (f i))
    (left : ∀ i < n, lo (i+1) = lower i (lo i))
    (right : ∀ i < n, hi (i+1) = upper i (hi i))
    (band : ∀ i < n, ∀ l y h, l ≤ y → y ≤ h →
             lower i l ≤ advance i y ∧ advance i y ≤ upper i h) :
    lo n ≤ f n ∧ f n ≤ hi n := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have prev := ih (fun i h => run i (by omega)) (fun i h => left i (by omega))
      (fun i h => right i (by omega)) (fun i h => band i (by omega))
    rw [run n (by omega),left n (by omega),right n (by omega)]
    exact band n (by omega) _ _ _ prev.1 prev.2

/-- The bounds preserve earlier-roster priority at an equality. -/
theorem ordered_all_rivals {n : ℕ} (score lo hi : Fin n → ℝ) (winner : Fin n)
    (bounds : ∀ i, lo i ≤ score i ∧ score i ≤ hi i)
    (earlier : ∀ i < winner, hi i < lo winner)
    (later : ∀ i > winner, hi i ≤ lo winner) :
    (∀ i < winner, score i < score winner) ∧ (∀ i > winner, score i ≤ score winner) := by
  exact ⟨fun i h => lt_of_le_of_lt (bounds i).2 ((earlier i h).trans_le (bounds winner).1),
         fun i h => (bounds i).2.trans ((later i h).trans (bounds winner).1)⟩

variable {I : Type*} [DecidableEq I]
def face (S : Finset I) (atSide a b z : I → ℝ) : Prop :=
  (∀ i, min (a i) (b i) ≤ z i ∧ z i ≤ max (a i) (b i)) ∧ (∀ i ∈ S, z i=atSide i)

theorem both_originals (S : Finset I) (a b : I → ℝ) :
    face S a a b a ∧ face S b a b b :=
  ⟨⟨fun i => ⟨min_le_left ..,le_max_left ..⟩,fun _ _ => rfl⟩,
   ⟨fun i => ⟨min_le_right ..,le_max_right ..⟩,fun _ _ => rfl⟩⟩

/-- The small set has a uniform causal contract on the common box.
Only the two endpoints require physical original admission. -/
theorem pair_predicts {X O K : Type*} (cut : X → I → ℝ) (obs : X → O)
    (tail : (I → ℝ) → O) (code : (I → ℝ) → K) (S : Finset I) (x y : X) (A B : O)
    (binding : ∀ z, obs z=tail (cut z)) (same : code (cut x)=code (cut y))
    (left : ∀ z, face S (cut x) (cut x) (cut y) z → tail z=A)
    (right : ∀ z, face S (cut y) (cut x) (cut y) z → tail z=B) (distinct : A≠B) :
    obs x=A ∧ obs y=B ∧ ¬ ∃ read : K → O, ∀ z, read (code (cut z))=obs z := by
  obtain ⟨a,b⟩ := both_originals S (cut x) (cut y)
  have hx := (binding x).trans (left _ a)
  have hy := (binding y).trans (right _ b)
  exact ⟨hx,hy,coarse_insufficient (fun z => code (cut z)) obs x y same (by rwa [hx,hy])⟩

theorem successor_of_selected {X O S : Type*} (advance : X → O → S)
    (x : X) (actual predicted : O) (proved : actual=predicted) :
    advance x actual=advance x predicted := congrArg (advance x) proved

end
end VerificationKernel.Mechanics.Recovered.DiscoveredObservation

end

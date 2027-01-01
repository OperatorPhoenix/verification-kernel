import VerificationKernel.Kernel.Algebra.LinearDynamics
import VerificationKernel.Kernel.Composition.SelectedTransition
import VerificationKernel.Kernel.Decisions.NativeMargins
import VerificationKernel.Kernel.Decisions.NormalizedObservation
import Mathlib.Algebra.BigOperators.Pi

/-!
# Finite Admission

Transport local contact and decision conditions across admitted selected transitions.
-/

namespace VerificationKernel.Mechanics.Recovered.SourceField
open Finset
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The owned ordered affine expansion. Coefficients and offsets may depend on
the entire actual source run. This definition does not free those controls. -/
def field (A : ℕ → Module.End ℝ V) (b : ℕ → V) (n : ℕ) (v : V) : V :=
  transition A n 0 v + ∑ j ∈ range n, transition A n (j+1) (b j)

/-- A source-ordered local law derives the whole field; equality of complete
outputs is a conclusion, never a hypothesis. The cut includes all live uses,
so this also applies to a DAG stored in source order with fan-out and joins. -/
theorem source_field {S : Type*} (f : ℕ → S → S) (cut : ℕ → S → V)
    (A : ℕ → Module.End ℝ V) (b : ℕ → V) (n : ℕ) (x : S)
    (law : ∀ j < n, cut (j+1) (f j (stageRun f 0 j x)) =
      A j (cut j (stageRun f 0 j x)) + b j) :
    cut n (stageRun f 0 n x) = field A b n (cut 0 x) := by
  have h := variation_of_constants A b (fun j => cut j (stageRun f 0 j x)) n
    (fun j hj => by simpa only [stageRun, Nat.zero_add, Module.End.smul_def] using law j hj)
  simpa only [field, stageRun, Module.End.smul_def] using h

/-- Keep the same source-conditioned operators while splitting literal local
contacts from the offset. This is not a second run with contacts disabled. -/
theorem field_contacts (A : ℕ → Module.End ℝ V) (b e : ℕ → V) (n : ℕ) (x : V) :
    field A (fun j => b j + e j) n x = field A b n x +
      ∑ j ∈ range n, transition A n (j+1) (e j) := by
  simp only [field, map_add, sum_add_distrib]
  abel

/-- Contract the complete consumer before any support/enclosure step. The
index can contain all rival covectors and value together; contacts stay shared. -/
theorem read_contacts {Y : Type*} [AddCommGroup Y]
    (read : V →+ Y) (A : ℕ → Module.End ℝ V) (b e : ℕ → V) (n : ℕ) (x : V) :
    read (field A (fun j => b j + e j) n x) = read (field A b n x) +
      ∑ j ∈ range n, read (transition A n (j+1) (e j)) := by
  rw [field_contacts, map_add, map_sum]

/-- Complete finite change with the operators rebound at the second actual
source. Changes of every offset and contact remain in the same forcing. -/
theorem field_change (A B : ℕ → Module.End ℝ V) (a b x y : ℕ → V) (n : ℕ)
    (hx : ∀ j < n, x (j+1) = A j (x j) + a j)
    (hy : ∀ j < n, y (j+1) = B j (y j) + b j) :
    y n - x n = field B (fun j => (B j - A j) (x j) + (b j-a j)) n (y 0-x 0) := by
  apply variation_of_constants B _ (fun j => y j-x j) n
  intro j hj
  rw [hy j hj, hx j hj]
  change B j (y j) + b j - (A j (x j) + a j) =
    B j (y j-x j) + ((B j (x j)-A j (x j)) + (b j-a j))
  rw [map_sub]
  abel

end VerificationKernel.Mechanics.Recovered.SourceField

namespace VerificationKernel.Mechanics.Recovered.CertifiedContinuation

/-- Join a complete ordered native decision to actual selected continuation.
Later ties are admitted. Value and other protected observations still need
their own commuting equation; decision preservation alone cannot supply it. -/
theorem ordered_native_fullTrace {X Q E O P : Type*} [LinearOrder E]
    (C : Transducer X E O P) (R : Transducer Q E O P)
    (I : Set X) (q : X → Q) (sourceChoose : X → E) (choose : Q → E)
    (score lower : X → E → ℝ)
    (hsource : ∀ x ∈ I, NormalizedSetDecision.FirstMax (score x) (sourceChoose x))
    (bounds : ∀ x ∈ I, ∀ e, lower x e ≤ score x (choose (q x))-score x e)
    (earlier : ∀ x ∈ I, ∀ e < choose (q x), 0 < lower x e)
    (later : ∀ x ∈ I, ∀ e, choose (q x) < e → 0 ≤ lower x e)
    (hinv : ∀ x ∈ I, C.step x (sourceChoose x) ∈ I)
    (hstep : ∀ x ∈ I, q (C.step x (sourceChoose x)) = R.step (q x) (sourceChoose x))
    (hout : ∀ x ∈ I, C.out x (sourceChoose x) = R.out (q x) (sourceChoose x))
    (hobs : ∀ x ∈ I, C.obs x = R.obs (q x)) (x : X) (hx : x ∈ I) (w : List Unit) :
    (selectState C sourceChoose).fullTrace x w = (selectState R choose).fullTrace (q x) w :=
  selected_fullTrace C R I q sourceChoose choose
    (fun y hy => NormalizedSetDecision.first_max_unique (score y) _ _ (hsource y hy)
      (NormalizedSetDecision.first_max_of_gap_bounds (score y) (lower y) (choose (q y))
        (bounds y hy) (earlier y hy) (later y hy))) hinv hstep hout hobs x hx w

end VerificationKernel.Mechanics.Recovered.CertifiedContinuation

section

/-! Source-bound numerical contacts are propagated and joined before support.
The ordered expansion reuses variation_of_constants; no global linear model
or independent native-error assignment is inferred from it. -/
namespace VerificationKernel.Mechanics.Recovered.ContactFlow
open Finset Deciding DecidingComposition NativeSelection
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def evolution (A : ℕ → Module.End ℝ V) (B : ℕ → W →ₗ[ℝ] V)
    (H0 : W →ₗ[ℝ] V) : ℕ → W →ₗ[ℝ] V
  | 0 => H0
  | n + 1 => (A n).comp (evolution A B H0 n) + B n

@[simp] theorem evolution_zero (A : ℕ → Module.End ℝ V) (B : ℕ → W →ₗ[ℝ] V)
    (H0 : W →ₗ[ℝ] V) : evolution A B H0 0 = H0 := rfl

@[simp] theorem evolution_succ (A : ℕ → Module.End ℝ V) (B : ℕ → W →ₗ[ℝ] V)
    (H0 : W →ₗ[ℝ] V) (n : ℕ) (e : W) :
    evolution A B H0 (n + 1) e = A n (evolution A B H0 n e) + B n e := rfl

theorem ordered_expansion (A : ℕ → Module.End ℝ V) (B : ℕ → W →ₗ[ℝ] V)
    (H0 : W →ₗ[ℝ] V) (n : ℕ) (e : W) :
    evolution A B H0 n e = transition A n 0 (H0 e) +
      ∑ j ∈ range n, transition A n (j + 1) (B j e) := by
  have h := variation_of_constants A (fun j => B j e)
    (fun j => evolution A B H0 j e) n (fun j _ => by rfl)
  exact h

def joinedRead (H : W →ₗ[ℝ] V) (w : V →ₗ[ℝ] ℝ) (direct : W →ₗ[ℝ] ℝ) : W →ₗ[ℝ] ℝ :=
  w.comp H + direct

@[simp] theorem joinedRead_apply (H : W →ₗ[ℝ] V) (w : V →ₗ[ℝ] ℝ)
    (direct : W →ₗ[ℝ] ℝ) (e : W) : joinedRead H w direct e = w (H e) + direct e := rfl

/-- Eligibility and maximality are source obligations; ties need another contract. -/
theorem choice_of_joined_contact {E : Type*}
    (H : W →ₗ[ℝ] V) (e : W) (delta : V) (hdelta : delta = H e)
    (score : E → ℝ) (eligible : E → Prop) (selected target : E)
    (hs : eligible selected) (ht : eligible target)
    (hmax : ∀ r, eligible r → score r ≤ score selected)
    (margin lower : E → ℝ) (w : E → V →ₗ[ℝ] ℝ) (direct : E → W →ₗ[ℝ] ℝ)
    (contact : ∀ r, eligible r → r ≠ target →
      score target - score r = margin r + w r delta + direct r e)
    (bound : ∀ r, eligible r → r ≠ target → lower r ≤ joinedRead H (w r) (direct r) e)
    (strict : ∀ r, eligible r → r ≠ target → 0 < margin r + lower r) :
    selected = target := by
  apply maximal_choice_eq score eligible selected target hs ht hmax
  intro r hr hne
  have hc := contact r hr hne
  have hb := bound r hr hne
  have hp := strict r hr hne
  rw [hdelta] at hc
  rw [joinedRead_apply] at hb
  linarith

section Coordinates
variable {J : Type*} [Fintype J] [DecidableEq J]

def coordinateRow (L : (J → ℝ) →ₗ[ℝ] ℝ) (j : J) : ℝ := L (Pi.single j 1)

theorem coordinate_expansion (L : (J → ℝ) →ₗ[ℝ] ℝ) (e : J → ℝ) :
    L e = ∑ j, coordinateRow L j * e j := by
  have he : (∑ j, e j • Pi.single j (1 : ℝ)) = e := by
    funext k
    simp [Pi.single_apply]
  calc
    L e = L (∑ j, e j • Pi.single j (1 : ℝ)) := congrArg L he.symm
    _ = ∑ j, e j * L (Pi.single j 1) := by simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by simp only [coordinateRow, mul_comm]

theorem joined_box_lower (H : (J → ℝ) →ₗ[ℝ] V) (w : V →ₗ[ℝ] ℝ)
    (direct : (J → ℝ) →ₗ[ℝ] ℝ) (e lo hi : J → ℝ)
    (hlo : ∀ j, 0 < coordinateRow (joinedRead H w direct) j → lo j ≤ e j)
    (hhi : ∀ j, coordinateRow (joinedRead H w direct) j < 0 → e j ≤ hi j) :
    boxSupport univ (coordinateRow (joinedRead H w direct)) lo hi ≤ joinedRead H w direct e := by
  rw [coordinate_expansion]
  exact boxSupport_le (fun j _ => hlo j) (fun j _ => hhi j)

end Coordinates
end VerificationKernel.Mechanics.Recovered.ContactFlow

end

section

/-! Local correspondence preserves admitted prefixes and exact first exits.
Unlike invariant-relative simulation, no step agreement after refusal is needed.
Safety kernels and domain-reflection doctrine are existing mathematical owners;
this module supplies their local source-to-functional boundary connection. -/
namespace VerificationKernel.Mechanics.Recovered.LocalAdmissionTransport
open DecisionPullback CertifiedContinuation
variable {X Q E O P : Type*}

theorem path_guard_forward (F : X → X) (U : Q → Q) (q : X → Q) (C : Set X) (D : Set Q)
    (hguard : ∀ x ∈ C, q x ∈ D) (hstep : ∀ x ∈ C, q (F x) = U (q x))
    (x : X) (n : ℕ) (hp : x ∈ pathRegion F (fun _ => C) n) :
    q x ∈ pathRegion U (fun _ => D) n := by
  intro k hk
  rw [← local_iterate_image F U q C hstep x k (fun j hj => hp j (by omega))]
  exact hguard _ (hp k hk)

/-- Guard reflection bootstraps each source state before invoking its local step law. -/
theorem path_guard_reflect (F : X → X) (U : Q → Q) (q : X → Q) (C : Set X) (D : Set Q)
    (hguard : ∀ x, x ∈ C ↔ q x ∈ D) (hstep : ∀ x ∈ C, q (F x) = U (q x))
    (x : X) (n : ℕ) (hp : q x ∈ pathRegion U (fun _ => D) n) :
    x ∈ pathRegion F (fun _ => C) n := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    apply (hguard _).mpr
    rw [local_iterate_image F U q C hstep x k (fun j hj => ih j hj (hj.le.trans hk))]
    exact hp k hk

theorem path_guard_iff (F : X → X) (U : Q → Q) (q : X → Q) (C : Set X) (D : Set Q)
    (hguard : ∀ x, x ∈ C ↔ q x ∈ D) (hstep : ∀ x ∈ C, q (F x) = U (q x))
    (x : X) (n : ℕ) :
    x ∈ pathRegion F (fun _ => C) n ↔ q x ∈ pathRegion U (fun _ => D) n :=
  ⟨path_guard_forward F U q C D (fun y hy => (hguard y).mp hy) hstep x n,
    path_guard_reflect F U q C D hguard hstep x n⟩

/-- This transports the owned all-future admission predicate; it constructs no new kernel. -/
theorem future_admission_iff (F : X → X) (U : Q → Q) (q : X → Q) (C : Set X) (D : Set Q)
    (hguard : ∀ x, x ∈ C ↔ q x ∈ D) (hstep : ∀ x ∈ C, q (F x) = U (q x)) (x : X) :
    (∀ n, F^[n] x ∈ C) ↔ ∀ n, U^[n] (q x) ∈ D := by
  constructor
  · intro h n
    exact ((path_guard_iff F U q C D hguard hstep x n).mp (fun k _ => h k)) n (Nat.le_refl _)
  · intro h n
    exact ((path_guard_iff F U q C D hguard hstep x n).mpr (fun k _ => h k)) n (Nat.le_refl _)

/-- Exact refusal time without an invariant or post-exit correspondence premise. -/
theorem first_exit_iff (F : X → X) (U : Q → Q) (q : X → Q) (C : Set X) (D : Set Q)
    (hguard : ∀ x, x ∈ C ↔ q x ∈ D) (hstep : ∀ x ∈ C, q (F x) = U (q x))
    (x : X) (n : ℕ) : FirstHit F Cᶜ x n ↔ FirstHit U Dᶜ (q x) n := by
  classical
  constructor
  · intro h
    have hs : ∀ k, k < n → F^[k] x ∈ C := by
      intro k hk
      simpa only [Set.mem_compl_iff, not_not] using h.2 k hk
    have he := local_iterate_image F U q C hstep x n hs
    refine ⟨?_, ?_⟩
    · intro hd
      exact h.1 ((hguard _).mpr (by rw [he]; exact hd))
    · intro k hk hbad
      have hei := local_iterate_image F U q C hstep x k (fun j hj => hs j (by omega))
      apply hbad
      rw [← hei]
      exact (hguard _).mp (hs k hk)
  · intro h
    have hs : ∀ k, k < n → F^[k] x ∈ C := by
      intro k hk
      have hp : q x ∈ pathRegion U (fun _ => D) k := by
        intro j hj
        simpa only [Set.mem_compl_iff, not_not] using h.2 j (by omega)
      exact path_guard_reflect F U q C D hguard hstep x k hp k (Nat.le_refl _)
    have he := local_iterate_image F U q C hstep x n hs
    refine ⟨?_, ?_⟩
    · intro hc
      have hd := (hguard _).mp hc
      rw [he] at hd
      exact h.1 hd
    · intro k hk hbad
      exact hbad (hs k hk)

/-- A new chart's first exit is read from the handed-off state. Guard reflection
is required only for that new chart; no post-exit step law is supplied. -/
theorem first_exit_after_handoff {Q' : Type*}
    (F : X → X) (U : Q → Q) (V : Q' → Q') (q : X → Q) (r : X → Q')
    (bridge : Q → Q') (C D : Set X) (D' : Set Q')
    (first : ∀ x ∈ C, q (F x) = U (q x))
    (second : ∀ x ∈ D, r (F x) = V (r x))
    (guards : ∀ x, x ∈ D ↔ r x ∈ D')
    (x : X) (n m : ℕ) (hprefix : ∀ k < n, F^[k] x ∈ C)
    (at_boundary : r (F^[n] x) = bridge (q (F^[n] x))) :
    FirstHit F Dᶜ (F^[n] x) m ↔ FirstHit V D'ᶜ (bridge (U^[n] (q x))) m := by
  rw [first_exit_iff F V r D D' guards second,
    at_boundary, local_iterate_image F U q C first x n hprefix]

/-- The final chart's first refusal is preserved after any finite sequence of
admitted handoffs. Only this last chart needs its guard reflected. -/
theorem first_exit_after_chart_chain {State : ℕ → Type*} (F : X → X)
    (q : (j : ℕ) → X → State j) (update : (j : ℕ) → State j → State j)
    (bridge : (j : ℕ) → State j → State (j+1)) (length : ℕ → ℕ) (C : ℕ → Set X)
    (x : X) (n m : ℕ)
    (steps : ∀ j < n, ∀ y ∈ C j, q j (F y) = update j (q j y))
    (prefixes : ∀ j < n, ∀ k < length j, F^[k] (F^[chartTime length j] x) ∈ C j)
    (boundaries : ∀ j < n, q (j+1) (F^[chartTime length (j+1)] x) =
      bridge j (q j (F^[chartTime length (j+1)] x)))
    (D : Set X) (D' : Set (State n))
    (last : ∀ y ∈ D, q n (F y) = update n (q n y))
    (guards : ∀ y, y ∈ D ↔ q n y ∈ D') :
    FirstHit F Dᶜ (F^[chartTime length n] x) m ↔
      FirstHit (update n) D'ᶜ (chartRun update bridge length (q 0 x) n) m := by
  rw [first_exit_iff F (update n) (q n) D D' guards last,
    finite_chart_image F q update bridge length C x n steps prefixes boundaries]

/-- Every boundary observation in this finite word is admitted. No invariant is needed. -/
theorem selected_prefix_trace (C : Transducer X E O P) (R : Transducer Q E O P)
    (D : Set X) (q : X → Q) (sourceChoose : X → E) (choose : Q → E)
    (hchoice : ∀ x ∈ D, sourceChoose x = choose (q x))
    (hstep : ∀ x ∈ D, q (C.step x (sourceChoose x)) = R.step (q x) (sourceChoose x))
    (hout : ∀ x ∈ D, C.out x (sourceChoose x) = R.out (q x) (sourceChoose x))
    (hobs : ∀ x ∈ D, C.obs x = R.obs (q x)) (x : X) (w : List Unit)
    (hp : x ∈ pathRegion (fun y => C.step y (sourceChoose y)) (fun _ => D) w.length) :
    (selectState C sourceChoose).trace x w = (selectState R choose).trace (q x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons u w ih =>
      have hc : x ∈ D := hp 0 (Nat.zero_le _)
      have hnext : C.step x (sourceChoose x) ∈
          pathRegion (fun y => C.step y (sourceChoose y)) (fun _ => D) w.length := by
        intro k hk
        have hh := hp (k + 1) (by simp only [List.length_cons]; omega)
        simpa only [Function.iterate_succ_apply] using hh
      have hs := CertifiedContinuation.selected_step C R D q sourceChoose choose hchoice hstep x hc
      simp only [Transducer.trace_cons]
      apply congrArg₂ List.cons
      · exact Prod.ext
          (CertifiedContinuation.selected_output C R D q sourceChoose choose hchoice hout x hc u)
          ((hobs _ (hnext 0 (Nat.zero_le _))).trans (congrArg R.obs hs))
      · exact (ih _ hnext).trans
          (congrArg (fun z => (selectState R choose).trace z w) hs)

theorem selected_prefix_fullTrace (C : Transducer X E O P) (R : Transducer Q E O P)
    (D : Set X) (q : X → Q) (sourceChoose : X → E) (choose : Q → E)
    (hchoice : ∀ x ∈ D, sourceChoose x = choose (q x))
    (hstep : ∀ x ∈ D, q (C.step x (sourceChoose x)) = R.step (q x) (sourceChoose x))
    (hout : ∀ x ∈ D, C.out x (sourceChoose x) = R.out (q x) (sourceChoose x))
    (hobs : ∀ x ∈ D, C.obs x = R.obs (q x)) (x : X) (w : List Unit)
    (hp : x ∈ pathRegion (fun y => C.step y (sourceChoose y)) (fun _ => D) w.length) :
    (selectState C sourceChoose).fullTrace x w = (selectState R choose).fullTrace (q x) w :=
  Prod.ext (hobs x (hp 0 (Nat.zero_le _)))
    (selected_prefix_trace C R D q sourceChoose choose hchoice hstep hout hobs x w hp)

theorem native_prefix_fullTrace (C : Transducer X E O P) (R : Transducer Q E O P)
    (D : Set X) (q : X → Q) (sourceChoose : X → E) (choose : Q → E)
    (score : X → E → ℝ)
    (hmax : ∀ x ∈ D, ∀ e, score x e ≤ score x (sourceChoose x))
    (hcert : ∀ x ∈ D, ∀ e, e ≠ choose (q x) → score x e < score x (choose (q x)))
    (hstep : ∀ x ∈ D, q (C.step x (sourceChoose x)) = R.step (q x) (sourceChoose x))
    (hout : ∀ x ∈ D, C.out x (sourceChoose x) = R.out (q x) (sourceChoose x))
    (hobs : ∀ x ∈ D, C.obs x = R.obs (q x)) (x : X) (w : List Unit)
    (hp : x ∈ pathRegion (fun y => C.step y (sourceChoose y)) (fun _ => D) w.length) :
    (selectState C sourceChoose).fullTrace x w = (selectState R choose).fullTrace (q x) w :=
  selected_prefix_fullTrace C R D q sourceChoose choose
    (fun y hy => NativeSelection.all_rivals_choice_eq (score y) (sourceChoose y)
      (choose (q y)) (hmax y hy) (hcert y hy)) hstep hout hobs x w hp

end VerificationKernel.Mechanics.Recovered.LocalAdmissionTransport

end

section

/-! Complete native margins can construct a selected relational invariant even
when numerical states differ. Clocks expose the existing relational trace owner;
they do not add model state, source acquisition or a new simulation foundation. -/
namespace VerificationKernel.Mechanics.Recovered.ContactContinuation
open CertifiedContinuation ContactFlow DecisionPullback

def clocked {S E O P : Type*} (C : Transducer S E O P) : Transducer (ℕ × S) E O P where
  step s e := (s.1 + 1, C.step s.2 e)
  out s e := C.out s.2 e
  obs s := C.obs s.2

theorem clocked_run {S E O P : Type*} (C : Transducer S E O P)
    (n : ℕ) (s : S) (w : List E) :
    (clocked C).run (n, s) w = (n + w.length, C.run s w) := by
  induction w generalizing n s with
  | nil => simp
  | cons e w ih =>
      change (clocked C).run (n + 1, C.step s e) w = _
      rw [ih]
      simp only [Transducer.run_cons, List.length_cons]
      congr 1
      omega

theorem clocked_trace {S E O P : Type*} (C : Transducer S E O P)
    (n : ℕ) (s : S) (w : List E) : (clocked C).trace (n, s) w = C.trace s w := by
  induction w generalizing n s with
  | nil => rfl
  | cons e w ih =>
      change (C.out s e, C.obs (C.step s e)) :: (clocked C).trace (n + 1, C.step s e) w = _
      rw [ih]
      rfl

variable {S T E O O' P P' V W : Type*}
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

def relation (G : ℕ → S → T → Prop) (vS : S → V) (vR : T → V)
    (H : ℕ → W →ₗ[ℝ] V) (epsilon : W) (s : ℕ × S) (t : ℕ × T) : Prop :=
  s.1 = t.1 ∧ G s.1 s.2 t.2 ∧ vS s.2 - vR t.2 = H s.1 epsilon

section Selected
variable (C : Transducer S E O P) (R : Transducer T E O' P')
  (sourceChoose : S → E) (choose : T → E) (vS : S → V) (vR : T → V)
  (A : ℕ → Module.End ℝ V) (B : ℕ → W →ₗ[ℝ] V) (H0 : W →ₗ[ℝ] V) (epsilon : W)
  (G : ℕ → S → T → Prop)
  (hchoice : ∀ n s t, G n s t → vS s - vR t = evolution A B H0 n epsilon →
    sourceChoose s = choose t)
  (hguard : ∀ n s t, G n s t → vS s - vR t = evolution A B H0 n epsilon →
    sourceChoose s = choose t → G (n + 1) (C.step s (sourceChoose s)) (R.step t (choose t)))
  (hcontact : ∀ n s t, G n s t → vS s - vR t = evolution A B H0 n epsilon →
    sourceChoose s = choose t →
    vS (C.step s (sourceChoose s)) - vR (R.step t (choose t)) =
      A n (vS s - vR t) + B n epsilon)

include hchoice hguard hcontact

/-- Current native choice is established before using selected-step correspondence. -/
theorem selected_relation_step (s : ℕ × S) (t : ℕ × T) (u : Unit)
    (h : relation G vS vR (evolution A B H0) epsilon s t) :
    relation G vS vR (evolution A B H0) epsilon
      ((clocked (selectState C sourceChoose)).step s u)
      ((clocked (selectState R choose)).step t u) := by
  rcases s with ⟨n, s⟩
  rcases t with ⟨m, t⟩
  rcases h with ⟨rfl, hg, hd⟩
  have hc := hchoice n s t hg hd
  refine ⟨rfl, hguard n s t hg hd hc, ?_⟩
  change vS (C.step s (sourceChoose s)) - vR (R.step t (choose t)) =
    evolution A B H0 (n + 1) epsilon
  rw [hcontact n s t hg hd hc, hd, evolution_succ]

theorem selected_run_relation (s : S) (t : T) (w : List Unit)
    (initial : relation G vS vR (evolution A B H0) epsilon (0, s) (0, t)) :
    relation G vS vR (evolution A B H0) epsilon
      (w.length, (selectState C sourceChoose).run s w)
      (w.length, (selectState R choose).run t w) := by
  have hr : ∀ a b, relation G vS vR (evolution A B H0) epsilon a b →
      relation G vS vR (evolution A B H0) epsilon
        ((clocked (selectState C sourceChoose)).run a w)
        ((clocked (selectState R choose)).run b w) := by
    induction w with
    | nil => intro a b h; exact h
    | cons u w ih =>
        intro a b h
        exact ih _ _ (selected_relation_step C R sourceChoose choose vS vR A B H0 epsilon G
          hchoice hguard hcontact a b u h)
  simpa only [clocked_run, Nat.zero_add] using hr (0, s) (0, t) initial

/-- Reuse the existing relational trace theorem with the newly constructed invariant. -/
theorem selected_fullTrace_related
    (OutRel : O → O' → Prop) (ObsRel : P → P' → Prop)
    (hout : ∀ n s t, G n s t → vS s - vR t = evolution A B H0 n epsilon →
      OutRel (C.out s (sourceChoose s)) (R.out t (choose t)))
    (hobs : ∀ n s t, G n s t → vS s - vR t = evolution A B H0 n epsilon →
      ObsRel (C.obs s) (R.obs t))
    (s : S) (t : T) (w : List Unit)
    (initial : relation G vS vR (evolution A B H0) epsilon (0, s) (0, t)) :
    ObsRel (C.obs s) (R.obs t) ∧
      List.Forall₂ (fun p q => (p.1.1 = q.1.1 ∧ OutRel p.1.2 q.1.2) ∧ ObsRel p.2 q.2)
        ((selectState C sourceChoose).trace s w) ((selectState R choose).trace t w) := by
  have ht := relational_trace (clocked (selectState C sourceChoose)) (clocked (selectState R choose))
    id (relation G vS vR (evolution A B H0) epsilon)
    (fun p q => p.1 = q.1 ∧ OutRel p.2 q.2) ObsRel
    (fun a b u h => selected_relation_step C R sourceChoose choose vS vR A B H0 epsilon G
      hchoice hguard hcontact a b u h)
    (fun a b _ h => by
      rcases a with ⟨n, a⟩
      rcases b with ⟨m, b⟩
      rcases h with ⟨rfl, hg, hd⟩
      exact ⟨hchoice n a b hg hd, hout n a b hg hd⟩)
    (fun a b h => by
      rcases a with ⟨n, a⟩
      rcases b with ⟨m, b⟩
      rcases h with ⟨rfl, hg, hd⟩
      exact hobs n a b hg hd)
    (0, s) (0, t) w initial
  exact ⟨hobs 0 s t initial.2.1 initial.2.2, by simpa only [List.map_id, clocked_trace] using ht⟩

theorem stop_after_word (HS : Set S) (HR : Set T)
    (hstop : ∀ n s t, G n s t → vS s - vR t = evolution A B H0 n epsilon →
      (s ∈ HS ↔ t ∈ HR)) (s : S) (t : T) (w : List Unit)
    (initial : relation G vS vR (evolution A B H0) epsilon (0, s) (0, t)) :
    (selectState C sourceChoose).run s w ∈ HS ↔ (selectState R choose).run t w ∈ HR := by
  have h := selected_run_relation C R sourceChoose choose vS vR A B H0 epsilon G
    hchoice hguard hcontact s t w initial
  exact hstop w.length _ _ h.2.1 h.2.2

end Selected

/-- Representation helper for the owned deterministic FirstHit predicate. -/
private theorem unit_run_iterate {S O P : Type*} (C : Transducer S Unit O P) (s : S) (n : ℕ) :
    C.run s (List.replicate n ()) = (fun x => C.step x ())^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, Transducer.run_cons, ih, Function.iterate_succ_apply]

theorem selected_firstHit_iff
    (C : Transducer S E O P) (R : Transducer T E O' P')
    (sourceChoose : S → E) (choose : T → E) (vS : S → V) (vR : T → V)
    (A : ℕ → Module.End ℝ V) (B : ℕ → W →ₗ[ℝ] V) (H0 : W →ₗ[ℝ] V) (epsilon : W)
    (G : ℕ → S → T → Prop)
    (hchoice : ∀ n s t, G n s t → vS s - vR t = evolution A B H0 n epsilon → sourceChoose s = choose t)
    (hguard : ∀ n s t, G n s t → vS s - vR t = evolution A B H0 n epsilon → sourceChoose s = choose t →
      G (n + 1) (C.step s (sourceChoose s)) (R.step t (choose t)))
    (hcontact : ∀ n s t, G n s t → vS s - vR t = evolution A B H0 n epsilon → sourceChoose s = choose t →
      vS (C.step s (sourceChoose s)) - vR (R.step t (choose t)) = A n (vS s - vR t) + B n epsilon)
    (HS : Set S) (HR : Set T)
    (hstop : ∀ n s t, G n s t → vS s - vR t = evolution A B H0 n epsilon → (s ∈ HS ↔ t ∈ HR))
    (s : S) (t : T)
    (initial : relation G vS vR (evolution A B H0) epsilon (0, s) (0, t)) (n : ℕ) :
    FirstHit (fun x => C.step x (sourceChoose x)) HS s n ↔
      FirstHit (fun x => R.step x (choose x)) HR t n := by
  have hc (k : ℕ) : (fun x => C.step x (sourceChoose x))^[k] s ∈ HS ↔
      (fun x => R.step x (choose x))^[k] t ∈ HR := by
    have h := stop_after_word C R sourceChoose choose vS vR A B H0 epsilon G
      hchoice hguard hcontact HS HR hstop s t (List.replicate k ()) initial
    simpa only [unit_run_iterate, selectState] using h
  simp only [FirstHit, hc]

end VerificationKernel.Mechanics.Recovered.ContactContinuation

end

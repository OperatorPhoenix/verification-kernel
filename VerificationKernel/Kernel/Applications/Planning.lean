import VerificationKernel.Kernel.Applications.Deadline
import VerificationKernel.Kernel.Composition.SelectedTransition
import VerificationKernel.Kernel.Composition.SharedResponse
import VerificationKernel.Kernel.Semantics.Simulation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Basic
import Mathlib.Tactic

/-!
# Planning

Source-specific resource, deadline, and planning constructions and their premises.
-/

section

/-! Joint-future interfaces for layered construction. These statements concern
exact relations; neural/native source binding is a separate explicit contract. -/
namespace VerificationKernel.Mechanics.Recovered.LayeredPlanning

variable {T A E : Type*}

def Join (M C : T → Prop) (t : T) : Prop := M t ∧ C t
def Supports (R : T → Prop) (first : T → A) (a : A) : Prop :=
  ∃ t, R t ∧ first t = a
def Safe (R : E → T → Prop) (first : T → A) (a : A) : Prop :=
  ∀ e, Supports (R e) first a

theorem join_exact (M C : T → Prop) (t : T) :
    Join M C t ↔ M t ∧ C t := Iff.rfl

/-- The outer composition needs only support interfaces, not constituent internals. -/
theorem safe_iff_contingent_program (R : E → T → Prop) (first : T → A) (a : A) :
    Safe R first a ↔ ∃ strategy : E → T, ∀ e, R e (strategy e) ∧ first (strategy e) = a := by
  classical
  constructor
  · intro h
    choose strategy hs using h
    exact ⟨strategy, hs⟩
  · rintro ⟨strategy, hs⟩ e
    exact ⟨strategy e, hs e⟩

theorem support_reuse (R Q : T → Prop) (first : T → A)
    (equal : ∀ t, R t ↔ Q t) (a : A) :
    Supports R first a ↔ Supports Q first a := by
  constructor <;> rintro ⟨t, ht, ha⟩
  · exact ⟨t, (equal t).mp ht, ha⟩
  · exact ⟨t, (equal t).mpr ht, ha⟩

def Least [LE T] (R : T → Prop) (t : T) : Prop := R t ∧ ∀ u, R u → t ≤ u

theorem least_after_condition [LE T] (R P : T → Prop) (t : T)
    (h : Least R t) (kept : P t) : Least (fun u => R u ∧ P u) t :=
  ⟨⟨h.1, kept⟩, fun u hu => h.2 u hu.1⟩

theorem least_unique [PartialOrder T] (R : T → Prop) (t u : T)
    (ht : Least R t) (hu : Least R u) : t = u :=
  le_antisymm (ht.2 u hu.1) (hu.2 t ht.1)

def Prefix (path : T → Nat → A) (history : Nat → A) (d : Nat) (t : T) : Prop :=
  ∀ i < d, path t i = history i

theorem prefix_selected_append (path : T → Nat → A) (history : Nat → A)
    (d : Nat) (t : T) (h : Prefix path history d t) :
    Prefix path (Function.update history d (path t d)) (d+1) t := by
  intro i hi
  by_cases same : i = d
  · subst i
    simp
  · have before : i < d := by omega
    simpa [Function.update_of_ne same] using h i before

theorem selected_append_retains_witness (R : T → Prop) (path : T → Nat → A)
    (history : Nat → A) (d : Nat) (t : T)
    (h : R t ∧ Prefix path history d t) :
    ∃ u, R u ∧ Prefix path (Function.update history d (path t d)) (d+1) u :=
  ⟨t, h.1, prefix_selected_append path history d t h.2⟩

/-- A complete least plan remains least at every one of its emitted prefixes. -/
theorem all_selected_prefixes [LE T] (R : T → Prop) (path : T → Nat → A)
    (t : T) (h : Least R t) (d : Nat) :
    Least (fun u => R u ∧ Prefix path (path t) d u) t :=
  least_after_condition R (Prefix path (path t) d) t h (fun _ _ => rfl)

theorem finite_horizon_rank (H d : Nat) (h : d < H) : H-(d+1) < H-d := by omega

/-- Two individually feasible scenarios need not have a common initial action. -/
theorem incompatible_first_refusal (R : E → T → Prop) (first : T → A)
    (e f : E) (a b : A) (different : a ≠ b)
    (left : ∀ t, R e t → first t = a)
    (right : ∀ t, R f t → first t = b) : ¬ ∃ c, Safe R first c := by
  rintro ⟨c, safe⟩
  obtain ⟨t, ht, hc⟩ := safe e
  obtain ⟨u, hu, hd⟩ := safe f
  exact different ((left t ht).symm.trans (hc.trans (hd.symm.trans (right u hu))))

end VerificationKernel.Mechanics.Recovered.LayeredPlanning

end

section

/-! Exact resource support and persistent-priority descent. Source/native bindings
and actor commutation are separate obligations. No global EOS theorem follows. -/
namespace VerificationKernel.Mechanics.Recovered.PersistentInterleaving

variable {I R : Type*} [DecidableEq I]

def use (d : I → R → ℕ) (s : Finset I) (r : R) : ℕ := ∑ i ∈ s, d i r

def Feasible (ready : I → Prop) (d : I → R → ℕ) (c : R → ℕ) (s : Finset I) : Prop :=
  (∀ i ∈ s, ready i) ∧ ∀ r, use d s r ≤ c r

theorem empty_feasible (ready : I → Prop) (d : I → R → ℕ) (c : R → ℕ) :
    Feasible ready d c ∅ := by simp [Feasible, use]

theorem feasible_downward (ready : I → Prop) (d : I → R → ℕ) (c : R → ℕ)
    {s t : Finset I} (sub : s ⊆ t) (h : Feasible ready d c t) :
    Feasible ready d c s := by
  refine ⟨fun i hi => h.1 i (sub hi), fun r => ?_⟩
  exact le_trans (Finset.sum_le_sum_of_subset sub) (h.2 r)

/-- Exact elimination of the remaining all-zero extension. -/
theorem insert_iff (ready : I → Prop) (d : I → R → ℕ) (c : R → ℕ)
    (s : Finset I) (i : I) (fresh : i ∉ s) (h : Feasible ready d c s) :
    Feasible ready d c (insert i s) ↔ ready i ∧ ∀ r, use d s r + d i r ≤ c r := by
  simp only [Feasible, Finset.mem_insert, forall_eq_or_imp]
  simp only [use, Finset.sum_insert fresh]
  constructor
  · intro g
    exact ⟨g.1.1, fun r => by simpa [Nat.add_comm] using g.2 r⟩
  · rintro ⟨hr, hc⟩
    exact ⟨⟨hr, h.1⟩, fun r => by simpa [Nat.add_comm] using hc r⟩

theorem rejected_has_no_extension (ready : I → Prop) (d : I → R → ℕ) (c : R → ℕ)
    (s : Finset I) (i : I) (bad : ¬ Feasible ready d c (insert i s)) :
    ¬ ∃ t, insert i s ⊆ t ∧ Feasible ready d c t := by
  rintro ⟨t, sub, good⟩
  exact bad (feasible_downward ready d c sub good)

theorem capacity_witness (d : I → R → ℕ) (c : R → ℕ) (s : Finset I) (i : I)
    (bad : ¬ ∀ r, use d s r + d i r ≤ c r) :
    ∃ r, c r < use d s r + d i r := by
  simpa only [not_forall, not_le] using bad

/-- If an individually fitting request was denied, a prior grant exists. -/
theorem denial_requires_prior_grant (d : I → R → ℕ) (c : R → ℕ)
    (s : Finset I) (i : I) (alone : ∀ r, d i r ≤ c r)
    (bad : ¬ ∀ r, use d s r + d i r ≤ c r) : s.Nonempty := by
  by_contra empty
  have hs : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp empty
  subst s
  exact bad (by simpa [use] using alone)

/-- For an ungranted slot, stable partition removes precisely prior grants. -/
def waitingAhead (ahead granted : Finset I) : Finset I := ahead \ granted

theorem waiting_rank_decreases (ahead granted : Finset I)
    (witness : ∃ j, j ∈ ahead ∧ j ∈ granted) :
    (waitingAhead ahead granted).card < ahead.card := by
  obtain ⟨j, hj, hg⟩ := witness
  have pos : 0 < (ahead ∩ granted).card := Finset.card_pos.mpr ⟨j, by simp [hj,hg]⟩
  have account := Finset.card_sdiff_add_card_inter ahead granted
  unfold waitingAhead
  omega

theorem bounded_denial_impossible (n : ℕ) (rank : ℕ → ℕ)
    (initial : rank 0 < n) : ¬ (∀ t < n, rank (t+1) < rank t) := by
  intro decrease
  have bound : ∀ k ≤ n, rank k + k ≤ rank 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hnext := decrease k (by omega)
      omega
  have impossible := bound n (by omega)
  omega

/-- Finite native context gives a protocol rank, not guaranteed successful EOS. -/
def contextRank (extent : ℕ) : ℕ := 304 - extent

theorem selected_append_rank (extent : ℕ) (room : extent < 303) :
    contextRank (extent+1) < contextRank extent := by unfold contextRank; omega

theorem last_context_rank : contextRank 303 = 1 := rfl

/-- Exact integer ramp used by the native constructor; no epsilon threshold. -/
theorem integer_ramp_nonpositive (z : ℤ) :
    max 0 (1 - max 0 z) = if z ≤ 0 then 1 else 0 := by
  split_ifs with h
  · rw [max_eq_left h]
    norm_num
  · have hz : 1 ≤ z := by omega
    rw [max_eq_right (by omega : 0 ≤ z), max_eq_left (by omega)]

end VerificationKernel.Mechanics.Recovered.PersistentInterleaving

#print axioms VerificationKernel.Mechanics.Recovered.PersistentInterleaving.empty_feasible
#print axioms VerificationKernel.Mechanics.Recovered.PersistentInterleaving.feasible_downward
#print axioms VerificationKernel.Mechanics.Recovered.PersistentInterleaving.insert_iff
#print axioms VerificationKernel.Mechanics.Recovered.PersistentInterleaving.rejected_has_no_extension
#print axioms VerificationKernel.Mechanics.Recovered.PersistentInterleaving.capacity_witness
#print axioms VerificationKernel.Mechanics.Recovered.PersistentInterleaving.denial_requires_prior_grant
#print axioms VerificationKernel.Mechanics.Recovered.PersistentInterleaving.waiting_rank_decreases
#print axioms VerificationKernel.Mechanics.Recovered.PersistentInterleaving.bounded_denial_impossible
#print axioms VerificationKernel.Mechanics.Recovered.PersistentInterleaving.selected_append_rank
#print axioms VerificationKernel.Mechanics.Recovered.PersistentInterleaving.last_context_rank
#print axioms VerificationKernel.Mechanics.Recovered.PersistentInterleaving.integer_ramp_nonpositive

end

section

namespace VerificationKernel.Mechanics.Recovered.GameLoadedChoice

/-- For a charge on one slot, one attained best rival represents all rivals. -/
theorem keeps_lead_iff {I : Type*} (s : I → ℝ) (j r : I) (p : ℝ)
    (other : r ≠ j) (highest : ∀ i, i ≠ j → s i ≤ s r) :
    (∀ i, i ≠ j → s i ≤ s j - p) ↔ p ≤ s j - s r := by
  constructor
  · intro h
    have hr := h r other
    linarith
  · intro h i hi
    exact (highest i hi).trans (by linarith)

/-- At the boundary, every previously strongest rival ties the charged slot. -/
theorem boundary_ties {I : Type*} (s : I → ℝ) (j r i : I) :
    s i = s j - (s j - s r) ↔ s i = s r := by ring_nf

/-- One common price suffices even when the two source states have different
    strongest rivals. The left field loses and the right retains strict lead. -/
theorem separated_by_one_charge {I : Type*} (a b : I → ℝ) (j r t : I)
    (other : r ≠ j) (bestRight : ∀ i, i ≠ j → b i ≤ b t)
    (gaps : a j - a r < b j - b t) :
    let p := ((a j - a r) + (b j - b t)) / 2
    (∃ i, i ≠ j ∧ a j - p < a i) ∧ (∀ i, i ≠ j → b i < b j - p) := by
  dsimp
  constructor
  · exact ⟨r, other, by linarith⟩
  · intro i hi
    have h := bestRight i hi
    linarith

end VerificationKernel.Mechanics.Recovered.GameLoadedChoice

end

section

open VerificationKernel.Mechanics.Recovered.LayeredPlanning
#print axioms join_exact
#print axioms safe_iff_contingent_program
#print axioms support_reuse
#print axioms least_after_condition
#print axioms least_unique
#print axioms prefix_selected_append
#print axioms selected_append_retains_witness
#print axioms all_selected_prefixes
#print axioms finite_horizon_rank
#print axioms incompatible_first_refusal

end

section

/-! A finite coherent action path, an automatic clock and a horizon. An
intrinsic board end precedes the clock; the clock precedes a coincident
fivefold end. The rules/source provide the path and the countdown premises. -/
namespace VerificationKernel.Mechanics.Recovered.GameDeadlineRace

inductive Kind where | mate | stalemate | repetition
  deriving DecidableEq
inductive End where | intrinsic (kind : Kind) | seventyFive | horizon
  deriving DecidableEq

def race (kind : Kind) (s c k : ℕ) : ℕ × End :=
  (min s (min c k),
   if s ≤ c ∧ s ≤ k ∧ (kind ≠ .repetition ∨ s < c) then .intrinsic kind
   else if c ≤ s ∧ c ≤ k then .seventyFive else .horizon)

def stepRun (kind : Kind) : ℕ → ℕ → ℕ → ℕ × End
  | 0, c, _ => (0, if kind = .repetition ∧ c = 0 then .seventyFive else .intrinsic kind)
  | _+1, 0, _ => (0,.seventyFive)
  | _+1, _+1, 0 => (0,.horizon)
  | s+1, c+1, k+1 => let r := stepRun kind s c k; (r.1+1,r.2)

theorem closed_form (kind : Kind) (s c k : ℕ) :
    stepRun kind s c k = race kind s c k := by
  induction s generalizing c k with
  | zero =>
    cases kind <;> cases c <;> simp [stepRun,race]
  | succ s ih =>
    cases c with
    | zero => simp [stepRun,race]
    | succ c =>
      cases k with
      | zero => simp [stepRun,race]
      | succ k => simp [stepRun,ih,race,Nat.succ_min_succ]

end VerificationKernel.Mechanics.Recovered.GameDeadlineRace

end

section

/-! Exact threshold motion and preparation-work accounting for the admitted
shared-bus source. Real mathematical loads, original selected updates, no
external state writes. Native installation and request termination are separate. -/
namespace VerificationKernel.Mechanics.Recovered.DPRWorkBudget
noncomputable section
open DPRSharedBus
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def threshold (m : ℕ) (p : Counts) : ℝ := 2*(p.1:ℝ)-4*m
def potential (p : Counts) : ℕ := 4*p.2-p.1
def discarded (p : Counts) (z : Bool) : ℕ := if z then 0 else 2*(2*p.2-p.1)

theorem decision_threshold (m : ℕ) (p : Counts) (l : DCELLParent.Load) :
    select m p l = true ↔ l.2-l.1 < threshold m p := select_iff m p l

theorem total_on (m : ℕ) (p : Counts) (hp : Valid m p) :
    (nextCounts p true).1 = p.1+workCounts p true := by
  dsimp [nextCounts,workCounts]
  rcases hp with ⟨_,h,_⟩
  omega

theorem threshold_work (m : ℕ) (p : Counts) (z : Bool) (hp : Valid m p) :
    threshold m (nextCounts p z)-threshold m p =
      if z then 2*(workCounts p z:ℝ) else -2*(workCounts p z:ℝ) := by
  cases z
  · dsimp [threshold,nextCounts,workCounts]
    ring
  · have hc : ((nextCounts p true).1:ℝ) = (p.1:ℝ)+(workCounts p true:ℝ) := by
      exact_mod_cast total_on m p hp
    change 2*((nextCounts p true).1:ℝ)-4*m-(2*(p.1:ℝ)-4*m) = 2*(workCounts p true:ℝ)
    linarith

theorem budget_account (m : ℕ) (p : Counts) (z : Bool) (hp : Valid m p) :
    potential p = potential (nextCounts p z)+workCounts p z+discarded p z := by
  cases z <;> dsimp [potential,nextCounts,workCounts,discarded]
  all_goals rcases hp with ⟨ha,hb,hc⟩
  all_goals omega

theorem potential_bound (m : ℕ) (p : Counts) (hp : Valid m p) : potential p ≤ 3*m := by
  dsimp [potential,Valid] at *
  omega

theorem positive_work_drop (m : ℕ) (p : Counts) (z : Bool) (hp : Valid m p)
    (hw : 0 < workCounts p z) : potential (nextCounts p z) < potential p := by
  have h := budget_account m p z hp
  omega

theorem potential_grouped (m n : ℕ) (p q : Counts) (hp : Valid m p) (hq : Valid n q) :
    potential (p.1+q.1,p.2+q.2) = potential p+potential q := by
  dsimp [potential,Valid] at *
  omega

theorem discarded_grouped (m n : ℕ) (p q : Counts) (hp : Valid m p) (hq : Valid n q) (z : Bool) :
    discarded (p.1+q.1,p.2+q.2) z = discarded p z+discarded q z := by
  cases z
  all_goals dsimp [discarded,Valid] at *
  all_goals omega

variable {I : Type*} [Fintype I]

theorem source_threshold_work (q : I → DCELLParent.Q) (l : DCELLParent.Load) :
    threshold (Fintype.card I) (image (fine.step q l))-threshold (Fintype.card I) (image q) =
      if (fine.out q l).1 then 2*((fine.out q l).2.2:ℝ) else -2*((fine.out q l).2.2:ℝ) := by
  rw [step_image,output_image]
  exact threshold_work (Fintype.card I) (image q)
    (select (Fintype.card I) (image q) l) (counts_valid (modes q))

theorem source_budget_account (q : I → DCELLParent.Q) (l : DCELLParent.Load) :
    potential (image q) = potential (image (fine.step q l))+(fine.out q l).2.2+
      discarded (image q) (fine.out q l).1 := by
  rw [step_image,output_image]
  exact budget_account (Fintype.card I) (image q)
    (select (Fintype.card I) (image q) l) (counts_valid (modes q))

/-- A sum of the existing trace's work observations; no new execution semantics. -/
def traceWork {P : Type*} (xs : List ((Bool × ℝ × ℕ) × P)) : ℕ :=
  (xs.map (fun t => t.1.2.2)).sum

theorem trace_budget (m : ℕ) (p : Counts) (events : List DCELLParent.Load) (hp : Valid m p) :
    traceWork ((parent m).trace p events)+potential ((parent m).run p events) ≤ potential p := by
  induction events generalizing p with
  | nil => simp [traceWork,Transducer.trace,Transducer.run]
  | cons l tail ih =>
    have hv := next_valid m p (select m p l) hp
    have ht := ih ((parent m).step p l) hv
    have hs := budget_account m p (select m p l) hp
    change potential p = potential ((parent m).step p l)+workCounts p (select m p l)+
      discarded p (select m p l) at hs
    change workCounts p (select m p l)+traceWork ((parent m).trace ((parent m).step p l) tail)+
      potential ((parent m).run ((parent m).step p l) tail) ≤ potential p
    omega

theorem source_trace_bound (q : I → DCELLParent.Q) (events : List DCELLParent.Load) :
    traceWork (fine.trace q events) ≤ potential (image q) := by
  have ht := congrArg (fun t => t.2) (complete_future q events)
  change fine.trace q events = (parent (Fintype.card I)).trace (image q) events at ht
  rw [ht]
  have h := trace_budget (Fintype.card I) (image q) events (counts_valid (modes q))
  omega

theorem source_trace_coarse (q : I → DCELLParent.Q) (events : List DCELLParent.Load) :
    traceWork (fine.trace q events) ≤ 3*Fintype.card I :=
  (source_trace_bound q events).trans (potential_bound _ _ (counts_valid (modes q)))

/-- The source recurrence is the only assumption on the loads; feedback is allowed. -/
theorem actual_prefix_account (q : ℕ → I → DCELLParent.Q) (loads : ℕ → DCELLParent.Load)
    (hs : ∀ n, q (n+1) = fine.step (q n) (loads n)) (n : ℕ) :
    (∑ t ∈ Finset.range n, (fine.out (q t) (loads t)).2.2)+
      (∑ t ∈ Finset.range n, discarded (image (q t)) (fine.out (q t) (loads t)).1)+
      potential (image (q n)) = potential (image (q 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := source_budget_account (q n) (loads n)
    rw [← hs n] at h
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    omega

theorem actual_prefix_bound (q : ℕ → I → DCELLParent.Q) (loads : ℕ → DCELLParent.Load)
    (hs : ∀ n, q (n+1) = fine.step (q n) (loads n)) (n : ℕ) :
    (∑ t ∈ Finset.range n, (fine.out (q t) (loads t)).2.2) ≤ potential (image (q 0)) := by
  have h := actual_prefix_account q loads hs n
  omega

theorem actual_prefix_coarse (q : ℕ → I → DCELLParent.Q) (loads : ℕ → DCELLParent.Load)
    (hs : ∀ n, q (n+1) = fine.step (q n) (loads n)) (n : ℕ) :
    (∑ t ∈ Finset.range n, (fine.out (q t) (loads t)).2.2) ≤ 3*Fintype.card I :=
  (actual_prefix_bound q loads hs n).trans (potential_bound _ _ (counts_valid (modes (q 0))))

def onLoad (m : ℕ) : DCELLParent.Load := (0,-4*(m:ℝ)-1)
def offLoad : DCELLParent.Load := (0,1)

theorem select_on (m : ℕ) (p : Counts) : select m p (onLoad m) = true := by
  apply (select_iff m p (onLoad m)).2
  dsimp [onLoad]
  have h : (0:ℝ) ≤ p.1 := Nat.cast_nonneg _
  linarith

theorem select_off (m : ℕ) (p : Counts) (hp : Valid m p) : select m p offLoad = false := by
  have hn : p.1 ≤ 2*m := by rcases hp with ⟨ha,hb,hc⟩; omega
  have hr : (p.1:ℝ) ≤ 2*m := by exact_mod_cast hn
  cases hz : select m p offLoad
  · rfl
  · have h := (select_iff m p offLoad).1 hz
    dsimp [offLoad] at h
    linarith

theorem sharp_parent (m : ℕ) (p : Counts) (hp : Valid m p) :
    traceWork ((parent m).trace p [onLoad m,offLoad]) = potential p := by
  change workCounts p (select m p (onLoad m))+
    (workCounts (nextCounts p (select m p (onLoad m)))
      (select m (nextCounts p (select m p (onLoad m))) offLoad)+0) = potential p
  rw [select_on,select_off m (nextCounts p true) (next_valid m p true hp)]
  dsimp [workCounts,nextCounts,potential]
  rcases hp with ⟨ha,hb,hc⟩
  omega

theorem sharp_terminal (m : ℕ) (p : Counts) (hp : Valid m p) :
    (parent m).run p [onLoad m,offLoad] = (0,0) := by
  change nextCounts (nextCounts p (select m p (onLoad m)))
    (select m (nextCounts p (select m p (onLoad m))) offLoad) = (0,0)
  rw [select_on,select_off m (nextCounts p true) (next_valid m p true hp)]
  rfl

theorem sharp_source (q : I → DCELLParent.Q) :
    traceWork (fine.trace q [onLoad (Fintype.card I),offLoad]) = potential (image q) := by
  have ht := congrArg (fun t => t.2) (complete_future q [onLoad (Fintype.card I),offLoad])
  change fine.trace q _ = (parent (Fintype.card I)).trace (image q) _ at ht
  rw [ht]
  exact sharp_parent _ _ (counts_valid (modes q))

theorem all_mixed_budget :
    potential (image (fun _ : I => (true,false))) = 3*Fintype.card I := by
  simp [potential,image,counts,total,active,modes,DCELLParent.mode,alive]
  omega

theorem all_mixed_sharp :
    traceWork (fine.trace (fun _ : I => (true,false)) [onLoad (Fintype.card I),offLoad]) =
      3*Fintype.card I := by
  rw [sharp_source,all_mixed_budget]

end
end VerificationKernel.Mechanics.Recovered.DPRWorkBudget

end

section

/-! A persistent additive caller. The budget theorem allows arbitrarily
many protected rows. Feasibility of the unbudgeted change is a premise. -/
namespace VerificationKernel.Mechanics.Recovered.ProtectedActionPrice

def Bound (strict : Bool) (x y : ℝ) : Prop := if strict then x < y else x ≤ y
noncomputable def clip (h x : ℝ) : ℝ := min h (max 0 x)

theorem protected_clip (strict : Bool) (x y b h : ℝ)
    (initial : Bound strict 0 b) (paid : Bound strict (x-y) b) :
    Bound strict (clip h x - clip h y) b := by
  cases strict <;> simp [Bound, clip, min_def, max_def] at * <;> split_ifs <;> linarith

theorem target_clip (strict : Bool) (b x h : ℝ)
    (cap : Bound strict b h) (paid : Bound strict b x) :
    Bound strict b (clip h x) := by
  cases strict <;> simp [Bound, clip, min_def, max_def] at * <;> split_ifs <;> linarith

structure Request (I E : Type*) where
  target : I
  src : E → I
  dst : E → I
  allowance : E → ℝ
  earlier : E → Bool
  original : ∀ e, Bound (earlier e) 0 (allowance e)
  rival : I → Prop
  gap : I → ℝ
  priority : I → Bool

def Fits {I E : Type*} (R : Request I E) (p : I → ℝ) : Prop :=
  (∀ e, Bound (R.earlier e) (p (R.dst e) - p (R.src e)) (R.allowance e)) ∧
  (∀ i, R.rival i → Bound (R.priority i) (R.gap i) (p i - p R.target))

def SpanLE {I : Type*} (p : I → ℝ) (h : ℝ) : Prop := ∀ i j, p i - p j ≤ h

theorem reduce_price {I E : Type*} (R : Request I E) (p : I → ℝ) (h : ℝ)
    (cost : 0 ≤ h) (cap : ∀ i, R.rival i → Bound (R.priority i) (R.gap i) h)
    (paid : Fits R p) :
    let q := fun i => clip h (p i - p R.target)
    Fits R q ∧ SpanLE q h ∧ q R.target = 0 := by
  dsimp only
  have zero : clip h (p R.target-p R.target) = 0 := by simp [clip, cost]
  refine ⟨⟨?_, ?_⟩, ?_, zero⟩
  · intro e
    apply protected_clip _ _ _ _ _ (R.original e)
    simpa only [sub_sub_sub_cancel_right] using paid.1 e
  · intro i hi
    change Bound (R.priority i) (R.gap i) (clip h (p i - p R.target) - clip h (p R.target - p R.target))
    rw [zero, sub_zero]
    exact target_clip _ _ _ _ (cap i hi) (paid.2 i hi)
  · intro i j
    have lower : 0 ≤ clip h (p j-p R.target) := le_min cost (le_max_left _ _)
    have upper : clip h (p i-p R.target) ≤ h := min_le_left _ _
    linarith

/-- A globally feasible single change costs exactly its isolated gap, with
    the original tie endpoint. No finiteness of the protected family is needed. -/
theorem budget_iff {I E : Type*} (R : Request I E) (h : ℝ) :
    (∃ p, Fits R p ∧ SpanLE p h) ↔
      (∃ p, Fits R p) ∧ 0 ≤ h ∧ (∀ i, R.rival i → Bound (R.priority i) (R.gap i) h) := by
  constructor
  · rintro ⟨p, hp, width⟩
    refine ⟨⟨p,hp⟩, by simpa using width R.target R.target, ?_⟩
    intro i hi
    have a := hp.2 i hi
    have b := width i R.target
    cases e : R.priority i <;> simp [Bound,e] at a ⊢ <;> linarith
  · rintro ⟨⟨p,hp⟩, h0, cap⟩
    have c := reduce_price R p h h0 cap hp
    exact ⟨_,c.1,c.2.1⟩

/-- Finite cyclic sums certify impossibility even when only a tie is lost.
    The caller binds the row sum to an actual closed walk of source comparisons. -/
theorem cyclic_obstruction (actual bound : ℝ) (strict : Bool)
    (cycle : actual = 0) (payment : Bound strict actual bound)
    (bad : bound < 0 ∨ (bound = 0 ∧ strict = true)) : False := by
  rcases bad with h | ⟨h,hs⟩
  · cases strict <;> simp [Bound,cycle] at payment <;> linarith
  · simp [Bound,cycle,h,hs] at payment

end VerificationKernel.Mechanics.Recovered.ProtectedActionPrice

end

section

/-! Verify original directed comparisons, including zero-cost cycles with
    an earlier rival. The last two lemmas check a shortest-distance witness
    on the strengthened integer grid without trusting the path finder. -/
namespace VerificationKernel.Mechanics.Recovered.SharedPriceCycle
open ProtectedActionPrice
variable {I : Type*}

inductive Walk (edge : I → I → ℝ → Bool → Prop) : I → I → ℝ → Bool → Prop
  | nil (i : I) : Walk edge i i 0 false
  | snoc {i j k b c s r} : Walk edge i j b s → edge j k c r →
      Walk edge i k (b+c) (s || r)

theorem telescope {edge : I → I → ℝ → Bool → Prop} (p : I → ℝ)
    (fits : ∀ i j b s, edge i j b s → Bound s (p j-p i) b)
    {i j b s} (walk : Walk edge i j b s) : Bound s (p j-p i) b := by
  induction walk with
  | nil => simp [Bound]
  | @snoc j k b c s r _ last ih =>
    have one := fits j k c r last
    cases s <;> cases r <;> simp [Bound] at one ih ⊢ <;> linarith

theorem obstructs {edge : I → I → ℝ → Bool → Prop}
    {i b s} (walk : Walk edge i i b s) (bad : b < 0 ∨ (b = 0 ∧ s = true)) :
    ¬∃ p : I → ℝ, ∀ u v c r, edge u v c r → Bound r (p v-p u) c := by
  rintro ⟨p,h⟩
  exact cyclic_obstruction _ _ _ (sub_self _) (telescope p h walk) bad

theorem capped_protected (B a d cost : ℤ) (nonneg : 0 ≤ cost) (path : d ≤ a+cost) :
    min 0 (d-B) - min 0 (a-B) ≤ cost := by
  simp only [min_def]
  split_ifs <;> omega

theorem capped_request (B d cost : ℤ) (budget : 0 ≤ B+cost) (cycle : 0 ≤ d+cost) :
    -B - min 0 (d-B) ≤ cost := by
  simp only [min_def]
  split_ifs <;> omega

end VerificationKernel.Mechanics.Recovered.SharedPriceCycle

end

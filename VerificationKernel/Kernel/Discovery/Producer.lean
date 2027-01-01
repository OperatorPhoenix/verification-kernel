import VerificationKernel.Kernel.Decisions.RequiredState
import VerificationKernel.Kernel.Semantics.Simulation
import VerificationKernel.Kernel.Source.Demand
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith

/-!
# Producer

Use source demand, writer incidence and threshold evidence to recognize a source-bound producer.
-/

section

/-! A complete original answer signature can have two different terminal
writers in its fiber, even with the same fully visible event core. -/
namespace VerificationKernel.Mechanics.Recovered.TerminalWriterIdentification

noncomputable def favorite (a b : ℝ) : Bool := decide (a < b)

def report (byAction : Bool) (commit : Option Bool) (provisional : Bool) : Bool :=
  if byAction then commit.getD provisional else provisional

def Ordinary (a b : ℝ) : Option Bool → Prop
  | none => True
  | some false => b ≤ a
  | some true => a < b

theorem ordinary_same (a b : ℝ) (c : Option Bool) (legal : Ordinary a b c) :
    report false c (favorite a b) = report true c (favorite a b) := by
  cases c with
  | none => rfl
  | some k =>
    cases k with
    | false =>
      change b ≤ a at legal
      simp [report, favorite, not_lt.mpr legal]
    | true =>
      change a < b at legal
      simp [report, favorite, legal]

theorem complete_original_signature {X Core : Type*} (core : X → Core)
    (a b : X → ℝ) (action : X → Option Bool) (bound : ∀ x, Ordinary (a x) (b x) (action x)) :
    (fun x => (core x, report false (action x) (favorite (a x) (b x)))) =
      (fun x => (core x, report true (action x) (favorite (a x) (b x)))) := by
  funext x
  rw [ordinary_same _ _ _ (bound x)]

theorem no_intervention_reader {X Core : Type*} (core : X → Core)
    (a b : X → ℝ) (action : X → Option Bool) (bound : ∀ x, Ordinary (a x) (b x) (action x))
    (j p : Bool) (separate : p ≠ j) :
    ¬∃ read : (X → Core × Bool) → Bool, ∀ w : Bool,
      report w (some j) p = read (fun x => (core x, report w (action x) (favorite (a x) (b x)))) := by
  exact no_factor_of_witness
    (fun w x => (core x, report w (action x) (favorite (a x) (b x))))
    (fun w => report w (some j) p) (complete_original_signature core a b action bound)
    (by simpa [report] using separate)

end VerificationKernel.Mechanics.Recovered.TerminalWriterIdentification

end

section

/-! Separate the data producing a returned value on one route from the
inputs selecting that route. The suppliers of each writer are the original
versioned operands, including reads that alias a different consumer. -/
namespace VerificationKernel.Mechanics.Recovered.DiscoveredWriterDemand
open SourceFrontier FunctionalSource GuardedSource SourceDemand
noncomputable section
variable {V : Type*} {A : V → Type*} [DecidableEq V]

def dataNeed (ws : List (Writer A)) (O : Set V) : Set V :=
  ws.foldr writeNeed O

def controlNeed : (T : Tree A) → Route T → Set V
  | .done, _ => ∅
  | .write w t, p => writeNeed w (controlNeed t p)
  | .branch g l _, .inl p => g.reads ∪ controlNeed l p
  | .branch g _ r, .inr p => g.reads ∪ controlNeed r p

theorem data_correct (ws : List (Writer A)) (O : Set V) (x y : ∀ v, A v)
    (h : Agree (dataNeed ws O) x y) : Agree O (run ws x) (run ws y) := by
  induction ws generalizing x y with
  | nil => exact h
  | cons w t ih => exact ih (step w x) (step w y) (updated_agree w _ x y h)

theorem control_correct (T : Tree A) (x y : ∀ v, A v)
    (h : Agree (controlNeed T (choose T x)) x y) : choose T x = choose T y := by
  induction T generalizing x y with
  | done => rfl
  | write w t ih => exact ih (step w x) (step w y) (updated_agree w _ x y h)
  | branch g l r il ir =>
    cases hx : g.test x with
    | false =>
      simp only [choose, hx, Bool.false_eq_true, ↓reduceIte, controlNeed] at h
      have hy := g.test_local x y (agree_mono Set.subset_union_left h)
      rw [hx] at hy
      simp only [choose, hx, ← hy, Bool.false_eq_true, ↓reduceIte]
      exact congrArg Sum.inr (ir x y (agree_mono Set.subset_union_right h))
    | true =>
      simp only [choose, hx, ↓reduceIte, controlNeed] at h
      have hy := g.test_local x y (agree_mono Set.subset_union_left h)
      rw [hx] at hy
      simp only [choose, hx, ← hy, ↓reduceIte]
      exact congrArg Sum.inl (il x y (agree_mono Set.subset_union_right h))

theorem fixed_route_value (T : Tree A) (O : Set V) (x y : ∀ v, A v)
    (same : choose T x = choose T y)
    (h : Agree (dataNeed (writers T (choose T x)) O) x y) :
    Agree O (finish T x) (finish T y) := by
  unfold finish
  rw [← same]
  exact data_correct _ O x y h

/-- A realized same-route output distinction cannot be charged to the
decision merely because that decision guarded the final assignment. -/
theorem distinguishing_supplier (T : Tree A) (O : Set V) (x y : ∀ v, A v)
    (same : choose T x = choose T y) (changed : ¬ Agree O (finish T x) (finish T y)) :
    ∃ v ∈ dataNeed (writers T (choose T x)) O, x v ≠ y v := by
  by_contra! h
  exact changed (fixed_route_value T O x y same h)

theorem guarded_outputs (T : Tree A) (O : Set V) (x y : ∀ v, A v)
    (h : Agree (controlNeed T (choose T x) ∪ dataNeed (writers T (choose T x)) O) x y) :
    choose T x = choose T y ∧ Agree O (finish T x) (finish T y) := by
  have same := control_correct T x y (agree_mono Set.subset_union_left h)
  exact ⟨same, fixed_route_value T O x y same (agree_mono Set.subset_union_right h)⟩

end
end VerificationKernel.Mechanics.Recovered.DiscoveredWriterDemand

end

section

/-! Exact attainable extrema certify a bipolar threshold match. Exchanging an included
wire for an equally heavy omitted wire obstructs the match even at a source tie. -/
namespace VerificationKernel.Mechanics.Recovered.ThresholdComponentDiscovery
open scoped BigOperators
variable {ι X S E : Type*} [DecidableEq ι]

def margin (b : ℤ) (a : ι → ℤ) (active : Finset ι) : ℤ :=
  b + 2 * ∑ i ∈ active, a i

theorem exchange_obstruction (b : ℤ) (a : ι → ℤ) (fixed : Finset ι)
    {i j : ι} (hi : i ∉ fixed) (hj : j ∉ fixed) (order : a i ≤ a j)
    (win : 0 ≤ margin b a (insert i fixed)) :
    ¬ margin b a (insert j fixed) < 0 := by
  simp [margin, Finset.sum_insert, hi] at win
  simp [margin, Finset.sum_insert, hj]
  linarith

theorem extremal_match (m : X → ℤ) (law : X → Prop) (yes no : X)
    (hy : law yes) (hn : ¬ law no)
    (least : ∀ x, law x → m yes ≤ m x)
    (greatest : ∀ x, ¬ law x → m x ≤ m no) :
    (∀ x, law x ↔ 0 ≤ m x) ↔ m no < 0 ∧ 0 ≤ m yes := by
  constructor
  · intro h
    exact ⟨lt_of_not_ge (fun hno => hn ((h no).2 hno)), (h yes).1 hy⟩
  · rintro ⟨hno, hyes⟩ x
    exact ⟨fun hx => le_trans hyes (least x hx), fun hx => by
      by_contra hn'
      exact (not_lt_of_ge hx) (lt_of_le_of_lt (greatest x hn') hno)⟩

theorem cofactor_join (q : X → Bool) (law left right : X → Prop)
    (l : ∀ x, q x = false → (law x ↔ left x))
    (r : ∀ x, q x = true → (law x ↔ right x)) (x : X) :
    law x ↔ (if q x then right x else left x) := by
  cases h : q x with
  | false => simpa using l x h
  | true => simpa using r x h

theorem feedback_lift (step impl : S → E → S) (one : ∀ s e, impl s e = step s e)
    (s : S) (events : List E) : events.foldl impl s = events.foldl step s := by
  induction events generalizing s with
  | nil => rfl
  | cons e t ih => simp only [List.foldl_cons, one]; exact ih _

/-- A source-bound strict comparison condition replaces the entire ordered
selector, including the empty roster and first-member tie ownership. The
condition premise must be rebound from the same actual source at each use. -/
theorem ordered_roster_replacement {I : Type*} (score : I → ℝ) (cut : I → I → Bool)
    (correct : ∀ i j, cut i j = true ↔ score i < score j) (roster : List I) :
    roster.foldl (fun old j => match old with
      | none => some j
      | some i => some (if cut i j then j else i)) none =
    roster.foldl (fun old j => match old with
      | none => some j
      | some i => some (if score i < score j then j else i)) none := by
  apply feedback_lift
  intro old j
  cases old with
  | none => rfl
  | some i =>
      by_cases h : cut i j = true
      · simp [h, (correct i j).mp h]
      · have hn : ¬ score i < score j := fun p => h ((correct i j).mpr p)
        simp [h, hn]

end VerificationKernel.Mechanics.Recovered.ThresholdComponentDiscovery

end

section

namespace VerificationKernel.Mechanics.Recovered.ExchangeableEvidence
open scoped BigOperators

/-- A source assignment to the other wires is necessary and sufficient. -/
theorem swap_window (s heavy light quota : ℤ) (ordered : light ≤ heavy) :
    (¬ ((quota ≤ s + heavy) ↔ (quota ≤ s + light))) ↔
      quota - heavy ≤ s ∧ s < quota - light := by omega

/-- Exact attained-total recurrence, with a shared assignment and either value of the added bit. -/
theorem subset_step {ι : Type*} [DecidableEq ι] (f : ι → ℤ)
    (t : Finset ι) (j : ι) (hj : j ∉ t) (v : ℤ) :
    (∃ u ⊆ insert j t, (∑ i ∈ u, f i) = v) ↔
      (∃ u ⊆ t, (∑ i ∈ u, f i) = v) ∨ (∃ u ⊆ t, (∑ i ∈ u, f i) + f j = v) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    by_cases h : j ∈ u
    · right
      refine ⟨u.erase j, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_erase.mp hi with ⟨ne, mem⟩
        exact (Finset.mem_insert.mp (hu mem)).resolve_left ne
      · exact Finset.sum_erase_add _ _ h
    · left
      exact ⟨u, fun i hi => (Finset.mem_insert.mp (hu hi)).resolve_left
        (fun e => h (e ▸ hi)), rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨u, fun _ hi => Finset.mem_insert_of_mem (hu hi), rfl⟩
    · refine ⟨insert j u, Finset.insert_subset_insert _ hu, ?_⟩
      rw [Finset.sum_insert (fun h => hj (hu h)), add_comm]

/-- On a decision-invariant finite orbit, the sum of margins has the original threshold
sign. The strict losing side and nonempty orbit matter. -/
theorem orbit_sign {ι : Type*} (o : Finset ι) (nonempty : o.Nonempty)
    (m : ι → ℚ) (ref : ℚ) (invariant : ∀ i ∈ o, 0 ≤ m i ↔ 0 ≤ ref) :
    0 ≤ ∑ i ∈ o, m i ↔ 0 ≤ ref := by
  constructor
  · intro h
    by_contra hneg
    have hn : ∀ i ∈ o, m i < 0 := fun i hi => lt_of_not_ge (fun hm => hneg ((invariant i hi).1 hm))
    exact (not_lt_of_ge h) (Finset.sum_neg hn nonempty)
  · intro h
    exact Finset.sum_nonneg (fun i hi => (invariant i hi).2 h)

/-- Double counting the active indicators exposes count times average weight.
The incidence premise is exactly the occupation frequency of each wire on its orbit. -/
theorem pooled_sum {ι κ : Type*} (o : Finset ι) (wires : Finset κ)
    (w : κ → ℚ) (on : ι → κ → ℚ) (frequency : ℚ)
    (balanced : ∀ j ∈ wires, ∑ i ∈ o, on i j = frequency) :
    (∑ i ∈ o, ∑ j ∈ wires, w j * on i j) = (∑ j ∈ wires, w j) * frequency := by
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum, balanced j hj]

end VerificationKernel.Mechanics.Recovered.ExchangeableEvidence

end

section

namespace VerificationKernel.Mechanics.Recovered.ReachableWireMatch
variable {S E : Type*}

/-- Simultaneous substitution on an inductive physical carrier preserves every
future word there. The same claim for a caller outside that carrier does not follow. -/
theorem on_carrier (carrier : S → Prop) (original component : S → E → S)
    (closed : ∀ s, carrier s → ∀ e, carrier (original s e))
    (same : ∀ s, carrier s → ∀ e, component s e = original s e)
    (s : S) (hs : carrier s) (events : List E) :
    events.foldl component s = events.foldl original s ∧ carrier (events.foldl original s) := by
  induction events generalizing s with
  | nil => exact ⟨rfl,hs⟩
  | cons e t ih =>
    simp only [List.foldl_cons, same s hs e]
    exact ih _ (closed s hs e)

end VerificationKernel.Mechanics.Recovered.ReachableWireMatch

end

section

namespace VerificationKernel.Mechanics.Recovered.CollectiveVoteGuard

/-- Attainable maximum on the complement identifies every necessary guard, including strict tie placement. -/
theorem required_iff {X : Type*} (m : X → ℤ) (guard : X → Prop) (off : X)
    (absent : ¬ guard off) (greatest : ∀ x, ¬ guard x → m x ≤ m off) :
    (∀ x, 0 ≤ m x → guard x) ↔ m off < 0 := by
  constructor
  · intro h
    exact lt_of_not_ge (fun a => absent (h off a))
  · intro h x hx
    by_contra ng
    exact (not_lt_of_ge hx) (lt_of_le_of_lt (greatest x ng) h)

/-- Join all necessary physical bits before using a law proved only under their joint guard. -/
theorem factor_all {X I : Type*} (accept inner : X → Prop) (g : I → X → Prop)
    (necessary : ∀ i x, accept x → g i x)
    (cofactor : ∀ x, (∀ i, g i x) → (accept x ↔ inner x)) (x : X) :
    accept x ↔ (∀ i, g i x) ∧ inner x := by
  constructor
  · intro h
    have all := fun i => necessary i x h
    exact ⟨all,(cofactor x all).1 h⟩
  · rintro ⟨all,h⟩
    exact (cofactor x all).2 h

theorem factor_any {X I : Type*} (accept inner : X → Prop) (g : I → X → Prop)
    (sufficient : ∀ i x, g i x → accept x)
    (cofactor : ∀ x, (¬ ∃ i, g i x) → (accept x ↔ inner x)) (x : X) :
    accept x ↔ (∃ i, g i x) ∨ inner x := by
  constructor
  · intro h
    by_cases a : ∃ i, g i x
    · exact Or.inl a
    · exact Or.inr ((cofactor x a).1 h)
  · rintro (⟨i,h⟩ | h)
    · exact sufficient i x h
    · by_cases a : ∃ i, g i x
      · obtain ⟨i,hi⟩ := a
        exact sufficient i x hi
      · exact (cofactor x a).2 h

end VerificationKernel.Mechanics.Recovered.CollectiveVoteGuard

end

section

namespace VerificationKernel.Mechanics.Recovered.SourceProducerDiscovery
variable {X K A : Type*}

/-- Opposite original decisions on a single signature rule out every consumer of that signature. -/
theorem excludes_signature (read : X → K) (gate : X → Bool) (a b : X)
    (same : read a = read b) (apart : gate a ≠ gate b) :
    ¬ ∃ program : K → Bool, ∀ x, program (read x) = gate x := by
  rintro ⟨p,h⟩
  exact apart ((h a).symm.trans ((congrArg p same).trans (h b)))

/-- The same recovered Boolean program admits two different native tie policies.
The certificate is about the complete original preactivation between its two bounds. -/
theorem interval_gate (strict : Bool) (program : X → Bool) (lo m hi : X → ℝ)
    (lower : ∀ x, lo x ≤ m x) (upper : ∀ x, m x ≤ hi x)
    (on : ∀ x, program x = true → (if strict then 0 < lo x else 0 ≤ lo x))
    (off : ∀ x, program x = false → (if strict then hi x ≤ 0 else hi x < 0)) (x : X) :
    program x = true ↔ (if strict then 0 < m x else 0 ≤ m x) := by
  constructor
  · intro hp
    have h := on x hp
    cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> linarith [lower x]
  · intro hm
    cases hp : program x with
    | true => rfl
    | false =>
      have h := off x hp
      cases strict <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm h <;> exfalso <;> linarith [upper x]

/-- Knowing the gate allows replacement of a rectifier without identifying its positive amplitude. -/
theorem route_payload (gate source : X → Prop) [DecidablePred gate] [DecidablePred source]
    (on off : X → A) (same : ∀ x, gate x ↔ source x) (x : X) :
    (if gate x then on x else off x) = (if source x then on x else off x) := by
  by_cases h : gate x
  · simp [h, (same x).mp h]
  · have hn : ¬ source x := fun hs => h ((same x).mpr hs)
    simp [h, hn]

/-- A guard recovered from other ancestors can feed an entire ordered consumer. -/
theorem compose_consumer {Y : Type*} (consumer : X → A → Y) (f g : X → A)
    (h : ∀ x, f x = g x) (x : X) : consumer x (f x) = consumer x (g x) :=
  congrArg (consumer x) (h x)

end VerificationKernel.Mechanics.Recovered.SourceProducerDiscovery

end

section

namespace VerificationKernel.Mechanics.Recovered.SourceProducerDiscovery
variable {X : Type*}

/-- All valid strict comparison thresholds on an attained carrier form exactly this half-open interval. -/
theorem threshold_window (score : X → ℝ) (gate : X → Prop) (yes no : X)
    (hyes : gate yes) (hno : ¬ gate no)
    (least : ∀ x, gate x → score yes ≤ score x)
    (greatest : ∀ x, ¬ gate x → score x ≤ score no) (t : ℝ) :
    (∀ x, gate x ↔ t < score x) ↔ score no ≤ t ∧ t < score yes := by
  constructor
  · intro h
    exact ⟨le_of_not_gt (fun bad => hno ((h no).2 bad)), (h yes).1 hyes⟩
  · rintro ⟨hn,hy⟩ x
    refine ⟨fun hx => lt_of_lt_of_le hy (least x hx), ?_⟩
    intro hx
    by_contra ng
    exact (not_lt_of_ge (le_trans (greatest x ng) hn)) hx

/-- Uniform interval certificates at the original input suffice even when the bound extrema are unattained. -/
theorem strict_projection (gate : X → Prop) (score l u : X → ℝ) (t : ℝ)
    (inside : ∀ x, l x ≤ score x ∧ score x ≤ u x)
    (win : ∀ x, gate x → t < l x) (lose : ∀ x, ¬ gate x → u x ≤ t) (x : X) :
    gate x ↔ t < score x := by
  refine ⟨fun h => lt_of_lt_of_le (win x h) (inside x).1, ?_⟩
  intro h
  by_contra ng
  exact (not_lt_of_ge (le_trans (inside x).2 (lose x ng))) h

/-- One signed majority supplies its own complementary read. -/
theorem complement_majority_three (a b c : ℤ) :
    (2 ≤ (1-a)+(1-b)+(1-c)) ↔ ¬ 2 ≤ a+b+c := by omega

end VerificationKernel.Mechanics.Recovered.SourceProducerDiscovery

end

section

namespace VerificationKernel.Mechanics.Recovered.SourceProducerDiscovery
variable {X E I V : Type*}

/-- A certified future read through a proved register copy is already an implementation
of a current register, even when the two physical states differ. -/
theorem pullback_copy (next : X → E → X) (reg : X → I → V) (e : E) (i j : I)
    (read : X → V) (producer : ∀ x, read x = reg (next x e) j)
    (copy : ∀ x, reg (next x e) j = reg x i) (x : X) :
    read x = reg x i := (producer x).trans (copy x)

/-- Independently discovered copy addresses may use different source events and registers. -/
theorem assemble_reads (next : X → E → X) (reg : X → I → V)
    (address : I → E × I) (read : I → X → V)
    (producer : ∀ i x, read i x = reg (next x (address i).1) (address i).2)
    (copy : ∀ i x, reg (next x (address i).1) (address i).2 = reg x i) (x : X) :
    (fun i => read i x) = reg x := by
  funext i
  exact (producer i x).trans (copy i x)

end VerificationKernel.Mechanics.Recovered.SourceProducerDiscovery

end

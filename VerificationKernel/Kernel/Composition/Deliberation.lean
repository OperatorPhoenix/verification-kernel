import VerificationKernel.Kernel.Composition.CollectivePlanning
import VerificationKernel.Kernel.Composition.Progress
import VerificationKernel.Kernel.Composition.ResourceChoice
import VerificationKernel.Kernel.Composition.SharedResponse
import VerificationKernel.Kernel.Semantics.Simulation

/-!
# Deliberation

Compare a complete joint resource field with grouped plans and their retained evidence.
-/

section

/-! A complete decision can be certified while its legal continuation tree is
only partly evaluated. Bounds describe ONE common value assignment. They may
be conservative; no product-domain attainability or native exactness follows.
Owned finite extrema and progress laws supply the roots. Concrete rules,
original tie ranks, learned leaf bounds and actual updates remain premises. -/
namespace VerificationKernel.Mechanics.Recovered.DeliberationEnvelope
noncomputable section

variable {J : Type*}

def Bounds (value lower upper : J → ℝ) : Prop :=
  ∀ j, lower j ≤ value j ∧ value j ≤ upper j

def First (value : J → ℝ) (rank : J → ℕ) (a : J) : Prop :=
  ∀ j, value j < value a ∨ (value j = value a ∧ rank a ≤ rank j)

def Separated (lower upper : J → ℝ) (rank : J → ℕ) (a : J) : Prop :=
  ∀ j, j ≠ a → upper j < lower a ∨ (upper j ≤ lower a ∧ rank a ≤ rank j)

theorem bounds_order {value lower upper : J → ℝ} (h : Bounds value lower upper)
    (j : J) : lower j ≤ upper j := (h j).1.trans (h j).2

/-- Strict versus weak rivals follows the ORIGINAL tie order. -/
theorem separated_first {value lower upper : J → ℝ} {rank : J → ℕ} {a : J}
    (h : Bounds value lower upper) (hc : Separated lower upper rank a) :
    First value rank a := by
  intro j
  by_cases he : j = a
  · subst j; exact Or.inr ⟨rfl, le_rfl⟩
  rcases hc j he with hs | ⟨hw, hr⟩
  · exact Or.inl (lt_of_le_of_lt (h j).2 (lt_of_lt_of_le hs (h a).1))
  · have hv : value j ≤ value a := (h j).2.trans (hw.trans (h a).1)
    rcases lt_or_eq_of_le hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr ⟨hv, hr⟩

theorem separated_refinement {lower upper lower' upper' : J → ℝ}
    {rank : J → ℕ} {a : J} (h : Separated lower upper rank a)
    (hl : ∀ j, lower j ≤ lower' j) (hu : ∀ j, upper' j ≤ upper j) :
    Separated lower' upper' rank a := by
  intro j hj
  rcases h j hj with hs | ⟨hw, hr⟩
  · exact Or.inl (lt_of_le_of_lt (hu j) (lt_of_lt_of_le hs (hl a)))
  · exact Or.inr ⟨(hu j).trans (hw.trans (hl a)), hr⟩

theorem resolved_complete {value : J → ℝ} {rank : J → ℕ} {a : J} :
    Separated value value rank a ↔ First value rank a := by
  constructor
  · exact separated_first (fun _ => ⟨le_rfl, le_rfl⟩)
  · intro h j _
    rcases h j with hs | ⟨he,hr⟩
    · exact Or.inl hs
    · exact Or.inr ⟨he.le,hr⟩

theorem unclosed_rival {lower upper : J → ℝ} {rank : J → ℕ} {a : J}
    (h : ¬ Separated lower upper rank a) :
    ∃ j, j ≠ a ∧ ¬ (upper j < lower a ∨
      (upper j ≤ lower a ∧ rank a ≤ rank j)) := by
  classical
  by_contra hn
  apply h
  intro j hj
  by_contra hc
  exact hn ⟨j,hj,hc⟩

theorem first_unique [DecidableEq J] {value : J → ℝ} {rank : J → ℕ}
    (injective : Function.Injective rank) {a b : J}
    (ha : First value rank a) (hb : First value rank b) : a = b := by
  rcases ha b with hab | ⟨he,hr⟩
  · rcases hb a with hba | ⟨he,_⟩ <;> linarith
  · rcases hb a with hba | ⟨_,hr'⟩
    · linarith
    · exact injective (Nat.le_antisymm hr hr')

section Children
variable [DecidableEq J]

def negateMax (children : Finset J) (hne : children.Nonempty) (v : J → ℝ) : ℝ :=
  children.sup' hne (fun j => -v j)

theorem negateMax_antitone (children : Finset J) (hne : children.Nonempty)
    (f g : J → ℝ) (h : ∀ j ∈ children, f j ≤ g j) :
    negateMax children hne g ≤ negateMax children hne f := by
  apply (Finset.sup'_le_iff hne _).2
  intro j hj
  exact (neg_le_neg (h j hj)).trans (children.le_sup' (fun k => -f k) hj)

theorem parent_bounds (children : Finset J) (hne : children.Nonempty)
    {value lower upper : J → ℝ} (h : Bounds value lower upper) :
    negateMax children hne upper ≤ negateMax children hne value ∧
    negateMax children hne value ≤ negateMax children hne lower := by
  exact ⟨negateMax_antitone children hne value upper (fun j _ => (h j).2),
    negateMax_antitone children hne lower value (fun j _ => (h j).1)⟩

theorem parent_narrows (children : Finset J) (hne : children.Nonempty)
    (lower upper lower' upper' : J → ℝ)
    (hl : ∀ j ∈ children, lower j ≤ lower' j)
    (hu : ∀ j ∈ children, upper' j ≤ upper j) :
    negateMax children hne upper ≤ negateMax children hne upper' ∧
    negateMax children hne lower' ≤ negateMax children hne lower := by
  exact ⟨negateMax_antitone children hne upper' upper hu,
    negateMax_antitone children hne lower lower' hl⟩

/-- A simultaneous set of resolved leaves cannot erase an unselected leaf's
actual value requirement. The SAME ground value is retained in both clauses. -/
theorem selected_refinement (selected : Finset J) {value lower upper : J → ℝ}
    (h : Bounds value lower upper) :
    Bounds value (fun j => if j ∈ selected then value j else lower j)
      (fun j => if j ∈ selected then value j else upper j) := by
  intro j
  by_cases hj : j ∈ selected <;> simp [hj, h j]

end Children

/-- Tree obligation weights retain work generated by a selected expansion. -/
def treeWork (branching : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => 1 + branching * treeWork branching d

theorem treeWork_pos (b d : ℕ) : 0 < treeWork b d := by
  cases d <;> simp [treeWork]

theorem child_work_below (b d k : ℕ) (hk : k ≤ b) :
    k * treeWork b d < treeWork b (d+1) := by
  have hm := Nat.mul_le_mul_right (treeWork b d) hk
  simp only [treeWork]
  omega

theorem expansion_drop (b d k before after : ℕ) (hk : k ≤ b)
    (account : after + treeWork b (d+1) = before + k * treeWork b d) :
    after < before := by
  have h := child_work_below b d k hk
  omega

/-- Actual multiple-task updates use the owned exact joint transfer law. -/
theorem joint_expansion_drop {K : Type*} [Fintype K]
    (weight before after spent spawned : K → ℕ)
    (account : ∀ k, after k + spent k = before k + spawned k)
    (productive : ComponentProgress.creditTotal weight spawned <
      ComponentProgress.creditTotal weight spent) :
    ComponentProgress.creditTotal weight after <
      ComponentProgress.creditTotal weight before :=
  ComponentProgress.productive_transfer weight before after spent spawned account productive

theorem productive_steps (P : ℕ → ℕ) (n : ℕ)
    (steps : ∀ t < n, P (t+1) + 1 ≤ P t) : P n + n ≤ P 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun t ht => steps t (Nat.lt_trans ht (Nat.lt_succ_self n)))
    have hn := steps n (Nat.lt_succ_self n)
    omega

theorem finite_completion (P : ℕ → ℕ) (done : ℕ → Prop)
    (progress : ∀ t, ¬ done t → P (t+1) + 1 ≤ P t) :
    ∃ t ≤ P 0, done t := by
  by_contra h
  push Not at h
  have hn := productive_steps P (P 0 + 1) (fun t ht =>
    progress t (h t (by omega)))
  omega

/-- A legitimate stopping observation at a complete all-rival separator uses
the same ground values; learning changes task order, not this implication. -/
theorem native_commit {nativeValue lower upper : J → ℝ} {rank : J → ℕ} {a : J}
    (sourceBounds : Bounds nativeValue lower upper)
    (certificate : Separated lower upper rank a) : First nativeValue rank a :=
  separated_first sourceBounds certificate

end
end VerificationKernel.Mechanics.Recovered.DeliberationEnvelope

end

section

/-! A higher-grain response of complete shared work families. The hypotheses
retain their one common state, attaining witnesses and all alternatives. The
real threshold law is not a reassociation license for native arithmetic. -/
namespace VerificationKernel.Mechanics.Recovered.DeliberationResources
noncomputable section

def switching (previous action : Bool) : ℝ := if previous = action then 0 else 1

def regime (response : Bool → ℝ) (previous : Bool) : Bool :=
  LoadedResponse.choose (fun action => response action + switching previous action)

theorem regime_loaded (response : Bool → ℝ) (previous : Bool) :
    regime response previous = true ↔
      LoadedResponse.gap response + LoadedResponse.gap (switching previous) < 0 :=
  LoadedResponse.choose_loaded_iff response (switching previous)

theorem acquire_threshold (response : Bool → ℝ) :
    regime response false = true ↔ response true - response false < -1 := by
  rw [regime_loaded]
  simp only [LoadedResponse.gap, switching, Bool.false_eq_true, if_false, if_true]
  constructor <;> intro h <;> linarith

theorem retain_threshold (response : Bool → ℝ) :
    regime response true = true ↔ response true - response false < 1 := by
  rw [regime_loaded]
  simp only [LoadedResponse.gap, switching, Bool.true_eq_false, if_false, if_true]
  constructor <;> intro h <;> linarith

theorem hysteresis (response : Bool → ℝ) (previous : Bool)
    (lo : -1 ≤ response true-response false)
    (hi : response true-response false < 1) : regime response previous = previous := by
  cases previous with
  | false =>
    have h : regime response false ≠ true := by
      intro h; have := (acquire_threshold response).1 h; linarith
    cases he : regime response false <;> simp_all
  | true => exact (retain_threshold response).2 hi

theorem source_tie_releases (response : Bool → ℝ)
    (tie : response true-response false = 1) : regime response true = false := by
  have h : regime response true ≠ true := by
    intro h; have := (retain_threshold response).1 h; linarith
  cases he : regime response true <;> simp_all

/-- The same complete response plus its actual witnesses composes as a parent.
There is no independence assumption between the action families for each mode. -/
theorem complete_parent {A : Bool → Type*} (cost : (q : Bool) → A q → ℝ)
    (response : Bool → ℝ) (witness : (q : Bool) → A q)
    (lower : ∀ q a, response q ≤ cost q a)
    (attains : ∀ q, cost q (witness q) = response q)
    (previous q : Bool) (a : A q) :
    cost (regime response previous) (witness (regime response previous)) +
        switching previous (regime response previous) ≤
      cost q a + switching previous q := by
  rw [attains]
  have hp := LoadedResponse.choose_minimizes
    (fun r => response r + switching previous r) q
  change response (regime response previous) + switching previous (regime response previous) ≤
    response q + switching previous q at hp
  have hl := lower q a
  linarith

/-- Complete native row envelopes use zero further loading; the preceding
theorem also covers arbitrary already-evaluated score functions without claiming
that a real reassociation is native-exact. -/
theorem exact_native_parent {A : Bool → Type*} (score : (q : Bool) → A q → ℝ)
    (response : Bool → ℝ) (witness : (q : Bool) → A q)
    (lower : ∀ q a, response q ≤ score q a)
    (attains : ∀ q, score q (witness q) = response q)
    (q : Bool) (a : A q) :
    score (LoadedResponse.choose response) (witness (LoadedResponse.choose response)) ≤ score q a := by
  rw [attains]
  exact le_trans (LoadedResponse.choose_minimizes response q) (lower q a)

end
end VerificationKernel.Mechanics.Recovered.DeliberationResources

end

section

/-! A complete finite ordered task tree with a fixed same-source leaf oracle.
The oracle may be native numerical computation. This does not identify its
value with a different real implementation or erase task history. -/
namespace VerificationKernel.Mechanics.Recovered.DeliberationTree
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

inductive Tree where
  | leaf (slot : ℕ)
  | fork (n : ℕ) (positive : 0 < n) (child : Fin n → Tree)

def indices_nonempty (n : ℕ) (h : 0 < n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0,h⟩,Finset.mem_univ _⟩

def join (n : ℕ) (h : 0 < n) (v : Fin n → ℝ) : ℝ :=
  DeliberationEnvelope.negateMax Finset.univ (indices_nonempty n h) v

def merge (n : ℕ) (h : 0 < n) (v : Fin n → ℝ × ℝ) : ℝ × ℝ :=
  (join n h (fun i => (v i).2),join n h (fun i => (v i).1))

def value (oracle : ℕ → ℝ) : Tree → ℝ :=
  Tree.rec (fun k => oracle k) (fun n h _ children => join n h children)

def interval (oracle : ℕ → ℝ) (known : Finset ℕ) : Tree → ℝ × ℝ :=
  Tree.rec (fun k => if k ∈ known then (oracle k,oracle k) else (-2,2))
    (fun n h _ children => merge n h children)

def leaves : Tree → Finset ℕ :=
  Tree.rec (fun k => {k}) (fun _ _ _ children => Finset.univ.biUnion children)

theorem tree_bounds (oracle : ℕ → ℝ) (known : Finset ℕ)
    (bounded : ∀ k, -2 ≤ oracle k ∧ oracle k ≤ 2) (tree : Tree) :
    (interval oracle known tree).1 ≤ value oracle tree ∧
    value oracle tree ≤ (interval oracle known tree).2 := by
  induction tree with
  | leaf k =>
    by_cases hk : k ∈ known
    · simp [interval,value,hk]
    · simpa [interval,value,hk] using bounded k
  | fork n h children ih =>
    exact DeliberationEnvelope.parent_bounds Finset.univ (indices_nonempty n h) (fun i => ih i)

theorem tree_refinement (oracle : ℕ → ℝ) (old next : Finset ℕ)
    (bounded : ∀ k, -2 ≤ oracle k ∧ oracle k ≤ 2) (retains : old ⊆ next) (tree : Tree) :
    (interval oracle old tree).1 ≤ (interval oracle next tree).1 ∧
    (interval oracle next tree).2 ≤ (interval oracle old tree).2 := by
  induction tree with
  | leaf k =>
    by_cases ho : k ∈ old
    · simp [interval,ho,retains ho]
    · by_cases hn : k ∈ next
      · simpa [interval,ho,hn] using bounded k
      · simp [interval,ho,hn]
  | fork n h children ih =>
    exact DeliberationEnvelope.parent_narrows Finset.univ (indices_nonempty n h)
      (fun i => (interval oracle old (children i)).1)
      (fun i => (interval oracle old (children i)).2)
      (fun i => (interval oracle next (children i)).1)
      (fun i => (interval oracle next (children i)).2)
      (fun i _ => (ih i).1) (fun i _ => (ih i).2)

/-- Unknown memory is unobserved by the envelope. Known observations must have
the same actual source binding; equal displayed values alone do not license
future task-state identification. -/
theorem observation_substitution (oracle memory : ℕ → ℝ) (known : Finset ℕ)
    (agrees : ∀ k ∈ known, memory k = oracle k) (tree : Tree) :
    interval memory known tree = interval oracle known tree := by
  induction tree with
  | leaf k =>
    by_cases hk : k ∈ known <;> simp [interval,hk,agrees k]
  | fork n h children ih =>
    change merge n h (fun i => interval memory known (children i)) =
      merge n h (fun i => interval oracle known (children i))
    rw [funext ih]

theorem all_resolved (oracle : ℕ → ℝ) (known : Finset ℕ) (tree : Tree)
    (complete : leaves tree ⊆ known) :
    interval oracle known tree = (value oracle tree,value oracle tree) := by
  induction tree with
  | leaf k =>
    have hk : k ∈ known := complete (by simp [leaves])
    simp [interval,value,hk]
  | fork n h children ih =>
    have hc : ∀ i, leaves (children i) ⊆ known := by
      intro i k hk
      apply complete
      exact Finset.mem_biUnion.2 ⟨i,Finset.mem_univ _,hk⟩
    have he := funext (fun i => ih i (hc i))
    change merge n h (fun i => interval oracle known (children i)) =
      (join n h (fun i => value oracle (children i)),join n h (fun i => value oracle (children i)))
    rw [he]
    rfl

def write (memory oracle : ℕ → ℝ) (selected : Finset ℕ) (k : ℕ) : ℝ :=
  if k ∈ selected then oracle k else memory k

theorem actual_write_preserves (memory oracle : ℕ → ℝ) (known selected : Finset ℕ)
    (agrees : ∀ k ∈ known, memory k = oracle k) :
    ∀ k ∈ known ∪ selected, write memory oracle selected k = oracle k := by
  intro k hk
  by_cases hs : k ∈ selected
  · simp [write,hs]
  · have ho := (Finset.mem_union.1 hk).resolve_right hs
    simp [write,hs,agrees k ho]

theorem unselected_retained (memory oracle : ℕ → ℝ) (selected : Finset ℕ)
    (k : ℕ) (hk : k ∉ selected) : write memory oracle selected k = memory k := by
  simp [write,hk]

theorem selected_work_decreases (unfinished selected : Finset ℕ)
    (nonempty : selected.Nonempty) (admitted : selected ⊆ unfinished) :
    (unfinished \ selected).card < unfinished.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.2
  refine ⟨Finset.sdiff_subset,?_⟩
  intro he
  obtain ⟨k,hk⟩ := nonempty
  have hh : k ∈ unfinished \ selected := he.symm ▸ admitted hk
  exact (Finset.mem_sdiff.1 hh).2 hk

theorem actual_stopping (P : ℕ → ℕ) (done : ℕ → Prop)
    (progress : ∀ t, ¬ done t → P (t+1) < P t) : ∃ t ≤ P 0, done t :=
  DeliberationEnvelope.finite_completion P done (fun t ht => progress t ht)

/-- A complete minimum of NEGATED native values is the complete first maximum
needed by the commitment certificate. Original ranks are exact naturals. -/
theorem complete_value_choice {J : Type*} (v : J → ℝ) (rank : J → ℕ) (a : J)
    (minimum : ∀ b, CollectiveElimination.Dominates (fun j => -v j) rank a b) :
    DeliberationEnvelope.First v rank a := by
  intro b
  have h := minimum b
  by_cases he : v b = v a
  · right
    refine ⟨he,?_⟩
    exact h.2 (by dsimp; rw [he])
  · left
    have hv := h.1
    have : v b ≤ v a := by linarith
    exact lt_of_le_of_ne this he

theorem exact_joint_commit {J : Type*} (v lo hi : J → ℝ) (rank : J → ℕ) (a : J)
    (sound : DeliberationEnvelope.Bounds v lo hi)
    (separated : DeliberationEnvelope.Separated lo hi rank a)
    (closed_value : lo a = hi a) :
    DeliberationEnvelope.First v rank a ∧ v a = lo a := by
  refine ⟨DeliberationEnvelope.native_commit sound separated,?_⟩
  have h := sound a
  exact le_antisymm (by rw [closed_value]; exact h.2) h.1

end
end VerificationKernel.Mechanics.Recovered.DeliberationTree

end

section

/-! The collective operating law at the actual field-input grain. Native
preparation, rewards and weights are retained inputs; real identities below
do not silently reassociate the ordered native affine consumer. -/
namespace VerificationKernel.Mechanics.Recovered.DeliberationCollective
noncomputable section

def bit (b : Bool) : ℝ := if b then 1 else 0
def surcharge (p : Bool) (weight load : ℝ) : ℝ :=
  weight * (max 0 (bit p + load - 3)) ^ 2

theorem singleton_zero (p member : Bool) (weight : ℝ) :
    surcharge p weight (1+bit member) = 0 := by
  cases p <;> cases member <;> norm_num [surcharge,bit]

theorem empty_zero (p : Bool) (weight : ℝ) : surcharge p weight 0 = 0 := by
  cases p <;> norm_num [surcharge,bit]

/-- R2's two-installation dividend of the shared field, at fixed common state.
The empty installation is the accounting reference, not an executable idle job. -/
theorem dividend (p a b : Bool) (base ra rb weight : ℝ) :
    (base-ra-rb+surcharge p weight (2+bit a+bit b)) -
      (base-ra+surcharge p weight (1+bit a)) -
      (base-rb+surcharge p weight (1+bit b)) +
      (base+surcharge p weight 0) = surcharge p weight (2+bit a+bit b) := by
  rw [singleton_zero,singleton_zero,empty_zero]
  ring

theorem membership_law (p a b : Bool) (weight : ℝ) :
    surcharge p weight (2+bit a+bit b) =
      weight*((1-bit p)*bit a*bit b + bit p*(bit a+bit b)^2) := by
  cases p <;> cases a <;> cases b <;> norm_num [surcharge,bit] <;> ring

theorem surcharge_nonnegative (p : Bool) (weight load : ℝ) (hw : 0 ≤ weight) :
    0 ≤ surcharge p weight load :=
  mul_nonneg hw (sq_nonneg _)

/-- Shared membership forbids two distinct roots both being the same commitment.
This source relation must not be replaced by independent membership bits. -/
theorem distinct_roots_not_both {J : Type*} (a b committed : J) (h : a ≠ b) :
    ¬ (a = committed ∧ b = committed) := by
  rintro ⟨ha,hb⟩
  exact h (ha.trans hb.symm)

def serial (p : Bool) (bestReward : ℝ) : ℝ := bit p-bestReward
def parallel (p : Bool) (bestJoint : ℝ) : ℝ := 2-bit p-bestJoint
def response (p : Bool) (bestReward bestJoint : ℝ) (q : Bool) : ℝ :=
  if q then parallel p bestJoint else serial p bestReward

/-- The one-task parallel configuration never strictly improves on the same
serial task. First-source ties choose the serial row. -/
theorem singleton_domination (p : Bool) (reward : ℝ) :
    serial p reward ≤ parallel p reward := by
  cases p <;> simp [serial,parallel,bit] <;> linarith

theorem complete_regime (p : Bool) (bestReward bestJoint : ℝ) :
    LoadedResponse.choose (response p bestReward bestJoint) = true ↔
      bestJoint-bestReward > 2-2*bit p := by
  simp only [LoadedResponse.choose,response,Bool.false_eq_true,if_false,if_true,
             parallel,serial,ite_eq_left_iff,Bool.false_eq_true,imp_false,not_not]
  constructor <;> intro h <;> linarith

theorem acquire (bestReward bestJoint : ℝ) :
    LoadedResponse.choose (response false bestReward bestJoint) = true ↔
      bestJoint-bestReward > 2 := by
  rw [complete_regime];norm_num [bit]

theorem retain (bestReward bestJoint : ℝ) :
    LoadedResponse.choose (response true bestReward bestJoint) = true ↔
      bestJoint > bestReward := by
  rw [complete_regime];norm_num [bit]

/-- Complete actual native response contacts, including possible changes of the
attaining row, appear explicitly. No zero optimization/rounding gap is assumed. -/
theorem native_regime (p : Bool) (bestReward bestJoint eSerial eParallel : ℝ) :
    LoadedResponse.choose (fun q => response p bestReward bestJoint q +
      if q then eParallel else eSerial) = true ↔
      bestJoint-bestReward > 2-2*bit p+eParallel-eSerial := by
  simp only [LoadedResponse.choose,response,Bool.false_eq_true,if_false,if_true,
             parallel,serial,ite_eq_left_iff,Bool.false_eq_true,imp_false,not_not]
  constructor <;> intro h <;> linarith

theorem native_sufficient_margin (p : Bool) (bestReward bestJoint eSerial eParallel bSerial bParallel : ℝ)
    (hs : -bSerial ≤ eSerial) (hp : eParallel ≤ bParallel)
    (gap : 2-2*bit p+bSerial+bParallel < bestJoint-bestReward) :
    LoadedResponse.choose (fun q => response p bestReward bestJoint q +
      if q then eParallel else eSerial) = true := by
  rw [native_regime];linarith

end
end VerificationKernel.Mechanics.Recovered.DeliberationCollective

end

section

/-! Exact CURRENT grouping by complete ordered native operands. The full
original witnesses/state are retained; the boundary is not a future quotient. -/
namespace VerificationKernel.Mechanics.Recovered.DeliberationGrouping
open CollectiveElimination
noncomputable section

theorem operand_cover {A K V : Type*} (key : A → K) (native : K → V)
    (observe : V → ℝ) (rank : A → ℕ) (original kept : Set A) (representative : A → A)
    (member : ∀ x ∈ original, representative x ∈ kept)
    (same : ∀ x ∈ original, key (representative x) = key x)
    (earlier : ∀ x ∈ original, rank (representative x) ≤ rank x) :
    Covers key (fun x => observe (native (key x))) rank kept original := by
  intro x hx
  refine ⟨representative x,member x hx,same x hx,?_,fun _ => earlier x hx⟩
  dsimp
  rw [same x hx]

theorem exact_winner {A K : Type*} (key : A → K) (score : A → ℝ) (rank : A → ℕ)
    (original kept : Set A) (a b : A) (injective : Function.Injective rank)
    (subset : kept ⊆ original) (ha : a ∈ kept) (hb : b ∈ original)
    (cover : Covers key score rank kept original)
    (small : ∀ x ∈ kept, Dominates score rank a x)
    (full : ∀ x ∈ original, Dominates score rank b x) : a=b :=
  dominates_same injective (frontier_complete cover small b hb) (full a (subset ha))

def takeStep {A : Type*} (q : List A) (a : A) : List A :=
  if q.length < 2 then q ++ [a] else q

theorem take_two_append {A : Type*} (xs : List A) (a : A) :
    takeStep (xs.take 2) a = (xs ++ [a]).take 2 := by
  cases xs with
  | nil => simp [takeStep]
  | cons x tail =>
    cases tail with
    | nil => simp [takeStep]
    | cons y rest => simp [takeStep]

def selectedStep {A : Type*} (admitted : A → Bool) (q : List A) (a : A) : List A :=
  if admitted a then takeStep q a else q

theorem first_two_prefix {A : Type*} (admitted : A → Bool) (front xs : List A) :
    xs.foldl (selectedStep admitted) ((front.filter admitted).take 2) =
      ((front ++ xs).filter admitted).take 2 := by
  induction xs generalizing front with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons]
    by_cases ha : admitted a = true
    · simp only [selectedStep,ha,if_true]
      rw [take_two_append]
      have he : front.filter admitted ++ [a] = (front ++ [a]).filter admitted := by
        simp [ha]
      rw [he,ih]
      simp [List.append_assoc]
    · have hf : admitted a = false := Bool.eq_false_iff.mpr ha
      simp only [selectedStep,hf,Bool.false_eq_true,if_false]
      rw [ih]
      simp [List.filter_append,hf]

theorem first_two_complete {A : Type*} (admitted : A → Bool) (xs : List A) :
    xs.foldl (selectedStep admitted) [] = (xs.filter admitted).take 2 := by
  simpa using first_two_prefix admitted [] xs

/-- This source-realizable sufficient condition removes the load for BOTH
preparation states. It must not be assumed for a pending committed branch. -/
theorem inactive_one_two_load (previous count : ℝ)
    (hp : 0 ≤ previous ∧ previous ≤ 1) (hc : 1 ≤ count ∧ count ≤ 2) :
    max (previous+count-3) 0 = 0 := by
  apply max_eq_right
  linarith [hp.2,hc.2]

end
end VerificationKernel.Mechanics.Recovered.DeliberationGrouping

end

section

/-! A common two-slot parent of whole deliberators. Source-native scores and
real response formulas remain different objects; all attaining states survive. -/
namespace VerificationKernel.Mechanics.Recovered.DeliberationJoint
noncomputable section
open DeliberationCollective

theorem both_active_serial (qa qb : Bool)
    (capacity : 2 + bit qa + bit qb ≤ 2) : qa = false ∧ qb = false := by
  cases qa <;> cases qb <;> norm_num [bit] at *

theorem joint_progress (a b a' b' : ℕ) (ha : a' ≤ a) (hb : b' ≤ b)
    (productive : a' < a ∨ b' < b) : a'+b' < a+b := by omega

theorem joint_closure (a b : ℕ → ℕ) (doneA doneB : ℕ → Prop)
    (nonincrease : ∀ t, a (t+1) ≤ a t ∧ b (t+1) ≤ b t)
    (productive : ∀ t, ¬ (doneA t ∧ doneB t) → a (t+1) < a t ∨ b (t+1) < b t) :
    ∃ t ≤ a 0+b 0, doneA t ∧ doneB t := by
  apply DeliberationTree.actual_stopping (fun t => a t+b t)
  intro t h
  exact joint_progress _ _ _ _ (nonincrease t).1 (nonincrease t).2 (productive t h)

def selected {A B EA EB : Type*} (stepA : A → EA → A) (stepB : B → EB → B)
    (s : A × B) (ea : Option EA) (eb : Option EB) : A × B :=
  (ea.elim s.1 (stepA s.1), eb.elim s.2 (stepB s.2))

theorem idle_left {A B EA EB : Type*} (stepA : A → EA → A) (stepB : B → EB → B)
    (s : A × B) (eb : Option EB) : (selected stepA stepB s none eb).1 = s.1 := rfl

theorem idle_right {A B EA EB : Type*} (stepA : A → EA → A) (stepB : B → EB → B)
    (s : A × B) (ea : Option EA) : (selected stepA stepB s ea none).2 = s.2 := rfl

/-- A direct R2 account at the whole-component grain. `realMin` minimizes the
sum of the two fixed actual child response fields on ONE feasible carrier. -/
theorem reconciliation_nonnegative {B : Type*} (a b : B → ℝ)
    (amin bmin realMin : ℝ) (w : B)
    (ha : ∀ x, amin ≤ a x) (hb : ∀ x, bmin ≤ b x)
    (attains : realMin = a w+b w) : 0 ≤ realMin-amin-bmin := by
  rw [attains]; have := ha w; have := hb w; linarith

theorem native_reconciliation (realMin nativeMin amin bmin : ℝ) :
    nativeMin-amin-bmin = (realMin-amin-bmin)+(nativeMin-realMin) := by ring

/-- The real reduced parent cell, with all three complete minima attained.
Native tie witnesses continue to require the complete declared carrier. -/
theorem left_parallel_vs_split (pa pb : Bool) (ma mb ga : ℝ) :
    parallel pa ga ≤ serial pa ma+serial pb mb ↔
      2-2*bit pa-bit pb ≤ ga-ma-mb := by
  simp only [parallel,serial];constructor <;> intro h <;> linarith

theorem singleton_dominated (sa sb : ℝ) (ha : sa ≤ 0) (hb : sb ≤ 0) :
    sa+sb ≤ sa ∧ sa+sb ≤ sb := by constructor <;> linarith

/-- A one-factor comparison of the field law, holding the shared assignment
and coefficients fixed. It is not a claim that a source arrival realizes both. -/
theorem preparation_advantage_change (a b : Bool) (weight : ℝ) :
    (2-surcharge true weight (2+bit a+bit b)) -
      (0-surcharge false weight (2+bit a+bit b)) =
      2-weight*(bit a+bit b+bit a*bit b) := by
  cases a <;> cases b <;> norm_num [surcharge,bit] <;> ring

end
end VerificationKernel.Mechanics.Recovered.DeliberationJoint

end

section

/-! Corollaries of the FROZEN construction, derived without assessment outcomes.
They add no recognizer rule, source modification or evaluation condition. The
rounding premise is explicit and conditional; no real/native identity is assumed. -/
namespace VerificationKernel.Mechanics.Recovered.DeliberationColdStart
noncomputable section

/-- Preserving the common task reward gives a strict gap that separate range
enclosures of the two alternatives would lose. -/
theorem common_task_gap (ra rb rc : ℝ) (hb : 8 ≤ rb) (hc : rc ≤ 9) :
    1 ≤ (2-ra-rc)-(-ra-rb) := by linarith

/-- At a cold arrival, splitting the two slots beats ANY unilateral pair.
The modest rounding budget is vastly smaller than the source-derived unit gap. -/
theorem native_split_beats_pair (round : ℝ → ℝ)
    (rounding : ∀ x : ℝ, |x| ≤ 32 → |round x-x| ≤ 1/262144)
    (ra rb rc : ℝ) (ha : 8 ≤ ra ∧ ra ≤ 9) (hb : 8 ≤ rb ∧ rb ≤ 9)
    (hc : 8 ≤ rc ∧ rc ≤ 9) :
    round (-ra-rb) < round (round (2-ra)-rc) := by
  have hfirst : |2-ra| ≤ 32 := abs_le.mpr ⟨by linarith [ha.1,ha.2],by linarith [ha.1,ha.2]⟩
  have hf := abs_le.mp (rounding (2-ra) hfirst)
  have hsecond : |round (2-ra)-rc| ≤ 32 :=
    abs_le.mpr ⟨by linarith [hf.1,hf.2,ha.1,ha.2,hc.1,hc.2],
                by linarith [hf.1,hf.2,ha.1,ha.2,hc.1,hc.2]⟩
  have hp := abs_le.mp (rounding (round (2-ra)-rc) hsecond)
  have hsplit : |-ra-rb| ≤ 32 := abs_le.mpr ⟨by linarith [ha.1,ha.2,hb.1,hb.2],by linarith [ha.1,ha.2,hb.1,hb.2]⟩
  have hs := abs_le.mp (rounding (-ra-rb) hsplit)
  linarith [common_task_gap ra rb rc hb.1 hc.2,hf.1,hp.1,hs.2]

/-- A cold standalone child with two pending tasks instead prefers a pair
over every singleton. Joint loading therefore changes the actual next mode. -/
theorem native_standalone_pair (round : ℝ → ℝ)
    (rounding : ∀ x : ℝ, |x| ≤ 32 → |round x-x| ≤ 1/262144)
    (ra rb rc : ℝ) (ha : 8 ≤ ra ∧ ra ≤ 9) (hb : 8 ≤ rb ∧ rb ≤ 9)
    (hc : 8 ≤ rc ∧ rc ≤ 9) :
    round (round (2-ra)-rb) < -rc := by
  have hfirst : |2-ra| ≤ 32 := abs_le.mpr ⟨by linarith [ha.1,ha.2],by linarith [ha.1,ha.2]⟩
  have hf := abs_le.mp (rounding (2-ra) hfirst)
  have hsecond : |round (2-ra)-rb| ≤ 32 :=
    abs_le.mpr ⟨by linarith [hf.1,hf.2,ha.1,ha.2,hb.1,hb.2],
                by linarith [hf.1,hf.2,ha.1,ha.2,hb.1,hb.2]⟩
  have hp := abs_le.mp (rounding (round (2-ra)-rb) hsecond)
  linarith [hf.2,hp.2,ha.1,hb.1,hc.2]

end
end VerificationKernel.Mechanics.Recovered.DeliberationColdStart

end

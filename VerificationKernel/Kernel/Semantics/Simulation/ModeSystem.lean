import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Mode systems: the mode law

A `ModeSystem` is a deterministic event system whose step is selected by a mode function
`selector : S → M`. Three structural laws govern it:
(i) selector constancy restricts the dynamics to a single frozen mode map;
(ii) mode transitions induce a reachability preorder (`ModeReach`), path traces (`IsModePath`),
and a partial order whenever a natural rank rises across distinct modes;
(iii) gates (`IsGate`) measure selector-changing perturbations and decompose step differences into
mode jumps plus single-mode variations.
-/

namespace VerificationKernel.Mechanics.Recovered

/-- A mode system: a selector reads the mode of a state, and each mode has a fixed step map. -/
structure ModeSystem (S : Type*) (E : Type*) (M : Type*) where
  selector : S → M
  step : M → S → E → S

namespace ModeSystem

variable {S : Type*} {E : Type*} {M : Type*}

/-- The system's step: the map of the mode its selector reads. -/
def next (A : ModeSystem S E M) (s : S) (e : E) : S := A.step (A.selector s) s e

/-- The state reached after an event word. -/
def run (A : ModeSystem S E M) : S → List E → S
  | s, [] => s
  | s, e :: w => A.run (A.next s e) w

/-- The run of one frozen mode: every event applies the map of `m`. -/
def modeRun (A : ModeSystem S E M) (m : M) : S → List E → S
  | s, [] => s
  | s, e :: w => A.modeRun m (A.step m s e) w

/-- The modes a run visits, its start included. -/
def modeTrace (A : ModeSystem S E M) : S → List E → List M
  | s, [] => [A.selector s]
  | s, e :: w => A.selector s :: A.modeTrace (A.next s e) w

/-- Every state at which the run of the word applies an event lies in `R`. -/
def Applies (A : ModeSystem S E M) (R : Set S) : S → List E → Prop
  | _, [] => True
  | s, e :: w => s ∈ R ∧ A.Applies R (A.next s e) w

@[simp] theorem run_nil (A : ModeSystem S E M) (s : S) : A.run s [] = s := rfl

@[simp] theorem run_cons (A : ModeSystem S E M) (s : S) (e : E) (w : List E) :
    A.run s (e :: w) = A.run (A.next s e) w := rfl

@[simp] theorem modeRun_nil (A : ModeSystem S E M) (m : M) (s : S) :
    A.modeRun m s [] = s := rfl

@[simp] theorem modeRun_cons (A : ModeSystem S E M) (m : M) (s : S) (e : E) (w : List E) :
    A.modeRun m s (e :: w) = A.modeRun m (A.step m s e) w := rfl

@[simp] theorem modeTrace_nil (A : ModeSystem S E M) (s : S) :
    A.modeTrace s [] = [A.selector s] := rfl

@[simp] theorem modeTrace_cons (A : ModeSystem S E M) (s : S) (e : E) (w : List E) :
    A.modeTrace s (e :: w) = A.selector s :: A.modeTrace (A.next s e) w := rfl

@[simp] theorem applies_nil (A : ModeSystem S E M) (R : Set S) (s : S) :
    A.Applies R s [] ↔ True := Iff.rfl

@[simp] theorem applies_cons (A : ModeSystem S E M) (R : Set S) (s : S) (e : E) (w : List E) :
    A.Applies R s (e :: w) ↔ s ∈ R ∧ A.Applies R (A.next s e) w := Iff.rfl

/-! ### (i) Selector constancy -/

/-- **(i) Selector constancy restricts the system to one mode's map.** -/
theorem next_eq_of_selector_const (A : ModeSystem S E M) {R : Set S} {m : M}
    (hconst : ∀ s ∈ R, A.selector s = m) {s : S} (hs : s ∈ R) (e : E) :
    A.next s e = A.step m s e := by
  rw [next, hconst s hs]

/-- Along a word: a run whose applied states stay in a constant-selector region equals the
frozen-mode run. -/
theorem run_eq_modeRun (A : ModeSystem S E M) {R : Set S} {m : M}
    (hconst : ∀ s ∈ R, A.selector s = m) (w : List E) (s : S) (happ : A.Applies R s w) :
    A.run s w = A.modeRun m s w := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih =>
      obtain ⟨hs, hw⟩ := (A.applies_cons R s e w).1 happ
      rw [run_cons, modeRun_cons, ← A.next_eq_of_selector_const hconst hs e]
      exact ih (A.next s e) hw

/-- The joint selector of a family of switches. -/
def joint {J : Type*} (switch : J → S → Bool) (s : S) : J → Bool := fun j => switch j s

/-- **The joint selector is constant on a region exactly when every switch is.** -/
theorem joint_const_iff {J : Type*} (switch : J → S → Bool) (R : Set S) (m : J → Bool) :
    (∀ s ∈ R, joint switch s = m) ↔ ∀ j, ∀ s ∈ R, switch j s = m j :=
  ⟨fun h j s hs => congrFun (h s hs) j, fun h s hs => funext fun j => h j s hs⟩

/-! ### (ii) The frame preorder -/

/-- Mode `m'` follows mode `m` on `R` when some state in `R` of mode `m` steps to mode `m'`. -/
def ModeStep (A : ModeSystem S E M) (R : Set S) (m m' : M) : Prop :=
  ∃ s ∈ R, A.selector s = m ∧ ∃ e, A.selector (A.next s e) = m'

/-- **The frame preorder**: reflexive-transitive closure of `ModeStep`. -/
def ModeReach (A : ModeSystem S E M) (R : Set S) : M → M → Prop :=
  Relation.ReflTransGen (A.ModeStep R)

/-- A state in `R` and an event give one mode step. -/
theorem modeStep_of (A : ModeSystem S E M) {R : Set S} {s : S} (hs : s ∈ R) (e : E) :
    A.ModeStep R (A.selector s) (A.selector (A.next s e)) :=
  ⟨s, hs, rfl, e, rfl⟩

theorem modeReach_refl (A : ModeSystem S E M) (R : Set S) (m : M) : A.ModeReach R m m :=
  Relation.ReflTransGen.refl

theorem modeReach_trans (A : ModeSystem S E M) (R : Set S) {m₁ m₂ m₃ : M}
    (h₁ : A.ModeReach R m₁ m₂) (h₂ : A.ModeReach R m₂ m₃) : A.ModeReach R m₁ m₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- **(ii) Reachability composes along event words.** -/
theorem modeReach_run (A : ModeSystem S E M) (R : Set S) (w : List E) (s : S)
    (happ : A.Applies R s w) : A.ModeReach R (A.selector s) (A.selector (A.run s w)) := by
  induction w generalizing s with
  | nil => exact Relation.ReflTransGen.refl
  | cons e w ih =>
      obtain ⟨hs, hw⟩ := (A.applies_cons R s e w).1 happ
      exact Relation.ReflTransGen.head (A.modeStep_of hs e) (ih (A.next s e) hw)

/-- Every mode a run visits is reachable from its start mode. -/
theorem modeReach_of_mem_modeTrace (A : ModeSystem S E M) (R : Set S) (w : List E) (s : S)
    (happ : A.Applies R s w) {m : M} (hm : m ∈ A.modeTrace s w) :
    A.ModeReach R (A.selector s) m := by
  induction w generalizing s with
  | nil =>
      rw [modeTrace_nil, List.mem_singleton] at hm
      exact hm ▸ Relation.ReflTransGen.refl
  | cons e w ih =>
      obtain ⟨hs, hw⟩ := (A.applies_cons R s e w).1 happ
      rcases (List.mem_cons.1 hm) with rfl | hm
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (A.modeStep_of hs e) (ih (A.next s e) hw hm)

/-- A path of the mode graph on a region. -/
def IsModePath (A : ModeSystem S E M) (R : Set S) : List M → Prop
  | [] => True
  | m :: l => (∀ m' ∈ l.head?, A.ModeStep R m m') ∧ A.IsModePath R l

theorem isModePath_cons (A : ModeSystem S E M) (R : Set S) (m : M) (l : List M) :
    A.IsModePath R (m :: l) ↔ (∀ m' ∈ l.head?, A.ModeStep R m m') ∧ A.IsModePath R l :=
  Iff.rfl

theorem modeTrace_eq_cons (A : ModeSystem S E M) (s : S) (w : List E) :
    ∃ l, A.modeTrace s w = A.selector s :: l := by
  cases w <;> exact ⟨_, rfl⟩

/-- **The finite-automaton reading**: the mode trace of every run is a path of the mode graph. -/
theorem modeTrace_isModePath (A : ModeSystem S E M) (R : Set S) (w : List E) (s : S)
    (happ : A.Applies R s w) : A.IsModePath R (A.modeTrace s w) := by
  induction w generalizing s with
  | nil => exact ⟨fun _ h => by simp at h, trivial⟩
  | cons e w ih =>
      obtain ⟨hs, hw⟩ := (A.applies_cons R s e w).1 happ
      obtain ⟨l, hl⟩ := A.modeTrace_eq_cons (A.next s e) w
      refine ⟨fun m' hm' => ?_, ih (A.next s e) hw⟩
      rw [hl, List.head?_cons, Option.mem_def, Option.some.injEq] at hm'
      exact hm' ▸ A.modeStep_of hs e

/-- The modes met from the states of `R` under words in `W` staying in `R`. -/
def modesMet (A : ModeSystem S E M) (R : Set S) (W : Set (List E)) : Set M :=
  {m | ∃ s ∈ R, ∃ w ∈ W, A.Applies R s w ∧ m ∈ A.modeTrace s w}

/-- The modes met are reachable from the modes of the region's states. -/
theorem modesMet_reachable (A : ModeSystem S E M) (R : Set S) (W : Set (List E)) {m : M}
    (hm : m ∈ A.modesMet R W) : ∃ s ∈ R, A.ModeReach R (A.selector s) m := by
  obtain ⟨s, hs, w, -, happ, hmem⟩ := hm
  exact ⟨s, hs, A.modeReach_of_mem_modeTrace R w s happ hmem⟩

/-- With finitely many modes, the modes met form a finite set. -/
theorem modesMet_finite [Finite M] (A : ModeSystem S E M) (R : Set S) (W : Set (List E)) :
    (A.modesMet R W).Finite :=
  Set.toFinite _

/-- **A rank that rises between distinct modes rises along reachability** (allowing self-loops). -/
theorem modeReach_rank (A : ModeSystem S E M) (R : Set S) (ρ : M → ℕ)
    (hρ : ∀ m m', m ≠ m' → A.ModeStep R m m' → ρ m < ρ m') {m m' : M}
    (h : A.ModeReach R m m') : m = m' ∨ ρ m < ρ m' := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail b c _ hbc ih =>
      by_cases hne : b = c
      · exact hne ▸ ih
      · right
        rcases ih with rfl | hlt
        · exact hρ _ _ hne hbc
        · exact hlt.trans (hρ _ _ hne hbc)

/-- **The frame poset**: a rank rising across every step between distinct modes makes mode
reachability antisymmetric. -/
theorem modeReach_antisymm_of_rank (A : ModeSystem S E M) (R : Set S) (ρ : M → ℕ)
    (hρ : ∀ m m', m ≠ m' → A.ModeStep R m m' → ρ m < ρ m') {m m' : M}
    (h₁ : A.ModeReach R m m') (h₂ : A.ModeReach R m' m) : m = m' := by
  rcases A.modeReach_rank R ρ hρ h₁ with heq | hlt
  · exact heq
  · rcases A.modeReach_rank R ρ hρ h₂ with heq' | hlt'
    · exact heq'.symm
    · exact absurd (hlt.trans hlt') (lt_irrefl _)

/-- Two-mode rank witness: identity selector, constant step to `true` (so `true` keeps itself). -/
def rankWitness : ModeSystem Bool Unit Bool where
  selector := id
  step := fun _ _ _ => true

/-- On `rankWitness`, rank `0, 1` rises strictly between distinct modes, fails the stronger
all-steps rise at `true → true`, and orders `false` strictly before `true`. -/
theorem rankWitness_premise :
    (∀ m m', m ≠ m' → rankWitness.ModeStep Set.univ m m' →
        (fun b : Bool => cond b 1 0) m < (fun b : Bool => cond b 1 0) m') ∧
      ¬ (∀ m m', rankWitness.ModeStep Set.univ m m' →
        (fun b : Bool => cond b 1 0) m < (fun b : Bool => cond b 1 0) m') ∧
      rankWitness.ModeReach Set.univ false true ∧ ¬ rankWitness.ModeReach Set.univ true false := by
  have hft : rankWitness.ModeStep Set.univ false true := ⟨false, Set.mem_univ _, rfl, (), rfl⟩
  have htt : rankWitness.ModeStep Set.univ true true := ⟨true, Set.mem_univ _, rfl, (), rfl⟩
  have rise : ∀ m m', m ≠ m' → rankWitness.ModeStep Set.univ m m' →
      (fun b : Bool => cond b 1 0) m < (fun b : Bool => cond b 1 0) m' := by
    rintro m m' hne ⟨_, -, -, _, rfl⟩
    cases m <;> [exact Nat.zero_lt_one; exact absurd rfl hne]
  refine ⟨rise, fun h => lt_irrefl _ (h true true htt), Relation.ReflTransGen.single hft, fun h => ?_⟩
  exact Bool.false_ne_true
    (rankWitness.modeReach_antisymm_of_rank Set.univ _ rise (Relation.ReflTransGen.single hft) h)

/-! ### (iii) Gates -/

/-- A perturbation is a gate on `R` when it changes the selector at some state in `R`. -/
def IsGate (A : ModeSystem S E M) (R : Set S) (p : S → S) : Prop :=
  ∃ s ∈ R, A.selector (p s) ≠ A.selector s

/-- One admitted move inside a region. -/
def Move (R : Set S) (admitted : Set (S → S)) (s t : S) : Prop :=
  s ∈ R ∧ ∃ p ∈ admitted, p s = t

/-- With no admitted gate on `R`, every chain of admitted moves preserves the mode. -/
theorem selector_eq_of_no_gate (A : ModeSystem S E M) {R : Set S} {admitted : Set (S → S)}
    (nogate : ∀ p ∈ admitted, ¬ A.IsGate R p) {s t : S}
    (h : Relation.ReflTransGen (Move R admitted) s t) : A.selector t = A.selector s := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
      obtain ⟨hb, p, hp, rfl⟩ := hbc
      have hkeep : A.selector (p _) = A.selector _ :=
        by_contra fun hne => nogate p hp ⟨_, hb, hne⟩
      rw [hkeep, ih]

/-- **(iii) A connected region stays in one mode iff no admitted perturbation is a gate on it.** -/
theorem one_mode_iff_no_gate (A : ModeSystem S E M) {R : Set S} {admitted : Set (S → S)}
    {s₀ : S} (closed : ∀ p ∈ admitted, ∀ s ∈ R, p s ∈ R)
    (connected : ∀ t ∈ R, Relation.ReflTransGen (Move R admitted) s₀ t) :
    (∀ t ∈ R, A.selector t = A.selector s₀) ↔ ∀ p ∈ admitted, ¬ A.IsGate R p :=
  ⟨fun hconst p hp ⟨s, hs, hne⟩ => hne ((hconst _ (closed p hp s hs)).trans (hconst s hs).symm),
    fun nogate t ht => A.selector_eq_of_no_gate nogate (connected t ht)⟩

/-- **(i) and (iii) together**: on a gate-free connected region, the system equals the base mode's
map. -/
theorem next_eq_of_no_gate (A : ModeSystem S E M) {R : Set S} {admitted : Set (S → S)}
    {s₀ : S} (connected : ∀ t ∈ R, Relation.ReflTransGen (Move R admitted) s₀ t)
    (nogate : ∀ p ∈ admitted, ¬ A.IsGate R p) {t : S} (ht : t ∈ R) (e : E) :
    A.next t e = A.step (A.selector s₀) t e :=
  A.next_eq_of_selector_const (fun u hu => A.selector_eq_of_no_gate nogate (connected u hu)) ht e

/-- **A gate's charge is a jump** (read at the realized state `z`): step difference splits into the
mode jump at `z` plus the ideal mode's own variation. -/
theorem next_sub [AddCommGroup S] (A : ModeSystem S E M) (i z : S) (e : E) :
    A.next z e - A.next i e =
      (A.step (A.selector z) z e - A.step (A.selector i) z e) +
        (A.step (A.selector i) z e - A.step (A.selector i) i e) :=
  (sub_add_sub_cancel _ _ _).symm

/-- **Off a gate there is no jump**: two states in one mode differ by that mode's map alone. -/
theorem next_sub_of_selector_eq [AddCommGroup S] (A : ModeSystem S E M) {i z : S}
    (h : A.selector z = A.selector i) (e : E) :
    A.next z e - A.next i e = A.step (A.selector i) z e - A.step (A.selector i) i e := by
  rw [A.next_sub, h, sub_self, zero_add]

/-- **The jump, read at the ideal state `i`**: step difference splits into the realized mode's
variation plus the mode jump at `i`. -/
theorem next_sub_ideal [AddCommGroup S] (A : ModeSystem S E M) (i z : S) (e : E) :
    A.next z e - A.next i e =
      (A.step (A.selector z) z e - A.step (A.selector z) i e) +
        (A.step (A.selector z) i e - A.step (A.selector i) i e) :=
  (sub_add_sub_cancel _ _ _).symm

/-- **Two-sided gate charge**: adding `next_sub` and `next_sub_ideal` groups twice the step
difference into the sum of both mode jumps plus the sum of both single-mode variations. -/
theorem two_nsmul_next_sub [AddCommGroup S] (A : ModeSystem S E M) (i z : S) (e : E) :
    2 • (A.next z e - A.next i e) =
      ((A.step (A.selector z) z e - A.step (A.selector i) z e) +
          (A.step (A.selector z) i e - A.step (A.selector i) i e)) +
        ((A.step (A.selector i) z e - A.step (A.selector i) i e) +
          (A.step (A.selector z) z e - A.step (A.selector z) i e)) :=
  calc 2 • (A.next z e - A.next i e)
      = (A.next z e - A.next i e) + (A.next z e - A.next i e) := two_nsmul _
    _ = ((A.step (A.selector z) z e - A.step (A.selector i) z e) +
          (A.step (A.selector i) z e - A.step (A.selector i) i e)) +
        ((A.step (A.selector z) i e - A.step (A.selector i) i e) +
          (A.step (A.selector z) z e - A.step (A.selector z) i e)) := by
        rw [add_comm (A.step (A.selector z) i e - A.step (A.selector i) i e)]
        exact congrArg₂ (· + ·) (A.next_sub i z e) (A.next_sub_ideal i z e)
    _ = _ := add_add_add_comm _ _ _ _

end ModeSystem

end VerificationKernel.Mechanics.Recovered

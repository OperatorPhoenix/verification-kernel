import VerificationKernel.Kernel.Algebra.Interaction
import VerificationKernel.Kernel.Composition.ParentRegions
import VerificationKernel.Kernel.Composition.SharedResponse

/-!
# Deadline

Bind the shared bus, load and private states to the complete deadline source, including distinguishing continuations.
-/

section

/-! DCELL-1 on its raw-zero, secondary-mode-zero invariant. Costs and loads
are real; native integer admission and actual PT realization are separate
source-binding obligations. The fine order is (bus, v, u), zero first. -/
namespace VerificationKernel.Mechanics.Recovered.DCELLParent
noncomputable section
open NormalizedSetDecision ScoreEnvelope
attribute [local instance] Classical.propDecidable

abbrev Q := Bool × Bool
abbrev Load := ℝ × ℝ
def bit (b : Bool) : ℝ := if b then 1 else 0
def mode (q : Q) : Fin 3 :=
  ⟨(if q.1 then 1 else 0) + (if q.2 then 1 else 0), by
    rcases q with ⟨a,b⟩; cases a <;> cases b <;> decide⟩
def bus (j : Fin 8) : Bool := decide (4 ≤ j.val)
def left (j : Fin 8) : Bool := decide (j.val % 2 = 1)
def right (j : Fin 8) : Bool := decide (2 ≤ j.val % 4)
def after (j : Fin 8) : Q := (left j,right j)
def consequence (j : Fin 8) : Bool × Fin 3 := (bus j,mode (after j))

def field (q : Q) (j : Fin 8) : ℝ :=
  bit q.1 + bit q.2 + 2*(1-bit q.1)*bit (left j) + 2*(1-bit q.2)*bit (right j) +
  (if left j = bus j then 0 else 2) + (if right j = bus j then 0 else 2) -
  (if left j = right j then 1 else 0)

def response (s : Fin 3) (k : Bool × Fin 3) : ℝ :=
  if k.2 = 0 then (s:ℝ) + 4*bit k.1 - 1 else
  if k.2 = 1 then (s:ℝ) + 4 - 2*(if s = 0 then 0 else 1) else
  7 - (s:ℝ) - 4*bit k.1

def witness (q : Q) (k : Bool × Fin 3) : Fin 8 :=
  if k.1 then
    if k.2 = 0 then 4 else if k.2 = 2 then 7 else if q.1 || !q.2 then 5 else 6
  else
    if k.2 = 0 then 0 else if k.2 = 2 then 3 else if q.1 || !q.2 then 1 else 2

theorem witness_law (q : Q) (k : Bool × Fin 3) :
    consequence (witness q k) = k ∧ field q (witness q k) = response (mode q) k := by
  rcases q with ⟨a,b⟩; rcases k with ⟨z,w⟩
  cases a <;> cases b <;> cases z <;> fin_cases w <;>
    norm_num [consequence,witness,field,response,mode,after,bus,left,right,bit,Fin.ext_iff]

theorem consequence_onto : Function.Surjective consequence := by
  intro k
  exact ⟨witness (false,false) k,(witness_law (false,false) k).1⟩

theorem response_lower (q : Q) (j : Fin 8) :
    response (mode q) (consequence j) ≤ field q j := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> fin_cases j <;>
    norm_num [response,mode,consequence,after,field,bus,left,right,bit,Fin.ext_iff]

theorem consequence_envelope (q : Q) (k : Bool × Fin 3) :
    envelope consequence consequence_onto (fun j => -field q j) k = -response (mode q) k := by
  apply envelope_eq
  · intro j hj
    have h := response_lower q j
    rw [hj] at h
    linarith
  · exact ⟨witness q k,(witness_law q k).1,by rw [(witness_law q k).2]⟩

def loadAt (l : Load) (z : Bool) : ℝ := if z then l.2 else l.1
def score (q : Q) (l : Load) (j : Fin 8) : ℝ := -(field q j + loadAt l (bus j))

theorem loaded_envelope (q : Q) (l : Load) (k : Bool × Fin 3) :
    envelope consequence consequence_onto (score q l) k =
      -(response (mode q) k + loadAt l k.1) := by
  have he : score q l = fun j => -field q j + (-loadAt l (consequence j).1) := by
    funext j
    dsimp [score,consequence]
    ring
  rw [he]
  have h := envelope_class_load consequence consequence_onto (fun j => -field q j)
    (fun k : Bool × Fin 3 => -loadAt l k.1) k
  rw [h,consequence_envelope]
  ring

def on (s : Fin 3) (l : Load) : Prop := l.2-l.1 < 2*(s:ℝ)-4
def chosen (q : Q) (l : Load) : Fin 8 :=
  if on (mode q) l then if mode q = 0 then 4 else 7 else 0
def parentBus (s : Fin 3) (l : Load) : Bool := decide (on s l)
def parentNext (s : Fin 3) (l : Load) : Fin 3 := if on s l ∧ s ≠ 0 then 2 else 0
def parentCost (s : Fin 3) (l : Load) : ℝ := min ((s:ℝ)-1+l.1) (3-(s:ℝ)+l.2)
def work (q : Q) (j : Fin 8) : ℕ :=
  (if q.1 = left j then 0 else 1) + (if q.2 = right j then 0 else 1)
def parentWork (s : Fin 3) (l : Load) : ℕ :=
  if on s l then if s = 0 then 0 else 2-s.val else s.val

/-- All rivals and the original order are retained, including the cold-state tie. -/
theorem selected_first (q : Q) (l : Load) : FirstMax (score q l) (chosen q l) := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [chosen,mode,on,Fin.ext_iff]
  all_goals split_ifs with h
  all_goals constructor
  all_goals first
    | (intro j; fin_cases j <;> norm_num [score,field,loadAt,bus,left,right,bit] <;> linarith)
    | (intro j hj; fin_cases j <;> norm_num [score,field,loadAt,bus,left,right,bit,Fin.lt_def] at * <;> linarith)

theorem selected_parent_envelope (q : Q) (l : Load) :
    EnvelopeFirst consequence consequence_onto (score q l) (consequence (chosen q l)) :=
  (envelope_first_iff consequence consequence_onto (score q l) _).2
    ⟨chosen q l,rfl,selected_first q l⟩

theorem bus_law (q : Q) (l : Load) : bus (chosen q l) = parentBus (mode q) l := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [chosen,parentBus,mode,on,Fin.ext_iff]
  all_goals split_ifs <;> norm_num [bus] <;> simp_all

theorem successor_law (q : Q) (l : Load) : mode (after (chosen q l)) = parentNext (mode q) l := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [chosen,parentNext,mode,on,Fin.ext_iff]
  all_goals split_ifs <;> norm_num [after,mode,left,right,Fin.ext_iff] at *

theorem work_law (q : Q) (l : Load) : work q (chosen q l) = parentWork (mode q) l := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [chosen,parentWork,mode,on,Fin.ext_iff]
  all_goals split_ifs <;> norm_num [work,left,right]

theorem cost_law (q : Q) (l : Load) :
    field q (chosen q l) + loadAt l (bus (chosen q l)) = parentCost (mode q) l := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [chosen,mode,on,parentCost,Fin.ext_iff]
  all_goals split_ifs with h
  all_goals norm_num [field,loadAt,bus,left,right,bit,min_def]
  all_goals intro h2; linarith

def source : Transducer Q Load (Bool × ℝ × ℕ) (Fin 3) where
  out q l := (bus (chosen q l),field q (chosen q l)+loadAt l (bus (chosen q l)),work q (chosen q l))
  step q l := after (chosen q l)
  obs := mode

def parent : Transducer (Fin 3) Load (Bool × ℝ × ℕ) (Fin 3) where
  out s l := (parentBus s l,parentCost s l,parentWork s l)
  step := parentNext
  obs := id

theorem complete_future (q : Q) (events : List Load) :
    source.fullTrace q events = parent.fullTrace (mode q) events := by
  have h := lockstep_trace source parent (fun _ => True) mode id id id
    (fun _ _ _ => True.intro)
    (fun q l _ => successor_law q l)
    (fun q l _ => by
      change (bus (chosen q l),field q (chosen q l)+loadAt l (bus (chosen q l)),work q (chosen q l)) = _
      rw [cost_law,work_law,bus_law]; rfl)
    (fun _ _ => rfl) q events True.intro
  simpa [Transducer.fullTrace,source,parent] using congrArg (fun t => (mode q,t)) h

theorem mixed_states_same_future (events : List Load) :
    source.fullTrace (true,false) events = source.fullTrace (false,true) events := by
  rw [complete_future,complete_future]
  rfl

theorem zero_absorbing (l : Load) : parentNext 0 l = 0 := by simp [parentNext]

/-- The real argmax relation includes a different successor at this internal tie. -/
theorem cold_internal_tie :
    field (false,false) 4 = field (false,false) 7 ∧
    consequence 4 ≠ consequence 7 := by
  norm_num [field,bit,bus,left,right,consequence,mode,after,Fin.ext_iff]

end
end VerificationKernel.Mechanics.Recovered.DCELLParent

end

section

/-! Present source-bus functions under a fixed common real load. The switches
are the two original preparation bits, anchored at 00. Original source choices,
ties and updates are unchanged. These are not installation or future dividends. -/
namespace VerificationKernel.Mechanics.Recovered.DPRLoading
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def read (q : DCELLParent.Q) (l : DCELLParent.Load) : Bool :=
  DCELLParent.bus (DCELLParent.chosen q l)

theorem read_true_iff (q : DCELLParent.Q) (l : DCELLParent.Load) :
    read q l = true ↔ l.2-l.1 < 2*(DCELLParent.mode q:ℝ)-4 := by
  rw [read,DCELLParent.bus_law]
  simp [DCELLParent.parentBus,DCELLParent.on]

theorem read_false_iff (q : DCELLParent.Q) (l : DCELLParent.Load) :
    read q l = false ↔ 2*(DCELLParent.mode q:ℝ)-4 ≤ l.2-l.1 := by
  rw [read,DCELLParent.bus_law]
  simp [DCELLParent.parentBus,DCELLParent.on,not_lt]

theorem read_one (l : DCELLParent.Load) (h : l.2-l.1 < -4) (q : DCELLParent.Q) :
    read q l = true := by
  apply (read_true_iff q l).2
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [DCELLParent.mode] <;> linarith

theorem read_or (l : DCELLParent.Load) (hlo : -4 ≤ l.2-l.1) (hhi : l.2-l.1 < -2)
    (q : DCELLParent.Q) : read q l = (q.1 || q.2) := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b
  all_goals first
    | (apply (read_true_iff _ _).2; norm_num [DCELLParent.mode]; linarith)
    | (apply (read_false_iff _ _).2; norm_num [DCELLParent.mode]; linarith)

theorem read_and (l : DCELLParent.Load) (hlo : -2 ≤ l.2-l.1) (hhi : l.2-l.1 < 0)
    (q : DCELLParent.Q) : read q l = (q.1 && q.2) := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b
  all_goals first
    | (apply (read_true_iff _ _).2; norm_num [DCELLParent.mode]; linarith)
    | (apply (read_false_iff _ _).2; norm_num [DCELLParent.mode]; linarith)

theorem read_zero (l : DCELLParent.Load) (h : 0 ≤ l.2-l.1) (q : DCELLParent.Q) :
    read q l = false := by
  apply (read_false_iff q l).2
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [DCELLParent.mode] <;> linarith

theorem uniform_one_iff (l : DCELLParent.Load) :
    (∀ q, read q l = true) ↔ l.2-l.1 < -4 := by
  constructor
  · intro h
    have h0 := (read_true_iff (false,false) l).1 (h (false,false))
    simpa [DCELLParent.mode] using h0
  · exact fun h q => read_one l h q

theorem uniform_or_iff (l : DCELLParent.Load) :
    (∀ q, read q l = (q.1 || q.2)) ↔ -4 ≤ l.2-l.1 ∧ l.2-l.1 < -2 := by
  constructor
  · intro h
    have h0 := (read_false_iff (false,false) l).1 (h (false,false))
    have h1 := (read_true_iff (true,false) l).1 (h (true,false))
    norm_num [DCELLParent.mode] at h0 h1
    constructor <;> linarith
  · exact fun h q => read_or l h.1 h.2 q

theorem uniform_and_iff (l : DCELLParent.Load) :
    (∀ q, read q l = (q.1 && q.2)) ↔ -2 ≤ l.2-l.1 ∧ l.2-l.1 < 0 := by
  constructor
  · intro h
    have h1 := (read_false_iff (true,false) l).1 (h (true,false))
    have h2 := (read_true_iff (true,true) l).1 (h (true,true))
    norm_num [DCELLParent.mode] at h1 h2
    constructor <;> linarith
  · exact fun h q => read_and l h.1 h.2 q

theorem uniform_zero_iff (l : DCELLParent.Load) :
    (∀ q, read q l = false) ↔ 0 ≤ l.2-l.1 := by
  constructor
  · intro h
    have h2 := (read_false_iff (true,true) l).1 (h (true,true))
    norm_num [DCELLParent.mode] at h2
    linarith
  · exact fun h q => read_zero l h q

theorem regime_cover (l : DCELLParent.Load) :
    l.2-l.1 < -4 ∨ (-4 ≤ l.2-l.1 ∧ l.2-l.1 < -2) ∨
      (-2 ≤ l.2-l.1 ∧ l.2-l.1 < 0) ∨ 0 ≤ l.2-l.1 := by
  rcases lt_or_ge (l.2-l.1) (-4) with h | h
  · exact Or.inl h
  · rcases lt_or_ge (l.2-l.1) (-2) with h2 | h2
    · exact Or.inr (Or.inl ⟨h,h2⟩)
    · rcases lt_or_ge (l.2-l.1) 0 with h3 | h3
      · exact Or.inr (Or.inr (Or.inl ⟨h2,h3⟩))
      · exact Or.inr (Or.inr (Or.inr h3))

def bind (T : Finset Bool) : DCELLParent.Q := (decide (false ∈ T),decide (true ∈ T))
def game (l : DCELLParent.Load) (T : Finset Bool) : ℝ := DCELLParent.bit (read (bind T) l)
def coefficients (l : DCELLParent.Load) : ℝ × ℝ × ℝ × ℝ :=
  (Deciding.interaction (game l) ∅,Deciding.interaction (game l) {false},
   Deciding.interaction (game l) {true},Deciding.interaction (game l) {false,true})

theorem pair_dividend (l : DCELLParent.Load) :
    Deciding.interaction (game l) {false,true} =
      game l {false,true}-game l {false}-game l {true}+game l ∅ := Deciding.interaction_pair (game l) (by decide)

theorem coefficients_eq (l : DCELLParent.Load) : coefficients l =
    (game l ∅,game l {false}-game l ∅,game l {true}-game l ∅,
      game l {false,true}-game l {false}-game l {true}+game l ∅) := by
  unfold coefficients
  rw [Deciding.interaction_singleton,Deciding.interaction_singleton,pair_dividend]
  simp [Deciding.interaction]

theorem coefficients_one (l : DCELLParent.Load) (h : l.2-l.1 < -4) :
    coefficients l = (1,0,0,0) := by
  rw [coefficients_eq]
  norm_num [game,read_one l h,DCELLParent.bit]

theorem coefficients_or (l : DCELLParent.Load) (hlo : -4 ≤ l.2-l.1) (hhi : l.2-l.1 < -2) :
    coefficients l = (0,1,1,-1) := by
  rw [coefficients_eq]
  norm_num [game,bind,read_or l hlo hhi,DCELLParent.bit]

theorem coefficients_and (l : DCELLParent.Load) (hlo : -2 ≤ l.2-l.1) (hhi : l.2-l.1 < 0) :
    coefficients l = (0,0,0,1) := by
  rw [coefficients_eq]
  norm_num [game,bind,read_and l hlo hhi,DCELLParent.bit]

theorem coefficients_zero (l : DCELLParent.Load) (h : 0 ≤ l.2-l.1) :
    coefficients l = (0,0,0,0) := by
  rw [coefficients_eq]
  norm_num [game,read_zero l h,DCELLParent.bit]

theorem source_interaction_expansion (l : DCELLParent.Load) (S : Finset Bool) :
    (∑ T ∈ S.powerset, Deciding.interaction (game l) T) = DCELLParent.bit (read (bind S) l) :=
  Deciding.sum_interaction (game l) S

theorem polynomial_read (l : DCELLParent.Load) (a b : Bool) :
    DCELLParent.bit (read (a,b) l) = (coefficients l).1 +
      (coefficients l).2.1*DCELLParent.bit a +
      (coefficients l).2.2.1*DCELLParent.bit b +
      (coefficients l).2.2.2*DCELLParent.bit a*DCELLParent.bit b := by
  rw [coefficients_eq]
  cases a <;> cases b
  all_goals simp [game,bind,DCELLParent.bit]
  all_goals ring

end
end VerificationKernel.Mechanics.Recovered.DPRLoading

end

section

/-! A finite product of the owned DCELL private carriers, with ONE shared bus.
The load is added once. This is a real mathematical assembly, not a new native
source-correspondence certificate. Private writers must be disjoint in a
realization. Original child priorities and zero-first bus priority are kept. -/
namespace VerificationKernel.Mechanics.Recovered.DPRSharedBus
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def profile (s : Fin 3) (z : Bool) : ℝ := if z then 3-(s:ℝ) else (s:ℝ)-1
def alive (s : Fin 3) : ℕ := if s = 0 then 0 else 1
def nextAt (s : Fin 3) (z : Bool) : Fin 3 := if z then if s = 0 then 0 else 2 else 0
def workAt (s : Fin 3) (z : Bool) : ℕ := if z then 2*alive s-s.val else s.val

/-- Fixed mathematical loads expose each owned conditional bus fiber. -/
def force (z : Bool) : DCELLParent.Load := if z then (0,-5) else (0,1)
def atChoice (q : DCELLParent.Q) (z : Bool) : Fin 8 := DCELLParent.chosen q (force z)

theorem force_bus (s : Fin 3) (z : Bool) : DCELLParent.parentBus s (force z) = z := by
  fin_cases s <;> cases z <;> norm_num [DCELLParent.parentBus,DCELLParent.on,force]

theorem force_cost (s : Fin 3) (z : Bool) :
    DCELLParent.parentCost s (force z) = profile s z + DCELLParent.loadAt (force z) z := by
  fin_cases s <;> cases z <;> norm_num [DCELLParent.parentCost,force,profile,DCELLParent.loadAt]

theorem force_next (s : Fin 3) (z : Bool) : DCELLParent.parentNext s (force z) = nextAt s z := by
  fin_cases s <;> cases z <;> norm_num [DCELLParent.parentNext,DCELLParent.on,force,nextAt,Fin.ext_iff]

theorem force_work (s : Fin 3) (z : Bool) : DCELLParent.parentWork s (force z) = workAt s z := by
  fin_cases s <;> cases z <;> norm_num [DCELLParent.parentWork,DCELLParent.on,force,workAt,alive,Fin.ext_iff]

theorem at_bus (q : DCELLParent.Q) (z : Bool) : DCELLParent.bus (atChoice q z) = z := by
  exact (DCELLParent.bus_law q (force z)).trans (force_bus (DCELLParent.mode q) z)

theorem at_cost (q : DCELLParent.Q) (z : Bool) : DCELLParent.field q (atChoice q z) = profile (DCELLParent.mode q) z := by
  have h := DCELLParent.cost_law q (force z)
  change DCELLParent.field q (atChoice q z) + DCELLParent.loadAt (force z) (DCELLParent.bus (atChoice q z)) = _ at h
  rw [at_bus,force_cost] at h
  linarith

theorem at_lower (q : DCELLParent.Q) (z : Bool) (j : Fin 8) (hj : DCELLParent.bus j = z) :
    profile (DCELLParent.mode q) z ≤ DCELLParent.field q j := by
  have h := (DCELLParent.selected_first q (force z)).1 j
  change -(DCELLParent.field q j + DCELLParent.loadAt (force z) (DCELLParent.bus j)) ≤
    -(DCELLParent.field q (atChoice q z) + DCELLParent.loadAt (force z) (DCELLParent.bus (atChoice q z))) at h
  rw [hj,at_bus,at_cost] at h
  linarith

theorem at_first (q : DCELLParent.Q) (z : Bool) (j : Fin 8) (hb : DCELLParent.bus j = z)
    (hj : j < atChoice q z) : DCELLParent.field q (atChoice q z) < DCELLParent.field q j := by
  have h := (DCELLParent.selected_first q (force z)).2 j hj
  change -(DCELLParent.field q j + DCELLParent.loadAt (force z) (DCELLParent.bus j)) <
    -(DCELLParent.field q (atChoice q z) + DCELLParent.loadAt (force z) (DCELLParent.bus (atChoice q z))) at h
  rw [hb,at_bus] at h
  linarith

theorem at_next (q : DCELLParent.Q) (z : Bool) : DCELLParent.mode (DCELLParent.after (atChoice q z)) = nextAt (DCELLParent.mode q) z :=
  (DCELLParent.successor_law q (force z)).trans (force_next (DCELLParent.mode q) z)

theorem at_work (q : DCELLParent.Q) (z : Bool) : DCELLParent.work q (atChoice q z) = workAt (DCELLParent.mode q) z :=
  (DCELLParent.work_law q (force z)).trans (force_work (DCELLParent.mode q) z)

theorem child_bounds (s : Fin 3) : alive s ≤ s.val ∧ s.val ≤ 2*alive s ∧ alive s ≤ 1 := by
  fin_cases s <;> norm_num [alive,Fin.ext_iff]

theorem child_next_value (s : Fin 3) (z : Bool) :
    (nextAt s z).val = if z then 2*alive s else 0 := by
  fin_cases s <;> cases z <;> norm_num [nextAt,alive,Fin.ext_iff]

theorem child_next_alive (s : Fin 3) (z : Bool) :
    alive (nextAt s z) = if z then alive s else 0 := by
  fin_cases s <;> cases z <;> norm_num [nextAt,alive,Fin.ext_iff]

theorem child_work_account (s : Fin 3) : workAt s true+s.val = 2*alive s := by
  fin_cases s <;> norm_num [workAt,alive,Fin.ext_iff]

abbrev Counts := ℕ × ℕ
def Valid (m : ℕ) (p : Counts) : Prop := p.2 ≤ p.1 ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ m
def total {I : Type*} [Fintype I] (s : I → Fin 3) : ℕ := ∑ i, (s i).val
def active {I : Type*} [Fintype I] (s : I → Fin 3) : ℕ := ∑ i, alive (s i)
def counts {I : Type*} [Fintype I] (s : I → Fin 3) : Counts := (total s,active s)
def aggregate (m : ℕ) (p : Counts) (z : Bool) : ℝ :=
  if z then 3*m-(p.1:ℝ) else (p.1:ℝ)-m
def nextCounts (p : Counts) (z : Bool) : Counts := if z then (2*p.2,p.2) else (0,0)
def workCounts (p : Counts) (z : Bool) : ℕ := if z then 2*p.2-p.1 else p.1
def modes {I : Type*} (q : I → DCELLParent.Q) : I → Fin 3 := fun i => DCELLParent.mode (q i)
def image {I : Type*} [Fintype I] (q : I → DCELLParent.Q) : Counts := counts (modes q)

variable {I : Type*} [Fintype I]

theorem counts_valid (s : I → Fin 3) : Valid (Fintype.card I) (counts s) := by
  have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (child_bounds (s i)).1)
  have h2 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (child_bounds (s i)).2.1)
  have h3 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (child_bounds (s i)).2.2)
  refine ⟨h1,?_,?_⟩
  · simpa [counts,total,active,Finset.mul_sum] using h2
  · simpa [counts,active] using h3

theorem next_valid (m : ℕ) (p : Counts) (z : Bool) (hp : Valid m p) : Valid m (nextCounts p z) := by
  cases z
  all_goals simp [nextCounts,Valid] at *
  all_goals omega

theorem profile_sum (s : I → Fin 3) (z : Bool) :
    (∑ i, profile (s i) z) = aggregate (Fintype.card I) (counts s) z := by
  cases z
  all_goals simp [profile,aggregate,counts,total,Finset.sum_sub_distrib,Nat.cast_sum]
  all_goals ring

theorem counts_next (s : I → Fin 3) (z : Bool) :
    counts (fun i => nextAt (s i) z) = nextCounts (counts s) z := by
  cases z <;> simp [counts,total,active,nextCounts,child_next_value,child_next_alive,Finset.mul_sum]

theorem work_sum (s : I → Fin 3) (z : Bool) :
    (∑ i, workAt (s i) z) = workCounts (counts s) z := by
  cases z
  · rfl
  · have h : (∑ i, workAt (s i) true)+total s = 2*active s := by
      calc
        _ = ∑ i, (workAt (s i) true+(s i).val) := (Finset.sum_add_distrib).symm
        _ = ∑ i, 2*alive (s i) := Finset.sum_congr rfl (fun i _ => child_work_account (s i))
        _ = _ := by simp [active,Finset.mul_sum]
    change (∑ i, workAt (s i) true) = 2*active s-total s
    omega

theorem joint_attains (q : I → DCELLParent.Q) (z : Bool) :
    (∑ i, DCELLParent.field (q i) (atChoice (q i) z)) = aggregate (Fintype.card I) (image q) z := by
  calc
    _ = ∑ i, profile (DCELLParent.mode (q i)) z := Finset.sum_congr rfl (fun i _ => at_cost (q i) z)
    _ = _ := profile_sum (modes q) z

theorem joint_lower (q : I → DCELLParent.Q) (z : Bool) (j : I → Fin 8)
    (hj : ∀ i, DCELLParent.bus (j i) = z) :
    aggregate (Fintype.card I) (image q) z ≤ ∑ i, DCELLParent.field (q i) (j i) := by
  change aggregate (Fintype.card I) (counts (modes q)) z ≤ _
  rw [← profile_sum (modes q) z]
  exact Finset.sum_le_sum (fun i _ => at_lower (q i) z (j i) (hj i))

def select (m : ℕ) (p : Counts) (l : DCELLParent.Load) : Bool :=
  LoadedResponse.choose (fun z => aggregate m p z+DCELLParent.loadAt l z)
/-- Reference selection retains the complete child fields; no parent summary is used. -/
def sourceSelect (q : I → DCELLParent.Q) (l : DCELLParent.Load) : Bool :=
  LoadedResponse.choose (fun z =>
    (∑ i, DCELLParent.field (q i) (atChoice (q i) z))+DCELLParent.loadAt l z)

theorem select_image (q : I → DCELLParent.Q) (l : DCELLParent.Load) :
    sourceSelect q l = select (Fintype.card I) (image q) l := by
  unfold sourceSelect select
  congr 1
  funext z
  rw [joint_attains]

def value (m : ℕ) (p : Counts) (l : DCELLParent.Load) : ℝ :=
  aggregate m p (select m p l)+DCELLParent.loadAt l (select m p l)

theorem select_iff (m : ℕ) (p : Counts) (l : DCELLParent.Load) :
    select m p l = true ↔ l.2-l.1 < 2*(p.1:ℝ)-4*m := by
  rw [select,LoadedResponse.choose_loaded_iff]
  dsimp [LoadedResponse.gap,aggregate,DCELLParent.loadAt]
  constructor <;> intro h <;> linarith

theorem select_tie (m : ℕ) (p : Counts) (l : DCELLParent.Load)
    (h : l.2-l.1 = 2*(p.1:ℝ)-4*m) : select m p l = false := by
  apply LoadedResponse.choose_loaded_tie
  dsimp [LoadedResponse.gap,aggregate,DCELLParent.loadAt]
  linarith

theorem selected_value (m : ℕ) (p : Counts) (l : DCELLParent.Load) :
    value m p l = min ((p.1:ℝ)-m+l.1) (3*m-(p.1:ℝ)+l.2) := by
  by_cases h : 3*(m:ℝ)-(p.1:ℝ)+l.2 < (p.1:ℝ)-m+l.1
  · simp [value,select,LoadedResponse.choose,aggregate,DCELLParent.loadAt,h,min_eq_right (le_of_lt h)]
  · simp [value,select,LoadedResponse.choose,aggregate,DCELLParent.loadAt,h,min_eq_left (le_of_not_gt h)]

theorem joint_selected_minimum (q : I → DCELLParent.Q) (l : DCELLParent.Load) (z : Bool) (j : I → Fin 8)
    (hj : ∀ i, DCELLParent.bus (j i) = z) :
    (∑ i, DCELLParent.field (q i) (atChoice (q i) (sourceSelect q l))) +
        DCELLParent.loadAt l (sourceSelect q l) ≤
      (∑ i, DCELLParent.field (q i) (j i)) + DCELLParent.loadAt l z := by
  rw [select_image,joint_attains]
  have hs := LoadedResponse.choose_minimizes
    (fun b => aggregate (Fintype.card I) (image q) b+DCELLParent.loadAt l b) z
  have hl := joint_lower q z j hj
  change aggregate (Fintype.card I) (image q) (select (Fintype.card I) (image q) l)+
    DCELLParent.loadAt l (select (Fintype.card I) (image q) l) ≤
      aggregate (Fintype.card I) (image q) z+DCELLParent.loadAt l z at hs
  linarith

def fine : Transducer (I → DCELLParent.Q) DCELLParent.Load (Bool × ℝ × ℕ) Counts where
  step q l i := DCELLParent.after (atChoice (q i) (sourceSelect q l))
  out q l := let z := sourceSelect q l
    (z,(∑ i, DCELLParent.field (q i) (atChoice (q i) z))+DCELLParent.loadAt l z,
       ∑ i, DCELLParent.work (q i) (atChoice (q i) z))
  obs := image

def parent (m : ℕ) : Transducer Counts DCELLParent.Load (Bool × ℝ × ℕ) Counts where
  step p l := nextCounts p (select m p l)
  out p l := (select m p l,value m p l,workCounts p (select m p l))
  obs := id

theorem step_image (q : I → DCELLParent.Q) (l : DCELLParent.Load) :
    image (fine.step q l) = (parent (Fintype.card I)).step (image q) l := by
  have h : modes (fine.step q l) =
      fun i => nextAt (modes q i) (sourceSelect q l) := by
    funext i
    exact at_next (q i) _
  change counts (modes (fine.step q l)) = _
  rw [h,counts_next,select_image]
  rfl

theorem output_image (q : I → DCELLParent.Q) (l : DCELLParent.Load) :
    fine.out q l = (parent (Fintype.card I)).out (image q) l := by
  have hw : (∑ i, DCELLParent.work (q i) (atChoice (q i) (sourceSelect q l))) =
      workCounts (image q) (sourceSelect q l) := by
    calc
      _ = ∑ i, workAt (DCELLParent.mode (q i)) (sourceSelect q l) :=
        Finset.sum_congr rfl (fun i _ => at_work (q i) _)
      _ = _ := work_sum (modes q) _
  change (_,(_)+_,_) = (_,_,_)
  rw [joint_attains,hw,select_image]
  rfl

theorem complete_future (q : I → DCELLParent.Q) (events : List DCELLParent.Load) :
    fine.fullTrace q events = (parent (Fintype.card I)).fullTrace (image q) events := by
  have h := lockstep_trace fine (parent (Fintype.card I)) (fun _ => True) image id id id
    (fun _ _ _ => True.intro) (fun q l _ => step_image q l)
    (fun q l _ => output_image q l) (fun _ _ => rfl) q events True.intro
  simpa [Transducer.fullTrace,fine,parent] using congrArg (fun t => (image q,t)) h

theorem equal_counts_futures (q r : I → DCELLParent.Q) (h : image q = image r) (events : List DCELLParent.Load) :
    fine.fullTrace q events = fine.fullTrace r events := by
  rw [complete_future,complete_future,h]

theorem counts_grouped (m n : ℕ) (p q : Counts) (z : Bool) :
    aggregate (m+n) (p.1+q.1,p.2+q.2) z = aggregate m p z+aggregate n q z := by
  cases z
  all_goals simp [aggregate,Nat.cast_add]
  all_goals ring

theorem next_grouped (p q : Counts) (z : Bool) :
    nextCounts (p.1+q.1,p.2+q.2) z =
      ((nextCounts p z).1+(nextCounts q z).1,(nextCounts p z).2+(nextCounts q z).2) := by
  cases z <;> simp [nextCounts,Nat.mul_add]

theorem work_grouped (m n : ℕ) (p q : Counts) (hp : Valid m p) (hq : Valid n q) (z : Bool) :
    workCounts (p.1+q.1,p.2+q.2) z = workCounts p z+workCounts q z := by
  cases z
  all_goals dsimp [workCounts]
  all_goals dsimp [Valid] at hp hq
  all_goals omega

end
end VerificationKernel.Mechanics.Recovered.DPRSharedBus

end

section

/-! A second role of the *same* published source. The inputs are the two
original primary preparation bits on the DCELL parent invariant. The low bit
is an observation of actual work; the carry is the actual selected bus.
The next preparation count is included so the current-value role cannot
silently acquire an independent reloading or private-identity guarantee. -/
namespace VerificationKernel.Mechanics.Exploration.DPRHalfAdder

open VerificationKernel.Mechanics.Recovered
open DCELLParent
noncomputable section

def sumBit (q : Q) : ℕ := if q.1 = q.2 then 0 else 1

theorem parity_all_loads (q : Q) (l : Load) :
    work q (chosen q l) % 2 = sumBit q := by
  rw [work_law]
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> unfold parentWork <;>
    split_ifs <;> norm_num [mode, sumBit] at *

def halfAdderAt (q : Q) (l : Load) : Prop :=
  bus (chosen q l) = (q.1 && q.2) ∧
  work q (chosen q l) = sumBit q ∧
  (mode (after (chosen q l))).val = 2 * (if q.1 && q.2 then 1 else 0)

theorem half_adder_iff (l : Load) :
    (∀ q, halfAdderAt q l) ↔ -2 ≤ l.2-l.1 ∧ l.2-l.1 < 0 := by
  constructor
  · exact fun h => (DPRLoading.uniform_and_iff l).1 (fun q => (h q).1)
  · rintro ⟨lo, hi⟩ q
    refine ⟨DPRLoading.read_and l lo hi q, ?_⟩
    rw [work_law, successor_law]
    rcases q with ⟨a,b⟩
    cases a <;> cases b <;>
      simp only [parentWork, parentNext, on] <;>
      split_ifs <;> norm_num [mode, sumBit] at * <;> linarith

theorem population_reconstructed (q : Q) (l : Load)
    (h : -2 ≤ l.2-l.1 ∧ l.2-l.1 < 0) :
    (mode q).val = work q (chosen q l) + 2 * (if bus (chosen q l) then 1 else 0) := by
  have ⟨hb,hw,_⟩ := (half_adder_iff l).2 h q
  rw [hb,hw]
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> decide

end
end VerificationKernel.Mechanics.Exploration.DPRHalfAdder

#print axioms VerificationKernel.Mechanics.Exploration.DPRHalfAdder.parity_all_loads
#print axioms VerificationKernel.Mechanics.Exploration.DPRHalfAdder.half_adder_iff
#print axioms VerificationKernel.Mechanics.Exploration.DPRHalfAdder.population_reconstructed

end

section

/-! Exact assembly witnesses and continuation consequences. No source is edited,
no new native execution is claimed, and no finite roster stands for a general
theorem. The negative factorization claims reuse the owned witness root. -/
namespace VerificationKernel.Mechanics.Recovered.DPRSharedBusConsequences
noncomputable section
open DPRSharedBus
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def segregated (i : Bool) : DCELLParent.Q := if i then (true,true) else (false,false)
def spread (_ : Bool) : DCELLParent.Q := (true,false)
def profileImage (q : Bool → DCELLParent.Q) : Bool → ℝ := aggregate 2 (image q)
def nextBus (q : Bool → DCELLParent.Q) : Bool :=
  (fine.out (fine.step q (0,-6)) (0,-2)).1

theorem segregated_counts : image segregated = (2,1) := by
  norm_num [image,counts,total,active,modes,segregated,DCELLParent.mode,alive,Fin.ext_iff]

theorem spread_counts : image spread = (2,2) := by
  norm_num [image,counts,total,active,modes,spread,DCELLParent.mode,alive,Fin.ext_iff]

theorem equal_total : total (modes segregated) = total (modes spread) := by
  change (image segregated).1 = (image spread).1
  rw [segregated_counts,spread_counts]

theorem equal_profile : profileImage segregated = profileImage spread := by
  funext z
  unfold profileImage
  rw [segregated_counts,spread_counts]
  rfl

theorem first_outputs :
    fine.out segregated (0,-6) = (true,(-2:ℝ),0) ∧
    fine.out spread (0,-6) = (true,(-2:ℝ),2) := by
  rw [output_image,output_image,segregated_counts,spread_counts]
  norm_num [parent,select,LoadedResponse.choose,aggregate,value,workCounts,DCELLParent.loadAt]

theorem different_successors :
    image (fine.step segregated (0,-6)) = (2,1) ∧
    image (fine.step spread (0,-6)) = (4,2) := by
  rw [step_image,step_image,segregated_counts,spread_counts]
  norm_num [parent,select,LoadedResponse.choose,aggregate,nextCounts,DCELLParent.loadAt]

theorem separating_continuation : nextBus segregated = false ∧ nextBus spread = true := by
  unfold nextBus
  rw [output_image,output_image,different_successors.1,different_successors.2]
  norm_num [parent,select,LoadedResponse.choose,aggregate,DCELLParent.loadAt]

theorem total_does_not_determine_work :
    ¬ ∃ G : ℕ → ℕ, ∀ q : Bool → DCELLParent.Q,
      (fine.out q (0,-6)).2.2 = G (total (modes q)) := by
  apply term_no_factor_of_witness (fun q : Bool → DCELLParent.Q => total (modes q))
    (fun q => (fine.out q (0,-6)).2.2) equal_total
  rw [first_outputs.1,first_outputs.2]
  decide

theorem profile_does_not_determine_future :
    ¬ ∃ G : (Bool → ℝ) → Bool, ∀ q : Bool → DCELLParent.Q, nextBus q = G (profileImage q) := by
  apply term_no_factor_of_witness profileImage nextBus equal_profile
  rw [separating_continuation.1,separating_continuation.2]
  decide

/-- The alternative uses a real attaining choice of the SAME original field. -/
theorem cold_tie_future :
    DCELLParent.field (false,false) 4 = DCELLParent.field (false,false) 7 ∧
    DCELLParent.bus 4 = DCELLParent.bus 7 ∧
    DCELLParent.parentBus (DCELLParent.mode (DCELLParent.after 4)) (0,-2) = false ∧
    DCELLParent.parentBus (DCELLParent.mode (DCELLParent.after 7)) (0,-2) = true := by
  refine ⟨DCELLParent.cold_internal_tie.1,?_,?_,?_⟩
  all_goals norm_num [DCELLParent.bus,DCELLParent.after,DCELLParent.mode,
    DCELLParent.left,DCELLParent.right,DCELLParent.parentBus,DCELLParent.on,Fin.ext_iff]

theorem cold_alternative_attains :
    DCELLParent.field (false,false) 7 = profile 0 true ∧
    atChoice (false,false) true = 4 := by
  have h := at_cost (false,false) true
  have ha : atChoice (false,false) true = 4 := by
    norm_num [atChoice,force,DCELLParent.chosen,DCELLParent.mode,DCELLParent.on,Fin.ext_iff]
  rw [ha,DCELLParent.cold_internal_tie.1] at h
  exact ⟨h,ha⟩

theorem holding_interval (l : DCELLParent.Load) (hlo : -4 ≤ l.2-l.1) (hhi : l.2-l.1 < 0) :
    DCELLParent.parentBus 0 l = false ∧ DCELLParent.parentNext 0 l = 0 ∧
    DCELLParent.parentBus 2 l = true ∧ DCELLParent.parentNext 2 l = 2 := by
  have h0 : ¬ DCELLParent.on 0 l := by norm_num [DCELLParent.on]; linarith
  have h2 : DCELLParent.on 2 l := by norm_num [DCELLParent.on]; linarith
  simp [DCELLParent.parentBus,DCELLParent.parentNext,h0,h2]

theorem mode_zero (q : DCELLParent.Q) (h : DCELLParent.mode q = 0) : q = (false,false) := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [DCELLParent.mode,Fin.ext_iff] at *

theorem cold_choice_fixed (z : Bool) : DCELLParent.after (atChoice (false,false) z) = (false,false) := by
  apply mode_zero
  rw [at_next]
  cases z <;> rfl

def cold {I : Type*} : I → DCELLParent.Q := fun _ => (false,false)

theorem cold_step {I : Type*} [Fintype I] (l : DCELLParent.Load) :
    fine.step (cold : I → DCELLParent.Q) l = cold := by
  funext i
  exact cold_choice_fixed _

theorem cold_word {I : Type*} [Fintype I] (events : List DCELLParent.Load) :
    fine.run (cold : I → DCELLParent.Q) events = cold := by
  induction events with
  | nil => rfl
  | cons l tail ih => rw [Transducer.run_cons,cold_step,ih]

/-- The load sequence need not be independent of state or earlier history. -/
theorem cold_feedback {I : Type*} [Fintype I]
    (q : ℕ → I → DCELLParent.Q) (loads : ℕ → DCELLParent.Load)
    (h0 : q 0 = cold) (hs : ∀ n, q (n+1) = fine.step (q n) (loads n)) :
    ∀ n, q n = cold := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hs,ih,cold_step]

def numberAt {I : Type*} [Fintype I] (s : I → Fin 3) (j : Fin 3) : ℕ :=
  ∑ i, if s i = j then 1 else 0

theorem child_occupancy (s : Fin 3) :
    (if s = 0 then 1 else 0)+alive s = 1 ∧
    (if s = 1 then 1 else 0)+s.val = 2*alive s ∧
    (if s = 2 then 1 else 0)+alive s = s.val := by
  fin_cases s <;> norm_num [alive,Fin.ext_iff]

theorem occupancy_counts {I : Type*} [Fintype I] (s : I → Fin 3) :
    numberAt s 0 = Fintype.card I-active s ∧
    numberAt s 1 = 2*active s-total s ∧ numberAt s 2 = total s-active s := by
  have h0 : numberAt s 0+active s = Fintype.card I := by
    calc
      _ = ∑ i, ((if s i = 0 then 1 else 0)+alive (s i)) := (Finset.sum_add_distrib).symm
      _ = ∑ _ : I, 1 := Finset.sum_congr rfl (fun i _ => (child_occupancy (s i)).1)
      _ = _ := by simp
  have h1 : numberAt s 1+total s = 2*active s := by
    calc
      _ = ∑ i, ((if s i = 1 then 1 else 0)+(s i).val) := (Finset.sum_add_distrib).symm
      _ = ∑ i, 2*alive (s i) := Finset.sum_congr rfl (fun i _ => (child_occupancy (s i)).2.1)
      _ = _ := by simp [active,Finset.mul_sum]
  have h2 : numberAt s 2+active s = total s := by
    calc
      _ = ∑ i, ((if s i = 2 then 1 else 0)+alive (s i)) := (Finset.sum_add_distrib).symm
      _ = ∑ i, (s i).val := Finset.sum_congr rfl (fun i _ => (child_occupancy (s i)).2.2)
      _ = _ := rfl
  omega

theorem on_work_counts_mixed {I : Type*} [Fintype I] (s : I → Fin 3) :
    (∑ i, workAt (s i) true) = numberAt s 1 := by
  rw [work_sum,(occupancy_counts s).2.1]
  rfl

theorem next_saturated (p : Counts) (z : Bool) :
    (nextCounts p z).1 = 2*(nextCounts p z).2 := by
  cases z <;> rfl

theorem source_arrival_saturated {I : Type*} [Fintype I]
    (q : I → DCELLParent.Q) (l : DCELLParent.Load) :
    (image (fine.step q l)).1 = 2*(image (fine.step q l)).2 := by
  rw [step_image]
  exact next_saturated _ _

end
end VerificationKernel.Mechanics.Recovered.DPRSharedBusConsequences

end

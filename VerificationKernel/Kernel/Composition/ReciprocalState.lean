import VerificationKernel.Kernel.Composition.SharedOrganization
import VerificationKernel.Kernel.Semantics.Simulation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Reciprocal State

Transport the reciprocal source field and its selected service transitions.
-/

section

/-! Original records are prepared jointly and kept in their absolute order.
This is an indexing application of R1/R3, not a new native softmax theorem.
Native preparation remains the same `make` at every occurrence. In particular
this does not authorize reusing old query-dependent numerical responses. -/
namespace VerificationKernel.Mechanics.Recovered.OriginalRecordContinuation

variable {Token Record Value : Type*}

def prepare (make : Nat → Token → Record) (tokens : List Token) : List Record :=
  tokens.mapIdx make

theorem selected_append (make : Nat → Token → Record) (tokens : List Token) (t : Token) :
    prepare make (tokens ++ [t]) = prepare make tokens ++ [make tokens.length t] := by
  simp [prepare, List.mapIdx_append]

theorem persistent_records (make : Nat → Token → Record) (tokens : List Token) (t : Token) :
    (prepare make (tokens ++ [t])).take tokens.length = prepare make tokens := by
  rw [selected_append]
  simpa [prepare] using List.take_left (prepare make tokens) [make tokens.length t]

theorem prepared_extent (make : Nat → Token → Record) (tokens : List Token) :
    (prepare make tokens).length = tokens.length := by
  simp [prepare]

theorem framed_extent (left right : Token) (originals history : List Token) :
    ([left] ++ originals ++ [right] ++ history).length = originals.length + history.length + 2 := by
  simp
  omega

theorem rebound_query (make : Nat → Token → Record) (tokens : List Token) (t : Token)
    (read : Record → Value) :
    (prepare make (tokens ++ [t])).getLast? = some (make tokens.length t) ∧
    ((prepare make (tokens ++ [t])).getLast?).map read = some (read (make tokens.length t)) := by
  simp [selected_append]

theorem active_append_budget (initial count limit : Nat) (h : initial + count ≤ limit) :
    count ≤ limit - initial := by omega

end VerificationKernel.Mechanics.Recovered.OriginalRecordContinuation

end

section

/-! Source-independent design laws for the learned-coupling and reciprocal-RDT
campaign. A caller must bind a rectangle to four attainable original states,
bind probe predictions to observable outcomes, and derive both induced-drift
inequalities from the actual joint transitions. -/
namespace VerificationKernel.Mechanics.Recovered.LearnedCouplingReciprocal

/-- Four contacts can disprove an entire class of additive explanations.
The four widths may differ and cover all errors in the stated comparison. -/
theorem rectangle_excludes_additive (read width : Bool → Bool → ℝ)
    (separated : width true true + width true false + width false true + width false false <
      |read true true - read true false - read false true + read false false|) :
    ¬ ∃ left right : Bool → ℝ, ∀ i j, |read i j - (left i + right j)| ≤ width i j := by
  rintro ⟨left, right, fits⟩
  have bound := DecidingComposition.four_corner_error_bound read
    (fun i j => left i+right j) width fits
  have zero : (left true+right true)-(left true+right false)-
      (left false+right true)+(left false+right false) = 0 := by ring
  rw [zero, sub_zero] at bound
  exact separated.not_ge bound

/-- On legal common experiments, a guaranteed binary diagnosis from a single
observable outcome exists exactly when some experiment's two nonempty outcome
sets are disjoint. For enclosure sets this concerns the enclosures themselves. -/
theorem decisive_probe_iff {Probe Obs : Type*} (legal : Probe → Prop)
    (left right : Probe → Set Obs) :
    (∃ p, legal p ∧ (left p).Nonempty ∧ (right p).Nonempty ∧
      ∃ label : Obs → Bool, (∀ o ∈ left p, label o = true) ∧
        (∀ o ∈ right p, label o = false)) ↔
    ∃ p, legal p ∧ (left p).Nonempty ∧ (right p).Nonempty ∧ Disjoint (left p) (right p) := by
  classical
  constructor
  · rintro ⟨p, hp, hl, hr, label, yes, no⟩
    refine ⟨p, hp, hl, hr, Set.disjoint_left.mpr ?_⟩
    intro o ho other
    have impossible : true = false := (yes o ho).symm.trans (no o other)
    cases impossible
  · rintro ⟨p, hp, hl, hr, separate⟩
    refine ⟨p, hp, hl, hr, (fun o => decide (o ∈ left p)), ?_, ?_⟩
    · intro o ho
      simp [ho]
    · intro o ho
      have outside : o ∉ left p := fun h => Set.disjoint_left.mp separate h ho
      simp [outside]

/-- Close two mutual overhead inequalities on the same prefix when the
product of their nonnegative gains is strictly below one. -/
theorem reciprocal_switch_bound (x y u v a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (contract : a*b < 1) (left : x ≤ u+a*y) (right : y ≤ v+b*x) :
    x ≤ (u+a*v)/(1-a*b) ∧ y ≤ (v+b*u)/(1-a*b) := by
  have denom : 0 < 1-a*b := sub_pos.mpr contract
  have hx : x ≤ u+a*(v+b*x) := by
    linarith only [left, mul_le_mul_of_nonneg_left right ha]
  have hy : y ≤ v+b*(u+a*y) := by
    linarith only [right, mul_le_mul_of_nonneg_left left hb]
  constructor
  · apply (le_div_iff₀ denom).mpr
    linarith only [hx]
  · apply (le_div_iff₀ denom).mpr
    linarith only [hy]

/-- Compose the owned actual-installation envelope with budgets for variation
induced by the other controller. Non-switch contributions must already be
included in the outside allowances or discharged by the source proof. -/
theorem actual_prefix_switch_bound
    (ix cx mx iy cy my : ℕ → ℕ) (ex ey : ℕ → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (contract : a*b < 1)
    (ix0 : ix 0 = 0) (mx0 : mx 0 = 0) (iy0 : iy 0 = 0) (my0 : my 0 = 0)
    (stepX : ∀ t, ix (t+1) + cx (t+1) + mx t ≤ ix t + cx t + mx (t+1))
    (stepY : ∀ t, iy (t+1) + cy (t+1) + my t ≤ iy t + cy t + my (t+1))
    (inducedX : ∀ n, (mx n : ℝ) ≤ ex n + a*(iy n : ℝ))
    (inducedY : ∀ n, (my n : ℝ) ≤ ey n + b*(ix n : ℝ)) (n : ℕ) :
    (ix n : ℝ) ≤ (((cx 0 : ℝ)+ex n) + a*((cy 0 : ℝ)+ey n))/(1-a*b) ∧
    (iy n : ℝ) ≤ (((cy 0 : ℝ)+ey n) + b*((cx 0 : ℝ)+ex n))/(1-a*b) := by
  have lx : (ix n : ℝ) ≤ (cx 0 : ℝ) + (mx n : ℝ) := by
    exact_mod_cast OrganizationChangeBudget.installation_envelope ix cx mx ix0 mx0 stepX n
  have ly : (iy n : ℝ) ≤ (cy 0 : ℝ) + (my n : ℝ) := by
    exact_mod_cast OrganizationChangeBudget.installation_envelope iy cy my iy0 my0 stepY n
  apply reciprocal_switch_bound _ _ _ _ a b ha hb contract
  · linarith only [lx, inducedX n]
  · linarith only [ly, inducedY n]

/-- At gain one the inequalities alone allow equal counters above any proposed
bound. This is a counterexample to the inference, not an operating cycle. -/
theorem unit_gain_allows_unbounded_counts (bound : ℕ) :
    ∃ x y : ℕ, bound < x ∧ bound < y ∧ x ≤ 0 + 1*y ∧ y ≤ 0 + 1*x := by
  exact ⟨bound+1, bound+1, Nat.lt_succ_self _, Nat.lt_succ_self _, by simp, by simp⟩

end VerificationKernel.Mechanics.Recovered.LearnedCouplingReciprocal

end

section

namespace VerificationKernel.Mechanics.Recovered.ReciprocalRecordField

def corner (pair : Fin 4 → Bool → Fin 150) (b : Fin 4 → Bool) := fun i => pair i (b i)

theorem ordinary_distinct (pair : Fin 4 → Bool → Fin 150)
    (apart : ∀ i j, i ≠ j → ∀ u v, pair i u ≠ pair j v) (b : Fin 4 → Bool) :
    Function.Injective (corner pair b) := by
  intro i j h
  by_contra ne
  exact apart i j ne (b i) (b j) h

theorem corners_injective (pair : Fin 4 → Bool → Fin 150)
    (different : ∀ i, Function.Injective (pair i)) : Function.Injective (corner pair) := by
  intro b c same
  funext i
  exact different i (congrFun same i)

theorem address_mosaic {I R Q K A : Type*} (record : I → Bool → R)
    (query : (I → R) → I → Q) (key : (I → R) → I → K) (dot : Q → K → A)
    (ql : ∀ (r s : I → R) i, r i = s i → query r i = query s i)
    (kl : ∀ (r s : I → R) i, r i = s i → key r i = key s i)
    (b : I → Bool) (i j : I) :
    dot (query (fun t => record t (b t)) i) (key (fun t => record t (b t)) j) =
    dot (query (fun t => record t (b i)) i) (key (fun t => record t (b j)) j) := by
  rw [ql _ (fun t => record t (b i)) i rfl, kl _ (fun t => record t (b j)) j rfl]

theorem complete_bank_consumer {I R Q K V A Y : Type*} (record : I → Bool → R)
    (query : (I → R) → I → Q) (key : (I → R) → I → K) (value : (I → R) → I → V)
    (dot : Q → K → A) (consumer : (I → I → A) → (I → V) → (I → R) → Y)
    (ql : ∀ (r s : I → R) i, r i = s i → query r i = query s i)
    (kl : ∀ (r s : I → R) i, r i = s i → key r i = key s i)
    (vl : ∀ (r s : I → R) i, r i = s i → value r i = value s i)
    (b : I → Bool) (r : I → R) (actual : r = fun t => record t (b t)) :
    consumer (fun i j => dot (query r i) (key r j)) (value r) r =
    consumer (fun i j => dot (query (fun t => record t (b i)) i)
      (key (fun t => record t (b j)) j)) (fun i => value (fun t => record t (b i)) i) r := by
  subst r
  congr 1
  · funext i j; exact address_mosaic record query key dot ql kl b i j
  · funext i; exact vl _ _ i rfl

theorem exchange (n z dn dz : ℝ) (hz : z ≠ 0) (hz' : z+dz ≠ 0) :
    (n+dn)/(z+dz) - n/z = (dn-dz*(n/z))/(z+dz) := by field_simp; ring

/-- The full pairwise interaction lies in the two single-displacement
directions with common coefficients shared by every content coordinate. -/
theorem mixed_direction (n z ni nj di dj : ℝ)
    (h0 : z ≠ 0) (hi : z+di ≠ 0) (hj : z+dj ≠ 0) (hij : z+di+dj ≠ 0) :
    (n+ni+nj)/(z+di+dj) - (n+ni)/(z+di) - (n+nj)/(z+dj) + n/z =
    -(dj*((n+ni)/(z+di)-n/z) + di*((n+nj)/(z+dj)-n/z))/(z+di+dj) := by
  field_simp
  ring

theorem actual_history_congruence {S T : Type*} (decision other : S → T)
    (step : S → T → S) (legal : S → Prop)
    (same : ∀ s, legal s → decision s = other s)
    (closed : ∀ s, legal s → legal (step s (decision s))) (s : S) (hs : legal s) (n : ℕ) :
    (fun s => step s (decision s))^[n] s = (fun s => step s (other s))^[n] s := DecisionPullback.iterate_image (fun x => step x (decision x)) (fun x => step x (other x))
    {x | legal x} id closed (fun x hx => congrArg (step x) (same x hx)) s hs n

theorem predicted_winner_excludes_rival {P Y : Type*} (legal : P → Prop)
    (p : P) (hp : legal p) (left right : P → Y) (observed : Y)
    (separate : left p ≠ right p) (matchLeft : observed = left p) :
    observed ≠ right p ∧ ∃ q, legal q ∧ left q ≠ right q :=
  ⟨matchLeft.symm ▸ separate, p, hp, separate⟩

end VerificationKernel.Mechanics.Recovered.ReciprocalRecordField

end

section

namespace VerificationKernel.Mechanics.Recovered.ReciprocalJointCells

def bit (b : Bool) : ℤ := if b then 1 else 0
def edit (a b : Bool) : ℤ := if a = b then 0 else 1
def dispatch (d g i : Bool) := 3*bit i - 6*bit i*bit g + edit d i
def supply (p j : Bool) (q r : ℤ) := bit j*(16*q-r) + 2*edit p j
def cost (d p g : Bool) (q r : ℤ) (i j : Bool) := dispatch d g i + supply p j q r
def feasible (d p i j : Bool) : Prop := i=d ∨ j=p
def priority (i j : Bool) : ℤ := 2*bit i+bit j
def cell (d p g : Bool) (q r : ℤ) (i j : Bool) : Prop :=
  feasible d p i j ∧ ∀ a b, feasible d p a b →
    cost d p g q r i j ≤ cost d p g q r a b ∧
    (cost d p g q r i j = cost d p g q r a b → priority i j ≤ priority a b)

theorem exact_native_scale (x y : ℤ) :
    ((x:ℝ)/16 ≤ (y:ℝ)/16) ↔ x ≤ y := by
  rw [div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<16)]
  exact_mod_cast Iff.rfl

theorem dispatch_strict (d g : Bool) : dispatch d g g < dispatch d g (!g) := by
  cases d <;> cases g <;> decide

theorem power_rise (q r : ℤ) : supply false true q r < supply false false q r ↔ 16*q+2<r := by
  simp [supply,bit,edit]; omega

theorem power_drop (q r : ℤ) : supply true false q r ≤ supply true true q r ↔ r≤16*q-2 := by
  simp [supply,bit,edit]; omega

theorem unique_choice (d p g i j a b : Bool) (q r : ℤ)
    (u : cell d p g q r i j) (v : cell d p g q r a b) : i=a ∧ j=b := by
  obtain ⟨uc,ut⟩:=u.2 a b v.1
  obtain ⟨vc,vt⟩:=v.2 i j u.1
  have eq:=le_antisymm uc vc
  have priorityEq:=le_antisymm (ut eq) (vt eq.symm)
  cases i <;> cases j <;> cases a <;> cases b <;> simp_all [priority,bit]

theorem shared_choice (d p g i j : Bool) (q r : ℤ)
    (fits : feasible d p i j) (dispatcher : i=g)
    (power : ∀ b, supply p j q r ≤ supply p b q r ∧
      (supply p j q r = supply p b q r → bit j ≤ bit b)) : cell d p g q r i j := by
  subst i
  refine ⟨fits, ?_⟩
  intro a b _
  obtain ⟨le,tie⟩:=power b
  by_cases h : a=g
  · subst a
    constructor
    · unfold cost; omega
    · unfold cost priority; intro H; have := tie (by omega); omega
  · have opposite : a = !g := by cases a <;> cases g <;> simp_all
    rw [opposite]
    have strict := dispatch_strict d g
    unfold cost
    constructor <;> omega

theorem power_low (q r : ℤ) (p : Bool) (enough : 16*q+2 < r) :
    ∀ b, supply p true q r ≤ supply p b q r ∧
      (supply p true q r = supply p b q r → bit true ≤ bit b) := by
  intro b; cases p <;> cases b <;> simp [supply,edit,bit] <;> omega

theorem power_high_hold (q r : ℤ) (enough : 16*q-2 < r) :
    ∀ b, supply true true q r ≤ supply true b q r ∧
      (supply true true q r = supply true b q r → bit true ≤ bit b) := by
  intro b; cases b <;> simp [supply,edit,bit] <;> omega

theorem power_high_release (q r : ℤ) (p : Bool) (low : r ≤ 16*q-2) :
    ∀ b, supply p false q r ≤ supply p b q r ∧
      (supply p false q r = supply p b q r → bit false ≤ bit b) := by
  intro b; cases p <;> cases b <;> simp [supply,edit,bit] <;> omega

end VerificationKernel.Mechanics.Recovered.ReciprocalJointCells

end

section

namespace VerificationKernel.Mechanics.Recovered.ReciprocalServiceOrbit
open ReciprocalJointCells

structure Control where
  d : Bool
  p : Bool
  q : ℤ
  deriving DecidableEq

abbrev Pair := Bool × Bool
def work (s : Control) (a : Pair) : ℤ :=
  if s.d = a.1 ∧ s.p = a.2 then (if s.d && s.p then 2 else 1) else 0
def advance (w : ℤ) (s : Control) (a : Pair) : Control :=
  ⟨a.1, a.2, if work s a = 0 then s.q else work s a * w⟩
def follows (w r : ℤ) (s : Control) : List Pair → Prop
  | [] => True
  | a :: rest => cell s.d s.p s.p s.q r a.1 a.2 ∧ follows w r (advance w s a) rest
def run (w : ℤ) (s : Control) : List Pair → Control
  | [] => s
  | a :: rest => run w (advance w s a) rest
def bill (w : ℤ) (s : Control) : List Pair → ℤ × ℤ
  | [] => (0,0)
  | a :: rest => let tail := bill w (advance w s a) rest
                 (work s a + tail.1, (if work s a = 0 then 1 else 0) + tail.2)

def up : List Pair := [(false,true),(true,true),(true,true)]
def down : List Pair := [(true,false),(false,false),(false,false)]
def high (w : ℤ) : Control := ⟨true,true,2*w⟩
def low (w : ℤ) : Control := ⟨false,false,w⟩
def origin : Control := ⟨false,false,0⟩

theorem rise (w q r : ℤ) (h : 16*q+2<r) :
    follows w r ⟨false,false,q⟩ up ∧ run w ⟨false,false,q⟩ up = high w := by
  constructor
  · change cell false false false q r false true ∧ cell false true true q r true true ∧
      cell true true true q r true true ∧ True
    exact ⟨shared_choice _ _ _ _ _ _ _ (Or.inl rfl) rfl (power_low _ _ _ h),
           shared_choice _ _ _ _ _ _ _ (Or.inr rfl) rfl (power_low _ _ _ h),
           shared_choice _ _ _ _ _ _ _ (Or.inl rfl) rfl (power_low _ _ _ h), trivial⟩
  · simp [run,advance,work,up,high]

theorem fall (w r : ℤ) (h : r≤16*(2*w)-2) :
    follows w r (high w) down ∧ run w (high w) down = low w := by
  constructor
  · change cell true true true (2*w) r true false ∧ cell true false false (2*w) r false false ∧
      cell false false false (2*w) r false false ∧ True
    exact ⟨shared_choice _ _ _ _ _ _ _ (Or.inl rfl) rfl (power_high_release _ _ _ h),
           shared_choice _ _ _ _ _ _ _ (Or.inr rfl) rfl (power_high_release _ _ _ h),
           shared_choice _ _ _ _ _ _ _ (Or.inl rfl) rfl (power_high_release _ _ _ h), trivial⟩
  · simp [run,advance,work,down,high,low]

theorem run_append (w : ℤ) (s : Control) (a b : List Pair) :
    run w s (a++b) = run w (run w s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons h t ih => exact ih (advance w s h)

theorem follows_append (w r : ℤ) (s : Control) (a b : List Pair) :
    follows w r s (a++b) ↔ follows w r s a ∧ follows w r (run w s a) b := by
  induction a generalizing s with
  | nil => simp [run,follows]
  | cons h t ih => simp only [List.cons_append, follows, run, ih, and_assoc]

theorem constructor_reaches (w r : ℤ) (funded : 2<r) :
    follows w r origin up ∧ run w origin up = high w :=
  rise w 0 r (by omega)

theorem settled (w r : ℤ) (above : 16*(2*w)-2 < r) :
    follows w r (high w) [(true,true)] ∧ run w (high w) [(true,true)] = high w ∧
      bill w (high w) [(true,true)] = (2,0) := by
  refine ⟨⟨shared_choice _ _ _ _ _ _ _ (Or.inl rfl) rfl (power_high_hold _ _ above),trivial⟩,?_,?_⟩
  · simp [high,run,advance,work]
  · simp [high,bill,work]

theorem recurrent (w r : ℤ) (riseAgain : 16*w+2 < r) (drop : r ≤ 16*(2*w)-2) :
    follows w r (high w) (down++up) ∧ run w (high w) (down++up) = high w ∧
      bill w (high w) (down++up) = (3,4) := by
  obtain ⟨a,b⟩:=fall w r drop
  obtain ⟨c,d⟩:=rise w w r riseAgain
  constructor
  · rw [follows_append,b]; exact ⟨a,c⟩
  constructor
  · rw [run_append,b]; exact d
  · simp [down,up,high,bill,advance,work]

def repeatWord (word : List Pair) : ℕ → List Pair
  | 0 => []
  | n+1 => word ++ repeatWord word n

theorem repeat_actual (w r : ℤ) (s : Control) (word : List Pair)
    (legal : follows w r s word) (returns : run w s word=s) (n : ℕ) :
    follows w r s (repeatWord word n) ∧ run w s (repeatWord word n)=s := by
  induction n with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    simp only [repeatWord,follows_append,run_append,returns]
    exact ⟨⟨legal,ih.1⟩,ih.2⟩

theorem boundary_tie (w : ℤ) :
    cost true true true (2*w) (32*w-2) true false =
      cost true true true (2*w) (32*w-2) true true ∧
      priority true false < priority true true := by
  constructor
  · simp [cost,dispatch,supply,bit,edit]; omega
  · decide

theorem queue_return (cursor : ℕ) : (cursor+4*3)%4=cursor%4 := by omega

theorem fair_period : ∀ (cursor client : Fin 4),
    ((List.range 12).filter (fun k => (cursor.val+k)%4 = client.val)).length = 3 := by decide

def energy (w : ℤ) (s : Control) : List Pair → ℤ
  | [] => 0
  | a :: rest => (if work s a = 0 then 1 else work s a*w) + energy w (advance w s a) rest

theorem settled_energy (w : ℤ) : energy w (high w) [(true,true)] = 2*w := by
  simp [energy,high,work]

theorem recurrent_energy (w : ℤ) : energy w (high w) (down++up) = 3*w+4 := by
  simp [energy,down,up,high,advance,work]; ring

end VerificationKernel.Mechanics.Recovered.ReciprocalServiceOrbit

end

section

namespace VerificationKernel.Mechanics.Recovered.ReciprocalRecovery
open ReciprocalJointCells

theorem joint_price_extent (d p g i j : Bool) (q r : ℤ)
    (hq : 0≤q) (hq' : q≤4) (hr : 0≤r) (hr' : r≤96) :
    -100 ≤ cost d p g q r i j ∧ cost d p g q r i j ≤ 72 := by
  cases d <;> cases p <;> cases g <;> cases i <;> cases j <;> simp [cost,dispatch,supply,edit,bit] <;> omega

theorem effect_change (old new : Bool) :
    bit old + bit new - 2*bit old*bit new = edit old new := by
  cases old <;> cases new <;> decide

theorem actual_work (d p i j : Bool) (h : feasible d p i j) :
    1 - edit d i - edit p j = if d=i ∧ p=j then 1 else 0 := by
  cases d <;> cases p <;> cases i <;> cases j <;> simp_all [feasible,edit]

theorem actual_bank_latch (p j : Bool) :
    (if p=j then p else j) = j := by split <;> simp_all

theorem actual_meter_latch (q measured : ℤ) (worked : Bool) :
    ((if worked then some measured else none).getD q) = (if worked then measured else q) := by
  cases worked <;> rfl

theorem protected_layout {I J V : Type*} (e : I ≃ J) (records : I → V) :
    OrganizationTransport.move e.symm (OrganizationTransport.move e records) = records :=
  OrganizationTransport.restore e records

/-- The physical world is an explicit argument. Equality of complete cell
relations determines the native first choice; the very same transaction then
controls observations, writes and feedback for every following original. -/
def machine {S E O P : Type*} (select : S → E → Bool×Bool)
    (commit : S → E → Bool×Bool → S) (emit : S → E → Bool×Bool → O)
    (view : S → P) : Transducer S E O P :=
  ⟨fun s e => commit s e (select s e), fun s e => emit s e (select s e), view⟩

theorem whole_trace {S E O P : Type*} (source read : S → E → Bool×Bool)
    (frame : S → E → Bool×Bool×Bool×ℤ×ℤ)
    (original : ∀ s e, let x := frame s e; let a := source s e
      cell x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 a.1 a.2)
    (recovered : ∀ s e, let x := frame s e; let a := read s e
      cell x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 a.1 a.2)
    (commit : S → E → Bool×Bool → S) (emit : S → E → Bool×Bool → O)
    (view : S → P) (s : S) (word : List E) :
    (machine source commit emit view).fullTrace s word =
      (machine read commit emit view).fullTrace s word := by
  have eq : source=read := by
    funext u e
    have h:=unique_choice _ _ _ _ _ _ _ _ _ (original u e) (recovered u e)
    exact Prod.ext h.1 h.2
  rw [eq]

/-- Unbounded counters lift a repeated control cycle by translation when the
decision and the original increments read only the future-sufficient image. -/
def ledgerStep {Q : Type*} (control : Q → Q) (amount : Q → ℕ) (s : Q×ℕ) : Q×ℕ :=
  (control s.1,s.2+amount s.1)

theorem translated_history {Q : Type*} (control : Q → Q) (amount : Q → ℕ)
    (q : Q) (a offset n : ℕ) :
    (ledgerStep control amount)^[n] (q,a+offset) =
      let endState := (ledgerStep control amount)^[n] (q,a)
      (endState.1,endState.2+offset) := by
  let shift (z : Q × ℕ) := (z.1, z.2 + offset)
  have commute : Function.Semiconj shift (ledgerStep control amount) (ledgerStep control amount) := by
    rintro ⟨x, k⟩
    simp only [shift, ledgerStep]
    exact Prod.ext rfl (Nat.add_right_comm k (amount x) offset)
  exact (commute.iterate_right n (q, a)).symm

end VerificationKernel.Mechanics.Recovered.ReciprocalRecovery

end

section

namespace VerificationKernel.Mechanics.Recovered.ReciprocalAdmission
open ReciprocalServiceOrbit ReciprocalJointCells

def safe (z : ℤ) := |z| ≤ 2^24
def admits (acc : ℤ) : List (ℤ×ℤ) → Prop
  | [] => safe acc
  | (w,x)::tail => safe acc ∧ safe (w*x) ∧ admits (acc+w*x) tail
def ordered (acc : ℤ) : List (ℤ×ℤ) → ℤ
  | [] => acc
  | (w,x)::tail => ordered (acc+w*x) tail
def stored (round : ℤ → ℤ) (acc : ℤ) : List (ℤ×ℤ) → ℤ
  | [] => acc
  | (w,x)::tail => stored round (round (acc+round (w*x))) tail

theorem first_safe (acc : ℤ) (terms : List (ℤ×ℤ)) (h : admits acc terms) : safe acc := by
  cases terms with
  | nil => exact h
  | cons z xs => exact h.1

theorem exact_ordered_contacts (round : ℤ → ℤ) (exact : ∀ z, safe z → round z=z)
    (acc : ℤ) (terms : List (ℤ×ℤ)) (safeTrace : admits acc terms) :
    stored round acc terms = ordered acc terms := by
  induction terms generalizing acc with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨w,x⟩
    obtain ⟨_,prod,rest⟩ := safeTrace
    simp only [stored,ordered,exact _ prod,exact _ (first_safe _ _ rest)]
    exact ih _ rest

theorem posted_settling (w posted claim : ℤ) (above : 32*w-2+claim < posted) :
    follows w (posted-claim) (high w) [(true,true)] ∧
    bill w (high w) [(true,true)] = (2,0) := by
  have h:=settled w (posted-claim) (by omega)
  exact ⟨h.1,h.2.2⟩

theorem posted_recurrence (w posted claim : ℤ)
    (enough : 16*w+2+claim < posted) (below : posted ≤ 32*w-2+claim) :
    follows w (posted-claim) (high w) (down++up) ∧
    run w (high w) (down++up)=high w ∧ bill w (high w) (down++up)=(3,4) :=
  recurrent w (posted-claim) (by omega) (by omega)

theorem posted_tie (w claim : ℤ) :
    cost true true true (2*w) ((32*w-2+claim)-claim) true false =
    cost true true true (2*w) ((32*w-2+claim)-claim) true true := by
  rw [add_sub_cancel_right]; exact (boundary_tie w).1

end VerificationKernel.Mechanics.Recovered.ReciprocalAdmission

end

import VerificationKernel.Kernel.Applications.Deadline
import VerificationKernel.Kernel.Composition.CausalWiring
import VerificationKernel.Kernel.Composition.JointRealization
import VerificationKernel.Kernel.Composition.ParentRegions

/-!
# Resource Construction

Bind the recovered resource law to the concrete two-station source, its native terminal and its admissible common price.
-/

section

/-! An inspection proof about which certified library interfaces can be promoted.
The state type can be an admitted original domain. The input type is a common
admitted challenge. A partial source needs its admission or refusal represented
before using this total transducer. Existence on unrealized summaries supplies
no source binding or source-computable implementation. -/
namespace VerificationKernel.Mechanics.Exploration.StockRefinement

open VerificationKernel.Mechanics.Recovered
open VerificationKernel.Mechanics.Recovered.ComponentWiring

variable {X K V I O : Type}

/-- A real pair an interface cannot distinguish although its consumer can. -/
def Gap (summary : X → K) (observe : X → O) (x y : X) : Prop :=
  summary x = summary y ∧ observe x ≠ observe y

theorem present_gap_product (s : X → K) (c : X → V) (o : X → O) (x y : X) :
    Gap (fun z => (s z, c z)) o x y ↔ Gap s o x y ∧ c x = c y := by
  simp only [Gap, Prod.mk.injEq]
  tauto

/-- At the same actual input, check both the returned output and the next
summary. A source may expose selection and emission as distinct output fields. -/
def StepGap (source : Proc X I O) (s : X → K) (x y : X) (i : I) : Prop :=
  Gap s (fun z => imagePair s (source z i)) x y

theorem step_gap_product (source : Proc X I O) (s : X → K) (c : X → V)
    (x y : X) (i : I) :
    StepGap source (fun z => (s z, c z)) x y i ↔
      c x = c y ∧ (StepGap source s x y i ∨
        (s x = s y ∧ c (source x i).2 ≠ c (source y i).2)) := by
  classical
  simp only [StepGap, Gap, imagePair, Ne, Prod.mk.injEq]
  tauto

/-- This is the owned fiber theorem applied to the complete one-step response
as a function of the challenge. Nonemptiness permits a total extension off-image. -/
theorem exists_realization_iff [Nonempty K] [Nonempty O]
    (source : Proc X I O) (s : X → K) :
    (∃ part : Proc K I O, Realizes source part s) ↔
      ∀ x y i, ¬ StepGap source s x y i := by
  classical
  change (∃ read : Proc K I O, ∀ x i, imagePair s (source x i) = read (s x) i) ↔ _
  rw [responses_factor_iff s (fun x i => imagePair s (source x i))]
  simp only [StepGap, Gap, not_and, not_not]
  exact ⟨fun h x y i hs => h x y hs i, fun h x y hs i => h x y i hs⟩

/-- Executable given a concrete writer for the new signal. -/
def extend (part : Proc K I O) (write : K × V → I → V) : Proc (K × V) I O :=
  fun q i =>
    let p := part q.1 i
    (p.1, (p.2, write q i))

theorem extend_realizes {source : Proc X I O} {part : Proc K I O} {s : X → K}
    (paid : Realizes source part s) (c : X → V) (write : K × V → I → V)
    (writer : ∀ x i, c (source x i).2 = write (s x, c x) i) :
    Realizes source (extend part write) (fun x => (s x, c x)) := by
  intro x i
  have out : (source x i).1 = (part (s x) i).1 :=
    congrArg (fun p : O × K => p.1) (paid x i)
  have next : s (source x i).2 = (part (s x) i).2 :=
    congrArg (fun p : O × K => p.2) (paid x i)
  change ((source x i).1, s (source x i).2, c (source x i).2) =
    ((part (s x) i).1, (part (s x) i).2, write (s x, c x) i)
  rw [out, next, writer x i]

/-- A closed parent leaves exactly the new writer's equation to discharge. -/
theorem extend_realizes_iff {source : Proc X I O} {part : Proc K I O} {s : X → K}
    (paid : Realizes source part s) (c : X → V) (write : K × V → I → V) :
    Realizes source (extend part write) (fun x => (s x,c x)) ↔
      ∀ x i, c (source x i).2 = write (s x,c x) i := by
  constructor
  · intro h x i
    exact congrArg (fun p : O × (K × V) => p.2.2) (h x i)
  · exact extend_realizes paid c write

/-- The new feature has a writer precisely when its next value agrees on every
attained enriched-state fiber, for each admitted input. This is R1 on the next feature. -/
theorem extension_exists_iff [Nonempty V]
    {source : Proc X I O} {part : Proc K I O} {s : X → K}
    (paid : Realizes source part s) (c : X → V) :
    (∃ write, Realizes source (extend part write) (fun x => (s x,c x))) ↔
      ∀ x y, s x = s y → c x = c y → ∀ i, c (source x i).2 = c (source y i).2 := by
  simp_rw [extend_realizes_iff paid c]
  rw [responses_factor_iff]
  simp only [Prod.mk.injEq, and_imp]

/-- Allowing any implementation on the richer state does not evade the writer condition. -/
theorem refinement_closed_iff [Nonempty V]
    {source : Proc X I O} {part : Proc K I O} {s : X → K}
    (paid : Realizes source part s) (c : X → V) :
    (∃ refined : Proc (K × V) I O, Realizes source refined (fun x => (s x,c x))) ↔
      ∀ x y, s x = s y → c x = c y → ∀ i, c (source x i).2 = c (source y i).2 := by
  constructor
  · rintro ⟨refined, h⟩ x y hs hc i
    have same := (h x i).trans (by simpa only [hs,hc] using (h y i).symm)
    exact congrArg (fun p : O × (K × V) => p.2.2) same
  · intro closed
    obtain ⟨write, h⟩ := (extension_exists_iff paid c).2 closed
    exact ⟨extend part write,h⟩

theorem extend_histories {source : Proc X I O} {part : Proc K I O} {s : X → K}
    (paid : Realizes source part s) (c : X → V) (write : K × V → I → V)
    (writer : ∀ x i, c (source x i).2 = write (s x, c x) i)
    (x : X) (inputs : List I) :
    ((transducer source).trace x inputs).map (fun p => (p.1, (s p.2, c p.2))) =
      (transducer (extend part write)).trace (s x, c x) inputs :=
  ComponentHierarchy.actual_histories
    (ComponentHierarchy.Builds.source (extend_realizes paid c write writer)) x inputs

/-- The first bit is public and persistent. Each tick copies a queued private
bit into the second bit. The first bit alone has a closed component; adding the
second bit without binding the queue does not give another closed component. -/
private def queue : Proc (Bool × Bool × Bool) Unit Bool :=
  fun x _ => (x.1, (x.1, x.2.2, x.2.2))

theorem queue_control :
    (∃ part : Proc Bool Unit Bool, Realizes queue part (fun x => x.1)) ∧
    ¬ ∃ part : Proc (Bool × Bool) Unit Bool,
        Realizes queue part (fun x => (x.1,x.2.1)) := by
  constructor
  · exact ⟨fun q _ => (q,q), fun _ _ => rfl⟩
  · intro h
    have paid : Realizes queue (fun q _ => (q,q)) (fun x => x.1) := fun _ _ => rfl
    have impossible := (refinement_closed_iff paid (fun x => x.2.1)).1 h
      (true,false,false) (true,false,true) rfl rfl ()
    cases impossible

/-- A stock component supplies a positive control for joint search. On the
existing DPR AND interval, neither one-bit projection can supply the current
bus decision everywhere, while one shared-parent law supplies all four states. -/
theorem dpr_needs_both (l : DCELLParent.Load) (lo : -2 ≤ l.2-l.1) (hi : l.2-l.1 < 0) :
    (∀ q, DPRLoading.read q l = (q.1 && q.2)) ∧
    (¬ ∃ g : Bool → Bool, ∀ q : DCELLParent.Q, DPRLoading.read q l = g q.1) ∧
    (¬ ∃ g : Bool → Bool, ∀ q : DCELLParent.Q, DPRLoading.read q l = g q.2) := by
  have hand := (DPRLoading.uniform_and_iff l).2 ⟨lo,hi⟩
  refine ⟨hand, ?_, ?_⟩
  · apply no_factor_of_witness Prod.fst (fun q => DPRLoading.read q l)
      (s := (true,false)) (t := (true,true)) rfl
    simp [hand]
  · apply no_factor_of_witness Prod.snd (fun q => DPRLoading.read q l)
      (s := (false,true)) (t := (true,true)) rfl
    simp [hand]

end VerificationKernel.Mechanics.Exploration.StockRefinement

#print axioms VerificationKernel.Mechanics.Exploration.StockRefinement.present_gap_product
#print axioms VerificationKernel.Mechanics.Exploration.StockRefinement.step_gap_product
#print axioms VerificationKernel.Mechanics.Exploration.StockRefinement.exists_realization_iff
#print axioms VerificationKernel.Mechanics.Exploration.StockRefinement.extend_realizes
#print axioms VerificationKernel.Mechanics.Exploration.StockRefinement.extend_histories
#print axioms VerificationKernel.Mechanics.Exploration.StockRefinement.queue_control
#print axioms VerificationKernel.Mechanics.Exploration.StockRefinement.dpr_needs_both

end

section

/-! Scalar-load discovery on a complete choice and its actual writer. The leaf's
source correspondence is a separate obligation. -/
namespace VerificationKernel.Mechanics.Recovered.DiscoveredJointAssembly

open ComponentWiring

/-- Each rival difference interpolates on an interval; strictness at interior
points needs at least one strict endpoint. Point ties are separate cells. -/
theorem affine_cell (a b x y t : ℝ) (ht : 0 < t) (hu : t < 1)
    (hx : 0 ≤ a+b*x) (hy : 0 ≤ a+b*y) :
    0 ≤ a+b*((1-t)*x+t*y) ∧
      (0 < a+b*((1-t)*x+t*y) ↔ 0 < a+b*x ∨ 0 < a+b*y) := by
  have he : a+b*((1-t)*x+t*y) = (1-t)*(a+b*x)+t*(a+b*y) := by ring
  rw [he]
  have h1 : 0 < 1-t := by linarith
  constructor
  · positivity
  · constructor
    · contrapose!
      intro h
      have e1 : a+b*x=0 := le_antisymm h.1 hx
      have e2 : a+b*y=0 := le_antisymm h.2 hy
      simp [e1,e2]
    · rintro (h|h) <;> positivity

/-- The actual split between two observation ports can vary with the original.
Restoring their common origin gives the same delivered quantity for any split. -/
theorem reunited (g split : ℤ) : (g - max 0 (g-split)) + max 0 (g-split) = g := by omega

/-- A pair of learned rectified currents collectively implements bounded service. -/
theorem two_ridges (n c : ℤ) (hn : 0 ≤ n) :
    max 0 c - max 0 (c-n) = min n (max 0 c) := by omega

theorem bounded_service (n c k : ℤ) (hn : 0 ≤ n) (hk : 0 ≤ k) (hc : c ≤ k) :
    max 0 c - max 0 (c-n) = min (min k n) (max 0 c) := by
  rw [two_ridges n c hn]
  omega

theorem stock_balance (n g k : ℤ) :
    g + (n - max 0 (n-k) - g) + max 0 (n-k) = n := by omega

theorem heat_write (g : ℤ) :
    max 0 (g-1) - max 0 (g-2) = (if 2 ≤ g then 1 else 0) := by split <;> omega

theorem no_double_spend (budget first second : ℤ) (hs : second ≤ budget-first) :
    first+second ≤ budget := by omega

/-- The second station's service on cold one-unit deposits, with the first
station paid before it. The switches are the original deposits. -/
noncomputable def rightService (capacity : ℕ) (deposits : Finset Bool) : ℝ :=
  (min (if true ∈ deposits then 1 else 0)
      (capacity - min capacity (if false ∈ deposits then 1 else 0)) : ℕ)

theorem shared_capacity_dividends :
    Deciding.interaction (rightService 1) {false,true} = -1 ∧
    Deciding.interaction (rightService 2) {false,true} = 0 := by
  rw [Deciding.interaction_pair (rightService 1) (by decide : false ≠ true),
    Deciding.interaction_pair (rightService 2) (by decide : false ≠ true)]
  norm_num [rightService]

/-- Changing capacity from one to two changes the joint deposit dependency by one.
This is the third finite difference on the same eight original assignments. -/
theorem shared_capacity_context_interaction :
    Deciding.interaction (fun U => rightService 2 U-rightService 1 U) {false,true} = 1 := by
  rw [DecidingComposition.interaction_sub, shared_capacity_dividends.1,
    shared_capacity_dividends.2]
  norm_num

/-- P0 exact finite contacts give zero width in the owned ordered all-rival
replacement theorem, with strictness precisely against earlier rivals. -/
theorem native_zero_width (f g : ℕ → ℝ) (eligible : ℕ → Prop) (n a : ℕ)
    (original : ComponentChoiceFold.Prefix f eligible n (some a))
    (ha : g a = f a) (hc : ∀ b<n, eligible b → g b = f b)
    (early : ∀ b<n, eligible b → b<a → f a < f b)
    (late : ∀ b<n, eligible b → a≤b → f a ≤ f b) :
    ComponentChoiceFold.Prefix g eligible n (some a) := by
  apply ComponentRealization.bounded_ordered_replacement f g (fun _ => 0) eligible n a original
  · intro b hb he
    simp [ha,hc b hb he]
  · intro b hb he hba
    exact sub_pos.mpr (early b hb he hba)
  · intro b hb he hab
    exact sub_nonneg.mpr (late b hb he hab)

/-- A successful match must preserve native emitted observations and the actual
projected successor, using the same binding on both sides of the step. -/
theorem joint_leaf {Q S I O : Type} (f : Proc Q I O) (g : Proc S I O) (p : Q → S)
    (ho : ∀ q i, (f q i).1 = (g (p q) i).1)
    (hw : ∀ q i, p (f q i).2 = (g (p q) i).2) :
    ComponentHierarchy.Builds p f g :=
  .source (fun q i => Prod.ext (ho q i) (hw q i))

/-- The second invocation receives the *same original* and the first invocation's
actual return. Both stations commit their own complete successor. -/
def coupled {Q E I O : Type} (f : Proc Q I O) (first : E → I)
    (rebind : E → O → I) : Proc (Q × Q) E (O × O) := fun q e =>
  let l := f q.1 (first e)
  let r := f q.2 (rebind e l.1)
  ((l.1,r.1),(l.2,r.2))

theorem actual_shared_wire {Q S E I O : Type} {f : Proc Q I O} {g : Proc S I O}
    {p : Q → S} (h : Realizes f g p) (first : E → I) (rebind : E → O → I) :
    Realizes (coupled f first rebind) (coupled g first rebind) (Prod.map p p) := by
  intro q e
  have l := h q.1 (first e)
  have lo := congrArg Prod.fst l
  have ls := congrArg Prod.snd l
  dsimp [imagePair] at lo ls
  have r := h q.2 (rebind e (f q.1 (first e)).1)
  have ro := congrArg Prod.fst r
  have rs := congrArg Prod.snd r
  dsimp [imagePair] at ro rs
  simp only [lo] at ro rs
  simp [imagePair,coupled,lo,ls,ro,rs]

theorem wired_history {Q S I O : Type} {f : Proc Q I O} {g : Proc S I O} {p : Q → S}
    (t : ComponentHierarchy.Builds p f g) (q : Q) (w : List I) :
    ((transducer f).trace q w).map (fun v => (v.1,p v.2)) =
      (transducer g).trace (p q) w := ComponentHierarchy.actual_histories t q w

end VerificationKernel.Mechanics.Recovered.DiscoveredJointAssembly

end

section

/-! Extracted straight-line numeric source SHA256 b1ce7d346b4e18e10c82e24dc38fa4ec0ae595df344a2744fc3ee2cbc93aa981. -/
namespace VerificationKernel.Mechanics.Recovered.DiscoveryAssemblySpecimen
open DiscoveredJointAssembly
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
abbrev Input := Nat → ℤ
def w0 (q : Input) : ℤ := q 0
def w1 (q : Input) : ℤ := q 1
def w2 (q : Input) : ℤ := q 2
def w3 (q : Input) : ℤ := q 3
def w4 (q : Input) : ℤ := q 4
def w5 (q : Input) : ℤ := 0 + (1 : ℤ) * (w1 q) + (1 : ℤ) * (w3 q)
def w6 (q : Input) : ℤ := -4 + (1 : ℤ) * (w5 q)
def w7 (q : Input) : ℤ := max 0 (w6 q)
def w8 (q : Input) : ℤ := 1 + (-1 : ℤ) * (w2 q)
def w9 (q : Input) : ℤ := 0 + (1 : ℤ) * (w3 q) + (-1 : ℤ) * (w1 q) + (1 : ℤ) * (w4 q)
def w10 (q : Input) : ℤ := 0 + (-2 : ℤ) * (w0 q) + (1 : ℤ) * (w4 q)
def w11 (q : Input) : ℤ := max 0 (w10 q)
def w12 (q : Input) : ℤ := 0 + (-1 : ℤ) * (w1 q) + (-2 : ℤ) * (w0 q) + (-1 : ℤ) * (w3 q) + (1 : ℤ) * (w4 q)
def w13 (q : Input) : ℤ := max 0 (w12 q)
def w14 (q : Input) : ℤ := 0 + (1 : ℤ) * (w11 q) + (-1 : ℤ) * (w13 q)
def w15 (q : Input) : ℤ := 0 + (1 : ℤ) * (w5 q) + (-1 : ℤ) * (w7 q) + (-1 : ℤ) * (w14 q)
def w16 (q : Input) : ℤ := -1 + (1 : ℤ) * (w14 q)
def w17 (q : Input) : ℤ := max 0 (w16 q)
def w18 (q : Input) : ℤ := 0 + (1 : ℤ) * (w14 q) + (-1 : ℤ) * (w17 q)
def w19 (q : Input) : ℤ := -2 + (1 : ℤ) * (w14 q)
def w20 (q : Input) : ℤ := max 0 (w19 q)
def w21 (q : Input) : ℤ := 0 + (1 : ℤ) * (w17 q) + (-1 : ℤ) * (w20 q)
def w22 (q : Input) : ℤ := 0 + (1 : ℤ) * (w4 q) + (-1 : ℤ) * (w14 q)
def w23 (q : Input) : ℤ := 0 + (1 : ℤ) * (w3 q) + (1 : ℤ) * (w2 q)
def w24 (q : Input) : ℤ := 2 + (1 : ℤ) * (w9 q) + (1 : ℤ) * (w2 q) + (1 : ℤ) * (w0 q)
def w25 (q : Input) : ℤ := 3 + (1 : ℤ) * (w9 q) + (1 : ℤ) * (w3 q) + (1 : ℤ) * (w0 q)
def w26 (q : Input) : ℤ := 0
def w27 (q : Input) : ℤ := -1 + (-2 : ℤ) * (w0 q) + (1 : ℤ) * (w4 q)
def w28 (q : Input) : ℤ := max 0 (w27 q)
def w29 (q : Input) : ℤ := -1 + (-1 : ℤ) * (w1 q) + (-2 : ℤ) * (w0 q) + (-1 : ℤ) * (w3 q) + (1 : ℤ) * (w4 q)
def w30 (q : Input) : ℤ := max 0 (w29 q)
def w31 (q : Input) : ℤ := 0 + (1 : ℤ) * (w28 q) + (-1 : ℤ) * (w30 q)
def w32 (q : Input) : ℤ := 0 + (1 : ℤ) * (w5 q) + (-1 : ℤ) * (w7 q) + (-1 : ℤ) * (w31 q)
def w33 (q : Input) : ℤ := -1 + (1 : ℤ) * (w31 q)
def w34 (q : Input) : ℤ := max 0 (w33 q)
def w35 (q : Input) : ℤ := 0 + (1 : ℤ) * (w31 q) + (-1 : ℤ) * (w34 q)
def w36 (q : Input) : ℤ := -2 + (1 : ℤ) * (w31 q)
def w37 (q : Input) : ℤ := max 0 (w36 q)
def w38 (q : Input) : ℤ := 0 + (1 : ℤ) * (w34 q) + (-1 : ℤ) * (w37 q)
def w39 (q : Input) : ℤ := 0 + (1 : ℤ) * (w4 q) + (-1 : ℤ) * (w31 q)
def w40 (q : Input) : ℤ := 1
def w41 (q : Input) : ℤ := 1 + (-2 : ℤ) * (w0 q) + (1 : ℤ) * (w4 q)
def w42 (q : Input) : ℤ := max 0 (w41 q)
def w43 (q : Input) : ℤ := 1 + (-1 : ℤ) * (w1 q) + (-2 : ℤ) * (w0 q) + (-1 : ℤ) * (w3 q) + (1 : ℤ) * (w4 q)
def w44 (q : Input) : ℤ := max 0 (w43 q)
def w45 (q : Input) : ℤ := 0 + (1 : ℤ) * (w42 q) + (-1 : ℤ) * (w44 q)
def w46 (q : Input) : ℤ := 0 + (1 : ℤ) * (w5 q) + (-1 : ℤ) * (w7 q) + (-1 : ℤ) * (w45 q)
def w47 (q : Input) : ℤ := -1 + (1 : ℤ) * (w45 q)
def w48 (q : Input) : ℤ := max 0 (w47 q)
def w49 (q : Input) : ℤ := 0 + (1 : ℤ) * (w45 q) + (-1 : ℤ) * (w48 q)
def w50 (q : Input) : ℤ := -2 + (1 : ℤ) * (w45 q)
def w51 (q : Input) : ℤ := max 0 (w50 q)
def w52 (q : Input) : ℤ := 0 + (1 : ℤ) * (w48 q) + (-1 : ℤ) * (w51 q)
def w53 (q : Input) : ℤ := 0 + (1 : ℤ) * (w4 q) + (-1 : ℤ) * (w45 q)
def w54 (q : Input) : ℤ := -1
theorem actual_row (q : Input) :
    (w17 q + w18 q) = ((-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) ∧
    (w15 q) = ((1 : ℤ) * (q 1) + (1 : ℤ) * (q 3) + (-1 : ℤ) * (max 0 ((-4 : ℤ) * 1 + (1 : ℤ) * (q 1) + (1 : ℤ) * (q 3))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) ∧
    (w7 q) = ((1 : ℤ) * (max 0 ((-4 : ℤ) * 1 + (1 : ℤ) * (q 1) + (1 : ℤ) * (q 3)))) ∧
    (w15 q) = ((1 : ℤ) * (q 1) + (1 : ℤ) * (q 3) + (-1 : ℤ) * (max 0 ((-4 : ℤ) * 1 + (1 : ℤ) * (q 1) + (1 : ℤ) * (q 3))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) ∧
    (w21 q) = ((-1 : ℤ) * (max 0 ((-2 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4))))) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))))) := by
  have v0 : w0 q = ((1 : ℤ) * (q 0)) := by simp only [w0] <;> ring
  have v1 : w1 q = ((1 : ℤ) * (q 1)) := by simp only [w1] <;> ring
  have v2 : w2 q = ((1 : ℤ) * (q 2)) := by simp only [w2] <;> ring
  have v3 : w3 q = ((1 : ℤ) * (q 3)) := by simp only [w3] <;> ring
  have v4 : w4 q = ((1 : ℤ) * (q 4)) := by simp only [w4] <;> ring
  have v5 : w5 q = ((1 : ℤ) * (q 1) + (1 : ℤ) * (q 3)) := by simp only [w5, v1, v3] <;> ring
  have v6 : w6 q = ((-4 : ℤ) * 1 + (1 : ℤ) * (q 1) + (1 : ℤ) * (q 3)) := by simp only [w6, v5] <;> ring
  have v7 : w7 q = ((1 : ℤ) * (max 0 ((-4 : ℤ) * 1 + (1 : ℤ) * (q 1) + (1 : ℤ) * (q 3)))) := by simp only [w7, v6] <;> ring
  have v8 : w8 q = ((1 : ℤ) * 1 + (-1 : ℤ) * (q 2)) := by simp only [w8, v2] <;> ring
  have v9 : w9 q = ((-1 : ℤ) * (q 1) + (1 : ℤ) * (q 3) + (1 : ℤ) * (q 4)) := by simp only [w9, v3, v1, v4] <;> ring
  have v10 : w10 q = ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)) := by simp only [w10, v0, v4] <;> ring
  have v11 : w11 q = ((1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w11, v10] <;> ring
  have v12 : w12 q = ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4)) := by simp only [w12, v1, v0, v3, v4] <;> ring
  have v13 : w13 q = ((1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4)))) := by simp only [w13, v12] <;> ring
  have v14 : w14 q = ((-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w14, v11, v13] <;> ring
  have v15 : w15 q = ((1 : ℤ) * (q 1) + (1 : ℤ) * (q 3) + (-1 : ℤ) * (max 0 ((-4 : ℤ) * 1 + (1 : ℤ) * (q 1) + (1 : ℤ) * (q 3))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w15, v5, v7, v14] <;> ring
  have v16 : w16 q = ((-1 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w16, v14] <;> ring
  have v17 : w17 q = ((1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))))) := by simp only [w17, v16] <;> ring
  have v18 : w18 q = ((-1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4))))) + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w18, v14, v17] <;> ring
  have v19 : w19 q = ((-2 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w19, v14] <;> ring
  have v20 : w20 q = ((1 : ℤ) * (max 0 ((-2 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))))) := by simp only [w20, v19] <;> ring
  have v21 : w21 q = ((-1 : ℤ) * (max 0 ((-2 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4))))) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))))) := by simp only [w21, v17, v20] <;> ring
  have v22 : w22 q = ((1 : ℤ) * (q 4) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w22, v4, v14] <;> ring
  have v23 : w23 q = ((1 : ℤ) * (q 2) + (1 : ℤ) * (q 3)) := by simp only [w23, v3, v2] <;> ring
  have v24 : w24 q = ((2 : ℤ) * 1 + (1 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (1 : ℤ) * (q 2) + (1 : ℤ) * (q 3) + (1 : ℤ) * (q 4)) := by simp only [w24, v9, v2, v0] <;> ring
  have v25 : w25 q = ((3 : ℤ) * 1 + (1 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (2 : ℤ) * (q 3) + (1 : ℤ) * (q 4)) := by simp only [w25, v9, v3, v0] <;> ring
  have v26 : w26 q = (0) := by norm_num [w26]
  have v27 : w27 q = ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)) := by simp only [w27, v0, v4] <;> ring
  have v28 : w28 q = ((1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w28, v27] <;> ring
  have v29 : w29 q = ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4)) := by simp only [w29, v1, v0, v3, v4] <;> ring
  have v30 : w30 q = ((1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4)))) := by simp only [w30, v29] <;> ring
  have v31 : w31 q = ((-1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w31, v28, v30] <;> ring
  have v32 : w32 q = ((1 : ℤ) * (q 1) + (1 : ℤ) * (q 3) + (-1 : ℤ) * (max 0 ((-4 : ℤ) * 1 + (1 : ℤ) * (q 1) + (1 : ℤ) * (q 3))) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (-1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w32, v5, v7, v31] <;> ring
  have v33 : w33 q = ((-1 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w33, v31] <;> ring
  have v34 : w34 q = ((1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))))) := by simp only [w34, v33] <;> ring
  have v35 : w35 q = ((-1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4))) + (-1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))))) := by simp only [w35, v31, v34] <;> ring
  have v36 : w36 q = ((-2 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w36, v31] <;> ring
  have v37 : w37 q = ((1 : ℤ) * (max 0 ((-2 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))))) := by simp only [w37, v36] <;> ring
  have v38 : w38 q = ((-1 : ℤ) * (max 0 ((-2 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4))))) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))))) := by simp only [w38, v34, v37] <;> ring
  have v39 : w39 q = ((1 : ℤ) * (q 4) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (-1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w39, v4, v31] <;> ring
  have v40 : w40 q = ((1 : ℤ) * 1) := by norm_num [w40]
  have v41 : w41 q = ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)) := by simp only [w41, v0, v4] <;> ring
  have v42 : w42 q = ((1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w42, v41] <;> ring
  have v43 : w43 q = ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4)) := by simp only [w43, v1, v0, v3, v4] <;> ring
  have v44 : w44 q = ((1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4)))) := by simp only [w44, v43] <;> ring
  have v45 : w45 q = ((-1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w45, v42, v44] <;> ring
  have v46 : w46 q = ((1 : ℤ) * (q 1) + (1 : ℤ) * (q 3) + (-1 : ℤ) * (max 0 ((-4 : ℤ) * 1 + (1 : ℤ) * (q 1) + (1 : ℤ) * (q 3))) + (1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (-1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w46, v5, v7, v45] <;> ring
  have v47 : w47 q = ((-1 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w47, v45] <;> ring
  have v48 : w48 q = ((1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))))) := by simp only [w48, v47] <;> ring
  have v49 : w49 q = ((-1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4))))) + (-1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w49, v45, v48] <;> ring
  have v50 : w50 q = ((-2 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w50, v45] <;> ring
  have v51 : w51 q = ((1 : ℤ) * (max 0 ((-2 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))))) := by simp only [w51, v50] <;> ring
  have v52 : w52 q = ((-1 : ℤ) * (max 0 ((-2 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4))))) + (1 : ℤ) * (max 0 ((-1 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))))) := by simp only [w52, v48, v51] <;> ring
  have v53 : w53 q = ((1 : ℤ) * (q 4) + (1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (-1 : ℤ) * (max 0 ((1 : ℤ) * 1 + (-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) := by simp only [w53, v4, v45] <;> ring
  have v54 : w54 q = ((-1 : ℤ) * 1) := by norm_num [w54]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [v2, v7, v8, v15, v17, v18, v21, v22, v23] <;> ring
theorem source_service (q : Input) (hn : 0 ≤ ((1 : ℤ) * (q 1) + (1 : ℤ) * (q 3))) (hc : ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)) ≤ 4) :
    (w17 q + w18 q) = min (min 4 ((1 : ℤ) * (q 1) + (1 : ℤ) * (q 3))) (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4))) := by
  rw [(actual_row q).1, ← bounded_service _ _ _ hn (by decide) hc]
  have h : ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4)) = ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)) - ((1 : ℤ) * (q 1) + (1 : ℤ) * (q 3)) := by ring
  rw [← h]
  ring
theorem actual_transfer (q : Input) :
    (w17 q + w18 q) + (w15 q) + (w7 q) = ((1 : ℤ) * (q 1) + (1 : ℤ) * (q 3)) ∧
    (w15 q) = (w15 q) ∧ (w7 q) = max 0 (((1 : ℤ) * (q 1) + (1 : ℤ) * (q 3)) - 4) ∧
    (w21 q) = (if 2 ≤ (w17 q + w18 q) then 1 else 0) := by
  obtain ⟨hg,hd,hs,hb,hh⟩ := actual_row q
  have lim : ((-4 : ℤ) * 1 + (1 : ℤ) * (q 1) + (1 : ℤ) * (q 3)) = ((1 : ℤ) * (q 1) + (1 : ℤ) * (q 3)) - 4 := by ring
  have hot1 : ((-1 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) = ((-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) - 1 := by ring
  have hot2 : ((-2 : ℤ) * 1 + (-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) = ((-1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (-1 : ℤ) * (q 3) + (1 : ℤ) * (q 4))) + (1 : ℤ) * (max 0 ((-2 : ℤ) * (q 0) + (1 : ℤ) * (q 4)))) - 2 := by ring
  refine ⟨?_, hb.trans hd.symm, ?_, ?_⟩
  · rw [hg,hd,hs]; ring
  · rw [hs,← lim]; ring
  · rw [hh,hg,← heat_write,← hot1,← hot2]; ring
theorem selected_at_zero (q : Input) (h0 : 0 ≤ q 0) (h1 : 0 ≤ q 1) (h2 : 0 ≤ q 2) (h3 : 0 ≤ q 3) (h4 : 0 ≤ q 4) :
    w9 q < w25 q ∧ w9 q < w24 q := by
  have v0 : w0 q = ((1 : ℤ) * (q 0)) := by simp only [w0] <;> ring
  have v1 : w1 q = ((1 : ℤ) * (q 1)) := by simp only [w1] <;> ring
  have v2 : w2 q = ((1 : ℤ) * (q 2)) := by simp only [w2] <;> ring
  have v3 : w3 q = ((1 : ℤ) * (q 3)) := by simp only [w3] <;> ring
  have v4 : w4 q = ((1 : ℤ) * (q 4)) := by simp only [w4] <;> ring
  have v9 : w9 q = ((-1 : ℤ) * (q 1) + (1 : ℤ) * (q 3) + (1 : ℤ) * (q 4)) := by simp only [w9, v3, v1, v4] <;> ring
  have v24 : w24 q = ((2 : ℤ) * 1 + (1 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (1 : ℤ) * (q 2) + (1 : ℤ) * (q 3) + (1 : ℤ) * (q 4)) := by simp only [w24, v9, v2, v0] <;> ring
  have v25 : w25 q = ((3 : ℤ) * 1 + (1 : ℤ) * (q 0) + (-1 : ℤ) * (q 1) + (2 : ℤ) * (q 3) + (1 : ℤ) * (q 4)) := by simp only [w25, v9, v3, v0] <;> ring
  simp only [v9, v25, v24] <;> omega
end VerificationKernel.Mechanics.Recovered.DiscoveryAssemblySpecimen

end

section

/-! Post-assessment corollary for source b1ce7d346b4e18e10c82e24dc38fa4ec0ae595df344a2744fc3ee2cbc93aa981.
The three ordered offers and each physical delivery below use the literal row
and port indices checked in the close receipt against the published source. -/
namespace VerificationKernel.Mechanics.Recovered.DiscoveryAssemblyPrice

open DiscoveryAssemblySpecimen
noncomputable section

def bid0 (q : Input) (v : ℝ) : ℝ := w9 q + v * w26 q
def bid1 (q : Input) (v : ℝ) : ℝ := w25 q + v * w54 q
def bid2 (q : Input) (v : ℝ) : ℝ := w24 q + v * w40 q
def selected (q : Input) (v : ℝ) : ℕ :=
  if bid0 q v ≤ bid1 q v ∧ bid0 q v ≤ bid2 q v then 0
  else if bid1 q v ≤ bid2 q v then 1 else 2

def delivered (q : Input) (i : ℕ) : ℤ :=
  if i=0 then w17 q + w18 q else if i=1 then w48 q + w49 q else w34 q + w35 q

def admitted (q : Input) : Prop :=
  (0 ≤ q 0 ∧ q 0 ≤ 1) ∧ (0 ≤ q 1 ∧ q 1 ≤ 4) ∧ (0 ≤ q 2 ∧ q 2 ≤ 1) ∧
  (0 ≤ q 3 ∧ q 3 ≤ 2) ∧ (0 ≤ q 4 ∧ q 4 ≤ 3)

def promised (q : Input) : ℤ := min (min 4 (q 1+q 3)) (max 0 (q 4 - 2*q 0))

theorem rival_differences (q : Input) (v : ℝ) :
    bid1 q v-bid0 q v = 3+(q 3 : ℝ)+q 0-v ∧
    bid2 q v-bid0 q v = 2+(q 2 : ℝ)+q 0+v := by
  simp [bid0,bid1,bid2,w25,w24,w26,w54,w40,w2,w0,w3]
  constructor <;> ring

theorem point_cell (q : Input) (v : ℝ) :
    selected q v = 0 ↔ -(2+(q 2 : ℝ)+q 0) ≤ v ∧ v ≤ 3+q 3+q 0 := by
  obtain ⟨h1,h2⟩ := rival_differences q v
  have choose : selected q v = 0 ↔ bid0 q v ≤ bid1 q v ∧ bid0 q v ≤ bid2 q v := by
    unfold selected
    split_ifs <;> simp_all
  rw [choose]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

def contrast : Input := fun i => if i=1 then 2 else if i=4 then 1 else 0

theorem contrast_deliveries :
    admitted contrast ∧ promised contrast = 1 ∧ delivered contrast 0 = 1 ∧
      delivered contrast 1 = 2 ∧ delivered contrast 2 = 0 := by
  unfold admitted
  decide

theorem uniform_service_iff (v : ℝ) :
    (∀ q, admitted q → delivered q (selected q v) = promised q) ↔ -2 ≤ v ∧ v ≤ 3 := by
  constructor
  · intro all
    obtain ⟨ha,hp,_,h1,h2⟩ := contrast_deliveries
    have g := all contrast ha
    have z : selected contrast v=0 := by
      by_contra hz
      have other : selected contrast v=1 ∨ selected contrast v=2 := by
        unfold selected at hz ⊢
        split_ifs <;> simp_all
      rcases other with one|two
      · rw [one,h1,hp] at g
        contradiction
      · rw [two,h2,hp] at g
        contradiction
    have c := (point_cell contrast v).mp z
    norm_num [contrast] at c
    exact c
  · rintro ⟨low,high⟩ q ⟨⟨h0,_⟩,⟨h1,_⟩,⟨h2,_⟩,⟨h3,_⟩,⟨_,h4⟩⟩
    have z : selected q v = 0 := by
      apply (point_cell q v).mpr
      have a : (0:ℝ) ≤ q 0 := by exact_mod_cast h0
      have b : (0:ℝ) ≤ q 2 := by exact_mod_cast h2
      have c : (0:ℝ) ≤ q 3 := by exact_mod_cast h3
      constructor <;> linarith
    rw [z]
    have G := source_service q (by omega) (by omega)
    simpa [delivered,promised,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using G

end
end VerificationKernel.Mechanics.Recovered.DiscoveryAssemblyPrice

end

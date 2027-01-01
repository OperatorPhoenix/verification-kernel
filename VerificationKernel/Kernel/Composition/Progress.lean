import VerificationKernel.Kernel.Composition.CausalWiring
import VerificationKernel.Kernel.Composition.ResourceChoice

/-!
# Progress

Relate feasible resource execution to work and a jointly retained component state.
-/

section

/-! Exact renewable work accounting and complete finite-burst drainage.
Macro correctness is supplied by ResourceExecution.terminal_image; the source
reader binds the native plan, action selector and writes to those contracts. -/
namespace VerificationKernel.Mechanics.Recovered.ResourceContinuation
open scoped BigOperators
open ResourceExecution ResourcePlanning

variable {J : Type*} [DecidableEq J]

def potential (s : State J) : ℕ := 3*s.2.card + s.1.card
def after (s : State J) (X : Finset J) : State J := (X, s.2 \ X)
def arrive (s : State J) (A : Finset J) : State J := (s.1, s.2 ∪ A)
def credit (Q X : Finset J) : ℕ := 2*(Q ∩ X).card

theorem work_account (s : State J) (X : Finset J) (hx : X ⊆ s.2) :
    potential s = potential (after s X) + work s.1 X + credit s.1 X := by
  have hb := Finset.card_sdiff_add_card_eq_card hx
  have hq := Finset.card_sdiff_add_card_inter s.1 X
  have hxq := Finset.card_sdiff_add_card_inter X s.1
  rw [Finset.inter_comm X s.1] at hxq
  simp only [potential, after, work, credit]
  omega

theorem arrival_account (s : State J) (A : Finset J) (ha : Disjoint s.2 A) :
    potential (arrive s A) = potential s + 3*A.card := by
  have hc := Finset.card_union_of_disjoint ha
  simp only [potential, arrive]
  omega

theorem selected_positive (s : State J) (X : Finset J)
    (hp : s.2.Nonempty → X.Nonempty) (hs : 0 < potential s) :
    0 < work s.1 X := by
  by_cases hx : X.Nonempty
  · have hc := Finset.card_pos.mpr hx
    unfold work
    omega
  · have xe : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hx
    have be : s.2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hb => hx (hp hb))
    rw [xe, work_empty]
    simpa [potential, be] using hs

theorem potential_drop (s : State J) (X : Finset J) (hx : X ⊆ s.2)
    (hp : s.2.Nonempty → X.Nonempty) (hs : 0 < potential s) :
    potential (after s X) < potential s := by
  have h := work_account s X hx
  have hw := selected_positive s X hp hs
  omega

omit [DecidableEq J] in
theorem zero_iff (s : State J) : potential s = 0 ↔ s = (∅,∅) := by
  rcases s with ⟨Q,B⟩
  change 3*B.card + Q.card = 0 ↔ (Q,B) = (∅,∅)
  constructor
  · intro h
    have hq : Q.card = 0 := by omega
    have hb : B.card = 0 := by omega
    simp [Finset.card_eq_zero.mp hq, Finset.card_eq_zero.mp hb]
  · intro h
    cases h
    simp

theorem empty_pending_releases (s : State J) (X : Finset J)
    (hb : s.2 = ∅) (hx : X ⊆ s.2) : after s X = (∅,∅) := by
  rw [hb] at hx
  have he : X = ∅ := Finset.subset_empty.mp hx
  simp [after, he, hb]

theorem finite_drain (F : Finset J → Prop) (select : State J → Finset J)
    (he : ∀ s, F s.1 → Eligible F s.2 (select s))
    (hp : ∀ s, F s.1 → s.2.Nonempty → (select s).Nonempty)
    (s : State J) (hs : F s.1) :
    ∃ n ≤ potential s, ((fun q => after q (select q))^[n]) s = (∅,∅) := by
  apply DecisionPullback.rank_reaches_halt (fun q => after q (select q)) {q | F q.1}
    {q | q = (∅, ∅)} potential (fun q hq => (he q hq).1) ?_ s hs
  intro q hq running
  exact potential_drop q (select q) (he q hq).2 (hp q hq)
    (Nat.pos_of_ne_zero fun hz => running ((zero_iff q).mp hz))

theorem finite_prefix_account (q : ℕ → State J) (A X : ℕ → Finset J)
    (ha : ∀ t, Disjoint (q t).2 (A t))
    (hx : ∀ t, X t ⊆ (arrive (q t) (A t)).2)
    (hstep : ∀ t, q (t+1) = after (arrive (q t) (A t)) (X t)) (n : ℕ) :
    (∑ t ∈ Finset.range n, work (q t).1 (X t)) +
    (∑ t ∈ Finset.range n, credit (q t).1 (X t)) + potential (q n) =
    potential (q 0) + 3*(∑ t ∈ Finset.range n, (A t).card) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hw := work_account (arrive (q n) (A n)) (X n) (hx n)
    have he := arrival_account (q n) (A n) (ha n)
    rw [← hstep n] at hw
    change potential (arrive (q n) (A n)) =
      potential (q (n+1)) + work (q n).1 (X n) + credit (q n).1 (X n) at hw
    simp only [Finset.sum_range_succ]
    omega

theorem finite_prefix_bound (q : ℕ → State J) (A X : ℕ → Finset J)
    (ha : ∀ t, Disjoint (q t).2 (A t))
    (hx : ∀ t, X t ⊆ (arrive (q t) (A t)).2)
    (hstep : ∀ t, q (t+1) = after (arrive (q t) (A t)) (X t)) (n : ℕ) :
    (∑ t ∈ Finset.range n, work (q t).1 (X t)) ≤
      potential (q 0) + 3*(∑ t ∈ Finset.range n, (A t).card) := by
  have h := finite_prefix_account q A X ha hx hstep n
  omega

omit [DecidableEq J] in
theorem reservation_distinguishes (i : J) :
    potential (({i} : Finset J),∅) = 1 ∧ potential ((∅ : Finset J),∅) = 0 := by
  simp [potential]

end VerificationKernel.Mechanics.Recovered.ResourceContinuation

end

section

/-! Joint progress for continuing assemblies. Credit counts remaining
obligations, including work transferred between children. These statements
reuse CRC's exact work identity; concrete source transfer and enabling premises
are still obligations of a realization. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentProgress
open scoped BigOperators
open ResourceExecution ResourcePlanning ResourceContinuation

section Credit
variable {J : Type*} [Fintype J]

def creditTotal (w n : J → ℕ) : ℕ := ∑ j, w j * n j

theorem transfer_balance (w before after spent spawned : J → ℕ)
    (h : ∀ j, after j + spent j = before j + spawned j) :
    creditTotal w after + creditTotal w spent =
      creditTotal w before + creditTotal w spawned := by
  simp only [creditTotal, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun n => w j * n) (h j))

theorem productive_transfer (w before after spent spawned : J → ℕ)
    (h : ∀ j, after j + spent j = before j + spawned j)
    (hp : creditTotal w spawned < creditTotal w spent) :
    creditTotal w after < creditTotal w before := by
  have he := transfer_balance w before after spent spawned h
  omega

theorem transfer_with_supply (w before after spent spawned supply : J → ℕ)
    (h : ∀ j, after j + spent j = before j + spawned j + supply j) :
    creditTotal w after + creditTotal w spent =
      creditTotal w before + creditTotal w spawned + creditTotal w supply := by
  simp only [creditTotal, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun n => w j * n) (h j))

end Credit

section Physical
variable {J : Type*} [DecidableEq J]

def potential (H : ℕ) (Q : Finset J) : ℕ := 3*H+Q.card

/-- Stage work may replenish the current pending interface while decreasing
remaining obligation credit. The excess drop is accounted for explicitly. -/
theorem stage_work_account (Q X : Finset J) (H H' excess : ℕ)
    (h : H = H' + X.card + excess) :
    potential H Q = potential H' X + work Q X + credit Q X + 3*excess := by
  have old := work_account (Q,X) X (Finset.Subset.refl X)
  simp only [ResourceContinuation.potential, ResourceContinuation.after,
    Finset.sdiff_self, Finset.card_empty, Nat.mul_zero, zero_add] at old
  unfold potential
  omega

theorem positive_work (Q X : Finset J) (H : ℕ)
    (hp : 0 < H → X.Nonempty) (hs : 0 < potential H Q) : 0 < work Q X := by
  by_cases hx : X.Nonempty
  · have hc := Finset.card_pos.mpr hx
    unfold work
    omega
  · have he := Finset.not_nonempty_iff_eq_empty.mp hx
    have hz : H = 0 := by by_contra hn; exact hx (hp (by omega))
    rw [he, ResourcePlanning.work_empty]
    simpa [potential, hz] using hs

theorem stage_drop (Q X : Finset J) (H H' excess : ℕ)
    (h : H = H' + X.card + excess) (hp : 0 < H → X.Nonempty)
    (hs : 0 < potential H Q) : potential H' X < potential H Q := by
  have ha := stage_work_account Q X H H' excess h
  have hw := positive_work Q X H hp hs
  omega

omit [DecidableEq J] in
theorem supply_account (Q : Finset J) (H supply : ℕ) :
    potential (H+supply) Q = potential H Q + 3*supply := by
  simp only [potential]
  omega

omit [DecidableEq J] in
theorem potential_zero (Q : Finset J) (H : ℕ) :
    potential H Q = 0 ↔ H = 0 ∧ Q = ∅ := by
  simp only [potential]
  constructor
  · intro h
    exact ⟨by omega, Finset.card_eq_zero.mp (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    simp

end Physical

/-- Generic rank descent used by the new transfer interface. This generalizes
the owned CRC induction to an arbitrary retained state, rather than replacing
its source-specific invariant/executor theorem. -/
theorem finite_rank_drain {S : Type*} (step : S → S) (Inv : S → Prop)
    (rank : S → ℕ)
    (closed : ∀ s, Inv s → Inv (step s))
    (drop : ∀ s, Inv s → 0 < rank s → rank (step s) < rank s)
    (s : S) (hs : Inv s) : ∃ n ≤ rank s, rank ((step^[n]) s) = 0 := by
  apply DecisionPullback.reaches_of_rank_progress step {q | Inv q} {q | rank q = 0} rank closed _ s hs
  intro q hq
  exact (Nat.eq_zero_or_pos (rank q)).imp_right (drop q hq)

theorem whole_stage_drain {S J : Type*} [DecidableEq J]
    (step : S → S) (Inv : S → Prop) (H : S → ℕ) (Q select : S → Finset J)
    (excess : S → ℕ)
    (closed : ∀ s, Inv s → Inv (step s))
    (claims : ∀ s, Inv s → Q (step s) = select s)
    (account : ∀ s, Inv s → H s = H (step s)+(select s).card+excess s)
    (enabled : ∀ s, Inv s → 0 < H s → (select s).Nonempty)
    (s : S) (hs : Inv s) :
    ∃ n ≤ potential (H s) (Q s), H ((step^[n]) s) = 0 ∧ Q ((step^[n]) s) = ∅ := by
  obtain ⟨n,hn,hz⟩ := finite_rank_drain step Inv (fun q => potential (H q) (Q q)) closed
    (fun q hq hp => by
      rw [claims q hq]
      exact stage_drop (Q q) (select q) (H q) (H (step q)) (excess q)
        (account q hq) (enabled q hq) hp) s hs
  exact ⟨n,hn,(potential_zero _ _).mp hz⟩

/-- An environment may supply new work. The exact finite-prefix account
charges every admitted supply and keeps the excess source drop separate. -/
theorem history_account (P work reuse excess supply : ℕ → ℕ)
    (h : ∀ t, P t + supply t = P (t+1) + work t + reuse t + excess t) (n : ℕ) :
    P n + (∑ t ∈ Finset.range n, work t) + (∑ t ∈ Finset.range n, reuse t) +
      (∑ t ∈ Finset.range n, excess t) = P 0 + (∑ t ∈ Finset.range n, supply t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := h n
    simp only [Finset.sum_range_succ]
    omega

theorem circular_replenishment_refused (a b : ℕ) :
    ¬ (b+1 ≤ a ∧ a+1 ≤ b) := by omega

/-- The same total pending count can conceal different remaining work. -/
theorem pending_only_control :
    let early : ℕ × ℕ := (1,2)
    let late : ℕ × ℕ := (1,1)
    early.1 = late.1 ∧ potential early.2 (∅ : Finset Bool) ≠
      potential late.2 (∅ : Finset Bool) := by decide

theorem pending_only_no_work_law :
    ¬ ∃ law : ℕ → ℕ, ∀ s : ℕ × ℕ, potential s.2 (∅ : Finset Bool) = law s.1 :=
  no_factor_of_witness Prod.fst (fun s : ℕ × ℕ => potential s.2 (∅ : Finset Bool))
    (s := (1,2)) (t := (1,1)) rfl (by decide)

end VerificationKernel.Mechanics.Recovered.ComponentProgress

end

section

/-! Close the link from a jointly loaded whole procedure to actual finite
continuation. The native source still has to establish these hypotheses. -/
namespace VerificationKernel.Mechanics.Recovered.ResourceController
open ResourceExecution ResourcePlanning ResourceContinuation
variable {J Z : Type*} [DecidableEq J]

theorem admitted_arrival_safe (F : Finset J → Prop) (s : State J)
    (A : Finset J) (hs : F s.1) : F (arrive s A).1 := hs

theorem whole_controller_drain (F : Finset J → Prop)
    (choose : State J → Z × Finset J)
    (r : Z → J → ℝ) (K : Z → Finset J → ℝ) (L : Z → ℝ)
    (hf : ∀ i, F {i}) (hr : ∀ z i, 2 < r z i)
    (h₀ : ∀ z, K z ∅ = 0) (h₁ : ∀ z i, K z {i} = 0)
    (he : ∀ s, F s.1 → Eligible F s.2 (choose s).2)
    (hm : ∀ s, F s.1 → ∀ z X, Eligible F s.2 X →
      cost s.1 (choose s).2 (r (choose s).1) (K (choose s).1) + L (choose s).1 ≤
      cost s.1 X (r z) (K z) + L z)
    (s : State J) (hs : F s.1) :
    ∃ n ≤ potential s, ((fun q => after q (choose q).2)^[n]) s = (∅,∅) := by
  apply finite_drain F (fun q => (choose q).2) he ?_ s hs
  intro q hq hb
  exact enclosing_progress F q.2 q.1 (choose q).2 (choose q).1 r K L
    hf hb hr h₀ h₁ (hm q hq)

theorem after_last_arrival (F : Finset J → Prop)
    (select : State J → Finset J)
    (he : ∀ s, F s.1 → Eligible F s.2 (select s))
    (hp : ∀ s, F s.1 → s.2.Nonempty → (select s).Nonempty)
    (s : State J) (A : Finset J) (hs : F s.1) :
    ∃ n ≤ potential (arrive s A),
      ((fun q => after q (select q))^[n]) (arrive s A) = (∅,∅) :=
  finite_drain F select he hp (arrive s A) (admitted_arrival_safe F s A hs)

theorem native_step_refinement {F : Finset J → Prop} (hf : Closed F)
    {X : Finset J} {s t : State J} (hs : F s.1) (h : Step F X s t) :
    F t.1 ∧ rank X t + 1 = rank X s :=
  ⟨safe_step hf hs h, unit_drop h⟩

end VerificationKernel.Mechanics.Recovered.ResourceController

end

section

/-! Source admission for prerequisite work, with fixed route identities.
The order is a certificate on prerequisite incidence, not an execution plan.
Actual complete-field choice remains free among all eligible feasible batches.
-/
namespace VerificationKernel.Mechanics.Recovered.ComponentWorkGraph
open ComponentProgress

variable {T O : Type*} [DecidableEq T] [DecidableEq O]

def Ready (R D : Finset T) (pred : T → Finset T) (t : T) : Prop :=
  t ∈ R \ D ∧ pred t ⊆ D

def Ideal (R D : Finset T) (pred : T → Finset T) : Prop :=
  D ⊆ R ∧ ∀ t ∈ D, pred t ⊆ D

/-- A finite downward-closed request with an acyclic prerequisite certificate
has ready work whenever anything remains. No preferred ready task is supplied. -/
theorem exists_ready (R D : Finset T) (pred : T → Finset T) (level : T → ℕ)
    (closed : ∀ t ∈ R, pred t ⊆ R)
    (earlier : ∀ t ∈ R, ∀ p ∈ pred t, level p < level t)
    (pending : (R \ D).Nonempty) : ∃ t, Ready R D pred t := by
  obtain ⟨t, ht, hm⟩ := Finset.exists_min_image (R \ D) level pending
  refine ⟨t, ht, ?_⟩
  intro p hp
  by_contra hn
  have hpr := closed t (Finset.mem_sdiff.mp ht).1 hp
  have hmin := hm p (Finset.mem_sdiff.mpr ⟨hpr, hn⟩)
  have hlt := earlier t (Finset.mem_sdiff.mp ht).1 p hp
  omega

theorem ready_route (R D : Finset T) (pred : T → Finset T) (level : T → ℕ)
    (owner : O → T) (B : Finset O)
    (closed : ∀ t ∈ R, pred t ⊆ R)
    (earlier : ∀ t ∈ R, ∀ p ∈ pred t, level p < level t)
    (covered : ∀ t, Ready R D pred t → ∃ o ∈ B, owner o = t)
    (pending : (R \ D).Nonempty) : B.Nonempty := by
  obtain ⟨t, ht⟩ := exists_ready R D pred level closed earlier pending
  obtain ⟨o, ho, _⟩ := covered t ht
  exact ⟨o, ho⟩

theorem append_ideal (R D : Finset T) (pred : T → Finset T)
    (owner : O → T) (X : Finset O)
    (old : Ideal R D pred)
    (selected : ∀ o ∈ X, Ready R D pred (owner o)) :
    Ideal R (D ∪ X.image owner) pred := by
  constructor
  · intro t ht
    rcases Finset.mem_union.mp ht with hd | hx
    · exact old.1 hd
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_sdiff.mp (selected o ho).1).1
  · intro t ht p hp
    apply Finset.mem_union.mpr
    left
    rcases Finset.mem_union.mp ht with hd | hx
    · exact old.2 t hd hp
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp hx
      exact (selected o ho).2 hp

theorem remaining_append (R D : Finset T) (owner : O → T) (X : Finset O) :
    R \ (D ∪ X.image owner) = (R \ D) \ X.image owner := by
  ext t
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- Fixed route IDs may share an owner, but a feasible batch selects at most
one per owner. This explicit premise is enforced by the task mutex resource. -/
theorem append_credit (R D : Finset T) (owner : O → T) (X : Finset O)
    (selected : X.image owner ⊆ R \ D)
    (distinct : Set.InjOn owner X) :
    (R \ D).card = (R \ (D ∪ X.image owner)).card + X.card := by
  have hc := Finset.card_sdiff_add_card_eq_card selected
  have hi := Finset.card_image_iff.mpr distinct
  rw [remaining_append]
  omega

theorem selected_credit (R D : Finset T) (pred : T → Finset T)
    (owner : O → T) (X : Finset O)
    (selected : ∀ o ∈ X, Ready R D pred (owner o))
    (distinct : Set.InjOn owner X) :
    (R \ D).card = (R \ (D ∪ X.image owner)).card + X.card := by
  apply append_credit R D owner X _ distinct
  intro t ht
  obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp ht
  exact (selected o ho).1

theorem actual_work_account (R D : Finset T) (pred : T → Finset T)
    (owner : O → T) (Q X : Finset O)
    (selected : ∀ o ∈ X, Ready R D pred (owner o))
    (distinct : Set.InjOn owner X) :
    potential (R \ D).card Q =
      potential (R \ (D ∪ X.image owner)).card X +
      ResourcePlanning.work Q X + ResourceContinuation.credit Q X := by
  have he := selected_credit R D pred owner X selected distinct
  simpa using stage_work_account Q X (R \ D).card
    (R \ (D ∪ X.image owner)).card 0 (by omega)

/-- Coverage, the actual singleton margin and the complete native selector
jointly establish progress. No abstract fairness oracle selects the batch. -/
theorem native_selected_nonempty (R D : Finset T) (pred : T → Finset T)
    (level : T → ℕ) (owner : O → T) (B Q X : Finset O)
    (F : Finset O → Prop) (r : O → ℝ) (K native : Finset O → ℝ) (delta : O → ℝ)
    (closed : ∀ t ∈ R, pred t ⊆ R)
    (earlier : ∀ t ∈ R, ∀ p ∈ pred t, level p < level t)
    (covered : ∀ t, Ready R D pred t → ∃ o ∈ B, owner o = t)
    (singletons : ∀ o ∈ B, F {o})
    (margin : ∀ o ∈ B, 2 + delta o < ComponentChoice.effectiveReward r K o)
    (contact : ∀ o ∈ B, F {o} →
      ResourcePlanning.cost Q ∅ r K - ResourcePlanning.cost Q {o} r K - delta o ≤
        native ∅ - native {o})
    (minimum : ∀ Y, ResourcePlanning.Eligible F B Y → native X ≤ native Y)
    (pending : (R \ D).Nonempty) : X.Nonempty := by
  obtain ⟨o, ho⟩ := ready_route R D pred level owner B closed earlier covered pending
  exact ComponentChoice.native_available_progress F B Q X r K native delta
    ⟨o, ho, singletons o ho, margin o ho⟩ contact minimum

end VerificationKernel.Mechanics.Recovered.ComponentWorkGraph

end

section

/-! Repeated useful work on fixed physical routes. Counts change; incidence does
not. This is the missing link between prerequisite completion and reusable
preparation, retaining the same paid physical work identity. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentWorkCounts
open scoped BigOperators
variable {T O : Type*} [Fintype T] [DecidableEq T] [DecidableEq O]

def Ready (quota done : T → ℕ) (pred : T → Finset T) (t : T) : Prop :=
  done t < quota t ∧ ∀ p ∈ pred t, done p = quota p

def remaining (quota done : T → ℕ) : ℕ := ∑ t, (quota t - done t)
def advance (done : T → ℕ) (Y : Finset T) (t : T) : ℕ := done t + if t ∈ Y then 1 else 0

theorem ready_exists (quota done level : T → ℕ) (pred : T → Finset T)
    (bounded : ∀ t, done t ≤ quota t)
    (earlier : ∀ t, ∀ p ∈ pred t, level p < level t)
    (pending : ∃ t, done t < quota t) : ∃ t, Ready quota done pred t := by
  let D := Finset.univ.filter (fun t => quota t ≤ done t)
  have hp : (Finset.univ \ D).Nonempty := by
    obtain ⟨t,ht⟩ := pending
    exact ⟨t, by simp [D]; omega⟩
  obtain ⟨t,ht,hp⟩ := ComponentWorkGraph.exists_ready Finset.univ D pred level
    (by intro t _; exact Finset.subset_univ _) (by intro t _; exact earlier t) hp
  refine ⟨t, ?_, ?_⟩
  · simpa [D] using ht
  · intro p hpp
    have hd := hp hpp
    have hl : quota p ≤ done p := (Finset.mem_filter.mp hd).2
    exact Nat.le_antisymm (bounded p) hl

theorem advance_bounded (quota done : T → ℕ) (Y : Finset T)
    (bounded : ∀ t, done t ≤ quota t)
    (selected : ∀ t ∈ Y, done t < quota t) :
    ∀ t, advance done Y t ≤ quota t := by
  intro t
  by_cases ht : t ∈ Y
  · have h := selected t ht
    simp only [advance,ht,if_true]
    omega
  · simpa [advance,ht] using bounded t

theorem advance_mono (done : T → ℕ) (Y : Finset T) (t : T) : done t ≤ advance done Y t := by
  simp only [advance]
  omega

theorem selected_credit (quota done : T → ℕ) (Y : Finset T)
    (bounded : ∀ t, done t ≤ quota t)
    (selected : ∀ t ∈ Y, done t < quota t) :
    remaining quota done = remaining quota (advance done Y) + Y.card := by
  have point : ∀ t, quota t - done t = quota t - advance done Y t + if t ∈ Y then 1 else 0 := by
    intro t
    have hb := bounded t
    by_cases ht : t ∈ Y
    · have hs := selected t ht
      simp only [advance, ht, if_true]
      omega
    · simp [advance,ht]
  unfold remaining
  simp_rw [point]
  rw [Finset.sum_add_distrib]
  simp

theorem prerequisite_preserved (quota done : T → ℕ) (pred : T → Finset T) (Y : Finset T)
    (bounded : ∀ t, done t ≤ quota t)
    (old : ∀ t, 0 < done t → ∀ p ∈ pred t, done p = quota p)
    (selected : ∀ t ∈ Y, Ready quota done pred t) :
    ∀ t, 0 < advance done Y t → ∀ p ∈ pred t, advance done Y p = quota p := by
  have hb := advance_bounded quota done Y bounded (fun t ht => (selected t ht).1)
  intro t ht p hp
  have he : done p = quota p := by
    by_cases hy : t ∈ Y
    · exact (selected t hy).2 p hp
    · have hd : 0 < done t := by simpa [advance,hy] using ht
      exact old t hd p hp
  have hm := advance_mono done Y p
  have hbp := hb p
  omega

theorem actual_work_account (quota done : T → ℕ) (pred : T → Finset T)
    (owner : O → T) (Q X : Finset O)
    (bounded : ∀ t, done t ≤ quota t)
    (selected : ∀ o ∈ X, Ready quota done pred (owner o))
    (distinct : Set.InjOn owner X) :
    ComponentProgress.potential (remaining quota done) Q =
      ComponentProgress.potential (remaining quota (advance done (X.image owner))) X +
      ResourcePlanning.work Q X + ResourceContinuation.credit Q X := by
  have hs : ∀ t ∈ X.image owner, done t < quota t := by
    intro t ht
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp ht
    exact (selected o ho).1
  have hc := selected_credit quota done (X.image owner) bounded hs
  have hi := Finset.card_image_iff.mpr distinct
  apply ComponentProgress.stage_work_account Q X _ _ 0
  omega

theorem zero_iff (quota done : T → ℕ) (bounded : ∀ t, done t ≤ quota t) :
    remaining quota done = 0 ↔ ∀ t, done t = quota t := by
  simp only [remaining, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_const, Nat.sub_eq_zero_iff_le]
  constructor
  · intro h t
    exact Nat.le_antisymm (bounded t) (h t)
  · intro h t
    exact Nat.le_of_eq (h t).symm

end VerificationKernel.Mechanics.Recovered.ComponentWorkCounts

end

section

/-! Joint nonlinear fields preserve enabling without erasing collective effects.
The identities are real-valued. Native zero/singleton contacts are separately
checked against their ordered source, not inferred from a sampled margin. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentWorkshop
open scoped BigOperators
open ComponentChoice ResourcePlanning
variable {O : Type*} [DecidableEq O]

def response (load : O → ℝ) (drive capacity weight : ℝ) (X : Finset O) : ℝ :=
  weight * (max (0 : ℝ) ((∑ i ∈ X, load i) + drive - capacity)) ^ 2

theorem empty_response (load : O → ℝ) (drive capacity weight : ℝ)
    (h : drive ≤ capacity) : response load drive capacity weight ∅ = 0 := by
  simp only [response, Finset.sum_empty, zero_add]
  rw [max_eq_left (by linarith)]
  ring

theorem singleton_response (load : O → ℝ) (drive capacity weight : ℝ) (i : O)
    (h : load i + drive ≤ capacity) : response load drive capacity weight {i} = 0 := by
  simp only [response, Finset.sum_singleton]
  rw [max_eq_left (by linarith)]
  ring

theorem bounded_singleton (load : O → ℝ) (drive capacity weight : ℝ) (i : O)
    (hl : load i ≤ 1) (hd : drive ≤ 1/2) (hc : 2 ≤ capacity) :
    response load drive capacity weight {i} = 0 := by
  apply singleton_response
  linarith

theorem field_nonnegative (load : O → ℝ) (drive capacity weight : ℝ)
    (hw : 0 ≤ weight) (X : Finset O) : 0 ≤ response load drive capacity weight X := by
  exact mul_nonneg hw (sq_nonneg _)

theorem exact_singleton_margin (Q : Finset O) (load : O → ℝ)
    (drive capacity weight reward : ℝ) (i : O)
    (hd : drive ≤ capacity) (hl : load i + drive ≤ capacity) :
    cost Q {i} (fun _ => reward) (response load drive capacity weight) -
      cost Q ∅ (fun _ => reward) (response load drive capacity weight) =
        2 - 2 * (if i ∈ Q then 1 else 0) - reward := by
  have h := complete_singleton_margin Q i (fun _ => reward)
    (response load drive capacity weight)
  simpa [effectiveReward, singletonLoad, empty_response load drive capacity weight hd,
    singleton_response load drive capacity weight i hl] using h

theorem native_progress_from_singletons (F : Finset O → Prop) (B X : Finset O)
    (native : Finset O → ℝ)
    (enabled : ∃ i ∈ B, F {i})
    (improves : ∀ i ∈ B, F {i} → native {i} < native ∅)
    (minimum : ∀ Y, Eligible F B Y → native X ≤ native Y) : X.Nonempty := by
  by_contra h
  have hx := Finset.not_nonempty_iff_eq_empty.mp h
  obtain ⟨i,hi,hf⟩ := enabled
  have hmin := minimum {i} ⟨hf, Finset.singleton_subset_iff.mpr hi⟩
  rw [hx] at hmin
  exact (not_le_of_gt (improves i hi hf)) hmin

end VerificationKernel.Mechanics.Recovered.ComponentWorkshop

end

section

/-! The first three-procedure chart. Each active procedure has unit load;
one resource-safe triple exists; smaller carriers attain their additive scores.
The source incidence and this chart's hypotheses are checked separately.
These are real laws; endpoint integer contacts additionally hold natively. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentWorkshopRegimes

noncomputable def tripleLoad (d : ℝ) : ℝ := 4 * (1+d)^2

theorem response_chart (d : ℝ) (lo : -(1/2:ℝ) ≤ d) (hi : d ≤ 0) :
    4 * (max (0:ℝ) (2+d-2))^2 = 0 ∧
    4 * (max (0:ℝ) (3+d-2))^2 = tripleLoad d := by
  constructor
  · rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith)]; unfold tripleLoad; ring

theorem all_rival_boundary (k : ℝ) :
    (-6+k < -4 ↔ k < 2) ∧ (-6+k = -4 ↔ k = 2) ∧ (-4 < -6+k ↔ 2 < k) := by
  constructor
  · constructor <;> intro h <;> linarith
  · constructor <;> constructor <;> intro h <;> linarith

/-- R2 applied to the candidate field: lower-order nonlinear responses vanish.
The -2 per-component baseline cancels; no interaction term was supplied. -/
theorem candidate_dividend (k : ℝ) :
    (-6+k) - 3*(-4) + 3*(-2) - 0 = k := by ring

/-- R2 applied AFTER complete feasible selection is a different account. -/
theorem selected_dividend (k : ℝ) :
    min (-4:ℝ) (-6+k) - 3*(-4) + 3*(-2) = min 2 k := by
  by_cases h : k ≤ 2
  · rw [min_eq_right (by linarith), min_eq_right h]; ring
  · rw [min_eq_left (by linarith), min_eq_left (le_of_lt (lt_of_not_ge h))]; ring

theorem contrasting_charts : tripleLoad 0 = 4 ∧ tripleLoad (-(1/2:ℝ)) = 1 := by
  norm_num [tripleLoad]

end VerificationKernel.Mechanics.Recovered.ComponentWorkshopRegimes

end

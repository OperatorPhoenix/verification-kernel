import VerificationKernel.Kernel.Composition.ReciprocalState
import VerificationKernel.Kernel.Composition.SharedResponse
import VerificationKernel.Kernel.Semantics.Simulation

/-!
# Learned Deliberation

Track learned response fields through the realized service loop and its protected observations.
-/

section

namespace VerificationKernel.Mechanics.Recovered.ThreeAssemblyDeliberation

open ReciprocalJointCells ReciprocalServiceOrbit

/-- Each entry is another child's committed bank, sampled before this tick. -/
def peerReserve (posted : ℤ) (banks : List Bool) : ℤ :=
  posted - 2 * (banks.count true : ℤ)

theorem equal_peer_reserve (posted : ℤ) (peers : ℕ) (p : Bool) :
    peerReserve posted (List.replicate peers p) = posted - 2 * peers * bit p := by
  cases p <;> simp [peerReserve, bit, List.count_replicate]

/-- The synchronized word is tested at its *changing* peer quote at each step.
    All four offers, feasibility and the source priority come from the owned cell. -/
def followsPeers (posted : ℤ) (peers : ℕ) (s : Control) : List Pair → Prop
  | [] => True
  | a :: rest =>
    cell s.d s.p s.p s.q (posted - 2 * peers * bit s.p) a.1 a.2 ∧
    followsPeers posted peers (advance 1 s a) rest

def steadySix : List Pair := List.replicate 6 (true, true)

local instance decisionsOnBool (test : Bool → Prop) [∀ b, Decidable (test b)] :
    Decidable (∀ b, test b) :=
  decidable_of_iff' (test false ∧ test true) Bool.forall_bool

private instance cellDecision (d p g i j : Bool) (q r : ℤ) :
    Decidable (cell d p g q r i j) := by
  unfold cell feasible
  infer_instance

private instance wordDecision (posted : ℤ) (peers : ℕ) (s : Control) :
    (word : List Pair) → Decidable (followsPeers posted peers s word)
  | [] => isTrue trivial
  | a :: rest =>
    letI := wordDecision posted peers (advance 1 s a) rest
    inferInstanceAs (Decidable
      (cell s.d s.p s.p s.q (posted - 2 * peers * bit s.p) a.1 a.2 ∧
       followsPeers posted peers (advance 1 s a) rest))

theorem aligned_startups :
    followsPeers 34 0 origin up ∧ followsPeers 34 1 origin up ∧
    followsPeers 34 2 origin up ∧ followsPeers 35 2 origin up ∧
    run 1 origin up = high 1 := by
  decide

theorem aligned_periods :
    followsPeers 34 0 (high 1) steadySix ∧ followsPeers 34 1 (high 1) steadySix ∧
    followsPeers 34 2 (high 1) (down ++ up) ∧ followsPeers 35 2 (high 1) steadySix ∧
    run 1 (high 1) steadySix = high 1 ∧ run 1 (high 1) (down ++ up) = high 1 := by
  decide

theorem peer_word_append (posted : ℤ) (peers : ℕ) (s : Control) (a b : List Pair) :
    followsPeers posted peers s (a ++ b) ↔
      followsPeers posted peers s a ∧ followsPeers posted peers (run 1 s a) b := by
  induction a generalizing s with
  | nil => simp [followsPeers, run]
  | cons x xs ih => simp only [List.cons_append, followsPeers, run, ih, and_assoc]

theorem repeat_peer_period (posted : ℤ) (peers : ℕ) (s : Control) (word : List Pair)
    (legal : followsPeers posted peers s word) (returns : run 1 s word = s) (n : ℕ) :
    followsPeers posted peers s (repeatWord word n) ∧ run 1 s (repeatWord word n) = s := by
  induction n with
  | zero => exact ⟨trivial, rfl⟩
  | succ n ih =>
    simp only [repeatWord, peer_word_append, run_append, returns]
    exact ⟨⟨legal, ih.1⟩, ih.2⟩

theorem work_append (s : Control) (a b : List Pair) :
    (bill 1 s (a ++ b)).1 = (bill 1 s a).1 + (bill 1 (run 1 s a) b).1 := by
  induction a generalizing s with
  | nil => simp [bill, run]
  | cons x xs ih => simp only [List.cons_append, bill, run, ih, add_assoc]

theorem period_work (s : Control) (word : List Pair) (returns : run 1 s word = s) (n : ℕ) :
    (bill 1 s (repeatWord word n)).1 = (n : ℤ) * (bill 1 s word).1 := by
  induction n with
  | zero => simp [repeatWord, bill]
  | succ n ih =>
    rw [repeatWord, work_append, returns, ih, Nat.cast_succ]
    ring

/-- The independent stations all charge work on the same tick. -/
def totalWork (copies : ℕ) (word : List Pair) (n : ℕ) : ℤ :=
  (copies : ℤ) * (bill 1 origin (up ++ repeatWord word n)).1

theorem synchronized_work (copies n : ℕ) :
    totalWork copies steadySix n = (copies : ℤ) * (2 + n * (12 : ℤ)) ∧
    totalWork copies (down ++ up) n = (copies : ℤ) * (2 + n * (3 : ℤ)) := by
  have startup : run 1 origin up = high 1 := by decide
  have initial : (bill 1 origin up).1 = 2 := by decide
  have highReturn : run 1 (high 1) steadySix = high 1 := by decide
  have lowReturn : run 1 (high 1) (down ++ up) = high 1 := by decide
  have fast : (bill 1 (high 1) steadySix).1 = 12 := by decide
  have slow : (bill 1 (high 1) (down ++ up)).1 = 3 := by decide
  simp only [totalWork, work_append, startup, initial, period_work _ _ highReturn,
    period_work _ _ lowReturn, fast, slow, and_self]

theorem third_installation_dividend (n : ℕ) :
    totalWork 3 (down ++ up) n - 3 * totalWork 2 steadySix n +
      3 * totalWork 1 steadySix n = -27 * (n : ℤ) := by
  rw [(synchronized_work 3 n).2, (synchronized_work 2 n).1, (synchronized_work 1 n).1]
  push_cast
  ring

theorem service_at_51 :
    totalWork 1 steadySix 8 = 98 ∧ totalWork 2 steadySix 8 = 196 ∧
    totalWork 3 (down ++ up) 8 = 78 ∧ totalWork 3 steadySix 8 = 294 ∧
    totalWork 3 (down ++ up) 8 - 3 * totalWork 2 steadySix 8 +
      3 * totalWork 1 steadySix 8 = -216 := by
  rw [third_installation_dividend, (synchronized_work 1 8).1, (synchronized_work 2 8).1,
    (synchronized_work 3 8).2, (synchronized_work 3 8).1]
  decide

/-- All coordinates use the same masses. Source preparation must justify the
    proposed numerator and mass (for example, a prediction from three corners). -/
theorem joint_mass_contact {I : Type*} (pred actual : I → ℝ) (zp za : ℝ)
    (hp : 0 < zp) (ha : 0 < za) (i : I) :
    actual i / za - pred i / zp =
      ((actual i - pred i) - (za - zp) * (pred i / zp)) / za := by
  have hN : pred i + (actual i - pred i) = actual i := by ring
  have hZ : zp + (za - zp) = za := by ring
  simpa only [hN, hZ] using
    ReciprocalRecordField.exchange (pred i) zp (actual i - pred i) (za - zp)
      (ne_of_gt hp) (by rw [hZ]; exact ne_of_gt ha)

theorem joint_content_iff {I : Type*} (pred actual : I → ℝ) (zp za : ℝ)
    (hp : 0 < zp) (ha : 0 < za) :
    (∀ i, actual i / za = pred i / zp) ↔
      ∀ i, actual i - pred i = (za - zp) * (pred i / zp) := by
  constructor
  · intro same i
    have h := joint_mass_contact pred actual zp za hp ha i
    rw [same i, sub_self] at h
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right (ne_of_gt ha))
  · intro balance i
    have h := joint_mass_contact pred actual zp za hp ha i
    rw [balance i, sub_self, zero_div] at h
    exact sub_eq_zero.mp h

end VerificationKernel.Mechanics.Recovered.ThreeAssemblyDeliberation

end

section

namespace VerificationKernel.Mechanics.Recovered.LearnedDeliberationField
open ReciprocalRecordField

/-- Both layouts have a row-local prepared record. The score primitive may
    include the position-dependent rotations of both of its operands. -/
theorem original_score_table {I R S : Type*} (records : I → Bool → R)
    (score : I → I → R → R → S) (choice : I → Bool) (i j : I) :
    (fun a b => score i j (records i a) (records j b)) (choice i) (choice j) =
      score i j ((fun k => records k (choice k)) i) ((fun k => records k (choice k)) j) := rfl

theorem installed_common_read {I R S V O : Type*} (records : I → Bool → R)
    (prepare : (I → R) → I → V) (localRead : ∀ r t i, r i = t i → prepare r i = prepare t i)
    (score : I → I → V → V → S) (tail : (I → I → S) → (I → V) → (I → R) → O)
    (choice : I → Bool) (r : I → R) (bound : r = fun i => records i (choice i)) :
    tail (fun i j => score i j (prepare r i) (prepare r j)) (prepare r) r =
    tail (fun i j => score i j (prepare (fun k => records k (choice i)) i)
      (prepare (fun k => records k (choice j)) j))
      (fun i => prepare (fun k => records k (choice i)) i) r := by
  subst r
  congr 1
  · funext i j
    rw [localRead _ (fun k => records k (choice i)) i rfl,
        localRead _ (fun k => records k (choice j)) j rfl]
  · funext i
    exact localRead _ _ i rfl

noncomputable def option (a b span : ℝ) := (max (a+span) b + max (a-span) b)/2

theorem option_premium (a b span : ℝ) (h : 0 ≤ span) :
    option a b span = max a b + max 0 (span-|a-b|)/2 := by
  unfold option
  rw [abs_sub_comm]
  simp only [abs, max_def]
  split_ifs <;> linarith

def disagreement (a b c d : ℝ) := max a b + max c d - max (a+c) (b+d)
noncomputable def threshold (a b c d span : ℝ) := option a b span + option c d span - max (a+c) (b+d)

theorem reconciliation_nonnegative (a b c d : ℝ) : 0 ≤ disagreement a b c d := by
  unfold disagreement
  have h := max_le (add_le_add (le_max_left a b) (le_max_left c d))
                   (add_le_add (le_max_right a b) (le_max_right c d))
  linarith

theorem purchase_price_account (a b c d span : ℝ) (h : 0 ≤ span) :
    threshold a b c d span = disagreement a b c d +
      (max 0 (span-|a-b|) + max 0 (span-|c-d|))/2 := by
  unfold threshold disagreement
  rw [option_premium _ _ _ h, option_premium _ _ _ h]
  ring

theorem request_iff (a b c d span price : ℝ) :
    max (a+c) (b+d) < option a b span + option c d span-price ↔
    price < threshold a b c d span := by unfold threshold; constructor <;> intro h <;> linarith

theorem first_price_tie (a b c d span : ℝ) :
    option a b span + option c d span - threshold a b c d span = max (a+c) (b+d) := by
  unfold threshold
  ring

theorem pressure_can_separate (p1 p2 : ℝ) (h : p1 < p2) :
    p1 < (p1+p2)/2 ∧ (p1+p2)/2 < p2 := by constructor <;> linarith

end VerificationKernel.Mechanics.Recovered.LearnedDeliberationField

end

section

namespace VerificationKernel.Mechanics.Recovered.DeliberationServiceProduct
open ReciprocalJointCells ReciprocalServiceOrbit ThreeAssemblyDeliberation

/-- succAbove enumerates every other station, excluding exactly the receiving station. -/
def quoteAt {n : ℕ} (s : Fin (n+1) → Control) (posted : ℤ) (i : Fin (n+1)) : ℤ :=
  peerReserve posted (List.ofFn fun j : Fin n => (s (i.succAbove j)).p)

theorem diagonal_quote (n : ℕ) (s : Control) (p : ℤ) (i : Fin (n+1)) :
    quoteAt (fun _ => s) p i = p - 2 * n * bit s.p := by
  unfold quoteAt
  simpa [List.ofFn_const] using equal_peer_reserve p n s.p

/-- The concrete source at each station supplies the selected four-offer cell.
    Private job identities and histories may differ even on the diagonal. -/
theorem selected_diagonal {n : ℕ} (states : Fin (n+1) → Control) (s : Control)
    (same : ∀ i, states i = s) (posted : ℤ) (chosen : Fin (n+1) → Pair) (a : Pair)
    (actual : ∀ i, cell (states i).d (states i).p (states i).p (states i).q
      (quoteAt states posted i) (chosen i).1 (chosen i).2)
    (law : cell s.d s.p s.p s.q (posted-2*n*bit s.p) a.1 a.2) :
    ∀ i, chosen i = a ∧ advance 1 (states i) (chosen i) = advance 1 s a := by
  have eq : states = fun _ => s := funext same
  subst states
  intro i
  have r := actual i
  rw [diagonal_quote] at r
  obtain ⟨l,h⟩ := unique_choice _ _ _ _ _ _ _ _ _ r law
  have ca : chosen i = a := Prod.ext l h
  exact ⟨ca, by rw [ca]⟩

theorem project_ticks {S Q : Type*} (read : S → Q) (actual : S → S)
    (step : Q → Q) (commutes : ∀ s, read (actual s) = step (read s)) (s : S) (n : ℕ) :
    read (actual^[n] s) = step^[n] (read s) := LocalAdmissionTransport.local_iterate_image actual step read Set.univ
    (fun x _ => commutes x) s n (fun _ _ => Set.mem_univ _)

theorem meter_can_be_seen :
    cell true true true 1 30 true true ∧ cell true true true 2 30 true false := by
  exact ⟨shared_choice _ _ _ _ _ _ _ (Or.inl rfl) rfl (power_high_hold _ _ (by decide)),
    shared_choice _ _ _ _ _ _ _ (Or.inl rfl) rfl (power_high_release _ _ _ (by decide))⟩

theorem evidence_debit (due paid : ℕ) :
    min paid due + (due-paid) = due ∧ ((due-paid = 0) ↔ due ≤ paid) := by omega

theorem idle_preserves_debt (due : ℕ) : due - 0 = due := by omega

end VerificationKernel.Mechanics.Recovered.DeliberationServiceProduct

end

section

namespace VerificationKernel.Mechanics.Recovered.LearnedDeliberationLoop
open LearnedDeliberationField

noncomputable def price (u v a b c d h : ℝ) :=
  u*option a b h + v*option c d h - max (u*a+v*c) (u*b+v*d)

theorem weighted_components (u v a b c d h : ℝ) (hh : 0 ≤ h) :
    price u v a b c d h =
      (u*max a b + v*max c d - max (u*a+v*c) (u*b+v*d)) +
      (u*max 0 (h-|a-b|) + v*max 0 (h-|c-d|))/2 := by
  unfold price
  rw [option_premium _ _ _ hh, option_premium _ _ _ hh]
  ring

theorem weighted_guard (u v a b c d h fee : ℝ) :
    max (u*a+v*c) (u*b+v*d) < u*option a b h + v*option c d h - fee ↔
    fee < price u v a b c d h := by
  unfold price
  constructor <;> intro t <;> linarith

theorem paid_wait (fee threshold remaining units : ℝ) (hfee : 0 ≤ fee)
    (hr : remaining ≤ units) (hu : 0 < units) (chosen : fee < threshold) :
    fee*remaining/units < threshold := by
  apply lt_of_le_of_lt _ chosen
  rw [div_le_iff₀ hu]
  exact mul_le_mul_of_nonneg_left hr hfee

theorem paid_wait_with_load (fee threshold load remaining units : ℝ)
    (hfee : 0 ≤ fee) (hr : remaining ≤ units) (hu : 0 < units)
    (chosen : fee+load < threshold) : fee*remaining/units+load < threshold := by
  have h : fee < threshold-load := by linarith
  have t := paid_wait fee (threshold-load) remaining units hfee hr hu h
  linarith

theorem shifted_hinge (a b c : ℝ) : max (a-c) (b-c) = max a b - c := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (by linarith : a-c ≤ b-c)]
  · rw [max_eq_left h,max_eq_left (by linarith : b-c ≤ a-c)]

theorem shared_original_append {B : Type*} (l r : List B) (payload : List B) (same : l=r) :
    l++payload=r++payload := by rw [same]

theorem next_query {B I : Type*} (encode : List B → I) (l r payload : List B)
    (same : l=r) : encode (l++payload) = encode (r++payload) := by rw [same]

/-- Each recovered block of six ticks starts at the paired high control state. -/
def cumulative (fast : Bool) (t : ℕ) : ℕ :=
  if t < 3 then 0 else if fast then 6+6*(t-3)
  else 6+9*((t-3)/6)+(if (t-3)%6 ≥ 3 then 3 else 0)

theorem first_order_arrival (fast : Bool) (t : ℕ) :
    14 ≤ cumulative fast t ↔ (if fast then 5 else 9) ≤ t := by
  cases fast <;> simp [cumulative] <;> split_ifs <;> omega

theorem second_order_arrival (fast : Bool) (t : ℕ) :
    10 ≤ cumulative fast t - cumulative fast (if fast then 5 else 9) ↔
      (if fast then 7 else 18) ≤ t := by
  cases fast <;> simp [cumulative] <;> split_ifs <;> omega

theorem deadline_separates :
    cumulative true 12 - cumulative true 5 ≥ 10 ∧
    cumulative false 12 - cumulative false 9 = 3 := by decide

theorem escape_quote (posted load : ℤ) : 30 < posted-load-4 ↔ 34+load < posted := by omega

/-- The selected decision, output and actual state update each belong in a whole-system proof. -/
theorem recovered_ticks {S E A O : Type*} (raw read : S → E → A)
    (step : S → E → A → S) (emit : S → E → A → O) (s : S) (events : List E)
    (valid : S → Prop) (bind : ∀ x e, valid x → raw x e = read x e)
    (closed : ∀ x e, valid x → valid (step x e (raw x e))) (initial : valid s) :
    (events.foldl (fun (acc : S × List O) e =>
      (step acc.1 e (raw acc.1 e),emit acc.1 e (raw acc.1 e)::acc.2)) (s,[])) =
    (events.foldl (fun (acc : S × List O) e =>
      (step acc.1 e (read acc.1 e),emit acc.1 e (read acc.1 e)::acc.2)) (s,[])) := by
  suffices general : ∀ (l : List E) (x : S) (o : List O), valid x →
      l.foldl (fun (z : S × List O) e => (step z.1 e (raw z.1 e),emit z.1 e (raw z.1 e)::z.2)) (x,o) =
      l.foldl (fun (z : S × List O) e => (step z.1 e (read z.1 e),emit z.1 e (read z.1 e)::z.2)) (x,o) from
    general events s [] initial
  intro l
  induction l with
  | nil => intros; rfl
  | cons e es ih =>
    intro x o hx
    simp only [List.foldl_cons]
    rw [← bind x e hx]
    exact ih _ _ (closed x e hx)

end VerificationKernel.Mechanics.Recovered.LearnedDeliberationLoop

end

section

namespace VerificationKernel.Mechanics.Recovered.DeliberationReceiptWindow
open LearnedDeliberationLoop LearnedDeliberationField ReciprocalServiceOrbit ThreeAssemblyDeliberation

theorem option_interior (a h : ℝ) (lo : -h ≤ a) (hi : a ≤ h) :
    option a 0 h = (a+h)/2 := by
  unfold option
  rw [max_eq_left (by linarith : 0 ≤ a+h), max_eq_right (by linarith : a-h ≤ 0)]
  ring

theorem interior_threshold (u v a c h : ℝ) (la : -h ≤ a) (ha : a ≤ h)
    (lc : -h ≤ c) (hc : c ≤ h) :
    price u v a 0 c 0 h = ((u+v)*h-|u*a+v*c|)/2 := by
  unfold price
  rw [option_interior _ _ la ha, option_interior _ _ lc hc]
  simp only [mul_zero, add_zero, zero_add]
  rcases le_total (u*a+v*c) 0 with le|ge
  · rw [max_eq_right le, abs_of_nonpos le]; ring
  · rw [max_eq_left ge, abs_of_nonneg ge]; ring

theorem rebound_window (u v a old new h : ℝ) (la : -h ≤ a) (ha : a ≤ h)
    (lo : -h ≤ old) (ho : old ≤ h) (ln : -h ≤ new) (hn : new ≤ h) :
    price u v a 0 old 0 h < price u v a 0 new 0 h ↔ |u*a+v*new| < |u*a+v*old| := by
  rw [interior_threshold _ _ _ _ _ la ha lo ho, interior_threshold _ _ _ _ _ la ha ln hn]
  constructor <;> intro t <;> linarith

theorem partial_slow_word (r : Fin 6) :
    (bill 1 (high 1) ((down++up).take r.val)).1 = if r.val ≥ 3 then 1 else 0 := by
  fin_cases r <;> decide

theorem partial_fast_word (r : Fin 6) :
    (bill 1 (high 1) (steadySix.take r.val)).1 = 2*(r.val : ℤ) := by
  fin_cases r <;> decide

theorem prefix_account (posted : ℤ) (peers : ℕ) (word : List Pair) (n : ℕ) (r : Fin 6)
    (legal : followsPeers posted peers (high 1) word) (returns : run 1 (high 1) word = high 1) :
    (bill 1 origin (up ++ (repeatWord word n ++ word.take r.val))).1 =
      2+(n : ℤ)*(bill 1 (high 1) word).1+(bill 1 (high 1) (word.take r.val)).1 := by
  have initial : (bill 1 origin up).1 = 2 := by decide
  have reaches : run 1 origin up = high 1 := by decide
  rw [work_append,initial,reaches,work_append,period_work _ _ returns,
      (repeat_peer_period posted peers (high 1) word legal returns n).2]
  ring

end VerificationKernel.Mechanics.Recovered.DeliberationReceiptWindow

end

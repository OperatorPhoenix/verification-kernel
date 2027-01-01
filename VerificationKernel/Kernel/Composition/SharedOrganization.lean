import VerificationKernel.Kernel.Composition.CausalWiring
import VerificationKernel.Kernel.Composition.CollectivePlanning
import VerificationKernel.Kernel.Composition.ParentRegions
import VerificationKernel.Kernel.Composition.ResourceChoice

/-!
# Shared Organization

Derive the decision and service effects of connected components on a common state.
-/

section

/-! Changing storage/incidence preserves actual logical records. This is not
action equivalence between deliberately different organizations. -/
namespace VerificationKernel.Mechanics.Recovered.OrganizationTransport

variable {I J K V : Type*}

def move (e : I ≃ J) (q : I → V) : J → V := fun j => q (e.symm j)

theorem original_record (e : I ≃ J) (q : I → V) (i : I) :
    move e q (e i) = q i := by simp [move]

theorem restore (e : I ≃ J) (q : I → V) :
    move e.symm (move e q) = q := by funext i; simp [move]

theorem consecutive (e : I ≃ J) (f : J ≃ K) (q : I → V) :
    move f (move e q) = move (e.trans f) q := rfl

theorem protected_observation {P : Type*} (e : I ≃ J) (q : I → V)
    (observe : (I → V) → P) : observe (move e.symm (move e q)) = observe q := by
  rw [restore]

theorem protected_invariant (e : I ≃ J) (q : I → V)
    (inv : (I → V) → Prop) (h : inv q) : inv (move e.symm (move e q)) := by
  simpa only [restore] using h

def selectedUpdate (e : I ≃ J) (update : (I → V) → I → V) (stored : J → V) : J → V :=
  move e (update (move e.symm stored))

theorem actual_update (e : I ≃ J) (q : I → V) (update : (I → V) → I → V) :
    selectedUpdate e update (move e q) = move e (update q) := by
  simp only [selectedUpdate, restore]

theorem decoded_update (e : I ≃ J) (q : I → V) (update : (I → V) → I → V) :
    move e.symm (selectedUpdate e update (move e q)) = update q := by
  rw [actual_update, restore]

theorem decoded_history (e : I ≃ J) (q : I → V)
    (updates : List ((I → V) → I → V)) :
    updates.foldl (fun stored update => selectedUpdate e update stored) (move e q) =
      move e (updates.foldl (fun state update => update state) q) := by
  induction updates generalizing q with
  | nil => rfl
  | cons update tail ih =>
      simp only [List.foldl_cons, actual_update]
      exact ih (update q)

theorem no_erased_commitment (e : I ≃ J) (q : I → ℕ) (i : I) (pending : 0 < q i) :
    0 < move e q (e i) := by simpa only [original_record] using pending

theorem same_supplier (e : I ≃ J) (q : I → V) (i : I) :
    (move e q (e i), move e q (e i)) = (q i, q i) := by simp only [original_record]

theorem duplicate_increment_differs (n : ℕ) : n + 1 ≠ (n + 1) + 1 := by omega

theorem rebind_from_logical_state {P : Type*} (e : I ≃ J) (q : I → V)
    (newResponse : (I → V) → P) :
    newResponse (move e.symm (move e q)) = newResponse q := protected_observation e q newResponse

end VerificationKernel.Mechanics.Recovered.OrganizationTransport

end

section

/-! An application of the owned complete envelope theorem to actual admitted
organization/action pairs, with installation included before selection. -/
namespace VerificationKernel.Mechanics.Recovered.OrganizationDecision
open NormalizedSetDecision
variable {J G X : Type*} [Fintype J]

theorem organization_relation (organization : J → G)
    (onto : Function.Surjective organization) (response : J → ℝ) (install : G → ℝ) (g : G) :
    Maximizes (ScoreEnvelope.envelope organization onto
      (fun j => -(install (organization j)+response j))) g ↔
    ∃ j, organization j=g ∧
      Maximizes (fun j => -(install (organization j)+response j)) j :=
  ScoreEnvelope.maximizes_iff organization onto _ g

theorem organizational_cells (organization : X → J → G)
    (onto : ∀ x, Function.Surjective (organization x))
    (response : X → J → ℝ) (install : X → G → ℝ) (g : G) :
    {x | Maximizes (ScoreEnvelope.envelope (organization x) (onto x)
      (fun j => -(install x (organization x j)+response x j))) g} =
    {x | ∃ j, organization x j=g ∧
      Maximizes (fun j => -(install x (organization x j)+response x j)) j} :=
  ScoreEnvelope.winner_cells organization onto _ g

theorem installation_threshold (oldResponse newResponse cost : ℝ) :
    newResponse+cost < oldResponse ↔ cost < oldResponse-newResponse := by
  constructor <;> intro h <;> linarith

end VerificationKernel.Mechanics.Recovered.OrganizationDecision

end

section

/-! Deduct actual installation capacity before invoking owned continuing
service. A preserved pending-work counter is not discharge. -/
namespace VerificationKernel.Mechanics.Recovered.OrganizationService

theorem capacity_after_installation (capacity discharge installation : ℕ → ℕ)
    (a m k tau n : ℕ)
    (offered : (a+m+1)*n ≤ capacity n+tau)
    (used : capacity n ≤ discharge n+installation n)
    (overhead : installation n ≤ m*n+k) :
    (a+1)*n ≤ discharge n+(k+tau) := by
  have expand : (a+m+1)*n = (a+1)*n+m*n := by ring
  rw [expand] at offered
  omega

theorem completion_with_migration (H A D C I : ℕ → ℕ) (a m sigma k tau : ℕ)
    (account : ∀ n, H n+D n=H 0+A n)
    (arrivals : ∀ n, A n≤a*n+sigma)
    (capacity : ∀ n, (∀ t≤n, 0<H t) → (a+m+1)*n≤C n+tau)
    (actualUse : ∀ n, (∀ t≤n, 0<H t) → C n≤D n+I n)
    (overhead : ∀ n, I n≤m*n+k) :
    ∃ t≤H 0+sigma+(k+tau)+1, H t=0 := by
  apply CollectiveContinuation.envelope_completion H A D a sigma (k+tau) account arrivals
  intro n busy
  exact capacity_after_installation C D I a m k tau n
    (capacity n busy) (actualUse n busy) (overhead n)

theorem pure_migration_is_not_work (before after discharge supplied : ℕ)
    (balance : after+discharge=before+supplied) (noSupply : supplied=0)
    (preserved : after=before) : discharge=0 := by omega

end VerificationKernel.Mechanics.Recovered.OrganizationService

end

section

/-! A scoped obstruction for positive disjoint buses, and a genuinely
overlapping construction. The shared Boolean supplier is not copied. -/
namespace VerificationKernel.Mechanics.Recovered.OrganizationCoupling
open scoped BigOperators
open CollectiveConnections

theorem pulse_conjunction (weight : ℝ) (a b c : Bool) :
    pulse weight a b c = if a ∧ b ∧ c then weight else 0 := by
  cases a <;> cases b <;> cases c <;> norm_num [pulse]

noncomputable def overlapping (w v : ℝ) (a b c d : Bool) : ℝ :=
  pulse w a b c + pulse v b c d

theorem overlapping_law (w v : ℝ) (a b c d : Bool) :
    overlapping w v a b c d =
      (if a ∧ b ∧ c then w else 0) + (if b ∧ c ∧ d then v else 0) := by
  simp only [overlapping, pulse_conjunction]

theorem first_required (w v : ℝ) : overlapping w v true true true false = w := by
  simp [overlapping_law]

theorem second_required (w v : ℝ) : overlapping w v false true true true = v := by
  simp [overlapping_law]

theorem first_forbidden (w v : ℝ) : overlapping w v true true false true = 0 := by
  simp [overlapping_law]

theorem second_forbidden (w v : ℝ) : overlapping w v true false true true = 0 := by
  simp [overlapping_law]

theorem common_suppliers (w v : ℝ) : overlapping w v true true true true = w+v := by
  simp [overlapping_law]

theorem positive_required (w v : ℝ) (hw : 0<w) (hv : 0<v) :
    0<overlapping w v true true true false ∧ 0<overlapping w v false true true true := by
  simpa only [first_required, second_required] using And.intro hw hv

theorem partition_obstruction {G : Type*} [Fintype G] [DecidableEq G]
    (weight : G → ℝ) (a b c d : G) (positive : ∀ g, 0<weight g)
    (abc : 0 < ∑ g, dividend (weight g) (decide (a=g)) (decide (b=g)) (decide (c=g)))
    (bcd : 0 < ∑ g, dividend (weight g) (decide (b=g)) (decide (c=g)) (decide (d=g)))
    (abd : (∑ g, dividend (weight g) (decide (a=g)) (decide (b=g)) (decide (d=g))) = 0) : False := by
  have habc := (positive_iff_shared weight a b c positive).mp abc
  have hbcd := (positive_iff_shared weight b c d positive).mp bcd
  have habd := (positive_iff_shared weight a b d positive).mpr
    ⟨habc.1, hbcd.1.trans hbcd.2⟩
  rw [abd] at habd
  exact (lt_irrefl 0) habd

theorem one_shared_update (update : ℕ → ℕ) (n : ℕ) :
    (update n, update n) = (fun state => (state,state)) (update n) := rfl

section Inverse
variable {I H : Type*} [DecidableEq I] [Fintype H]

noncomputable def field (edge : H → Finset I) (weight : H → ℝ) (active : Finset I) : ℝ :=
  ∑ h, if edge h ⊆ active then weight h else 0

theorem same_size_support (edge : H → Finset I) (distinct : Function.Injective edge)
    (size : ∀ h, (edge h).card=3) (h k : H) : edge h ⊆ edge k ↔ h=k := by
  constructor
  · intro hs
    apply distinct
    exact Finset.eq_of_subset_of_card_le hs (by simp [size])
  · rintro rfl
    exact Finset.Subset.refl _

theorem coefficient_exposed (edge : H → Finset I) (distinct : Function.Injective edge)
    (size : ∀ h, (edge h).card=3) (weight : H → ℝ) (h : H) :
    field edge weight (edge h) = weight h := by
  classical
  simp only [field, same_size_support edge distinct size]
  simp

theorem proper_subset_silent (edge : H → Finset I) (size : ∀ h, (edge h).card=3)
    (weight : H → ℝ) (active : Finset I) (small : active.card<3) :
    field edge weight active = 0 := by
  apply Finset.sum_eq_zero
  intro h hh
  have no : ¬edge h ⊆ active := by
    intro hs
    have hc := Finset.card_le_card hs
    rw [size h] at hc
    omega
  exact if_neg no

theorem unique_coefficients (edge : H → Finset I) (distinct : Function.Injective edge)
    (size : ∀ h, (edge h).card=3) (left right : H → ℝ)
    (same : ∀ active, field edge left active = field edge right active) : left=right := by
  funext h
  have he := same (edge h)
  simpa only [coefficient_exposed edge distinct size] using he

theorem coefficient_change (edge : H → Finset I) (before after : H → ℝ)
    (active : Finset I) :
    field edge after active - field edge before active =
      field edge (fun h => after h-before h) active := by
  unfold field
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  split_ifs <;> ring

end Inverse

end VerificationKernel.Mechanics.Recovered.OrganizationCoupling

end

section

/-! A change budget from actual learned error, compatibility and installed
source fanout. Hidden target error is an analysis potential, never controller
ingress. This does not assert sampling coverage or resource availability. -/
namespace VerificationKernel.Mechanics.Recovered.OrganizationChangeBudget

def tail (maximum reads : ℕ) (stale : Bool) := if stale then maximum+1 else reads
def potential (maximum error reads : ℕ) (stale : Bool) :=
  (maximum+2)*error + tail maximum reads stale

theorem tail_bound (m r : ℕ) (s : Bool) (hr : r ≤ m) : tail m r s ≤ m+1 := by
  cases s <;> simp [tail] <;> omega

theorem observed_drop (m e e' r r' : ℕ) (s s' : Bool) (changed : e'<e) (hr : r'≤m) :
    potential m e' r' s' < potential m e r s := by
  have h := Nat.mul_le_mul_left (m+2) changed
  rw [Nat.mul_succ] at h
  have ht := tail_bound m r' s' hr
  unfold potential
  omega

theorem forced_install (m e old new : ℕ) (admitted : new≤m) :
    potential m e new false < potential m e old true := by
  simp [potential,tail]; omega

theorem elective_install (m e old new : ℕ) (strict : new<old) :
    potential m e new false < potential m e old false := by
  simp [potential,tail,strict]

theorem drift_charge (m e e' r variation : ℕ) (s : Bool) (moved : e'≤e+variation) :
    potential m e' r s ≤ potential m e r s + (m+2)*variation := by
  have h := Nat.mul_le_mul_left (m+2) moved
  rw [Nat.mul_add] at h
  unfold potential
  omega

/-- Sum the actual one-step credit, including cost movement between samples. -/
theorem installation_envelope (installed credit movement : ℕ → ℕ)
    (start : installed 0=0) (origin : movement 0=0)
    (step : ∀ t, installed (t+1)+credit (t+1)+movement t ≤
      installed t+credit t+movement (t+1)) (n : ℕ) :
    installed n ≤ credit 0 + movement n := by
  have inv : ∀ t, installed t + credit t ≤ credit 0 + movement t := by
    intro t; induction t with
    | zero => simp [start, origin]
    | succ t ih => have h := step t; omega
  have h := inv n; omega

theorem dominated_with_installation (old new installation actualOld actualNew : ℝ)
    (field : old ≤ new) (price : 1/256 ≤ installation)
    (lo : |actualOld-old| ≤ 1/1024) (hi : |actualNew-(new+installation)| ≤ 1/1024) :
    actualOld < actualNew := by
  have a := (abs_le.mp lo).2
  have b := (abs_le.mp hi).1
  linarith

end VerificationKernel.Mechanics.Recovered.OrganizationChangeBudget

end

section

/-! Application obligations: a four-member positive threshold bus, selection
through native rounding on a shared activity fiber, inherited fine priority,
and non-idleness under a bounded learned load. No trained-source premise or
physical availability is obtained merely by proving these implications. -/
namespace VerificationKernel.Mechanics.Recovered.OrganizationApplication
open scoped BigOperators

theorem four_member_bus (w : ℝ) (a b c d : Bool) :
    w * (max 0 ((if a then 1 else 0)+(if b then 1 else 0)+
      (if c then 1 else 0)+(if d then 1 else 0)-2))^2 =
    (if a ∧ b ∧ c then w else 0)+(if a ∧ b ∧ d then w else 0)+
    (if a ∧ c ∧ d then w else 0)+(if b ∧ c ∧ d then w else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num <;> ring

/-- Once the common field is fixed, a genuine private cost gap survives the
one final native store. The result preserves complete tie membership too. -/
theorem native_private_fiber {J : Type*} [Fintype J] (best other : J → ℝ)
    (common : ℝ) (native : ℝ → ℝ)
    (gap : ∀ j, best j = other j ∨ best j + 1/4 ≤ other j)
    (left : |native (common + ∑ j, best j) - (common + ∑ j, best j)| ≤ 1/64)
    (right : |native (common + ∑ j, other j) - (common + ∑ j, other j)| ≤ 1/64) :
    native (common + ∑ j, best j) ≤ native (common + ∑ j, other j) ∧
    (native (common + ∑ j, best j) = native (common + ∑ j, other j) ↔
      ∀ j, best j = other j) := by
  classical
  by_cases same : ∀ j, best j = other j
  · have eq := funext same
    subst other
    simp
  · obtain ⟨i,hi⟩ := not_forall.mp same
    have nonnegative : ∀ j, 0 ≤ other j-best j := by
      intro j
      rcases gap j with h | h <;> linarith
    have one := Finset.single_le_sum (f := fun j => other j-best j)
      (fun j _ => nonnegative j) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib] at one
    have actual := (gap i).resolve_left hi
    have l := (abs_le.mp left).2
    have r := (abs_le.mp right).1
    have strict : native (common + ∑ j, best j) < native (common + ∑ j, other j) := by linarith
    exact ⟨le_of_lt strict, iff_of_false (ne_of_lt strict) same⟩

/-- At the first unequal activity digit, an idle digit precedes every actual
nonidle attaining index. Previous identical private choices form `prefix`. -/
theorem fine_priority (leading idleTail activeTail place digit : ℕ)
    (bounded : idleTail < place) (positive : 0 < digit) :
    leading+idleTail < leading+digit*place+activeTail := by
  have h : place ≤ digit*place := by simpa using Nat.mul_le_mul_right place positive
  omega

theorem learned_singleton_margin (charge contact : ℝ)
    (load : charge ≤ 5/8) (width : contact ≤ 1/8) :
    2+contact < 4-charge := by linarith

end VerificationKernel.Mechanics.Recovered.OrganizationApplication

end

section

namespace VerificationKernel.Mechanics.Recovered.OrganizationLiveService

/-- Service windows are in original ticks, including any zero reached
inside a block. Busy at the two endpoints alone would not suffice. -/
theorem block_completion (H A D C I : ℕ → ℕ) (a m sigma k tau width : ℕ)
    (account : ∀ t, H t + D t = H 0 + A t)
    (arrivals : ∀ n, A (width*n) ≤ a*n + sigma)
    (offered : ∀ n, (∀ t ≤ width*n, 0 < H t) → (a+m+1)*n ≤ C (width*n)+tau)
    (used : ∀ n, (∀ t ≤ width*n, 0 < H t) → C (width*n) ≤ D (width*n)+I (width*n))
    (overhead : ∀ n, I (width*n) ≤ m*n+k) :
    ∃ t ≤ width*(H 0+sigma+(k+tau)+1), H t=0 := by
  classical
  let n := H 0+sigma+(k+tau)+1
  by_contra neg
  push Not at neg
  have busy : ∀ t ≤ width*n, 0 < H t := by
    intro t ht; exact Nat.pos_of_ne_zero (neg t ht)
  have cap := OrganizationService.capacity_after_installation
    (fun j => C (width*j)) (fun j => D (width*j)) (fun j => I (width*j))
    a m k tau n (offered n busy) (used n busy) (overhead n)
  have h := account (width*n)
  have arr := arrivals n
  have exp : (a+1)*n = a*n+n := by ring
  change (a+1)*n ≤ D (width*n)+(k+tau) at cap
  rw [exp] at cap
  have pos := busy (width*n) (le_refl _)
  dsimp [n] at *
  omega

theorem bounded_drift_overhead (installed credit variation : ℕ → ℕ)
    (M v burst width : ℕ)
    (cert : ∀ n, installed n ≤ credit 0 + (M+2)*variation n)
    (drift : ∀ n, variation (width*n) ≤ v*n+burst) (n : ℕ) :
    installed (width*n) ≤ ((M+2)*v)*n + (credit 0 + (M+2)*burst) := by
  have h := Nat.mul_le_mul_left (M+2) (drift n)
  have q := cert (width*n)
  rw [Nat.mul_add, ← Nat.mul_assoc] at h
  omega

end VerificationKernel.Mechanics.Recovered.OrganizationLiveService

end

section

/-! Binding a noncontiguous, possibly shared numerical realization. A mapped
node need not have its own target slot; the same target can serve two source
reads if both ordered native equations really hold. This covers pure values,
not duplication, deletion or reordering of actual effects. -/
namespace VerificationKernel.Mechanics.Recovered.OrganizationGraph

theorem interleaved_shared_read {V Slot : Type*} (N : ℕ) (parents : ℕ → List ℕ)
    (localOp : ℕ → List V → V) (before : ℕ → V) (after : Slot → V) (atSlot : ℕ → Slot)
    (causal : ∀ i : ℕ, i < N → ∀ j ∈ parents i, j < i)
    (source : ∀ i : ℕ, i < N → before i = localOp i ((parents i).map before))
    (target : ∀ i : ℕ, i < N → after (atSlot i) = localOp i ((parents i).map (fun j => after (atSlot j)))) :
    ∀ i : ℕ, i < N → before i = after (atSlot i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rw [source i hi, target i hi]
    congr 1
    apply List.map_congr_left
    intro j hj
    exact ih j (causal i hi j hj) (lt_trans (causal i hi j hj) hi)

theorem fuse_into_native_sum {V T : Type*} (step : V → T → V) (z : V) (first later : List T)
    (boundary : V → V) (exactContact : boundary (first.foldl step z) = first.foldl step z) :
    later.foldl step (boundary (first.foldl step z)) = (first++later).foldl step z := by
  simp only [exactContact, List.foldl_append]

theorem common_record_exposures (a b c d : Bool) :
    ((b && c) && a, (a && d) && b, (a && d) && c, (b && c) && d) =
    (a && b && c, a && b && d, a && c && d, b && c && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The one numerical store after private aggregation may not create an
extra tie; the ingress is at an actual common field and has a private gap. -/
theorem native_contact_budget (contacts : List ℝ)
    (extent : contacts.length ≤ 32)
    (width : ∀ x ∈ contacts, |x| ≤ 1/32768) : |contacts.sum| ≤ 1/1024 := by
  have bound : ∀ xs : List ℝ, (∀ x ∈ xs, |x| ≤ 1/32768) →
        |xs.sum| ≤ (xs.length : ℝ) * (1/32768) := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih =>
      intro hx
      have a := hx x (by simp)
      have b := ih (fun y hy => hx y (by simp [hy]))
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have t := abs_add_le x xs.sum
      linarith
  have h := bound contacts width
  have n : (contacts.length : ℝ) ≤ 32 := by exact_mod_cast extent
  linarith

end VerificationKernel.Mechanics.Recovered.OrganizationGraph

end

section

namespace VerificationKernel.Mechanics.Recovered.OrganizationEffect
open scoped BigOperators

theorem read_charge_dominance {J : Type*} [Fintype J]
    (activity price old new : J → ℝ) (a : ∀ i, 0 ≤ activity i)
    (p : ∀ i, 0 ≤ price i) (reads : ∀ i, old i ≤ new i) :
    ∑ i, (activity i*price i)*old i ≤ ∑ i, (activity i*price i)*new i := by
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (reads i) (mul_nonneg (a i) (p i))

theorem four_setup_capacity (a b c d : Bool) :
    ((if a then 1 else 0)+(if b then 1 else 0)+(if c then 1 else 0)+
      (if d then 1 else 0) : ℕ) ≤ 1 ↔
    ¬((a ∧ b) ∨ (a ∧ c) ∨ (a ∧ d) ∨ (b ∧ c) ∨ (b ∧ d) ∨ (c ∧ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Effect exclusivity follows from the ONE actual awarded organization.
In particular a proposed action of a newly selected graph is not yet work. -/
theorem selective_effect {J : Type*} (selected : Option J) (same : J → Bool) :
    (((selected.map same).getD false && (selected.map (fun i => !(same i))).getD false) = false) ∧
    (((selected.map same).getD false || (selected.map (fun i => !(same i))).getD false) = selected.isSome) := by
  cases selected with
  | none => simp
  | some i => cases h : same i <;> simp [h]

end VerificationKernel.Mechanics.Recovered.OrganizationEffect

namespace VerificationKernel.Mechanics.Recovered.OrganizationEffect
open scoped BigOperators
open CollectiveConnections

theorem third_order_contact (e : Fin 8 → ℝ) (width : ℝ)
    (contact : ∀ i, |e i| ≤ width) : |∑ i, e i| ≤ 8*width := by
  calc
    |∑ i, e i| ≤ ∑ i, |e i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 8, width := Finset.sum_le_sum (fun i _ => contact i)
    _ = 8*width := by simp

/-- Even approximate matching fails when one positive triple forces two
other triples to have an identical dividend but their required intervals
are disjoint. Native widths of BOTH targets must be charged by the caller. -/
theorem robust_partition_gap {G : Type*} [Fintype G] [DecidableEq G]
    (w : G → ℝ) (a b c d : G) (positive : ∀ g, 0 < w g)
    (l m width : ℝ) (separated : 2*width < l) (detected : width < m)
    (abc : |(∑ g, dividend (w g) (decide (a=g)) (decide (b=g)) (decide (c=g))) - l| ≤ width)
    (bcd : |(∑ g, dividend (w g) (decide (b=g)) (decide (c=g)) (decide (d=g))) - m| ≤ width)
    (abd : |∑ g, dividend (w g) (decide (a=g)) (decide (b=g)) (decide (d=g))| ≤ width) : False := by
  have lo := (abs_le.mp bcd).1
  have pos : 0 < ∑ g, dividend (w g) (decide (b=g)) (decide (c=g)) (decide (d=g)) := by linarith
  have eq := ((positive_iff_shared w b c d positive).mp pos).2
  rw [← eq] at abd
  have lower := (abs_le.mp abc).1
  have upper := (abs_le.mp abd).2
  linarith

end VerificationKernel.Mechanics.Recovered.OrganizationEffect

end

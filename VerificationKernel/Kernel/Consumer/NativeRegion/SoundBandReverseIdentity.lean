import VerificationKernel.Kernel.Discovery.InternalCommunication
import VerificationKernel.Kernel.Consumer.NativeRegion.SoundBandMovingIdeal

/-! Joint-part gate enclosures and reverse-bound graph identities along chains. -/

section
namespace VerificationKernel.Mechanics.Recovered.SoundBand
open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

/-! Quantitative gate interaction: connecting mode-law gates to `InternalInteractionFormation`. -/

/-- **No gate, no interaction formed:** if the rectifier's sign read has no gate across the four corners `u`, `u + b`, `u + c`, and `u + b + c + h`, then the outgoing joint part equals the frame slope times the incoming joint part `h`. -/
theorem joint_part_of_noGate (u b c h : ℝ)
    (nogate : NoGateOn rectifierModes.selector u {u + b, u + c, u + b + c + h}) :
    InternalInteractionFormation.mixed (InternalInteractionFormation.R u)
        (InternalInteractionFormation.R (u + b)) (InternalInteractionFormation.R (u + c))
        (InternalInteractionFormation.R (u + b + c + h)) =
      cond (rectifierModes.selector u) 1 0 * h := by
  have sel : ∀ x : ℝ, rectifierModes.selector x = decide (0 < x) := fun _ => rfl
  have hb := nogate (u + b) (by simp)
  have hc := nogate (u + c) (by simp)
  have hd := nogate (u + b + c + h) (by simp)
  simp only [sel] at hb hc hd ⊢
  unfold InternalInteractionFormation.mixed InternalInteractionFormation.R
  by_cases hu : 0 < u
  · rw [decide_eq_true hu] at hb hc hd ⊢
    rw [max_eq_left (of_decide_eq_true hb).le, max_eq_left (of_decide_eq_true hc).le,
      max_eq_left (of_decide_eq_true hd).le, max_eq_left hu.le, cond_true]
    ring
  · rw [decide_eq_false hu] at hb hc hd ⊢
    rw [max_eq_right (not_lt.1 (of_decide_eq_false hb)), max_eq_right (not_lt.1 (of_decide_eq_false hc)),
      max_eq_right (not_lt.1 (of_decide_eq_false hd)), max_eq_right (not_lt.1 hu), cond_false]
    ring

/-- **The gate's quantitative overlap:** the magnitude of the joint part formed by a rectifier from zero incoming interaction equals `InternalInteractionFormation.overlap`, the portion of the first move's span carried across the threshold by the second move. -/
theorem abs_mixed_eq_overlap (u b c : ℝ) :
    |InternalInteractionFormation.mixed (InternalInteractionFormation.R u)
        (InternalInteractionFormation.R (u + b)) (InternalInteractionFormation.R (u + c))
        (InternalInteractionFormation.R (u + b + c))| = InternalInteractionFormation.overlap u b c := by
  have hnn : 0 ≤ InternalInteractionFormation.overlap u b c := le_max_left _ _
  rw [InternalInteractionFormation.signed_overlap, abs_mul, abs_of_nonneg hnn]
  split_ifs <;> simp

/-- **Off the gates the overlap vanishes:** with no gate across the four additive corners, the rectifier forms no joint part and its overlap is zero (`joint_part_of_noGate` via `abs_mixed_eq_overlap`). -/
theorem overlap_eq_zero_of_noGate (u b c : ℝ)
    (nogate : NoGateOn rectifierModes.selector u {u + b, u + c, u + b + c}) :
    InternalInteractionFormation.overlap u b c = 0 := by
  have h0 := joint_part_of_noGate u b c 0 (by simpa only [add_zero] using nogate)
  rw [add_zero, mul_zero] at h0
  rw [← abs_mixed_eq_overlap, h0, abs_zero]

/-- **A positive overlap is a gate**: where the rectifier forms a joint part, one of the moves to the
three other corners is a gate of its sign read in the mode law's own sense (`noGateOn_iff_not_isGate`). -/
theorem gate_of_overlap_pos {u b c : ℝ} (hpos : 0 < InternalInteractionFormation.overlap u b c) :
    ∃ q ∈ ({u + b, u + c, u + b + c} : Set ℝ),
      (readModes rectifierModes.selector).IsGate {u} (fun _ => q) := by
  by_contra hno
  have h := overlap_eq_zero_of_noGate u b c
    ((noGateOn_iff_not_isGate _ _ _).2 fun q hq hg => hno ⟨q, hq, hg⟩)
  linarith

/-- **The interaction fan's bound is one instance of `complete_enclosure`**: a joint part carried by a secant and formed at each store stays inside the recursive envelope. -/
theorem joint_part_enclosure (hj φ S bφ bS env : ℕ → ℝ) (h0 : hj 0 = 0)
    (rec : ∀ n, hj (n + 1) = S n * hj n + φ n) (hφ : ∀ n, |φ n| ≤ bφ n) (hS : ∀ n, |S n| ≤ bS n)
    (henv0 : env 0 = 0) (henv : ∀ n, env (n + 1) = bφ n + bS n * env n) :
    ∀ n, |hj n| ≤ env n := by
  have one : ∀ (F : ℕ → ℝ) (m : ℕ) (x : ℕ → ℝ),
      ∑ k ∈ Finset.range (m + 1), (if k = m then F m else 0) * x k = F m * x m := by
    intro F m x
    rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hm
      simp at hm
  refine AdjointResidualSweep.complete_enclosure hj (fun n => match n with | 0 => 0 | m + 1 => φ m)
    (fun n => match n with | 0 => 0 | m + 1 => bφ m) env
    (fun n k => match n with | 0 => 0 | m + 1 => if k = m then S m else 0)
    (fun n k => match n with | 0 => 0 | m + 1 => if k = m then bS m else 0) ?_ ?_ ?_ ?_
  · intro n
    cases n with
    | zero => simp [h0]
    | succ m =>
        show hj (m + 1) = φ m + ∑ k ∈ Finset.range (m + 1), (if k = m then S m else 0) * hj k
        rw [one, rec]
        ring
  · intro n
    cases n with
    | zero => simp [henv0]
    | succ m =>
        show env (m + 1) = bφ m + ∑ k ∈ Finset.range (m + 1), (if k = m then bS m else 0) * env k
        rw [one, henv]
  · intro n
    cases n with
    | zero => simp
    | succ m => exact hφ m
  · intro n k hk
    cases n with
    | zero => exact absurd hk (Nat.not_lt_zero k)
    | succ m =>
        show |(if k = m then S m else 0)| ≤ (if k = m then bS m else 0)
        split_ifs
        · exact hS m
        · simp

/-- Concrete witnesses for interaction formation: an active element with no gate (preserving incoming joint part), a threshold-crossing pair with strictly positive overlap, and a bounded recursive envelope. -/
example : InternalInteractionFormation.mixed (InternalInteractionFormation.R 1)
      (InternalInteractionFormation.R (1 + 1 / 4)) (InternalInteractionFormation.R (1 + 1 / 4))
      (InternalInteractionFormation.R (1 + 1 / 4 + 1 / 4 + 1 / 4)) = 1 / 4 ∧
    0 < InternalInteractionFormation.overlap 1 (-2) (-2) ∧
    ∀ n, |@Nat.rec (fun _ => ℝ) 0 (fun _ x => 1 / 2 * x + 1) n| ≤
      @Nat.rec (fun _ => ℝ) 0 (fun _ x => 1 / 2 * x + 1) n := by
  refine ⟨?_, ?_, ?_⟩
  · have hng : NoGateOn rectifierModes.selector 1 {1 + 1 / 4, 1 + 1 / 4, 1 + 1 / 4 + 1 / 4 + 1 / 4} := by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      have hq' : (0 : ℝ) < q := by rcases hq with rfl | rfl | rfl <;> norm_num
      show decide (0 < q) = decide ((0 : ℝ) < 1)
      rw [decide_eq_true hq', decide_eq_true one_pos]
    rw [joint_part_of_noGate 1 (1 / 4) (1 / 4) (1 / 4) hng]
    show cond (decide ((0 : ℝ) < 1)) 1 0 * (1 / 4 : ℝ) = 1 / 4
    rw [decide_eq_true one_pos, cond_true, one_mul]
  · norm_num [InternalInteractionFormation.overlap, max_def, min_def]
  · exact joint_part_enclosure (fun n => @Nat.rec (fun _ => ℝ) 0 (fun _ x => 1 / 2 * x + 1) n)
      (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1) (fun _ => 1 / 2)
      (fun n => @Nat.rec (fun _ => ℝ) 0 (fun _ x => 1 / 2 * x + 1) n) rfl
      (fun _ => rfl) (fun _ => by norm_num) (fun _ => by norm_num) rfl (fun _ => add_comm _ _)

/-! The reverse identity along a chain. -/

/-- **The reverse identity at a chain, with any covectors** (RV1's chain case). -/
theorem reverse_identity_chain {α β : Type*} [AddCommGroup α] [AddCommGroup β] (f : ℕ → α → α)
    (L : ℕ → α →+ α) (w : α →+ β) (g : ℕ → α →+ β) (n : ℕ) :
    w (flow f n 0 0) =
      ∑ k ∈ Finset.range n, g (k + 1) (f k (flow f k 0 0) - L k (flow f k 0 0)) +
        (∑ k ∈ Finset.range n, (g (k + 1) (L k (flow f k 0 0)) - g k (flow f k 0 0)) +
          (w (flow f n 0 0) - g n (flow f n 0 0))) := by
  have tele : ∑ k ∈ Finset.range n, (g (k + 1) (flow f (k + 1) 0 0) - g k (flow f k 0 0)) =
      g n (flow f n 0 0) - g 0 (flow f 0 0 0) :=
    Finset.sum_range_sub (fun k => g k (flow f k 0 0)) n
  have step : ∀ k ∈ Finset.range n, g (k + 1) (flow f (k + 1) 0 0) - g k (flow f k 0 0) =
      g (k + 1) (f k (flow f k 0 0) - L k (flow f k 0 0)) +
        (g (k + 1) (L k (flow f k 0 0)) - g k (flow f k 0 0)) := by
    intro k _
    rw [flow_succ_left f (Nat.zero_le k), map_sub]
    abel
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, flow_self, (g 0).map_zero, sub_zero] at tele
  rw [← add_assoc, tele]
  abel

/-- **Reverse identity equals the read of the switch-term fan:** for any covector family, the first-order sum and the adjoint-residual sum of `reverse_identity_chain` together equal `w` applied to `reference_deviation_fan`. -/
theorem reverse_identity_eq_fan {α β : Type*} [AddCommGroup α] [AddCommGroup β] (f : ℕ → α → α)
    (L : ℕ → α →+ α) (w : α →+ β) (g : ℕ → α →+ β) (n : ℕ) :
    ∑ k ∈ Finset.range n, g (k + 1) (f k (flow f k 0 0) - L k (flow f k 0 0)) +
        (∑ k ∈ Finset.range n, (g (k + 1) (L k (flow f k 0 0)) - g k (flow f k 0 0)) +
          (w (flow f n 0 0) - g n (flow f n 0 0))) =
      w (-∑ k ∈ Finset.range n,
        flow (fun k => L k) n (k + 1) (L k (flow f k 0 0) - f k (flow f k 0 0))) := by
  rw [← reference_deviation_fan f L n]
  exact (reverse_identity_chain f L w g n).symm

/-- The flow of additive stages, as an additive map: the reference suffix a covector is carried
back through. -/
def flowHom {α : Type*} [AddCommGroup α] (L : ℕ → α →+ α) (n m : ℕ) : α →+ α where
  toFun := flow (fun k => L k) n m
  map_zero' := by
    show flow (fun k => L k) n m 0 = 0
    unfold flow
    induction n - m with
    | zero => rfl
    | succ k ih => simp only [stageRun, ih, map_zero]
  map_add' := fun x y => by
    show flow (fun k => L k) n m (x + y) = flow (fun k => L k) n m x + flow (fun k => L k) n m y
    unfold flow
    induction n - m with
    | zero => rfl
    | succ k ih => simp only [stageRun, ih, map_add]

/-- **Zero residual for the exact adjoint:** pulling `w` back through `flowHom L n k` satisfies the adjoint recursion identically, so every node's adjoint residual vanishes. -/
theorem exact_adjoint_residual {α β : Type*} [AddCommGroup α] [AddCommGroup β] (L : ℕ → α →+ α)
    (w : α →+ β) {n k : ℕ} (hk : k < n) (y : α) :
    (w.comp (flowHom L n (k + 1))) (L k y) - (w.comp (flowHom L n k)) y = 0 := by
  have e := flow_succ_right (fun k => (L k : α → α)) hk y
  exact sub_eq_zero.2 (congrArg (fun x => w x) e.symm)

/-- **Reverse identity at the exact adjoint:** setting `g k = w ∘ flowHom L n k` eliminates all adjoint residuals and reduces the reverse identity to the read of the reference-carried injection fan. -/
theorem reverse_identity_exact_adjoint {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    (f : ℕ → α → α) (L : ℕ → α →+ α) (w : α →+ β) (n : ℕ) :
    w (flow f n 0 0) = ∑ k ∈ Finset.range n,
      w (flow (fun k => L k) n (k + 1) (f k (flow f k 0 0) - L k (flow f k 0 0))) := by
  have h : w (flow f n 0 0) =
      ∑ k ∈ Finset.range n,
          (w.comp (flowHom L n (k + 1))) (f k (flow f k 0 0) - L k (flow f k 0 0)) +
        (∑ k ∈ Finset.range n, ((w.comp (flowHom L n (k + 1))) (L k (flow f k 0 0)) -
            (w.comp (flowHom L n k)) (flow f k 0 0)) +
          (w (flow f n 0 0) - (w.comp (flowHom L n n)) (flow f n 0 0))) :=
    reverse_identity_chain f L w (fun k => w.comp (flowHom L n k)) n
  have res : ∑ k ∈ Finset.range n, ((w.comp (flowHom L n (k + 1))) (L k (flow f k 0 0)) -
      (w.comp (flowHom L n k)) (flow f k 0 0)) = 0 := by
    exact Finset.sum_eq_zero fun k hk => exact_adjoint_residual L w (Finset.mem_range.1 hk) _
  have fin : w (flow f n 0 0) - (w.comp (flowHom L n n)) (flow f n 0 0) = 0 := by
    have e := flow_self (fun k => (L k : α → α)) n (flow f n 0 0)
    exact sub_eq_zero.2 (congrArg (fun x => w x) e.symm)
  rw [res, fin, add_zero, add_zero] at h
  exact h

/-- **The fan of a read with arbitrary rows: the reverse identity indexed by stage and element.** -/
theorem reverse_read_fan {α ι : Type*} [AddCommGroup α] (C : Finset ι) (f : ℕ → α → α)
    (L : ℕ → α →+ α) (n : ℕ) (read : α →+ ℝ) (g : ℕ → α →+ ℝ) (coord : ι → α →+ ℝ) (row δ : ℕ → ι → ℝ)
    (hlast : ∀ y, g n y = read y)
    (hrow : ∀ k < n, ∀ y, g (k + 1) y = ∑ i ∈ C, row k i * coord i y)
    (hδ : ∀ k < n, ∀ i ∈ C, |coord i (L k (flow f k 0 0) - f k (flow f k 0 0))| ≤ δ k i) :
    read (flow f n 0 0) =
        -∑ k ∈ Finset.range n, ∑ i ∈ C,
            row k i * coord i (L k (flow f k 0 0) - f k (flow f k 0 0)) +
          ∑ k ∈ Finset.range n, (g (k + 1) (L k (flow f k 0 0)) - g k (flow f k 0 0)) ∧
      |read (flow f n 0 0)| ≤ ∑ k ∈ Finset.range n, ∑ i ∈ C, |row k i| * δ k i +
          ∑ k ∈ Finset.range n, |g (k + 1) (L k (flow f k 0 0)) - g k (flow f k 0 0)| := by
  have h : read (flow f n 0 0) =
      -∑ k ∈ Finset.range n, ∑ i ∈ C,
          row k i * coord i (L k (flow f k 0 0) - f k (flow f k 0 0)) +
        ∑ k ∈ Finset.range n, (g (k + 1) (L k (flow f k 0 0)) - g k (flow f k 0 0)) := by
    have e := reverse_identity_chain f L read g n
    rw [hlast, sub_self, add_zero] at e
    rw [e]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hrow k (Finset.mem_range.1 hk), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_neg, ← map_neg, neg_sub]
  refine ⟨h, ?_⟩
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ (Finset.abs_sum_le_sum_abs _ _))
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hw := weighted_store_defect C (fun i => |row k i|) (δ k)
    (fun i => coord i (L k (flow f k 0 0) - f k (flow f k 0 0))) (fun _ => 0) (fun i _ => abs_nonneg _)
    (fun i hi => by rw [sub_zero]; exact hδ k (Finset.mem_range.1 hk) i hi)
  refine (Finset.sum_le_sum fun i _ => ?_).trans hw
  show |row k i * coord i (L k (flow f k 0 0) - f k (flow f k 0 0))| ≤
    |row k i| * |coord i (L k (flow f k 0 0) - f k (flow f k 0 0)) - 0|
  rw [abs_mul, sub_zero]

/-- **The reverse identity on a graph** (RV1 as the proof line writes it, scalarized as `complete_enclosure` is). -/
theorem reverse_identity_graph (N : ℕ) (delta inj w g : ℕ → ℝ) (L : ℕ → ℕ → ℝ)
    (identity : ∀ n < N, delta n = inj n + ∑ k ∈ Finset.range n, L n k * delta k) :
    ∑ j ∈ Finset.range N, w j * delta j =
      ∑ n ∈ Finset.range N, g n * inj n +
        ∑ j ∈ Finset.range N,
          (w j + ∑ n ∈ (Finset.range N).filter (fun n => j < n), g n * L n j - g j) * delta j := by
  have swap : ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range n, g n * (L n k * delta k) =
      ∑ j ∈ Finset.range N, ∑ n ∈ (Finset.range N).filter (fun n => j < n),
        g n * (L n j * delta j) := by
    refine Finset.sum_comm' fun n k => ?_
    simp only [Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨hn, hk⟩
      exact ⟨⟨hn, hk⟩, lt_trans hk hn⟩
    · rintro ⟨⟨hn, hk⟩, -⟩
      exact ⟨hn, hk⟩
  have hg : ∑ j ∈ Finset.range N, g j * delta j =
      ∑ n ∈ Finset.range N, g n * inj n +
        ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range n, g n * (L n k * delta k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.mul_sum, ← mul_add, ← identity n (Finset.mem_range.1 hn)]
  have hres : ∑ j ∈ Finset.range N,
      (w j + ∑ n ∈ (Finset.range N).filter (fun n => j < n), g n * L n j - g j) * delta j =
      ∑ j ∈ Finset.range N, w j * delta j +
          ∑ j ∈ Finset.range N, ∑ n ∈ (Finset.range N).filter (fun n => j < n),
            g n * (L n j * delta j) -
        ∑ j ∈ Finset.range N, g j * delta j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_mul, add_mul, Finset.sum_mul]
    simp only [mul_assoc]
  rw [hres, hg, swap]
  ring

/-- **Reverse bound on a directed acyclic graph:** given injection bounds `b n` and read-coefficient bounds `A n k`, any covector family bounds the deviation read by its injection sum plus the adjoint residuals weighted against `complete_enclosure`. -/
theorem reverse_bound_graph (N : ℕ) (delta inj w g b env : ℕ → ℝ) (L A : ℕ → ℕ → ℝ)
    (identity : ∀ n, delta n = inj n + ∑ k ∈ Finset.range n, L n k * delta k)
    (recurrence : ∀ n, env n = b n + ∑ k ∈ Finset.range n, A n k * env k)
    (hb : ∀ n, |inj n| ≤ b n) (hA : ∀ n k, k < n → |L n k| ≤ A n k) :
    |∑ j ∈ Finset.range N, w j * delta j| ≤
      ∑ n ∈ Finset.range N, |g n| * b n +
        ∑ j ∈ Finset.range N,
          |w j + ∑ n ∈ (Finset.range N).filter (fun n => j < n), g n * L n j - g j| * env j := by
  have henv := AdjointResidualSweep.complete_enclosure delta inj b env L A identity recurrence hb hA
  rw [reverse_identity_graph N delta inj w g L fun n _ => identity n]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb n) (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (henv j) (abs_nonneg _)

/-- The graph forms inhabited: every node reads every earlier node with coefficient `1` and injects
`1`, so the deviations are the powers of two and so is their envelope; any read and any covectors. -/
example (N : ℕ) (w g : ℕ → ℝ) :
    |∑ j ∈ Finset.range N, w j * (2 : ℝ) ^ j| ≤
      ∑ n ∈ Finset.range N, |g n| * 1 +
        ∑ j ∈ Finset.range N,
          |w j + ∑ n ∈ (Finset.range N).filter (fun n => j < n), g n * 1 - g j| * (2 : ℝ) ^ j := by
  have id2 : ∀ n : ℕ, (2 : ℝ) ^ n = 1 + ∑ k ∈ Finset.range n, 1 * (2 : ℝ) ^ k := by
    intro n
    simp only [one_mul]
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) n]
    ring
  exact reverse_bound_graph N (fun n => 2 ^ n) (fun _ => 1) w g (fun _ => 1) (fun n => 2 ^ n)
    (fun _ _ => 1) (fun _ _ => 1) id2 id2 (fun _ => by simp) (fun _ _ _ => by simp)

end VerificationKernel.Mechanics.Recovered.SoundBand
end

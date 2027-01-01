import VerificationKernel.Kernel.Consumer.NativeRegion.SoundBandReverseIdentity

/-! Source-order chain passes (`ChainPass`), rectifier and sigmoid slopes, and charge uniqueness/minimality. -/

section
namespace VerificationKernel.Mechanics.Recovered.SoundBand
open VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

/-! The pass along a chain: the source-order forward pass formalized as a theorem. -/

/-- **A chain with elements, for the pass:** the data read by the source-order pass. -/
structure ChainPass (α ι M : Type*) [AddCommGroup α] where
  /-- The elements of every stage. -/
  C : Finset ι
  /-- The realized deviation stages. -/
  dev : ℕ → α → α
  /-- The reference stages. -/
  ref : ℕ → α →+ α
  /-- An element's output, read from a deviation. -/
  coord : ι → α →+ ℝ
  /-- An element's pre-activation deviation at a stage, read from the deviation entering the stage. -/
  pre : ℕ → ι → α →+ ℝ
  /-- An element's ideal pre-activation at a stage. -/
  ideal : ℕ → ι → ℝ
  /-- An element's selector at a stage, on its pre-activation. -/
  sel : ℕ → ι → ℝ → M
  /-- `row k i j l`: element `i`'s pre-activation read at stage `k`, carried back through the reference
  stages after stage `j`, at element `l`. -/
  row : ℕ → ι → ℕ → ι → ℝ
  /-- An element's dialect defect at a stage. -/
  defect : ℕ → ι → ℝ
  /-- An element's selector charge at a stage, as a function of its entering band. -/
  gate : ℕ → ι → ℝ → ℝ

namespace ChainPass

variable {α ι M : Type*} [AddCommGroup α] (P : ChainPass α ι M)

/-- The band entering element `i` of stage `k`, from a table `c` of the earlier stages' charges: the
element's reference rows against those charges. -/
def bandOf (c : ℕ → ι → ℝ) (k : ℕ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.range k, ∑ l ∈ P.C, |P.row k i j l| * c j l

open Classical in
/-- An element's charge at its entering band `B`: its defect, plus its selector's charge at `B` when its
selector has a gate on the ball of radius `B` about its ideal pre-activation. -/
noncomputable def chargeAt (k : ℕ) (i : ι) (B : ℝ) : ℝ :=
  P.defect k i +
    if NoGateOn (P.sel k i) (P.ideal k i) (Metric.closedBall (P.ideal k i) B) then 0 else P.gate k i B

/-- The pass up to stage `k`: the charges of the stages before `k`, computed in the source order. -/
noncomputable def table : ℕ → ℕ → ι → ℝ
  | 0 => fun _ _ => 0
  | k + 1 => fun j i => if j < k then table k j i else P.chargeAt k i (P.bandOf (table k) k i)

/-- **The pass's charge** of element `i` at stage `k`. -/
noncomputable def charge (k : ℕ) (i : ι) : ℝ := P.table (k + 1) k i

/-- **The pass's band** entering element `i` of stage `k`. -/
noncomputable def band (k : ℕ) (i : ι) : ℝ := P.bandOf P.charge k i

/-- **The switch set, derived**: element `i` of stage `k` is a switch when its selector has a gate on the
ball of its entering band about its ideal pre-activation. -/
def Switch (k : ℕ) (i : ι) : Prop :=
  ¬ NoGateOn (P.sel k i) (P.ideal k i) (Metric.closedBall (P.ideal k i) (P.band k i))

/-- The table holds the pass's charges of the stages before it. -/
theorem table_eq : ∀ k j, j < k → ∀ i, P.table k j i = P.charge j i := by
  intro k
  induction k with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
      intro j hj i
      show (if j < k then P.table k j i else P.chargeAt k i (P.bandOf (P.table k) k i)) = P.charge j i
      by_cases h : j < k
      · rw [if_pos h, ih j h i]
      · obtain rfl : j = k := by omega
        rw [if_neg h]
        show _ = (if j < j then P.table j j i else P.chargeAt j i (P.bandOf (P.table j) j i))
        rw [if_neg (lt_irrefl j)]

/-- **The pass's equation**: an element's charge is its charge at its entering band, the band computed
from the earlier stages' charges. -/
theorem charge_eq (k : ℕ) (i : ι) : P.charge k i = P.chargeAt k i (P.band k i) := by
  show (if k < k then P.table k k i else P.chargeAt k i (P.bandOf (P.table k) k i)) = _
  rw [if_neg (lt_irrefl k)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l _ => ?_
  rw [P.table_eq k j (Finset.mem_range.1 hj) l]

/-- **The pass's equation has one solution:** any table of charges satisfying the pass's equation at stages before `n` agrees with the pass's table there, because each band reads only charges from earlier stages. -/
theorem charge_unique (n : ℕ) (c : ℕ → ι → ℝ)
    (hc : ∀ k < n, ∀ i ∈ P.C, c k i = P.chargeAt k i (P.bandOf c k i)) :
    ∀ k < n, ∀ i ∈ P.C, c k i = P.charge k i := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk i hi
    rw [hc k hk i hi, P.charge_eq k i]
    exact congrArg (P.chargeAt k i) (Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l hl => by
      rw [ih j (Finset.mem_range.1 hj) ((Finset.mem_range.1 hj).trans hk) l hl])

/-- **The pass at a point:** the deviation fan along each prefix, element by element, with its charge premise evaluated solely at the visited states. -/
theorem at_point (n : ℕ) (c : ℕ → ι → ℝ)
    (hrow : ∀ k ≤ n, ∀ i ∈ P.C, ∀ j < k, ∀ y,
      P.pre k i (flow (fun k => P.ref k) k (j + 1) y) = ∑ l ∈ P.C, P.row k i j l * P.coord l y)
    (hc : ∀ k < n, ∀ i ∈ P.C,
      |P.coord i (P.ref k (flow P.dev k 0 0) - P.dev k (flow P.dev k 0 0))| ≤ c k i) :
    (∀ k ≤ n, ∀ i ∈ P.C, P.pre k i (flow P.dev k 0 0) =
        -∑ j ∈ Finset.range k, ∑ l ∈ P.C,
          P.row k i j l * P.coord l (P.ref j (flow P.dev j 0 0) - P.dev j (flow P.dev j 0 0))) ∧
      (∀ k ≤ n, ∀ i ∈ P.C, |P.pre k i (flow P.dev k 0 0)| ≤ P.bandOf c k i) := by
  have h := fun k (hk : k ≤ n) i (hi : i ∈ P.C) =>
    reference_read_fan P.C P.dev P.ref k (P.pre k i) P.coord (P.row k i) c
      (fun j hj y => hrow k hk i hi j hj y) (fun j hj l hl => hc j (by omega) l hl)
  exact ⟨fun k hk i hi => (h k hk i hi).1, fun k hk i hi => (h k hk i hi).2⟩

/-- **The pass on a region for any dominating table of bands and charges.** -/
theorem on_region (n : ℕ) (B c : ℕ → ι → ℝ)
    (hrow : ∀ k ≤ n, ∀ i ∈ P.C, ∀ j < k, ∀ y,
      P.pre k i (flow (fun k => P.ref k) k (j + 1) y) = ∑ l ∈ P.C, P.row k i j l * P.coord l y)
    (hB : ∀ k ≤ n, ∀ i ∈ P.C, P.bandOf c k i ≤ B k i)
    (hcharge : ∀ k < n, ∀ y, (∀ l ∈ P.C, |P.pre k l y| ≤ B k l) →
      ∀ i ∈ P.C, |P.coord i (P.ref k y - P.dev k y)| ≤ c k i) :
    (∀ k ≤ n, ∀ i ∈ P.C, |P.pre k i (flow P.dev k 0 0)| ≤ B k i) ∧
      (∀ k ≤ n, ∀ i ∈ P.C,
        NoGateOn (P.sel k i) (P.ideal k i) (Metric.closedBall (P.ideal k i) (B k i)) →
          P.sel k i (P.ideal k i + P.pre k i (flow P.dev k 0 0)) = P.sel k i (P.ideal k i)) := by
  have bands : ∀ k, k ≤ n → ∀ i ∈ P.C, |P.pre k i (flow P.dev k 0 0)| ≤ B k i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk i hi
      exact ((P.at_point k c (fun k' hk' => hrow k' (hk'.trans hk))
        (fun j hj l hl => hcharge j (by omega) _ (fun m hm => ih j hj (by omega) m hm) l hl)).2
          k le_rfl i hi).trans (hB k hk i hi)
  refine ⟨bands, fun k hk i hi hno => hno _ ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left]
  exact bands k hk i hi

/-- **The pass along a chain:** the source-order counterpart of mode fidelity along one word, certifying bands and non-switching element modes at every prefix. -/
theorem sound (n : ℕ)
    (hrow : ∀ k ≤ n, ∀ i ∈ P.C, ∀ j < k, ∀ y,
      P.pre k i (flow (fun k => P.ref k) k (j + 1) y) = ∑ l ∈ P.C, P.row k i j l * P.coord l y)
    (hcharge : ∀ k < n, ∀ y, (∀ l ∈ P.C, |P.pre k l y| ≤ P.band k l) →
      ∀ i ∈ P.C, |P.coord i (P.ref k y - P.dev k y)| ≤ P.charge k i) :
    (∀ k ≤ n, ∀ i ∈ P.C, |P.pre k i (flow P.dev k 0 0)| ≤ P.band k i) ∧
      (∀ k ≤ n, ∀ i ∈ P.C, ¬ P.Switch k i →
        P.sel k i (P.ideal k i + P.pre k i (flow P.dev k 0 0)) = P.sel k i (P.ideal k i)) := by
  obtain ⟨hb, hm⟩ := P.on_region n P.band P.charge hrow (fun _ _ _ _ => le_rfl) hcharge
  exact ⟨hb, fun k hk i hi hsw => hm k hk i hi (not_not.1 hsw)⟩

/-- An element's charge is monotone as its band widens whenever its selector charge is monotone and nonnegative on the wider band, since a gate on a ball remains a gate on every larger ball. -/
theorem chargeAt_mono (k : ℕ) (i : ι) (hgate : Monotone (P.gate k i)) {b b' : ℝ} (hb : b ≤ b')
    (h0 : 0 ≤ P.gate k i b') : P.chargeAt k i b ≤ P.chargeAt k i b' := by
  classical
  unfold chargeAt
  refine add_le_add le_rfl ?_
  by_cases h' : NoGateOn (P.sel k i) (P.ideal k i) (Metric.closedBall (P.ideal k i) b')
  · have h : NoGateOn (P.sel k i) (P.ideal k i) (Metric.closedBall (P.ideal k i) b) :=
      fun q hq => h' q (Metric.closedBall_subset_closedBall hb hq)
    rw [if_pos h, if_pos h']
  · rw [if_neg h']
    by_cases h : NoGateOn (P.sel k i) (P.ideal k i) (Metric.closedBall (P.ideal k i) b)
    · rw [if_pos h]
      exact h0
    · rw [if_neg h]
      exact hgate hb

/-- **The pass's table is the least table dominating under its own charge rule.** -/
theorem least (n : ℕ) (B c : ℕ → ι → ℝ) (hgate : ∀ k i, Monotone (P.gate k i))
    (h0 : ∀ k < n, ∀ i ∈ P.C, 0 ≤ P.gate k i (B k i))
    (hB : ∀ k ≤ n, ∀ i ∈ P.C, P.bandOf c k i ≤ B k i)
    (hc : ∀ k < n, ∀ i ∈ P.C, P.chargeAt k i (B k i) ≤ c k i) :
    (∀ k ≤ n, ∀ i ∈ P.C, P.band k i ≤ B k i) ∧ (∀ k < n, ∀ i ∈ P.C, P.charge k i ≤ c k i) := by
  have both : ∀ k, (k ≤ n → ∀ i ∈ P.C, P.band k i ≤ B k i) ∧
      (k < n → ∀ i ∈ P.C, P.charge k i ≤ c k i) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hband : k ≤ n → ∀ i ∈ P.C, P.band k i ≤ B k i := by
        intro hk i hi
        refine le_trans ?_ (hB k hk i hi)
        exact Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_left
            ((ih j (Finset.mem_range.1 hj)).2 (lt_of_lt_of_le (Finset.mem_range.1 hj) hk) l hl)
            (abs_nonneg _)
      refine ⟨hband, fun hk i hi => ?_⟩
      rw [P.charge_eq k i]
      exact (P.chargeAt_mono k i (hgate k i) (hband hk.le i hi) (h0 k hk i hi)).trans (hc k hk i hi)
  exact ⟨fun k hk => (both k).1 hk, fun k hk => (both k).2 hk⟩

/-- **The envelope and the read.** -/
theorem at_point_of_envelope (n : ℕ) (c : ℕ → ι → ℝ) (Env : ℕ → Set α)
    (hrow : ∀ k ≤ n, ∀ i ∈ P.C, ∀ j < k, ∀ y,
      P.pre k i (flow (fun k => P.ref k) k (j + 1) y) = ∑ l ∈ P.C, P.row k i j l * P.coord l y)
    (h0 : (0 : α) ∈ Env 0)
    (hstep : ∀ k < n, ∀ y ∈ Env k,
      (∀ i ∈ P.C, |P.pre (k + 1) i (P.dev k y)| ≤ P.bandOf c (k + 1) i) → P.dev k y ∈ Env (k + 1))
    (hcharge : ∀ k < n, ∀ y ∈ Env k, ∀ i ∈ P.C, |P.coord i (P.ref k y - P.dev k y)| ≤ c k i) :
    (∀ k ≤ n, flow P.dev k 0 0 ∈ Env k) ∧
      (∀ k ≤ n, ∀ i ∈ P.C, |P.pre k i (flow P.dev k 0 0)| ≤ P.bandOf c k i) := by
  have hmem : ∀ k, k ≤ n → flow P.dev k 0 0 ∈ Env k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      cases k with
      | zero =>
          rw [flow_self]
          exact h0
      | succ k =>
          have hfan := (P.at_point (k + 1) c (fun k' hk' => hrow k' (hk'.trans hk))
            (fun j hj i hi => hcharge j (by omega) _ (ih j (by omega) (by omega)) i hi)).2 (k + 1) le_rfl
          rw [flow_succ_left P.dev (Nat.zero_le k)] at hfan ⊢
          exact hstep k (by omega) _ (ih k (by omega) (by omega)) hfan
  exact ⟨hmem, (P.at_point n c hrow (fun k hk i hi => hcharge k hk _ (hmem k hk.le) i hi)).2⟩

/-- The band half of `on_region` is the envelope form evaluated on the boxes of the bands. -/
theorem on_region_band_of_envelope (n : ℕ) (B c : ℕ → ι → ℝ)
    (hrow : ∀ k ≤ n, ∀ i ∈ P.C, ∀ j < k, ∀ y,
      P.pre k i (flow (fun k => P.ref k) k (j + 1) y) = ∑ l ∈ P.C, P.row k i j l * P.coord l y)
    (hB : ∀ k ≤ n, ∀ i ∈ P.C, P.bandOf c k i ≤ B k i)
    (hcharge : ∀ k < n, ∀ y, (∀ l ∈ P.C, |P.pre k l y| ≤ B k l) →
      ∀ i ∈ P.C, |P.coord i (P.ref k y - P.dev k y)| ≤ c k i) :
    ∀ k ≤ n, ∀ i ∈ P.C, |P.pre k i (flow P.dev k 0 0)| ≤ B k i := by
  have h := P.at_point_of_envelope n c (fun k => {y | ∀ l ∈ P.C, |P.pre k l y| ≤ B k l}) hrow
    (by
      intro l hl
      show |P.pre 0 l 0| ≤ B 0 l
      have hb := hB 0 (Nat.zero_le n) l hl
      unfold bandOf at hb
      rw [Finset.sum_range_zero] at hb
      rw [map_zero, abs_zero]
      exact hb)
    (fun k hk y _ hfan l hl => (hfan l hl).trans (hB (k + 1) (by omega) l hl))
    (fun k hk y hy i hi => hcharge k hk y hy i hi)
  exact fun k hk i hi => (h.2 k hk i hi).trans (hB k hk i hi)

end ChainPass

open Classical in
/-- **A rectifier element's reference slope from its entering band:** the active or inactive frame slope when the sign read has no gate on the ball of radius `B` about the ideal pre-activation `i`, and the chord slope `1/2` otherwise. -/
noncomputable def rectifierSlope (i B : ℝ) : ℝ :=
  if NoGateOn rectifierModes.selector i (Metric.closedBall i B) then (if 0 < i then 1 else 0) else 1 / 2

open Classical in
/-- **A rectifier element's charge from its entering band:** for any pre-activation deviation `p` within `B` reaching `x ↦ max x 0 + c` about `i`, its injection about `rectifierSlope i B` is at most its contact plus half the band when switching (`switch_remainder`), and exact off a gate (`rectifier_noGate_iff`). -/
theorem rectifier_charge (i c B p : ℝ) (hp : |p| ≤ B) :
    |rectifierSlope i B * p - (max (i + p) 0 + c - max i 0)| ≤
      |c| + if NoGateOn rectifierModes.selector i (Metric.closedBall i B) then 0 else B / 2 := by
  unfold rectifierSlope
  by_cases hno : NoGateOn rectifierModes.selector i (Metric.closedBall i B)
  · rw [if_pos hno, if_pos hno, add_zero]
    obtain ⟨h1, h2⟩ := (rectifier_noGate_iff i B).1 hno
    have hp' := abs_le.1 hp
    by_cases hi : 0 < i
    · rw [if_pos hi, max_eq_left (by linarith [h1 hi, hp'.1] : 0 ≤ i + p), max_eq_left hi.le,
        show 1 * p - (i + p + c - i) = -c by ring, abs_neg]
    · rw [if_neg hi, max_eq_right (by linarith [h2 (not_lt.1 hi), hp'.2] : i + p ≤ 0),
        max_eq_right (not_lt.1 hi), show 0 * p - (0 + c - 0) = -c by ring, abs_neg]
  · rw [if_neg hno, if_neg hno]
    have hrem := switch_remainder (i + p) i
    rw [show i + p - i = p by ring] at hrem
    have e : 1 / 2 * p - (max (i + p) 0 + c - max i 0) =
        -((max (i + p) 0 - max i 0 - 1 / 2 * p) + c) := by
      ring
    rw [e, abs_neg]
    have := abs_add_le (max (i + p) 0 - max i 0 - 1 / 2 * p) c
    linarith

/-- **A product element's charge from its two entering bands:** for a product of two reads about ideal values `a` and `b` linearized by `(p, q) ↦ b * p + a * q`, any deviations within bands `A` and `B` incur injection at most `A * B`. -/
theorem product_charge (a b p q A B : ℝ) (hp : |p| ≤ A) (hq : |q| ≤ B) :
    |(b * p + a * q) - ((a + p) * (b + q) - a * b)| ≤ A * B := by
  rw [show b * p + a * q - ((a + p) * (b + q) - a * b) = -(p * q) by ring, abs_neg, abs_mul]
  exact mul_le_mul hp hq (abs_nonneg q) ((abs_nonneg p).trans hp)

/-- **A product about a centre:** linearizing at a centre `(xc, gc)` with `|g - gc| ≤ dg` and `|x0 - xc| ≤ dx`, the product change from `(x0, g0)` to `(x, g)` minus its first-order map at the centre is at most `dg * |x - x0| + dx * |g - g0|`. -/
theorem product_about_centre (x x0 xc g g0 gc dg dx : ℝ) (hg : |g - gc| ≤ dg) (hx : |x0 - xc| ≤ dx) :
    |x * g - x0 * g0 - (gc * (x - x0) + xc * (g - g0))| ≤ dg * |x - x0| + dx * |g - g0| := by
  rw [show x * g - x0 * g0 - (gc * (x - x0) + xc * (g - g0)) = (g - gc) * (x - x0) + (x0 - xc) * (g - g0) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hg (abs_nonneg _)) (mul_le_mul_of_nonneg_right hx (abs_nonneg _))

/-- The exact sigmoid's second derivative `s * (1 - s) * (1 - 2 * s)` for `s ∈ [0, 1]` has magnitude at most `9623/100000`, since setting `v = 1 - 2 * s` yields `(v - v ^ 3) / 4`, whose maximum on `[-1, 1]` is `1 / (6 * √3) < 9623/100000`. -/
theorem sigmoid_second_le (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : |s * (1 - s) * (1 - 2 * s)| ≤ 9623 / 100000 := by
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (1 - 2 * s + 57735 / 100000)) (show (0 : ℝ) ≤ -(1 - 2 * s) + 2 * (57735 / 100000) by linarith),
      mul_nonneg h0 (sub_nonneg.2 h1)]
  · nlinarith [mul_nonneg (sq_nonneg (1 - 2 * s - 57735 / 100000)) (show (0 : ℝ) ≤ (1 - 2 * s) + 2 * (57735 / 100000) by linarith),
      mul_nonneg h0 (sub_nonneg.2 h1)]

/-- The exact sigmoid's derivative `s (1 - s)`, the slope the band owner takes at the realized centre
(`decision_families._band_sig_slope`, there enclosed from the exact sigmoid at `2^-160`). -/
noncomputable def sigmoidSlope (t : ℝ) : ℝ := Real.sigmoid t * (1 - Real.sigmoid t)

theorem hasDerivAt_sigmoidSlope (t : ℝ) :
    HasDerivAt sigmoidSlope (Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t)) t := by
  have h := (Real.hasDerivAt_sigmoid t).mul ((Real.hasDerivAt_sigmoid t).const_sub 1)
  have e : Real.sigmoid t * (1 - Real.sigmoid t) * (1 - Real.sigmoid t) +
      Real.sigmoid t * -(Real.sigmoid t * (1 - Real.sigmoid t)) =
      Real.sigmoid t * (1 - Real.sigmoid t) * (1 - 2 * Real.sigmoid t) := by ring
  rw [e] at h
  exact h

/-- The sigmoid's slope is Lipschitz with constant `9623/100000` (`sigmoid_second_le`, the mean value inequality). -/
theorem sigmoidSlope_lip (t c : ℝ) : |sigmoidSlope t - sigmoidSlope c| ≤ 9623 / 100000 * |t - c| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := sigmoidSlope) (C := 9623 / 100000) (fun z _ => (hasDerivAt_sigmoidSlope z).differentiableAt)
    (fun z _ => by
      rw [(hasDerivAt_sigmoidSlope z).deriv, Real.norm_eq_abs]
      exact sigmoid_second_le _ (Real.sigmoid_nonneg z) (Real.sigmoid_le_one z))
    (Set.mem_univ c) (Set.mem_univ t)
  simpa only [Real.norm_eq_abs] using h

/-- **A sigmoid about a centre:** for `c, z, i ∈ [L, U]`, the exact sigmoid's change from `i` to `z` minus its tangent map at `c` is at most `(9623/100000) * max (U - c) (c - L) * |z - i|` by the mean value theorem and `sigmoidSlope_lip`. -/
theorem sigmoid_about_centre {L U c z i : ℝ} (hc : c ∈ Set.Icc L U) (hz : z ∈ Set.Icc L U) (hi : i ∈ Set.Icc L U) :
    |Real.sigmoid z - Real.sigmoid i - sigmoidSlope c * (z - i)| ≤ 9623 / 100000 * max (U - c) (c - L) * |z - i| := by
  rcases hc with ⟨_, _⟩
  let φ : ℝ → ℝ := fun t => Real.sigmoid t - sigmoidSlope c * t
  have hd : ∀ t, HasDerivAt φ (sigmoidSlope t - sigmoidSlope c) t := fun t => by
    have h1 : HasDerivAt Real.sigmoid (sigmoidSlope t) t := Real.hasDerivAt_sigmoid t
    have h2 : HasDerivAt (fun x : ℝ => sigmoidSlope c * x) (sigmoidSlope c) t := by
      simpa using (hasDerivAt_id t).const_mul (sigmoidSlope c)
    exact h1.sub h2
  have bound : ∀ t ∈ Set.Icc L U, ‖deriv φ t‖ ≤ 9623 / 100000 * max (U - c) (c - L) := by
    intro t ht
    rw [(hd t).deriv, Real.norm_eq_abs]
    refine (sigmoidSlope_lip t c).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [abs_le]
    constructor
    · linarith [le_max_right (U - c) (c - L), ht.1]
    · linarith [le_max_left (U - c) (c - L), ht.2]
  have h := (convex_Icc L U).norm_image_sub_le_of_norm_deriv_le (fun t _ => (hd t).differentiableAt) bound hi hz
  simp only [Real.norm_eq_abs] at h
  convert h using 2
  simp only [φ]
  ring

/-- **The SiLU charge about a centre:** for `c, z, i ∈ [L, U]` with `w = max (U - c) (c - L)`, SiLU's change from `i` to `z` minus its tangent map `SiLU'(c) = σ(c) + c * σ'(c)` is at most `w * (1/2 + (9623/100000) * |c|) * |z - i|`. -/
theorem silu_about_centre (L U c z i : ℝ) (hc : c ∈ Set.Icc L U) (hz : z ∈ Set.Icc L U) (hi : i ∈ Set.Icc L U) :
    |z * Real.sigmoid z - i * Real.sigmoid i - (Real.sigmoid c + c * sigmoidSlope c) * (z - i)| ≤
      max (U - c) (c - L) * (1 / 2 + 9623 / 100000 * |c|) * |z - i| := by
  have near : ∀ t ∈ Set.Icc L U, |t - c| ≤ max (U - c) (c - L) := fun t ht =>
    abs_le.mpr ⟨by linarith [le_max_right (U - c) (c - L), ht.1], by linarith [le_max_left (U - c) (c - L), ht.2]⟩
  have quarter : ∀ x ∈ Set.Icc L U, ∀ y ∈ Set.Icc L U,
      |Real.sigmoid x - Real.sigmoid y| ≤ |x - y| / 4 := by
    intro x hx y hy
    obtain ⟨k, hk0, hk1, hk⟩ := NativeSecantField.clipped_sigmoid_sector L U x y
    rw [max_eq_right hx.1, min_eq_right hx.2, max_eq_right hy.1, min_eq_right hy.2] at hk
    rw [hk, abs_mul, abs_of_nonneg hk0]
    nlinarith [mul_le_mul_of_nonneg_right hk1 (abs_nonneg (x - y))]
  have hw0 : 0 ≤ max (U - c) (c - L) := (abs_nonneg _).trans (near i hi)
  have hA := product_about_centre z i c (Real.sigmoid z) (Real.sigmoid i) (Real.sigmoid c)
    (max (U - c) (c - L) / 4) (max (U - c) (c - L))
    ((quarter z hz c hc).trans (by linarith [near z hz])) (near i hi)
  have hB := sigmoid_about_centre hc hz hi
  have hq := quarter z hz i hi
  have e : z * Real.sigmoid z - i * Real.sigmoid i - (Real.sigmoid c + c * sigmoidSlope c) * (z - i) =
      (z * Real.sigmoid z - i * Real.sigmoid i - (Real.sigmoid c * (z - i) + c * (Real.sigmoid z - Real.sigmoid i))) +
        c * (Real.sigmoid z - Real.sigmoid i - sigmoidSlope c * (z - i)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  nlinarith [hA, mul_le_mul_of_nonneg_left hq hw0, mul_le_mul_of_nonneg_left hB (abs_nonneg c), abs_nonneg (z - i),
    abs_nonneg c]

/-- A closed instance (class toy): the box `[-1, 1]` about the centre `0`, from `1/2` to `1`. -/
theorem silu_about_centre_toy :
    |1 * Real.sigmoid 1 - (1 / 2) * Real.sigmoid (1 / 2) - (Real.sigmoid 0 + 0 * sigmoidSlope 0) * (1 - 1 / 2)| ≤
      max (1 - 0) (0 - (-1)) * (1 / 2 + 9623 / 100000 * |(0 : ℝ)|) * |1 - 1 / 2| :=
  silu_about_centre (-1) 1 0 1 (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-! Direct statement forms matching the theorems above. -/

/-- Direct statement of `silu_about_centre`. -/
example (L U c z i : ℝ) (hc : c ∈ Set.Icc L U) (hz : z ∈ Set.Icc L U) (hi : i ∈ Set.Icc L U) : |z * Real.sigmoid z - i * Real.sigmoid i - (Real.sigmoid c + c * sigmoidSlope c) * (z - i)| ≤ max (U - c) (c - L) * (1 / 2 + 9623 / 100000 * |c|) * |z - i| :=
  silu_about_centre L U c z i hc hz hi

end VerificationKernel.Mechanics.Recovered.SoundBand
end

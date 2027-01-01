import VerificationKernel.Kernel.Algebra.Interaction
import VerificationKernel.Kernel.Discovery.SpatialRead
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Memory

Carry the spatial record through shifted filters, pooling, gated writes and successive observations.
-/

section

namespace VerificationKernel.Mechanics.Recovered.ShiftedFilterPool
open Finset
noncomputable section
variable {I : Type*} [Fintype I]

def face (u : ℝ) : ℝ := if 0 < u then 1 else if u < 0 then -1 else 0

theorem own_face (u : ℝ) : u * face u = |u| := by
  rcases lt_trichotomy 0 u with h | h | h
  · simp [face,h,abs_of_pos h]
  · subst u; simp [face]
  · simp [face,not_lt_of_ge h.le,h,abs_of_neg h]

theorem rival_le (w u : ℝ) : w * face u ≤ |w| := by
  unfold face
  split_ifs
  · simpa using le_abs_self w
  · simpa using neg_le_abs w
  · simp

/-- An unmatched nonzero on the other translate makes its support strictly smaller
on the chosen original, even if every overlapping coefficient has the same sign. -/
theorem shifted_winner (v w : I → ℝ) (equal : ∑ i, |v i| = ∑ i, |w i|)
    (outside : ∃ i, v i = 0 ∧ w i ≠ 0) :
    (∑ i, w i * face (v i)) < ∑ i, v i * face (v i) := by
  simp_rw [own_face]
  rw [equal]
  apply sum_lt_sum (fun i _ => rival_le (w i) (v i))
  obtain ⟨i,hv,hw⟩ := outside
  exact ⟨i,mem_univ i,by simpa [face,hv] using abs_pos.mpr hw⟩

theorem shared_gray (v : I → ℝ) (u : I → ℝ) (m d : ℝ) :
    (∑ i, v i*(m+d*u i)) = m*(∑ i,v i)+d*(∑ i,v i*u i) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Any strict common response preserves every attained supplier comparison. -/
theorem after_response (f : ℝ → ℝ) (hf : StrictMono f) (base d a b : ℝ)
    (hd : 0 < d) (h : a < b) : f (base+d*a) < f (base+d*b) :=
  hf (add_lt_add_right (mul_lt_mul_of_pos_left h hd) base)

end
end VerificationKernel.Mechanics.Recovered.ShiftedFilterPool

end

section

namespace VerificationKernel.Mechanics.Recovered.PooledPhaseReturn

def quads (m v h d : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (m+v+h+d, m+v-h-d, m-v+h-d, m-v-h+d)

theorem recover_modes (a b c d : ℝ) :
    quads ((a+b+c+d)/4) ((a+b-c-d)/4) ((a-b+c-d)/4) ((a-b-c+d)/4) =
      (a,b,c,d) := by
  simp only [quads, Prod.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem pair_peak (m s : ℝ) : max (m+s) (m-s) = m+|s| := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]
  · rw [abs_of_nonpos h, max_eq_right (by linarith)]; ring

theorem whole_pool (m v h d : ℝ) :
    max (max (m+v+h+d) (m+v-h-d)) (max (m-v+h-d) (m-v-h+d)) =
      m + max (v+|h+d|) (-v+|h-d|) := by
  have left : max (m+v+h+d) (m+v-h-d) = (m+v)+|h+d| := by
    convert pair_peak (m+v) (h+d) using 2 <;> ring
  have right : max (m-v+h-d) (m-v-h+d) = (m-v)+|h-d| := by
    convert pair_peak (m-v) (h-d) using 2 <;> ring
  rw [left,right]
  rcases le_total (v+|h+d|) (-v+|h-d|) with k | k
  · rw [max_eq_right k, max_eq_right (by linarith)]; ring
  · rw [max_eq_left k, max_eq_left (by linarith)]; ring

theorem first_phase_wins (m v h d : ℝ) :
    (m+v-h-d ≤ m+v+h+d ∧ m-v+h-d ≤ m+v+h+d ∧ m-v-h+d ≤ m+v+h+d) ↔
    (0 ≤ h+d ∧ 0 ≤ v+d ∧ 0 ≤ v+h) := by
  constructor <;> rintro ⟨a,b,c⟩ <;> constructor <;> (try constructor) <;> linarith

variable {X C S Y : Type*}

/-- For translated originals with a common deep summary the complete output
difference is carried by the *same* enclosing write reading the fine state. -/
theorem shared_deep (deep : X → C) (skip : X → S) (write : C → S → Y)
    {x y : X} (same : deep x = deep y) :
    write (deep y) (skip y) = write (deep x) (skip y) ∧
    write (deep y) (skip x) = write (deep x) (skip x) := by simp [same]

theorem required_skip (deep : X → C) (skip : X → S) (write : C → S → Y)
    {x y : X} (same : deep x = deep y)
    (different : write (deep x) (skip x) ≠ write (deep y) (skip y)) :
    ¬ ∃ f : C → Y, ∀ z, write (deep z) (skip z) = f (deep z) :=
  no_factor_of_witness deep (fun z => write (deep z) (skip z)) same different

end VerificationKernel.Mechanics.Recovered.PooledPhaseReturn

end

section

namespace VerificationKernel.Mechanics.Recovered.PooledGridClosure
open Finset

/-- The sum and imbalance of the two opposite taps, with exact common source values. -/
theorem three_ports (l c r x y z : ℝ) :
    c*y + (l+r)*((x+z)/2) + (r-l)*((z-x)/2) = l*x+c*y+r*z := by ring

/-- Swapping opposite learned taps is invisible on the entire equality fiber. -/
theorem reflect_read (l r x y : ℝ) :
    (l*x+r*y)-(r*x+l*y) = (l-r)*(x-y) := by ring

/-- The in-image correction is the actual field minus its reference. At a
missing convolution position the same equation reconstructs literal zero. -/
theorem padded_contact (bulk err : ℝ) (inside : Prop) [Decidable inside] :
    bulk+(if inside then err else -bulk) = (if inside then bulk+err else 0) := by
  by_cases h : inside <;> simp [h]

/-- One inequality row of a physical maximum, including the cost of overtaking
a supplier with a larger reference value. -/
theorem gap_comparison (m a b ea eb : ℝ) :
    (a+ea ≤ b+eb) ↔ ea-(m-a) ≤ eb-(m-b) := by constructor <;> intro h <;> linarith

theorem chosen_correction (m a e : ℝ) : (a+e)-m = e-(m-a) := by ring

/-- Before a faster rival has repaid its gap, the incumbent still covers it. -/
theorem next_pool_contact (a b da db t : ℝ) (gain : 0 < db-da) :
    b+t*db ≤ a+t*da ↔ t ≤ (a-b)/(db-da) := by
  rw [le_div_iff₀ gain]
  constructor <;> intro h <;> nlinarith

/-- At a tie the faster right slope owns the outgoing interval. -/
theorem right_tie (a d g t : ℝ) (ht : 0 ≤ t) (h : d ≤ g) :
    max (a+t*d) (a+t*g) = a+t*g :=
  max_eq_right (add_le_add_right (mul_le_mul_of_nonneg_left h ht) a)

/-- Quotient bounds for restoring the odd parent length 2m+1. -/
theorem odd_even_address (m k : ℤ) (hm : 0 ≤ m) (hk : 0 ≤ k) (h : k ≤ m) :
    k*(2*m+1) ≤ (2*k)*(m+1) ∧ (2*k)*(m+1) < (k+1)*(2*m+1) := by
  constructor <;> nlinarith

theorem odd_odd_address (m k : ℤ) (hm : 0 ≤ m) (hk : 0 ≤ k) (h : k < m) :
    k*(2*m+1) ≤ (2*k+1)*(m+1) ∧ (2*k+1)*(m+1) < (k+1)*(2*m+1) := by
  constructor <;> nlinarith

variable {I X Z Y : Type*}

/-- The exact identity is on one original, so all requested positive comparisons
cannot coexist in that same image. -/
theorem joint_strict_refusal (s : Finset I) (hs : s.Nonempty)
    (w : I → ℝ) (row : I → X → ℝ) (pos : ∀ i ∈ s, 0 < w i)
    (identity : ∀ x, ∑ i ∈ s, w i*row i x = 0) :
    ¬ ∃ x, ∀ i ∈ s, 0 < row i x := by
  rintro ⟨x,hx⟩
  have h := Finset.sum_pos (fun i hi => mul_pos (pos i hi) (hx i hi)) hs
  rw [identity x] at h
  exact lt_irrefl 0 h

/-- The joint ties can establish the source condition needed by a previous
impossibility proof. The independently supplied rank witness discharges inj. -/
theorem tied_original_refusal [Zero Z] (variation : X → Z) (read : Z → Y)
    (inj : Function.Injective read) (ties demand : X → Prop)
    (observed : ∀ x, ties x → read (variation x) = read 0)
    (conditional : ∀ x, variation x = 0 → ¬ demand x) :
    ¬ ∃ x, ties x ∧ demand x := by
  rintro ⟨x,ht,hd⟩
  exact conditional x (inj (observed x ht)) hd

end VerificationKernel.Mechanics.Recovered.PooledGridClosure

end

section

namespace VerificationKernel.Mechanics.Recovered.EventGatedMemory

/-- Newest event first. The rounding contact belongs to this coordinate of this event. -/
structure Write where
  keep : ℝ
  proposal : ℝ
  contact : ℝ

def cell (z h c : ℝ) := z*h + (1-z)*c

def carried (h : ℝ) : List Write → ℝ
  | [] => h
  | w :: tail => cell w.keep (carried h tail) w.proposal + w.contact

def survival : List Write → ℝ
  | [] => 1
  | w :: tail => w.keep * survival tail

def weighted (v : Write → ℝ) : List Write → ℝ
  | [] => 0
  | w :: tail => v w + w.keep * weighted v tail

theorem expansion (h : ℝ) (ws : List Write) :
    carried h ws = survival ws*h + weighted (fun w => (1-w.keep)*w.proposal) ws
      + weighted Write.contact ws := by
  induction ws with
  | nil => simp [carried, survival, weighted]
  | cons w ws ih => simp only [carried, survival, weighted, cell, ih]; ring

theorem partition (ws : List Write) :
    survival ws + weighted (fun w => 1-w.keep) ws = 1 := by
  induction ws with
  | nil => simp [survival, weighted]
  | cons w ws ih =>
    simp only [survival, weighted]
    linear_combination w.keep * ih

theorem quiet_hold (h c : ℝ) : cell 1 h c = h := by simp [cell]

/-- A two-endpoint expansion on one assignment. The gate-change term values
the new contrast between carried and proposed content. -/
theorem finite_change (z h c Z H C : ℝ) :
    cell Z H C - cell z h c = z*(H-h)+(1-z)*(C-c)+(Z-z)*(H-C) := by
  unfold cell; ring

theorem separating_rate {lo hi rate : ℤ} :
    (lo ≤ rate ∧ ¬ hi ≤ rate) ↔ rate ∈ Set.Ico lo hi := by simp [Set.mem_Ico]

/-- An exact common-rate requirement, with arbitrary source-indexed arrivals. -/
theorem uniform_rate {I : Type*} (a b : I → ℤ) (rate : ℤ) :
    (∀ i, (a i ≤ rate ↔ b i ≤ rate)) ↔
    (∀ i, rate ∉ Set.Ico (min (a i) (b i)) (max (a i) (b i))) := by
  simp only [Set.mem_Ico]
  constructor <;> intro h i <;> specialize h i <;> rcases le_total (a i) (b i) with hab | hba
  all_goals first | rw [min_eq_left hab, max_eq_right hab] at * | rw [min_eq_right hba, max_eq_left hba] at *
  all_goals omega

/-- A strict derivative-defect certificate on a convex state box makes the
complete joined output sufficient there, under the given future inputs. -/
theorem joint_state_injective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (hs : Convex ℝ s)
    (read : E → F) (recover : F →L[ℝ] E) (d : E → E →L[ℝ] E) {q : ℝ} (hq : q < 1)
    (deriv : ∀ x ∈ s, HasFDerivWithinAt (fun y => y - recover (read y)) (d x) s x)
    (price : ∀ x ∈ s, ‖d x‖ ≤ q) : Set.InjOn read s := by
  intro x hx y hy same
  have h := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le deriv price hx hy
  change ‖(y - recover (read y)) - (x - recover (read x))‖ ≤ q * ‖y-x‖ at h
  rw [same, sub_sub_sub_cancel_right] at h
  by_contra neq
  have pos : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm neq))
  nlinarith

/-- A certified inner-image condition keeps every contracted iterate in its original box. -/
theorem stays_in_box {r q e before after : ℝ} (hq : 0 ≤ q) (inside : before ≤ r)
    (target : e ≤ (1-q)*r) (step : after ≤ q*before+e) : after ≤ r := by
  nlinarith [mul_le_mul_of_nonneg_left inside hq]

/-- Apply the existing Banach theorem on the admitted complete region. A
fixed point really realizes the requested observation when its preconditioner is injective. -/
theorem target_realized {E F : Type*} [NormedAddCommGroup E] [AddCommGroup F]
    (read : E → F) (p : F →+ E) (pinj : Function.Injective p) (target : F)
    {s : Set E} (complete : IsComplete s) {anchor : E} (ha : anchor ∈ s)
    (step : E → E) (law : ∀ x, step x = x + p (target-read x))
    (bound : Set.MapsTo step s s) {q : NNReal}
    (contract : ContractingWith q (bound.restrict step s s)) : ∃ x ∈ s, read x = target := by
  obtain ⟨x, hx, fixed, _, _⟩ := contract.exists_fixedPoint' complete bound ha (edist_ne_top _ _)
  have h : x + p (target-read x) = x := (law x).symm.trans fixed
  have hz0 : p (target-read x) = 0 :=
    add_left_cancel (show x + p (target-read x) = x + 0 by simpa using h)
  have hz : p (target-read x) = p 0 := by simpa using hz0
  exact ⟨x,hx,(sub_eq_zero.mp (pinj hz)).symm⟩

/-- If actual state differences span, the only fixed linear read hidden on
every attained difference is zero. The rank witness is a source obligation. -/
theorem no_fixed_hidden_row {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Set V}
    (full : Submodule.span ℝ S = ⊤) (row : V →ₗ[ℝ] ℝ)
    (invisible : ∀ v ∈ S, row v = 0) : row = 0 := by
  have h : Submodule.span ℝ S ≤ LinearMap.ker row := Submodule.span_le.mpr invisible
  ext v
  exact h (by rw [full]; exact Submodule.mem_top)

/-- Native output words from two reached original histories and the two
crossed numerical ports. The exceptional return admits no additive split. -/
theorem native_collision_not_additive (bank feature : Bool → ℚ) :
    ¬ (bank false + feature false = 16629829/16777216 ∧
       bank true + feature false = 16629829/16777216 ∧
       bank false + feature true = 16629829/16777216 ∧
       bank true + feature true = 16629828/16777216) := by
  rintro ⟨ff, tf, ft, tt⟩
  have zero := Deciding.four_corner_sub_additive
    (bank false + feature false) (bank true + feature false)
    (bank false + feature true) (bank true + feature true)
    (bank false) (bank true) (feature false) (feature true)
  simp only [sub_self, add_zero] at zero
  rw [ff, tf, ft, tt] at zero
  norm_num at zero

/-- A second kind of memory shares the event clock. Each original innovation
competes against its aged predecessor. The list is ordered newest first. -/
def peak (h : ℝ) : List (NNReal × ℝ) → ℝ
  | [] => h
  | (a,e) :: tail => max e ((a : ℝ) * peak h tail)

def peakGain : List (NNReal × ℝ) → ℝ
  | [] => 1
  | (a,_) :: tail => (a : ℝ) * peakGain tail

/-- Any length of the common future reduces to its fresh envelope and one
survival factor on the old band. This is the exact real expansion. -/
theorem peak_source_chart (h : ℝ) (nonneg : 0 ≤ h) (events : List (NNReal × ℝ)) :
    peak h events = max (peak 0 events) (peakGain events*h) := by
  induction events with
  | nil => simp [peak, peakGain, max_eq_right nonneg]
  | cons w rest ih =>
    obtain ⟨a,e⟩ := w
    simp only [peak, peakGain]
    rw [ih, mul_max_of_nonneg (peak 0 rest) (peakGain rest*h)
      (show 0 ≤ (a : ℝ) from a.property), mul_assoc, max_assoc]

/-- Two distinct old levels are indistinguishable exactly when the new
envelope covers the higher aged level, assuming positive net survival. -/
theorem peak_erasure {a b gain e : ℝ} (order : a < b) (positive : 0 < gain) :
    max e (gain*a) = max e (gain*b) ↔ gain*b ≤ e := by
  have h := mul_lt_mul_of_pos_left order positive
  constructor
  · intro same
    by_contra! above
    rw [max_eq_right above.le] at same
    exact (ne_of_lt (max_lt above h)) same
  · intro covered
    rw [max_eq_left (le_trans h.le covered), max_eq_left covered]

end VerificationKernel.Mechanics.Recovered.EventGatedMemory

end

section

namespace VerificationKernel.Mechanics.Recovered.OriginalSpectralSource
open Finset

/-- The same operand that contributes the weight is present in both denominators. -/
theorem innovation_contact (m m' u u' f f' : ℝ) (eq0 : m = u*f) (eq1 : m' = u'*f') :
    u'*(f'-f) = (m'-m) - (u'-u)*f := by rw [eq0,eq1]; ring

/-- A three-slot native register; the local arithmetic functions may include rounding. -/
structure Phase (X : Type*) where
  angle : X
  slope : X
  curvature : X

def write {X : Type*} (sub : X → X → X) (fourth : X → X) (u v : X) (h : Phase X) : Phase X :=
  ⟨v,sub v u,fourth (sub (sub v u) (sub u h.angle))⟩

theorem two_events_forget {X : Type*} (sub : X → X → X) (fourth : X → X)
    (u v s t : X) (h g : Phase X) :
    write sub fourth s t (write sub fourth u v h) =
      write sub fourth s t (write sub fourth u v g) := rfl

/-- No division or field assumptions are needed for the complete invisible-direction theorem. -/
theorem complete_kernel {R : Type*} [CommRing R] (a b u v x y : R) (bezout : u*a+v*b=1) :
    a*x+b*y=0 ↔ ∃! d, x=b*d ∧ y= -a*d := by
  constructor
  · intro h
    refine ⟨v*x-u*y, ⟨?_,?_⟩,?_⟩
    · linear_combination u*h - x*bezout
    · linear_combination v*h - y*bezout
    · rintro d ⟨hx,hy⟩
      rw [hx,hy]
      linear_combination -d*bezout
  · rintro ⟨d,⟨hx,hy⟩,_⟩
    rw [hx,hy]
    ring

/-- Identity in the delay indeterminate at the two exact stored gains.
Evaluation in a real polynomial ring follows by coefficient equality. -/
theorem stored_bezout (q : ℝ) :
    (1264999931862793628203390282498048/487581205310870068308849314870333
      +3442578491708436587862632521793536/1462743615932610204926547944610999*q)*
       ((10191103/16777216+q)*(1+157947/1048576*q))+
    (-5593042367335915032588624251060224/1462743615932610204926547944610999
      -284559290604689173157221140267008/487581205310870068308849314870333*q)*
       ((157947/1048576+q)*(1+10191103/16777216*q))=1 := by ring

open Polynomial
noncomputable def evenDelay : Polynomial ℝ :=
  (C (10191103/16777216)+X)*(1+C (157947/1048576)*X)
noncomputable def oddDelay : Polynomial ℝ :=
  (C (157947/1048576)+X)*(1+C (10191103/16777216)*X)

/-- All finite original differences with identical zero-extended low output,
instantiated at the actual two filter gains as a polynomial identity. -/
theorem all_finite_originals (e o : Polynomial ℝ) :
    evenDelay*e+oddDelay*o=0 ↔ ∃! d, e=oddDelay*d ∧ o= -evenDelay*d := by
  let u : Polynomial ℝ := C (1264999931862793628203390282498048/487581205310870068308849314870333)
    +C (3442578491708436587862632521793536/1462743615932610204926547944610999)*X
  let v : Polynomial ℝ := C (-5593042367335915032588624251060224/1462743615932610204926547944610999)
    -C (284559290604689173157221140267008/487581205310870068308849314870333)*X
  apply complete_kernel evenDelay oddDelay u v
  apply Polynomial.funext
  intro q
  simpa [u,v,evenDelay,oddDelay] using stored_bezout q

/-- Online right and left inverse on one original clock. -/
theorem causal_coordinates (a b u v x y : ℝ) (gains : a ≠ b) :
    let un := x-a*u
    let vn := y-b*v
    let low := (a*un+u+b*vn+v)/2
    let d := (un+vn)/(b-a)
    let old := (u+v)/(b-a)
    (2*low/(a-b)+b*d+old)+a*u=x ∧ (-2*low/(a-b)-a*d-old)+b*v=y := by
  dsimp
  constructor <;> field_simp [sub_ne_zero.mpr gains, sub_ne_zero.mpr gains.symm] <;> ring

theorem prescribed_low (a b u v low d : ℝ) (gains : a ≠ b) :
    let old := (u+v)/(b-a)
    let un := 2*low/(a-b)+b*d+old
    let vn := -2*low/(a-b)-a*d-old
    (a*un+u+b*vn+v)/2=low ∧ (un+vn)/(b-a)=d := by
  dsimp
  constructor <;> field_simp [sub_ne_zero.mpr gains, sub_ne_zero.mpr gains.symm] <;> ring

/-- The small-signal right inverse respects the physical box. -/
theorem original_capacity (k a x old : ℝ) (ha : 0 ≤ a)
    (hx : |x| ≤ k) (ho : |old| ≤ k) : |x+a*old| ≤ (1+a)*k := by
  calc
    |x+a*old| ≤ |x|+|a*old| := abs_add_le ..
    _ = |x|+a*|old| := by rw [abs_mul,abs_of_nonneg ha]
    _ ≤ k+a*k := add_le_add hx (mul_le_mul_of_nonneg_left ho ha)
    _ = (1+a)*k := by ring

/-- Boolean and numerical supports must share the incoming low-window overlap. -/
theorem overlap_obstruction {X O : Type*} (inverse : O → X) (left right : O)
    (separated : inverse left ≠ inverse right) :
    ¬ ∃ x : X, inverse left = x ∧ inverse right = x := by
  rintro ⟨x,h,g⟩
  exact separated (h.trans g.symm)

theorem stable_control (old next budget gain price amp : ℝ) (nonneg : 0 ≤ gain)
    (previous : old ≤ budget) (cost : price*amp ≤ (1-gain)*budget)
    (source : next ≤ price*amp+gain*old) : next ≤ budget := by
  nlinarith [mul_le_mul_of_nonneg_left previous nonneg]

/-- Two circle landmarks. Inputs use their unique representative in [0,1). -/
noncomputable def atZero (x : ℝ) := if x ≤ 1/2 then x else 1-x
noncomputable def atQuarter (x : ℝ) := if x ≤ 1/4 then 1/4-x else if x ≤ 3/4 then x-1/4 else 5/4-x

theorem recover_circle (x : ℝ) (hx : 0 ≤ x) (hu : x < 1) :
    (if atQuarter x ≤ 1/4 then atZero x else 1-atZero x) = x := by
  unfold atQuarter atZero
  split_ifs <;> linarith

theorem landmark_interval (x : ℝ) (hx : 0 ≤ x) (hu : x < 1) :
    atZero x ∈ Set.Icc (0:ℝ) (1/2) ∧ atQuarter x ∈ Set.Icc (0:ℝ) (1/2) := by
  unfold atZero atQuarter
  simp only [Set.mem_Icc]
  split_ifs <;> constructor <;> constructor <;> linarith

noncomputable def diametric (d : ℝ) := d^4-(1/2-d)^4

theorem diametric_strict : StrictMonoOn diametric (Set.Icc (0:ℝ) (1/2)) := by
  intro x hx y hy h
  have first : x^4 < y^4 := pow_lt_pow_left₀ h hx.1 (by decide)
  have rest : (1/2-y)^4 ≤ (1/2-x)^4 := by gcongr; linarith [hy.2]
  unfold diametric
  linarith

/-- A common unknown curvature cancels between opposite source probes. -/
theorem opposite_probes (d e k l : ℝ) (hd : d ∈ Set.Icc (0:ℝ) (1/2))
    (he : e ∈ Set.Icc (0:ℝ) (1/2))
    (same : k+d^4=l+e^4) (opposite : k+(1/2-d)^4=l+(1/2-e)^4) : d=e :=
  diametric_strict.injOn hd he (by unfold diametric; linarith)

/-- Four alternative delayed reads identify the wrapped predictor and depth of its old response. -/
theorem four_queries (x y k l : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) (hy : y ∈ Set.Ico (0:ℝ) 1)
    (a : k+(atZero x)^4 = l+(atZero y)^4)
    (b : k+(atQuarter x)^4 = l+(atQuarter y)^4)
    (c : k+(1/2-atZero x)^4 = l+(1/2-atZero y)^4)
    (d : k+(1/2-atQuarter x)^4 = l+(1/2-atQuarter y)^4) : x=y ∧ k=l := by
  obtain ⟨x0,x1⟩ := landmark_interval x hx.1 hx.2
  obtain ⟨y0,y1⟩ := landmark_interval y hy.1 hy.2
  have h0 := opposite_probes _ _ _ _ x0 y0 a c
  have h1 := opposite_probes _ _ _ _ x1 y1 b d
  have eq := recover_circle x hx.1 hx.2
  rw [h0,h1,recover_circle y hy.1 hy.2] at eq
  exact ⟨eq.symm, by rw [h0] at a; linarith⟩

/-- Dispersion of the amplitudes, including every shared energy in the normalization. -/
theorem dispersion {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, ∑ j, (x i-x j)^2) = 2*((n:ℝ)*(∑ i, (x i)^2)-(∑ i, x i)^2) := by
  have row (i : Fin n) : (∑ j, (x i-x j)^2) =
      (n:ℝ)*(x i)^2 - (2*x i)*(∑ j, x j) + ∑ j, (x j)^2 := by
    simp_rw [sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [nsmul_eq_mul]
  simp_rw [row]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
      ← Finset.mul_sum]
  simp [nsmul_eq_mul]
  ring

/-- The price for clipping a normalized temporal read can be tested on its actual deficit. -/
theorem concentration_cell (energy mass cap : ℝ) (positive : 0 < energy) :
    cap^2 ≤ mass^2/energy ↔ energy-mass^2 ≤ (1-cap^2)*energy := by
  rw [le_div_iff₀ positive]
  constructor <;> intro h <;> linarith

/-- Replace any paid original block that emits the same low words and rejoins the physical state.
The whole future of a downstream observer that consumes only these words is preserved. -/
theorem shared_suffix {S E O P : Type*} (M : Transducer S E O P) (s : S)
    (left right future : List E) (visible : M.trace s left = M.trace s right)
    (joined : M.run s left = M.run s right) :
    M.trace s (left++future)=M.trace s (right++future) ∧
    M.run s (left++future)=M.run s (right++future) := by
  simp only [Transducer.trace_append,Transducer.run_append,visible,joined,true_and]

/-- The backwards projection retains a realizable dropped coordinate on a closed interval. -/
theorem closed_fiber (lo hi : ℝ) : (∃ z, lo ≤ z ∧ z ≤ hi) ↔ lo ≤ hi := by
  constructor
  · rintro ⟨z,l,h⟩; exact l.trans h
  · intro h; exact ⟨lo,le_rfl,h⟩

/-- Invert the actual strictly decreasing rational phase response prior to native contacts. -/
theorem phase_response_injective (scale offset x y : ℝ)
    (s : 0 < scale) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (same : 1/(1+scale*x)-offset = 1/(1+scale*y)-offset) : x=y := by
  have nx : 1+scale*x ≠ 0 := by positivity
  have ny : 1+scale*y ≠ 0 := by positivity
  have h : 1/(1+scale*x) = 1/(1+scale*y) := by linarith
  field_simp [nx,ny] at h
  nlinarith

theorem nonnegative_quartic {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (same : x^4=y^4) : x=y := by
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim ((ne_of_lt (pow_lt_pow_left₀ h hx (by decide : 4 ≠ 0))) same)
  · exact h
  · exact False.elim ((ne_of_lt (pow_lt_pow_left₀ h hy (by decide : 4 ≠ 0))) same.symm)

/-- Two non-antipodal fast probes recover the first circular coordinate. -/
theorem two_fast (x y : ℝ) (hx : x ∈ Set.Ico (0:ℝ) 1) (hy : y ∈ Set.Ico (0:ℝ) 1)
    (p : (atZero x)^4=(atZero y)^4) (q : (atQuarter x)^4=(atQuarter y)^4) : x=y := by
  obtain ⟨x0,x1⟩ := landmark_interval x hx.1 hx.2
  obtain ⟨y0,y1⟩ := landmark_interval y hy.1 hy.2
  have h := recover_circle x hx.1 hx.2
  rw [nonnegative_quartic x0.1 y0.1 p, nonnegative_quartic x1.1 y1.1 q,
    recover_circle y hy.1 hy.2] at h
  exact h.symm

/-- A two-event original phase preparation on a chart whose angles need no wrap.
The preceding record is arbitrary. Actual feasibility of these angular demands
is supplied by the overlap controller and the source rational-angle brackets. -/
theorem write_three_coordinates (a p r first : ℝ) (h : Phase ℝ)
    (wrap4 : ℝ → ℝ) (cell : wrap4 r = r^4) :
    let prior := r+3*a-2*p
    let next := write (·-·) wrap4 (2*a-p) a (write (·-·) wrap4 first prior h)
    next.angle=a ∧ next.angle+next.slope=p ∧ next.curvature=r^4 := by
  dsimp [write]
  refine ⟨rfl,by ring,?_⟩
  have source : a-(2*a-p)-((2*a-p)-(r+3*a-2*p))=r := by ring
  rw [source,cell]

end VerificationKernel.Mechanics.Recovered.OriginalSpectralSource

end

section

namespace VerificationKernel.Mechanics.Recovered.AcquiredOriginalControl

/-- A complete read has one source history. The original directions were selected
by the source matcher and the two displayed matrix identities were checked exactly. -/
theorem present_and_carried {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (current : X →+ Y) (previous : X →+ Y) (right : Y →+ X) (carry : X →+ X)
    (inverse : ∀ y, current (right y)=y) (coupled : ∀ x, current (carry x)=previous x)
    (old : X) (want : Y) : current (right want-carry old)+previous old=want := by
  rw [map_sub,inverse,coupled]; abel

/-- No accumulation with word length on a common source if the induced carry fits
the paid budget. This applies to typed coordinates of either time or space. -/
theorem every_horizon (a z : ℕ → ℝ) (budget price q cap : ℝ) (zero : a 0 ≤ budget)
    (hp : 0 ≤ price) (hq : 0 ≤ q) (reserve : price*cap ≤ (1-q)*budget)
    (request : ∀ t, z t ≤ cap) (law : ∀ t, a (t+1) ≤ price*z t+q*a t) :
    ∀ n, a n ≤ budget := by
  intro n
  induction n with
  | zero => exact zero
  | succ t ih =>
    apply OriginalSpectralSource.stable_control (a t) (a (t+1)) budget q price cap hq ih reserve
    exact (law t).trans (add_le_add (mul_le_mul_of_nonneg_left (request t) hp) le_rfl)

theorem both_color_costs (base margin : ℝ) (positive : 0 ≤ margin) (bit : Bool) :
    |((1/2:ℝ)+(if bit then margin else -margin))-base| ≤ |1/2-base|+margin := by
  have change : (1/2:ℝ)+(if bit then margin else -margin)-base =
      (1/2-base)+(if bit then margin else -margin) := by ring
  rw [change]
  apply (abs_add_le ..).trans
  cases bit <;> simp [abs_of_nonneg positive]

/-- The two source-specified raw levels are strictly separated from the
UNORM8 half-integer wall and round to its two adjacent display words. -/
theorem displayed_levels :
    (127:ℚ) < 255*(1/2-1/65536) ∧ 255*(1/2-1/65536 : ℚ) < 255/2 ∧
    255/2 < 255*(1/2+1/65536 : ℚ) ∧ 255*(1/2+1/65536 : ℚ) < 128 := by norm_num

end VerificationKernel.Mechanics.Recovered.AcquiredOriginalControl

end

section

namespace VerificationKernel.Mechanics.Recovered.PairedMemoryImage

open Set Function
noncomputable section

variable {I : Type*}
abbrev Bank (I : Type*) := I → ℝ

/-- The incoming exposure is one shared assignment to all three functions. The
source-specific recurrent minor certifies surjectivity of the fourth linear logit. -/
structure Cell (I : Type*) where
  retain : Bank I → Bank I
  write : Bank I → Bank I
  logit : Bank I → Bank I
  positive : ∀ h j, 0 < retain h j
  onto : Surjective logit

def stored (s : Cell I) (h c : Bank I) : Bank I := fun j => s.retain h j * c j + s.write h j

def step (s : Cell I) (h c : Bank I) : Bank I × Bank I :=
  (fun j => Real.sigmoid (s.logit h j) * Real.tanh (stored s h c j), stored s h c)

def Admits (h c : Bank I) := ∀ j, ∃ o ∈ Ioo (0 : ℝ) 1, h j = o * Real.tanh (c j)

theorem complete_image (s : Cell I) (h c : Bank I) :
    (∃ a b, step s a b = (h,c)) ↔ Admits h c := by
  constructor
  · rintro ⟨a,b,hp⟩ j
    have hc := congrFun (congrArg Prod.snd hp) j
    have hh := congrFun (congrArg Prod.fst hp) j
    change stored s a b j = c j at hc
    change Real.sigmoid _ * Real.tanh (stored s a b j) = h j at hh
    exact ⟨_,⟨Real.sigmoid_pos _,Real.sigmoid_lt_one _⟩,by rw [← hc]; exact hh.symm⟩
  · intro hyp
    choose gate hg he using hyp
    have ha : ∀ j, ∃ t, Real.sigmoid t = gate j := fun j => by
      have hmem : gate j ∈ range Real.sigmoid := Real.range_sigmoid.symm ▸ hg j
      exact hmem
    choose logits hl using ha
    obtain ⟨a,eq⟩ := s.onto logits
    let b : Bank I := fun j => (c j - s.write a j) / s.retain a j
    have hc : stored s a b = c := by
      funext j
      dsimp [stored,b]
      field_simp [ne_of_gt (s.positive a j)]
      ring
    refine ⟨a,b,Prod.ext ?_ hc⟩
    funext j
    change Real.sigmoid (s.logit a j) * Real.tanh (stored s a b j) = h j
    rw [eq,hc,hl j,he j]

theorem sector (h c : ℝ) :
    (∃ o ∈ Ioo (0 : ℝ) 1, h = o * Real.tanh c) ↔
    (c = 0 ∧ h = 0) ∨ (c ≠ 0 ∧ h / Real.tanh c ∈ Ioo (0 : ℝ) 1) := by
  have hc : Real.tanh c = 0 ↔ c = 0 := by
    simpa using (Real.tanh_injective.eq_iff (a := c) (b := 0))
  by_cases cz : c = 0
  · subst c
    simp only [Real.tanh_zero, mul_zero, true_and, ne_self_iff_false, false_and, or_false]
    constructor
    · rintro ⟨_,_,rfl⟩; rfl
    · intro h0; exact ⟨1/2,by constructor <;> norm_num,h0⟩
  · have nz : Real.tanh c ≠ 0 := fun h0 => cz (hc.mp h0)
    constructor
    · rintro ⟨o,ho,rfl⟩
      exact Or.inr ⟨cz,by simpa [nz] using ho⟩
    · rintro (⟨hz,_⟩ | ⟨_,hm⟩)
      · exact (cz hz).elim
      · exact ⟨_,hm,(div_mul_cancel₀ _ nz).symm⟩

theorem unique_away_from_zero (s : Cell I) (inj : Injective s.logit)
    {a b A B : Bank I} (eq : step s a b = step s A B)
    (nz : ∀ j, Real.tanh (stored s a b j) ≠ 0) : a = A ∧ b = B := by
  have stores : stored s a b = stored s A B := congrArg Prod.snd eq
  have same : a = A := by
    apply inj
    funext j
    apply Real.sigmoid_strictMono.injective
    apply mul_right_cancel₀ (nz j)
    have h := congrFun (congrArg Prod.fst eq) j
    change _ * Real.tanh (stored s a b j) = _ * Real.tanh (stored s A B j) at h
    rwa [← stores] at h
  subst A
  refine ⟨rfl,funext fun j => ?_⟩
  have h := congrFun stores j
  exact mul_left_cancel₀ (ne_of_gt (s.positive a j)) (add_right_cancel h)

/-- Joining components must reuse the attained upstream output in the chosen downstream chart. -/
theorem serial_image {X Y A B : Type*} (f : X → A) (g : A → Y → B) (a : A) (b : B) :
    (∃ x y, (f x,g (f x) y) = (a,b)) ↔ a ∈ range f ∧ b ∈ range (g a) := by
  constructor
  · rintro ⟨x,y,h⟩
    have e := congrArg Prod.fst h
    change f x = a at e
    exact ⟨⟨x,e⟩,⟨y,by simpa only [← e] using congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    exact ⟨x,y,rfl⟩

theorem identical_exposure_distinguishable_storage (f w o a b : ℝ)
    (hf : f ≠ 0) (ho : o ≠ 0) (hab : a ≠ b) :
    o * Real.tanh (f*a+w) ≠ o * Real.tanh (f*b+w) := by
  intro h
  exact hab (mul_left_cancel₀ hf (add_right_cancel (Real.tanh_injective (mul_left_cancel₀ ho h))))

theorem variance_injective (e v w : ℝ) (he : 0 < e) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : v/(e+v) = w/(e+w)) : v = w := by
  have hz := (div_eq_div_iff (by positivity : e+v ≠ 0) (by positivity : e+w ≠ 0)).mp h
  have hm : e*(v-w) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (ne_of_gt he))

theorem normalized_shift (x mean offset scale bias : ℝ) :
    (x+offset)*scale + (bias-(mean+offset)*scale) = x*scale+(bias-mean*scale) := by ring

/-- The common normalized second moment identifies the original variance. Nonzero learned
slopes then recover every centered coordinate, leaving just one common translation. -/
theorem centered_fiber {J : Type*} (a b gain bias : J → ℝ) (u v e p q : ℝ)
    (he : 0 < e) (hp : 0 ≤ p) (hq : 0 ≤ q) (hg : ∀ j, gain j ≠ 0)
    (moment : p/(e+p)=q/(e+q))
    (same : ∀ j, gain j*((a j-u)/Real.sqrt (e+p))+bias j =
                  gain j*((b j-v)/Real.sqrt (e+q))+bias j) :
    ∀ j, b j-a j = v-u := by
  have eq := variance_injective e p q he hp hq moment
  subst q
  have nz : Real.sqrt (e+p) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by linarith))
  intro j
  have hc := mul_left_cancel₀ (hg j) (add_right_cancel (same j))
  have hd : a j-u = b j-v := (div_left_inj' nz).mp hc
  linarith

theorem masked_join (x left right : Bank I) :
    (fun j => x j * left j) = (fun j => x j * right j) ↔
    ∀ j, x j ≠ 0 → left j = right j := by
  constructor
  · intro h j hj; exact mul_left_cancel₀ hj (congrFun h j)
  · intro h; funext j; by_cases hj : x j = 0
    · simp [hj]
    · rw [h j hj]

theorem conditional_separation {S X O : Type*} (read : Bank I → S → X → O)
    (a b x : Bank I) (s : S) (other : X) (h : ∀ j, x j ≠ 0 → a j = b j) :
    read (fun j => x j*a j) s other = read (fun j => x j*b j) s other := by
  rw [(masked_join x a b).mpr h]

/-- An original compensation arm is a source actuator for the joint message. -/
theorem compensate {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (A : X →+ Y) (R : Y →+ X) (right : ∀ y, A (R y) = y) (v : X) (before after : Y) :
    A (v + R (before-after)) + after = A v + before := by
  rw [map_add,right]; abel

/-- An arbitrary masked interval protects the later bank, even while the upstream banks evolve. -/
theorem protected_interval {S : Type*} (a b : ℕ → S) (advance : ℕ → S → S) (n : ℕ)
    (start : a 0 = b 0)
    (left : ∀ t < n, a (t+1) = advance t (a t))
    (right : ∀ t < n, b (t+1) = advance t (b t)) : a n = b n := by
  induction n with
  | zero => exact start
  | succ k ih =>
    rw [left k (by omega), right k (by omega),
        ih (fun t h => left t (by omega)) (fun t h => right t (by omega))]

/-- Two opposite measurements along a lattice of attainable requests imply a distinguishing
single shift. This applies even if the physical decision has several intervening boundaries. -/
theorem distinguishing_shift {O : Type*} (read : ℕ → O) (n : ℕ)
    (different : read 0 ≠ read n) : ∃ k < n, read k ≠ read (k+1) := by
  induction n with
  | zero => exact (different rfl).elim
  | succ t ih =>
    by_cases h : read 0 = read t
    · exact ⟨t,by omega,fun e => different (h.trans e)⟩
    · obtain ⟨k,hk,hv⟩ := ih h
      exact ⟨k,by omega,hv⟩

end
end VerificationKernel.Mechanics.Recovered.PairedMemoryImage

end

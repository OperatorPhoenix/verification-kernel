import VerificationKernel.Kernel.Consumer.ControllerResponse
import VerificationKernel.Kernel.Consumer.QuadraticDemand
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Spectral Budget

Relate a fresh source account and its available gap to the complete directed consumer.
-/

section

/-! The original source majorant, its support-local version, and their exact
carried difference. Shared per-position masses are retained. -/
namespace VerificationKernel.Mechanics.Recovered.SupportedFreshAccount
open Finset
open LinearMap (BilinForm)
open QuadraticReadDemand
noncomputable section
variable {T E F : Type*} [Fintype T] [DecidableEq T]
variable [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def mass (psi : T → ℝ) (I : Finset T) : ℝ := ∑ t ∈ I, psi t
def energy (psi : T → ℝ) (G : T → BilinForm ℝ E) (I : Finset T) : BilinForm ℝ E :=
  ∑ t ∈ I, psi t • G t
def localAccount (psi : T → ℝ) (G : T → BilinForm ℝ E) (I : Finset T) : BilinForm ℝ E :=
  mass psi I • energy psi G I
def inheritedAccount (psi : T → ℝ) (G : T → BilinForm ℝ E) (I : Finset T) : BilinForm ℝ E :=
  mass psi univ • energy psi G I

theorem mass_partition (psi : T → ℝ) (I : Finset T) :
    mass psi univ = mass psi I + mass psi Iᶜ := by
  simpa [mass] using (Finset.sum_add_sum_compl I psi).symm

theorem unread_charge (psi : T → ℝ) (G : T → BilinForm ℝ E) (I : Finset T) :
    inheritedAccount psi G I - localAccount psi G I = mass psi Iᶜ • energy psi G I := by
  rw [inheritedAccount, localAccount, mass_partition psi I, add_smul]
  abel

theorem energy_nonneg (psi : T → ℝ) (G : T → BilinForm ℝ E) (I : Finset T)
    (hp : ∀ t ∈ I, 0 ≤ psi t) (hg : ∀ t ∈ I, ∀ u, 0 ≤ G t u u) :
    ∀ u, 0 ≤ energy psi G I u u := by
  intro u
  change 0 ≤ (∑ t ∈ I, psi t • G t) u u
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg (fun t ht => mul_nonneg (hp t ht) (hg t ht u))

theorem unread_nonneg (psi : T → ℝ) (G : T → BilinForm ℝ E) (I : Finset T)
    (hp : ∀ t, 0 ≤ psi t) (hg : ∀ t, ∀ u, 0 ≤ G t u u) :
    ∀ u, 0 ≤ (inheritedAccount psi G I - localAccount psi G I) u u := by
  rw [unread_charge]
  intro u
  change 0 ≤ mass psi Iᶜ * energy psi G I u u
  exact mul_nonneg (Finset.sum_nonneg (fun t _ => hp t))
    (energy_nonneg psi G I (fun t _ => hp t) (fun t _ => hg t) u)

/-- Weighted Cauchy-Schwarz includes zero allowances. `r` is the actual signed
projection at each position; `e` is that position's nonnegative read energy. -/
theorem local_majorant (I : Finset T) (psi e r : T → ℝ)
    (hp : ∀ t ∈ I, 0 ≤ psi t) (he : ∀ t ∈ I, 0 ≤ e t)
    (hr : ∀ t ∈ I, (r t)^2 ≤ (psi t)^2 * e t) :
    (∑ t ∈ I, r t)^2 ≤ mass psi I * ∑ t ∈ I, psi t * e t := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I hp
    (fun t ht => mul_nonneg (hp t ht) (he t ht))
  intro t ht
  calc (r t)^2 ≤ (psi t)^2 * e t := hr t ht
    _ = psi t * (psi t * e t) := by ring

theorem step_difference (C H : BilinForm ℝ E) (a : ℝ) (B : F →ₗ[ℝ] E)
    (Q U : BilinForm ℝ F) :
    step C a B Q - step H a B U = step (C-H) a B (Q-U) := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change a * C (B u) (B v) + Q u v - (a * H (B u) (B v) + U u v) =
    a * (C (B u) (B v) - H (B u) (B v)) + (Q u v - U u v)
  ring

section Tower
variable (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module ℝ (V n)]
variable (C H : BilinForm ℝ (V 0)) (a : ℕ → ℝ)
variable (B : ∀ n, V (n+1) →ₗ[ℝ] V n)
variable (Q U : ∀ n, BilinForm ℝ (V (n+1)))

theorem complete_carried_difference (n : ℕ) :
    forward V C a B Q n - forward V H a B U n =
      forward V (C-H) a B (fun j => Q j-U j) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [forward, step_difference, ih]

theorem carried_nonneg (ha : ∀ n, 0 ≤ a n) (h0 : ∀ u, 0 ≤ (C-H) u u)
    (hQ : ∀ n u, 0 ≤ (Q n-U n) u u) (n : ℕ) :
    ∀ u, 0 ≤ (forward V C a B Q n - forward V H a B U n) u u := by
  rw [complete_carried_difference]
  induction n with
  | zero => exact h0
  | succ n ih => exact step_nonneg _ _ _ _ (ha n) ih (hQ n)

theorem complete_gap_read (n : ℕ) (R : F →ₗ[ℝ] V n) :
    read (forward V C a B Q n - forward V H a B U n) R =
      readback V (C-H) a B (fun j => Q j-U j) n R := by
  rw [complete_carried_difference, readback_eq]

end Tower
end
end VerificationKernel.Mechanics.Recovered.SupportedFreshAccount

end

section

/-! Causal support derived through the masked source construction. The local
zero laws are bound to the frozen norm/read, rotation and nonlinear derivative
operations in the source audit, for both signals and tracked errors. -/
namespace VerificationKernel.Mechanics.Recovered.CausalSourceRead
open Finset
noncomputable section
variable {T X W V : Type*} [Fintype T] [LinearOrder T]
variable [AddCommGroup X] [AddCommGroup W] [AddCommGroup V] [Module ℝ V]

def ZeroPrefix (t : T) (x : T → X) : Prop := ∀ i, i ≤ t → x i = 0

/-- Query and key effects read the SAME input x at their named positions.
`response` includes the full weighted row contraction; `deliver` retains its
signed payload. Bundled signal/error values may be used for X,W,V. -/
structure Chain (T X W V : Type*) [Fintype T] [LinearOrder T]
    [AddCommGroup X] [AddCommGroup W] [AddCommGroup V] [Module ℝ V] where
  query : T → T → X → W
  key : T → T → X → W
  query_zero : ∀ i j, query i j 0 = 0
  key_zero : ∀ i j, key i j 0 = 0
  response : T → (T → W) → T → W
  response_zero : ∀ i, response i 0 = 0
  deliver : T → T → W → V
  deliver_zero : ∀ i j, deliver i j 0 = 0
  value : T → X → V
  value_zero : ∀ j, value j 0 = 0
  probability : T → T → ℝ
  masked : ∀ i j, i < j → probability i j = 0
  write : T → V → X
  write_zero : ∀ i, write i 0 = 0
  localResponse : T → X → X
  local_zero : ∀ i, localResponse i 0 = 0
  parallel : Bool

namespace Chain
variable (c : Chain T X W V)

def score (x : T → X) (i j : T) : W :=
  if j ≤ i then c.query i j (x i) + c.key i j (x j) else 0

def responseRow (x : T → X) (i : T) : T → W := c.response i (c.score x i)

def blend (x : T → X) (i : T) : V :=
  ∑ j, (c.deliver i j (c.responseRow x i j) + c.probability i j • c.value j (x j))

def residual (x : T → X) (i : T) : X := x i + c.write i (c.blend x i)

def run (x : T → X) (i : T) : X :=
  c.residual x i + c.localResponse i (if c.parallel then x i else c.residual x i)

theorem score_zero (t : T) (x : T → X) (hx : ZeroPrefix t x)
    (i : T) (hi : i ≤ t) : c.score x i = 0 := by
  funext j
  by_cases hj : j ≤ i
  · simp [score, hj, hx i hi, hx j (hj.trans hi), c.query_zero, c.key_zero]
  · simp [score, hj]

theorem response_zero_on_prefix (t : T) (x : T → X) (hx : ZeroPrefix t x)
    (i : T) (hi : i ≤ t) : c.responseRow x i = 0 := by
  rw [responseRow, c.score_zero t x hx i hi, c.response_zero]

theorem blend_zero (t : T) (x : T → X) (hx : ZeroPrefix t x)
    (i : T) (hi : i ≤ t) : c.blend x i = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have hr : c.responseRow x i j = 0 := congrFun (c.response_zero_on_prefix t x hx i hi) j
  by_cases hj : j ≤ i
  · simp [hr, c.deliver_zero, hx j (hj.trans hi), c.value_zero]
  · simp [hr, c.deliver_zero, c.masked i j (lt_of_not_ge hj)]

theorem residual_zero (t : T) (x : T → X) (hx : ZeroPrefix t x)
    (i : T) (hi : i ≤ t) : c.residual x i = 0 := by
  simp [residual, hx i hi, c.blend_zero t x hx i hi, c.write_zero]

theorem run_zero (t : T) (x : T → X) (hx : ZeroPrefix t x) :
    ZeroPrefix t (c.run x) := by
  intro i hi
  simp [run, c.residual_zero t x hx i hi, hx i hi, c.local_zero]

end Chain

theorem future_impulse (t j : T) (h : t < j) (v : X) :
    ZeroPrefix t (Pi.single j v) := by
  intro i hi
  have hij : i ≠ j := ne_of_lt (hi.trans_lt h)
  simp [Pi.single_apply, hij, Ne.symm hij]

theorem future_source_column (c : Chain T X W V) (t j : T) (h : t < j)
    (v : X) (i : T) (hi : i ≤ t) : c.run (Pi.single j v) i = 0 :=
  c.run_zero t _ (future_impulse t j h v) i hi

theorem compose_support (f g : (T → X) → T → X)
    (hf : ∀ t x, ZeroPrefix t x → ZeroPrefix t (f x))
    (hg : ∀ t x, ZeroPrefix t x → ZeroPrefix t (g x))
    (t : T) (x : T → X) (hx : ZeroPrefix t x) :
    ZeroPrefix t (g (f x)) := hg t _ (hf t x hx)

theorem joined_heads {H : Type*} [Fintype H] (f : H → (T → X) → T → X)
    (h : ∀ h t x, ZeroPrefix t x → ZeroPrefix t (f h x))
    (t : T) (x : T → X) (hx : ZeroPrefix t x) :
    ZeroPrefix t (fun i => ∑ h, f h x i) := by
  intro i hi
  exact Finset.sum_eq_zero (fun k _ => h k t x hx i hi)

section Linear
variable [Module ℝ X]

def cut (t : T) : Module.End ℝ (T → X) where
  toFun x i := if i ≤ t then x i else 0
  map_add' x y := by funext i; by_cases hi : i ≤ t <;> simp [hi]
  map_smul' a x := by funext i; by_cases hi : i ≤ t <;> simp [hi]

theorem cut_remainder (t : T) (x : T → X) : ZeroPrefix t (x - cut t x) := by
  intro i hi
  simp [cut, hi]

/-- The source-column proof supplies this premise for its assembled linear
operator. The omitted part is killed before the actual prefix read. -/
theorem linear_prefix_factor (f : Module.End ℝ (T → X))
    (hf : ∀ t x, ZeroPrefix t x → ZeroPrefix t (f x)) (t : T) (x : T → X) :
    cut t (f x) = cut t (f (cut t x)) := by
  have h := hf t (x - cut t x) (cut_remainder t x)
  funext i
  by_cases hi : i ≤ t
  · have hz := h i hi
    rw [map_sub] at hz
    have he : f x i = f (cut t x) i := sub_eq_zero.mp hz
    simp [cut, hi, he]
  · simp [cut, hi]

theorem gram_cut {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (C : LinearMap.BilinForm ℝ (T → X)) (J : Y →ₗ[ℝ] (T → X)) (t : T)
    (hJ : ∀ y, cut t (J y) = J y) :
    QuadraticReadDemand.read C J =
      QuadraticReadDemand.read (QuadraticReadDemand.read C (cut t)) J := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change C (J u) (J v) = C (cut t (J u)) (cut t (J v))
  rw [hJ, hJ]

end Linear
end
end VerificationKernel.Mechanics.Recovered.CausalSourceRead

end

section

/-! Exact source-relative slack of a balanced quadratic account. States are
linear evaluations on the covector space; B is the source pullback. Contacts
are signed in the identity and nonnegative only under an explicit premise. -/
namespace VerificationKernel.Mechanics.Recovered.BalancedSourceGap
open LinearMap (BilinForm)
open QuadraticReadDemand
noncomputable section
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

def outer (x : E →ₗ[ℝ] ℝ) : BilinForm ℝ E := BilinForm.linMulLin x x
def gap (C : BilinForm ℝ E) (x : E →ₗ[ℝ] ℝ) : BilinForm ℝ E := C - outer x
def update (x : E →ₗ[ℝ] ℝ) (B : F →ₗ[ℝ] E) (f : F →ₗ[ℝ] ℝ) := x.comp B + f
def alignment (x : E →ₗ[ℝ] ℝ) (B : F →ₗ[ℝ] E) (f : F →ₗ[ℝ] ℝ) (t : ℝ) :=
  (1-t) • x.comp B - t • f
def balanced (C : BilinForm ℝ E) (t : ℝ) (B : F →ₗ[ℝ] E)
    (P K : BilinForm ℝ F) : BilinForm ℝ F :=
  t⁻¹ • QuadraticReadDemand.read C B + (1-t)⁻¹ • P + K
def freshGap (x : E →ₗ[ℝ] ℝ) (B : F →ₗ[ℝ] E) (f : F →ₗ[ℝ] ℝ)
    (t : ℝ) (P K : BilinForm ℝ F) : BilinForm ℝ F :=
  (1-t)⁻¹ • gap P f + (t*(1-t))⁻¹ • outer (alignment x B f t) + K

theorem exact_step (C : BilinForm ℝ E) (x : E →ₗ[ℝ] ℝ) (B : F →ₗ[ℝ] E)
    (f : F →ₗ[ℝ] ℝ) (t : ℝ) (P K : BilinForm ℝ F)
    (ht : t ≠ 0) (h1 : 1-t ≠ 0) :
    gap (balanced C t B P K) (update x B f) =
      step (gap C x) t⁻¹ B (freshGap x B f t P K) := by
  apply LinearMap.ext; intro u
  apply LinearMap.ext; intro v
  change (t⁻¹ * C (B u) (B v) + (1-t)⁻¹ * P u v + K u v) -
      (x (B u) + f u)*(x (B v) + f v) =
    t⁻¹ * (C (B u) (B v) - x (B u)*x (B v)) +
      ((1-t)⁻¹ * (P u v - f u*f v) + (t*(1-t))⁻¹ *
      (((1-t)*x (B u)-t*f u)*((1-t)*x (B v)-t*f v)) + K u v)
  field_simp
  <;> ring

theorem fresh_nonneg (x : E →ₗ[ℝ] ℝ) (B : F →ₗ[ℝ] E) (f : F →ₗ[ℝ] ℝ)
    (t : ℝ) (P K : BilinForm ℝ F) (ht : 0 < t) (h1 : t < 1)
    (hP : ∀ u, 0 ≤ gap P f u u) (hK : ∀ u, 0 ≤ K u u) :
    ∀ u, 0 ≤ freshGap x B f t P K u u := by
  intro u
  change 0 ≤ (1-t)⁻¹ * gap P f u u + (t*(1-t))⁻¹ *
    (alignment x B f t u * alignment x B f t u) + K u u
  exact add_nonneg (add_nonneg
    (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr h1.le)) (hP u))
    (mul_nonneg (inv_nonneg.mpr (mul_nonneg ht.le (sub_nonneg.mpr h1.le)))
      (mul_self_nonneg _))) (hK u)

theorem read_zero_iff (C : BilinForm ℝ E) (x : E →ₗ[ℝ] ℝ) (B : F →ₗ[ℝ] E)
    (f : F →ₗ[ℝ] ℝ) (t : ℝ) (P K : BilinForm ℝ F) (u : F)
    (ht : 0 < t) (h1 : t < 1)
    (hC : 0 ≤ gap C x (B u) (B u)) (hP : 0 ≤ gap P f u u) (hK : 0 ≤ K u u) :
    gap (balanced C t B P K) (update x B f) u u = 0 ↔
      gap C x (B u) (B u) = 0 ∧ gap P f u u = 0 ∧
      alignment x B f t u = 0 ∧ K u u = 0 := by
  rw [exact_step C x B f t P K (ne_of_gt ht) (ne_of_gt (sub_pos.mpr h1))]
  change t⁻¹ * gap C x (B u) (B u) +
    ((1-t)⁻¹ * gap P f u u + (t*(1-t))⁻¹ *
      (alignment x B f t u * alignment x B f t u) + K u u) = 0 ↔ _
  have a : 0 < t⁻¹ := inv_pos.mpr ht
  have b : 0 < (1-t)⁻¹ := inv_pos.mpr (sub_pos.mpr h1)
  have c : 0 < (t*(1-t))⁻¹ := inv_pos.mpr (mul_pos ht (sub_pos.mpr h1))
  have ha := mul_nonneg a.le hC
  have hb := mul_nonneg b.le hP
  have hc := mul_nonneg c.le (mul_self_nonneg (alignment x B f t u))
  constructor
  · intro hz
    have za : t⁻¹ * gap C x (B u) (B u) = 0 := by linarith
    have zb : (1-t)⁻¹ * gap P f u u = 0 := by linarith
    have zc : (t*(1-t))⁻¹ * (alignment x B f t u * alignment x B f t u) = 0 := by linarith
    refine ⟨(mul_eq_zero.mp za).resolve_left (ne_of_gt a),
      (mul_eq_zero.mp zb).resolve_left (ne_of_gt b), ?_, by linarith⟩
    exact (mul_self_eq_zero.mp ((mul_eq_zero.mp zc).resolve_left (ne_of_gt c)))
  · rintro ⟨za, zb, zc, zk⟩
    simp [za, zb, zc, zk]

theorem no_fresh (C : BilinForm ℝ E) (x : E →ₗ[ℝ] ℝ)
    (B : F →ₗ[ℝ] E) (K : BilinForm ℝ F) :
    gap (QuadraticReadDemand.read C B + K) (x.comp B) =
      QuadraticReadDemand.read (gap C x) B + K := by
  apply LinearMap.ext; intro u
  apply LinearMap.ext; intro v
  change C (B u) (B v) + K u v - x (B u)*x (B v) =
    (C (B u) (B v)-x (B u)*x (B v)) + K u v
  ring

theorem zero_carry (P K : BilinForm ℝ F) (f : F →ₗ[ℝ] ℝ) (b : ℝ) :
    gap (b • P + K) f = b • gap P f + (b-1) • outer f + K := by
  apply LinearMap.ext; intro u
  apply LinearMap.ext; intro v
  change b*P u v+K u v-f u*f v = b*(P u v-f u*f v)+(b-1)*(f u*f v)+K u v
  ring

section Tower
variable (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module ℝ (V n)]
variable (x0 : V 0 →ₗ[ℝ] ℝ) (B : ∀ n, V (n+1) →ₗ[ℝ] V n)
variable (f : ∀ n, V (n+1) →ₗ[ℝ] ℝ)

def signal : ∀ n, V n →ₗ[ℝ] ℝ
  | 0 => x0
  | n+1 => update (signal n) (B n) (f n)

variable (C0 : BilinForm ℝ (V 0)) (t : ℕ → ℝ)
variable (P K : ∀ n, BilinForm ℝ (V (n+1)))

def enclosure := forward V C0 (fun n => (t n)⁻¹) B (fun n => (1-t n)⁻¹ • P n + K n)
def localGap (n : ℕ) := freshGap (signal V x0 B f n) (B n) (f n) (t n) (P n) (K n)

theorem complete_gap (ht : ∀ n, t n ≠ 0) (h1 : ∀ n, 1-t n ≠ 0) (n : ℕ) :
    gap (enclosure V B C0 t P K n) (signal V x0 B f n) =
      forward V (gap C0 x0) (fun j => (t j)⁻¹) B (localGap V x0 B f t P K) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : enclosure V B C0 t P K (n+1) =
      balanced (enclosure V B C0 t P K n) (t n) (B n) (P n) (K n) := by
      simp [enclosure, forward, balanced, step, add_assoc]
    rw [he, signal, exact_step _ _ _ _ _ _ _ (ht n) (h1 n), ih]
    rfl

theorem complete_read (ht : ∀ n, t n ≠ 0) (h1 : ∀ n, 1-t n ≠ 0)
    (n : ℕ) (R : F →ₗ[ℝ] V n) :
    QuadraticReadDemand.read
      (gap (enclosure V B C0 t P K n) (signal V x0 B f n)) R =
      readback V (gap C0 x0) (fun j => (t j)⁻¹) B (localGap V x0 B f t P K) n R := by
  rw [complete_gap V x0 B f C0 t P K ht h1, readback_eq]

end Tower
end
end VerificationKernel.Mechanics.Recovered.BalancedSourceGap

end

section

namespace VerificationKernel.Mechanics.Recovered.BalancedGapRead
open LinearMap (BilinForm)
open QuadraticReadDemand BalancedSourceGap
noncomputable section

theorem scalar_gap (t a b : ℝ) (ht : t ≠ 0) (h1 : 1-t ≠ 0) :
    a^2/t + b^2/(1-t) - (a+b)^2 = ((1-t)*a-t*b)^2/(t*(1-t)) := by
  field_simp
  <;> ring

theorem opposite_effects_floor (t : ℝ) (ht : 0 < t) (h1 : t < 1) :
    4 ≤ (1 : ℝ)^2/t + (-1 : ℝ)^2/(1-t) - (1 + (-1 : ℝ))^2 := by
  rw [scalar_gap t 1 (-1) (ne_of_gt ht) (ne_of_gt (sub_pos.mpr h1))]
  have hd : 0 < t*(1-t) := mul_pos ht (sub_pos.mpr h1)
  apply (le_div_iff₀ hd).2
  nlinarith [sq_nonneg (t-(1/2 : ℝ))]

/-- The source manuscript already owns the RV/RX identification. This checks
its complete scale, including the RV contact multiplied by n+1. -/
theorem rv_rewrite (n c p k : ℝ) (hn : 0 < n) :
    (n+1)*(c+p+k) = (n*c)/(n/(n+1)) + p/(1-n/(n+1)) + (n+1)*k := by
  have hN : n+1 ≠ 0 := ne_of_gt (by linarith : 0 < n+1)
  have he : 1-n/(n+1) = 1/(n+1) := by field_simp; ring
  rw [he]
  field_simp
  <;> ring

variable (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module ℝ (V n)]
variable (x0 : V 0 →ₗ[ℝ] ℝ) (B : ∀ n, V (n+1) →ₗ[ℝ] V n)
variable (f : ∀ n, V (n+1) →ₗ[ℝ] ℝ) (C0 : BilinForm ℝ (V 0)) (t : ℕ → ℝ)
variable (P K : ∀ n, BilinForm ℝ (V (n+1)))

def closes : ∀ n, V n → Prop
  | 0, u => gap C0 x0 u u = 0
  | n+1, u => closes n (B n u) ∧ gap (P n) (f n) u u = 0 ∧
      alignment (signal V x0 B f n) (B n) (f n) (t n) u = 0 ∧ K n u u = 0

theorem gap_nonneg (ht : ∀ n, 0 < t n) (h1 : ∀ n, t n < 1)
    (h0 : ∀ u, 0 ≤ gap C0 x0 u u)
    (hP : ∀ n u, 0 ≤ gap (P n) (f n) u u) (hK : ∀ n u, 0 ≤ K n u u) (n : ℕ) :
    ∀ u, 0 ≤ gap (enclosure V B C0 t P K n) (signal V x0 B f n) u u := by
  rw [complete_gap V x0 B f C0 t P K (fun j => ne_of_gt (ht j))
    (fun j => ne_of_gt (sub_pos.mpr (h1 j)))]
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact step_nonneg _ _ _ _ (inv_nonneg.mpr (ht n).le) ih
      (fresh_nonneg _ _ _ _ _ _ (ht n) (h1 n) (hP n) (hK n))

/-- No local contributor is dropped: zero final slack is equivalent to the
entire pulled-back source-relative gap program closing. -/
theorem complete_zero_iff (ht : ∀ n, 0 < t n) (h1 : ∀ n, t n < 1)
    (h0 : ∀ u, 0 ≤ gap C0 x0 u u)
    (hP : ∀ n u, 0 ≤ gap (P n) (f n) u u) (hK : ∀ n u, 0 ≤ K n u u) (n : ℕ) :
    ∀ u, gap (enclosure V B C0 t P K n) (signal V x0 B f n) u u = 0 ↔
      closes V x0 B f C0 t P K n u := by
  induction n with
  | zero => intro u; rfl
  | succ n ih =>
    intro u
    have he : enclosure V B C0 t P K (n+1) =
      balanced (enclosure V B C0 t P K n) (t n) (B n) (P n) (K n) := by
      simp [enclosure, forward, balanced, step, add_assoc]
    rw [he, signal, read_zero_iff _ _ _ _ _ _ _ _ (ht n) (h1 n)
      (gap_nonneg V x0 B f C0 t P K ht h1 h0 hP hK n (B n u)) (hP n u) (hK n u)]
    change (_ ∧ _ ∧ _ ∧ _) ↔ (closes V x0 B f C0 t P K n (B n u) ∧ _ ∧ _ ∧ _)
    rw [ih]

theorem obstruction_is_strict (ht : ∀ n, 0 < t n) (h1 : ∀ n, t n < 1)
    (h0 : ∀ u, 0 ≤ gap C0 x0 u u)
    (hP : ∀ n u, 0 ≤ gap (P n) (f n) u u) (hK : ∀ n u, 0 ≤ K n u u)
    (n : ℕ) (u : V n) (hf : ¬ closes V x0 B f C0 t P K n u) :
    0 < gap (enclosure V B C0 t P K n) (signal V x0 B f n) u u := by
  have hne : gap (enclosure V B C0 t P K n) (signal V x0 B f n) u u ≠ 0 :=
    fun hz => hf ((complete_zero_iff V x0 B f C0 t P K ht h1 h0 hP hK n u).mp hz)
  exact lt_of_le_of_ne (gap_nonneg V x0 B f C0 t P K ht h1 h0 hP hK n u) (Ne.symm hne)

end
end VerificationKernel.Mechanics.Recovered.BalancedGapRead

end

section

/-! The source signal's exact quadratic account is itself an owned QD
recurrence. Subtraction supplies gap transport through arbitrary finite branch
multipliers, including zero carry; no new recurrence engine is introduced. -/
namespace VerificationKernel.Mechanics.Recovered.SourceGapTransport
open LinearMap (BilinForm)
open QuadraticReadDemand BalancedSourceGap SupportedFreshAccount
noncomputable section
variable (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module ℝ (V n)]
variable (x : ∀ n, V n →ₗ[ℝ] ℝ) (a : ℕ → ℝ)
variable (B : ∀ n, V (n+1) →ₗ[ℝ] V n)

def sourceInjection (n : ℕ) : BilinForm ℝ (V (n+1)) :=
  outer (x (n+1)) - a n • QuadraticReadDemand.read (outer (x n)) (B n)

theorem source_reconstructed (n : ℕ) :
    forward V (outer (x 0)) a B (sourceInjection V x a B) n = outer (x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [forward, ih, step, sourceInjection]
    abel

variable (C0 : BilinForm ℝ (V 0)) (Q : ∀ n, BilinForm ℝ (V (n+1)))

theorem complete_gap (n : ℕ) :
    gap (forward V C0 a B Q n) (x n) =
      forward V (gap C0 (x 0)) a B (fun j => Q j-sourceInjection V x a B j) n := by
  unfold gap
  rw [← source_reconstructed V x a B n]
  exact complete_carried_difference V C0 (outer (x 0)) a B Q (sourceInjection V x a B) n

theorem complete_read {F : Type*} [AddCommGroup F] [Module ℝ F]
    (n : ℕ) (R : F →ₗ[ℝ] V n) :
    QuadraticReadDemand.read (gap (forward V C0 a B Q n) (x n)) R =
      readback V (gap C0 (x 0)) a B (fun j => Q j-sourceInjection V x a B j) n R := by
  rw [complete_gap V x a B C0 Q, readback_eq]

def closes : ∀ n, V n → Prop
  | 0, u => gap C0 (x 0) u u = 0
  | n+1, u => (a n = 0 ∨ closes n (B n u)) ∧
      (Q n-sourceInjection V x a B n) u u = 0

theorem gap_nonneg (ha : ∀ n, 0 ≤ a n) (h0 : ∀ u, 0 ≤ gap C0 (x 0) u u)
    (hQ : ∀ n u, 0 ≤ (Q n-sourceInjection V x a B n) u u) (n : ℕ) :
    ∀ u, 0 ≤ gap (forward V C0 a B Q n) (x n) u u := by
  rw [complete_gap V x a B C0 Q]
  induction n with
  | zero => exact h0
  | succ n ih => exact step_nonneg _ _ _ _ (ha n) ih (hQ n)

theorem complete_zero_iff (ha : ∀ n, 0 ≤ a n) (h0 : ∀ u, 0 ≤ gap C0 (x 0) u u)
    (hQ : ∀ n u, 0 ≤ (Q n-sourceInjection V x a B n) u u) (n : ℕ) :
    ∀ u, gap (forward V C0 a B Q n) (x n) u u = 0 ↔ closes V x a B C0 Q n u := by
  rw [complete_gap V x a B C0 Q]
  induction n with
  | zero => intro u; rfl
  | succ n ih =>
    intro u
    have hn : 0 ≤ forward V (gap C0 (x 0)) a B
        (fun j => Q j-sourceInjection V x a B j) n (B n u) (B n u) := by
      rw [← complete_gap V x a B C0 Q]
      exact gap_nonneg V x a B C0 Q ha h0 hQ n (B n u)
    change a n * (forward V (gap C0 (x 0)) a B
      (fun j => Q j-sourceInjection V x a B j) n (B n u) (B n u)) +
      (Q n-sourceInjection V x a B n) u u = 0 ↔
      (a n = 0 ∨ closes V x a B C0 Q n (B n u)) ∧
      (Q n-sourceInjection V x a B n) u u = 0
    rw [add_eq_zero_iff_of_nonneg (mul_nonneg (ha n) hn) (hQ n u), mul_eq_zero, ih]

end
end VerificationKernel.Mechanics.Recovered.SourceGapTransport

end

section

/-! Conditional closure of a source-derived budget schedule. Fresh bounds may
depend on the current valid accounts; they are not frozen independently of
the carried deviation. Source/numerical applicability remains in the binding. -/
namespace VerificationKernel.Mechanics.Recovered.SourceBudgetClosure
open LinearMap (BilinForm)
open QuadraticReadDemand BalancedSourceGap
noncomputable section
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

def Bounds (s : ℝ) (C : BilinForm ℝ E) (x : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ u, (x u)^2 ≤ s * C u u

theorem counted_scalar (a b n c p : ℝ) (hn : 0 < n)
    (ha : a^2 ≤ n*c) (hb : b^2 ≤ p) :
    (a+b)^2 ≤ (n+1)*(c+p) := by
  have hA : 0 ≤ (n+1)*(n*c-a^2) := mul_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ n*(n+1)*(p-b^2) := mul_nonneg (mul_nonneg hn.le (by linarith)) (by linarith)
  have hid : n*((n+1)*(c+p)-(a+b)^2) =
      (n+1)*(n*c-a^2) + n*(n+1)*(p-b^2) + (a-n*b)^2 := by ring
  have h : 0 ≤ n*((n+1)*(c+p)-(a+b)^2) := by
    rw [hid]
    exact add_nonneg (add_nonneg hA hB) (sq_nonneg _)
  by_contra hbad
  have hneg : (n+1)*(c+p)-(a+b)^2 < 0 := by linarith
  exact (not_lt_of_ge h) (mul_neg_of_pos_of_neg hn hneg)

theorem counted_step (n : ℝ) (C : BilinForm ℝ E) (x : E →ₗ[ℝ] ℝ)
    (B : F →ₗ[ℝ] E) (f : F →ₗ[ℝ] ℝ) (P K : BilinForm ℝ F)
    (hn : 0 < n) (hC : Bounds n C x) (hP : Bounds 1 P f)
    (hK : ∀ u, 0 ≤ K u u) :
    Bounds (n+1) (QuadraticReadDemand.read C B + P + K) (update x B f) := by
  intro u
  have hp : (f u)^2 ≤ P u u := by simpa using hP u
  have h := counted_scalar (x (B u)) (f u) n (C (B u) (B u)) (P u u) hn (hC (B u)) hp
  change (x (B u)+f u)^2 ≤ (n+1)*((C (B u) (B u)+P u u)+K u u)
  have hk := mul_nonneg (show 0 ≤ n+1 by linarith) (hK u)
  nlinarith

theorem balanced_step (C : BilinForm ℝ E) (x : E →ₗ[ℝ] ℝ)
    (B : F →ₗ[ℝ] E) (f : F →ₗ[ℝ] ℝ) (P K : BilinForm ℝ F) (t : ℝ)
    (ht : 0 < t) (h1 : t < 1) (hC : Bounds 1 C x) (hP : Bounds 1 P f)
    (hK : ∀ u, 0 ≤ K u u) : Bounds 1 (balanced C t B P K) (update x B f) := by
  have hc : ∀ u, 0 ≤ gap C x u u := by
    intro u
    have h := hC u
    change 0 ≤ C u u-x u*x u
    exact sub_nonneg.mpr (by simpa only [one_mul, pow_two] using h)
  have hp : ∀ u, 0 ≤ gap P f u u := by
    intro u
    have h := hP u
    change 0 ≤ P u u-f u*f u
    exact sub_nonneg.mpr (by simpa only [one_mul, pow_two] using h)
  have hg : ∀ u, 0 ≤ gap (balanced C t B P K) (update x B f) u u := by
    rw [BalancedSourceGap.exact_step C x B f t P K (ne_of_gt ht) (ne_of_gt (sub_pos.mpr h1))]
    exact step_nonneg _ _ _ _ (inv_nonneg.mpr ht.le) hc
      (fresh_nonneg x B f t P K ht h1 hp hK)
  intro u
  have h := hg u
  change 0 ≤ balanced C t B P K u u - update x B f u * update x B f u at h
  simpa [pow_two] using sub_nonneg.mp h

/-- Branches carry actual source guards, not numerical heuristics. -/
inductive WeightedUpdate (C : BilinForm ℝ E) (x : E →ₗ[ℝ] ℝ)
    (B : F →ₗ[ℝ] E) (f : F →ₗ[ℝ] ℝ) (P K : BilinForm ℝ F) :
    BilinForm ℝ F → Prop
  | interior (t : ℝ) (ht : 0 < t) (h1 : t < 1) :
      WeightedUpdate C x B f P K (balanced C t B P K)
  | noFresh (hf : f = 0) :
      WeightedUpdate C x B f P K (QuadraticReadDemand.read C B + K)
  | zeroCarry (b : ℝ) (hb : 1 ≤ b) (hz : x.comp B = 0) :
      WeightedUpdate C x B f P K (b • P + K)

theorem weighted_update_sound (C : BilinForm ℝ E) (x : E →ₗ[ℝ] ℝ)
    (B : F →ₗ[ℝ] E) (f : F →ₗ[ℝ] ℝ) (P K next : BilinForm ℝ F)
    (step : WeightedUpdate C x B f P K next)
    (hC : Bounds 1 C x) (hP : Bounds 1 P f) (hK : ∀ u, 0 ≤ K u u) :
    Bounds 1 next (update x B f) := by
  cases step with
  | interior t ht h1 => exact balanced_step C x B f P K t ht h1 hC hP hK
  | noFresh hf =>
      intro u
      have hc := hC (B u)
      have hk := hK u
      simp only [one_mul] at hc
      simp only [update, hf, LinearMap.add_apply, LinearMap.comp_apply,
        add_zero, one_mul, read_apply]
      linarith
  | zeroCarry b hb hz =>
      intro u
      have hz' : x (B u) = 0 := by
        have := LinearMap.congr_fun hz u
        simpa using this
      have hp : (f u)^2 ≤ P u u := by simpa using hP u
      have hpp : 0 ≤ P u u := (sq_nonneg _).trans hp
      have hscale := mul_nonneg (sub_nonneg.mpr hb) hpp
      change (x (B u)+f u)^2 ≤ 1*(b*P u u+K u u)
      rw [hz']
      have hk := hK u
      nlinarith

section Tower
variable (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module ℝ (V n)]
variable (x : ∀ n, V n →ₗ[ℝ] ℝ) (B : ∀ n, V (n+1) →ₗ[ℝ] V n)
variable (f : ∀ n, V (n+1) →ₗ[ℝ] ℝ)
variable (C W : ∀ n, BilinForm ℝ (V n))
variable (P K H : ∀ n, BilinForm ℝ (V (n+1))) (active : ℕ → Prop)

/-- The local rule is invoked under the CURRENT invariant. P may depend on
both accounts; no independence or frozen-future-budget hypothesis is present.
An unavailable weighted stream does not invalidate the counted stream. -/
theorem conditional_two_stream
    (hx : ∀ n, x (n+1) = update (x n) (B n) (f n))
    (hc : ∀ n, C (n+1) = QuadraticReadDemand.read (C n) (B n) + P n + K n)
    (hw : ∀ n, active (n+1) → WeightedUpdate (W n) (x n) (B n) (f n) (P n) (H n) (W (n+1)))
    (hpast : ∀ n, active (n+1) → active n)
    (fresh : ∀ n : ℕ, Bounds ((n:ℝ)+1) (C n) (x n) →
      (active n → Bounds 1 (W n) (x n)) → Bounds 1 (P n) (f n))
    (hK : ∀ n u, 0 ≤ K n u u) (hH : ∀ n u, 0 ≤ H n u u)
    (h0 : Bounds 1 (C 0) (x 0)) (hw0 : active 0 → Bounds 1 (W 0) (x 0)) :
    ∀ n : ℕ, Bounds ((n:ℝ)+1) (C n) (x n) ∧ (active n → Bounds 1 (W n) (x n)) := by
  intro n
  induction n with
  | zero => exact ⟨by simpa using h0, hw0⟩
  | succ n ih =>
      have hp := fresh n ih.1 ih.2
      constructor
      · rw [hx n, hc n]
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
          counted_step ((n:ℝ)+1) (C n) (x n) (B n) (f n) (P n) (K n)
            (by positivity) ih.1 hp (hK n)
      · intro ha
        rw [hx n]
        exact weighted_update_sound (W n) (x n) (B n) (f n) (P n) (H n)
          (W (n+1)) (hw n ha) (ih.2 (hpast n ha)) hp (hH n)

end Tower
end
end VerificationKernel.Mechanics.Recovered.SourceBudgetClosure

end

section

/-! Complete refinement transport. The source supplies the local defect balls;
the maps are composed before taking support. Native inclusion and numerical
matrix enclosures remain explicit source/certificate premises. -/
namespace VerificationKernel.Mechanics.Recovered.JoinedProducerTube
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem four_expansion (J₁ J₂ J₃ J₄ : E →ₗ[ℝ] E)
    (x₀ x₁ x₂ x₃ x₄ f₁ f₂ f₃ f₄ : E)
    (h₀ : x₀=0) (h₁ : x₁=J₁ x₀+f₁) (h₂ : x₂=J₂ x₁+f₂)
    (h₃ : x₃=J₃ x₂+f₃) (h₄ : x₄=J₄ x₃+f₄) :
    x₄=J₄ (J₃ (J₂ f₁))+J₄ (J₃ f₂)+J₄ f₃+f₄ := by
  rw [h₄,h₃,h₂,h₁,h₀]
  simp only [map_zero,zero_add,map_add]

theorem row_ball (ell : E →ₗ[ℝ] ℝ) (T : E →ₗ[ℝ] E)
    (f : E) (c b : ℝ) (hc : 0≤c)
    (row : ∀ v, |ell (T v)|≤c*‖v‖) (ball : ‖f‖≤b) :
    |ell (T f)|≤c*b := (row f).trans (mul_le_mul_of_nonneg_left ball hc)

theorem four_row_support (ell : E →ₗ[ℝ] ℝ) (a b c d x : E)
    (A B C D : ℝ) (source : x=a+b+c+d)
    (ha : |ell a|≤A) (hb : |ell b|≤B) (hc : |ell c|≤C) (hd : |ell d|≤D) :
    |ell x|≤A+B+C+D := by
  rw [source]
  simp only [map_add]
  have h₁ := norm_add_le (ell a) (ell b)
  have h₂ := norm_add_le (ell a+ell b) (ell c)
  have h₃ := norm_add_le (ell a+ell b+ell c) (ell d)
  simp only [Real.norm_eq_abs] at h₁ h₂ h₃
  linarith

/-- In particular these maps need not commute, and injections are not independent. -/
theorem joined_row_radius (J₁ J₂ J₃ J₄ : E →ₗ[ℝ] E) (ell : E →ₗ[ℝ] ℝ)
    (x₀ x₁ x₂ x₃ x₄ f₁ f₂ f₃ f₄ : E) (A B C D : ℝ)
    (h₀ : x₀=0) (h₁ : x₁=J₁ x₀+f₁) (h₂ : x₂=J₂ x₁+f₂)
    (h₃ : x₃=J₃ x₂+f₃) (h₄ : x₄=J₄ x₃+f₄)
    (ha : |ell (J₄ (J₃ (J₂ f₁)))|≤A) (hb : |ell (J₄ (J₃ f₂))|≤B)
    (hc : |ell (J₄ f₃)|≤C) (hd : |ell f₄|≤D) : |ell x₄|≤A+B+C+D :=
  four_row_support ell _ _ _ _ x₄ A B C D
    (four_expansion J₁ J₂ J₃ J₄ x₀ x₁ x₂ x₃ x₄ f₁ f₂ f₃ f₄ h₀ h₁ h₂ h₃ h₄)
    ha hb hc hd

/-- The complete fixed-selector defect, including every crossing. -/
theorem response_radius (a d r : ℝ) (hr : |d|≤r) :
    0≤max 0 (a+d)-max 0 a-(if 0<a then d else 0) ∧
    max 0 (a+d)-max 0 a-(if 0<a then d else 0)≤max 0 (r-|a|) := by
  have hlo := (abs_le.mp hr).1
  have hhi := (abs_le.mp hr).2
  by_cases ha : 0<a
  · rw [if_pos ha,max_eq_right ha.le,abs_of_pos ha]
    by_cases hz : 0≤a+d
    · rw [max_eq_right hz]
      constructor
      · linarith
      · have := le_max_left (0:ℝ) (r-a); linarith
    · rw [max_eq_left (le_of_not_ge hz)]
      constructor
      · linarith
      · have := le_max_right (0:ℝ) (r-a); linarith
  · have ha' : a≤0 := le_of_not_gt ha
    rw [if_neg ha,max_eq_left ha',abs_of_nonpos ha',sub_zero]
    by_cases hz : 0≤a+d
    · rw [max_eq_right hz]
      constructor
      · linarith
      · have := le_max_right (0:ℝ) (r- -a); linarith
    · rw [max_eq_left (le_of_not_ge hz)]
      constructor
      · norm_num
      · have := le_max_left (0:ℝ) (r- -a); linarith

/-- Exact quadratic product remainder under two bounds on the SAME source. -/
theorem product_radius (g p G P : ℝ) (hg : |g|≤G) (hp : |p|≤P) :
    |g*p|≤G*P := by
  rw [abs_mul]
  exact mul_le_mul hg hp (abs_nonneg p) ((abs_nonneg g).trans hg)

theorem contact_difference (e e₀ E : ℝ) (h : |e|≤E) :
    -E-e₀≤e-e₀ ∧ e-e₀≤E-e₀ := by
  have he := abs_le.mp h
  constructor <;> linarith [he.1,he.2]

/-- Source state bounds constrain a fresh injection through its complete return law. -/
theorem source_return (ell : E →ₗ[ℝ] ℝ) (J : E →ₗ[ℝ] E)
    (x y f : E) (A B : ℝ) (law : y=J x+f)
    (output : |ell y|≤A) (incoming : |ell (J x)|≤B) : |ell f|≤A+B := by
  have he : ell f=ell y-ell (J x) := by rw [law,map_add]; ring
  rw [he]
  have h := norm_sub_le (ell y) (ell (J x))
  simp only [Real.norm_eq_abs] at h
  linarith

theorem source_return_refusal (ell : E →ₗ[ℝ] ℝ) (J : E →ₗ[ℝ] E)
    (x y f : E) (A B : ℝ) (output : |ell y|≤A) (incoming : |ell (J x)|≤B)
    (witness : A+B < |ell f|) : y≠J x+f := by
  intro law
  exact (not_lt_of_ge (source_return ell J x y f A B law output incoming)) witness

/-- Both cross terms survive for the same source; no independent fresh state. -/
theorem source_return_quadratic (C : LinearMap.BilinForm ℝ E)
    (y carried f : E) (law : y=carried+f) :
    C y y=C carried carried+C carried f+C f carried+C f f := by
  rw [law]
  simp only [map_add,LinearMap.add_apply]
  ring

/-- A narrowed producer image is consumed by the complete downstream contract. -/
theorem consumer_on_image {X : Type*} (actual : X) (region : X → Prop)
    (observation : X → ℝ) (lo hi : ℝ) (source : region actual)
    (consumer : ∀ x, region x → lo≤observation x ∧ observation x≤hi) :
    lo≤observation actual ∧ observation actual≤hi := consumer actual source

end
end VerificationKernel.Mechanics.Recovered.JoinedProducerTube

end

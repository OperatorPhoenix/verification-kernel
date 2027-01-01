import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic

/-!
# Quadratic Demand

Pull a quadratic read and its error requirements backward through the source directions.
-/

section

/-! Exact carriage of complete quadratic reads. The reader columns are
covectors; `B` below is the transpose of the forward source map. This uses
Mathlib's existing bilinear composition, not a new spectral estimate.
Source/numerical applicability is recorded in the scoped source audit. -/
namespace VerificationKernel.Mechanics.Recovered.QuadraticReadDemand
open LinearMap (BilinForm)
open Module (Basis)
noncomputable section

variable {E F G : Type*}
variable [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F]
variable [AddCommGroup G] [Module ℝ G]

abbrev read (C : BilinForm ℝ E) (R : F →ₗ[ℝ] E) : BilinForm ℝ F := C.comp R R

@[simp] theorem read_apply (C : BilinForm ℝ E) (R : F →ₗ[ℝ] E) (u v : F) :
    read C R u v = C (R u) (R v) := rfl

theorem read_comp (C : BilinForm ℝ E) (B : F →ₗ[ℝ] E) (R : G →ₗ[ℝ] F) :
    read (read C B) R = read C (B.comp R) := rfl

theorem read_id (C : BilinForm ℝ E) : read C (LinearMap.id : E →ₗ[ℝ] E) = C :=
  C.comp_id_id

/-- A source contact is part of the same prepared vector. Pulling its energy
back retains both mixed terms; replacing them by two separate energies is
not an identity. No symmetry or positive-semidefiniteness is required. -/
theorem affine_contact_read (C : BilinForm ℝ E) (R : F →ₗ[ℝ] E)
    (u : F) (e : E) :
    C (R u + e) (R u + e) = read C R u u +
      C (R u) e + C e (R u) + C e e := by
  simp only [map_add, LinearMap.add_apply, read_apply]
  ring

/-- The complete oriented cone slack on one common source. `a` includes the
reference margin and its admitted native allowance. The orientation must
still be checked separately; this algebra does not remove its sign premise. -/
theorem affine_cone_pullback (C : BilinForm ℝ E) (R : F →ₗ[ℝ] E)
    (w : E →ₗ[ℝ] ℝ) (u : F) (e : E) (a scale : ℝ) :
    (a + w (R u + e))^2 - scale * C (R u + e) (R u + e) =
      (a + w e)^2 + 2 * (a + w e) * ((w.comp R) u) + ((w.comp R) u)^2 -
        scale * (read C R u u + C (R u) e + C e (R u) + C e e) := by
  rw [affine_contact_read, map_add]
  simp only [LinearMap.comp_apply]
  ring

def step (C : BilinForm ℝ E) (a : ℝ) (B : F →ₗ[ℝ] E)
    (Q : BilinForm ℝ F) : BilinForm ℝ F := a • read C B + Q

theorem step_read (C : BilinForm ℝ E) (a : ℝ) (B : F →ₗ[ℝ] E)
    (Q : BilinForm ℝ F) (R : G →ₗ[ℝ] F) :
    read (step C a B Q) R = a • read C (B.comp R) + read Q R := by
  ext u v
  rfl

/-- The complete pulled-back read and fresh read, not a present decision or
coordinate diagonal alone, are the sufficient successor interface. -/
theorem successor_read (C D : BilinForm ℝ E) (a : ℝ) (B : F →ₗ[ℝ] E)
    (Q U : BilinForm ℝ F) (R : G →ₗ[ℝ] F)
    (hcarry : read C (B.comp R) = read D (B.comp R))
    (hfresh : read Q R = read U R) :
    read (step C a B Q) R = read (step D a B U) R := by
  rw [step_read, step_read, hcarry, hfresh]

theorem read_nonneg (C : BilinForm ℝ E) (R : F →ₗ[ℝ] E)
    (h : ∀ x, 0 ≤ C x x) : ∀ u, 0 ≤ read C R u u := fun u => h (R u)

theorem step_nonneg (C : BilinForm ℝ E) (a : ℝ) (B : F →ₗ[ℝ] E)
    (Q : BilinForm ℝ F) (ha : 0 ≤ a) (hC : ∀ x, 0 ≤ C x x)
    (hQ : ∀ y, 0 ≤ Q y y) : ∀ y, 0 ≤ step C a B Q y y := by
  intro y
  change 0 ≤ a * C (B y) (B y) + Q y y
  exact add_nonneg (mul_nonneg ha (hC (B y))) (hQ y)

theorem zero_carry (C : BilinForm ℝ E) (B : F →ₗ[ℝ] E) (Q : BilinForm ℝ F) :
    step C 0 B Q = Q := by simp [step]

theorem no_fresh (C : BilinForm ℝ E) (a : ℝ) (B : F →ₗ[ℝ] E) :
    step C a B 0 = a • read C B := by simp [step]

section Tower
variable (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module ℝ (V n)]
variable (C0 : BilinForm ℝ (V 0)) (a : ℕ → ℝ)
variable (B : ∀ n, V (n + 1) →ₗ[ℝ] V n)
variable (Q : ∀ n, BilinForm ℝ (V (n + 1)))

/-- The persistent complete account; dimensions may change at the final read. -/
def forward : (n : ℕ) → BilinForm ℝ (V n)
  | 0 => C0
  | n + 1 => step (forward n) (a n) (B n) (Q n)

/-- A complete reader pulled through the same source recurrence, retaining
every fresh contribution. This definition does not choose a position subset. -/
def readback : (n : ℕ) → (F →ₗ[ℝ] V n) → BilinForm ℝ F
  | 0, R => read C0 R
  | n + 1, R => a n • readback n ((B n).comp R) + read (Q n) R

theorem readback_eq (n : ℕ) : ∀ R : F →ₗ[ℝ] V n,
    readback V C0 a B Q n R = read (forward V C0 a B Q n) R := by
  induction n with
  | zero => intro R; rfl
  | succ n ih =>
      intro R
      simp only [readback, forward, step_read, ih]

/-- Exact values, including off-diagonal terms, follow before applying any
spectral, normalization, or decision consumer. -/
theorem complete_value (n : ℕ) (R : F →ₗ[ℝ] V n) (u v : F) :
    readback V C0 a B Q n R u v = forward V C0 a B Q n (R u) (R v) := by
  rw [readback_eq]
  rfl

/-- A later nonlinear consumer is preserved if it receives this ENTIRE read;
this does not permit omitting its other source, arithmetic, or history inputs. -/
theorem complete_consumer {O : Type*} (n : ℕ) (R : F →ₗ[ℝ] V n)
    (consume : BilinForm ℝ F → O) :
    consume (readback V C0 a B Q n R) = consume (read (forward V C0 a B Q n) R) := by
  rw [readback_eq]

end Tower

section Coordinates
variable {ι : Type*} (b : Basis ι ℝ E)

/-- Uses the owned Mathlib basis-extensionality theorem. A complete coordinate
account covers global norm/row-sum budgets too; a few quadratic diagonals do not. -/
theorem coordinate_complete (C D : BilinForm ℝ E)
    (h : ∀ i j, C (b i) (b j) = D (b i) (b j)) : C = D :=
  BilinForm.ext_basis b h

end Coordinates
end
end VerificationKernel.Mechanics.Recovered.QuadraticReadDemand

end

section

/-! Source-directed injection records and complete error interfaces. The source
binding is in source-directed-quadratic-evaluation. This does not assert that
the existing VJP's local residual is an accumulated pullback error. -/
namespace VerificationKernel.Mechanics.Recovered.DirectedQuadraticRead
open Finset
open LinearMap (BilinForm)
noncomputable section
variable {E F J I : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

def records (s : Finset J) (w : J → ℝ) (L : J → E →ₗ[ℝ] ℝ) : BilinForm ℝ E :=
  ∑ j ∈ s, w j • BilinForm.linMulLin (L j) (L j)

theorem records_apply (s : Finset J) (w : J → ℝ) (L : J → E →ₗ[ℝ] ℝ)
    (u v : E) : records s w L u v = ∑ j ∈ s, w j * L j u * L j v := by
  simp [records, mul_assoc]

/-- All cross-reader terms use the SAME pulled-back source record. -/
theorem read_records (s : Finset J) (w : J → ℝ) (L : J → E →ₗ[ℝ] ℝ)
    (R : F →ₗ[ℝ] E) :
    QuadraticReadDemand.read (records s w L) R =
      records s w (fun j => (L j).comp R) := by
  ext u v
  simp [records_apply]

theorem records_nonneg (s : Finset J) (w : J → ℝ) (L : J → E →ₗ[ℝ] ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (u : E) : 0 ≤ records s w L u u := by
  rw [records_apply]
  apply Finset.sum_nonneg
  intro j hj
  simpa [mul_assoc] using mul_nonneg (hw j hj) (mul_self_nonneg (L j u))

/-- A Gram enclosure of the IDEAL map already covers its query error. It
does not require a second stored-map error times a global source radius. -/
theorem ideal_read_enclosure (C : BilinForm ℝ E) (G K : BilinForm ℝ F)
    (R : F →ₗ[ℝ] E) (x : E →ₗ[ℝ] ℝ) (S : ℝ) (hS : 0 ≤ S)
    (hx : ∀ v, (x v)^2 ≤ S * C v v)
    (hread : ∀ u, C (R u) (R u) ≤ G u u + K u u) :
    ∀ u, (x (R u))^2 ≤ S * (G u u + K u u) := by
  intro u
  exact (hx (R u)).trans (mul_le_mul_of_nonneg_left (hread u) hS)

/-- Minimum of valid stream bounds, taken at each position of ONE state. -/
theorem common_state_energy (s : Finset I) (actual rv weighted : I → ℝ)
    (hr : ∀ i ∈ s, actual i ≤ rv i) (hw : ∀ i ∈ s, actual i ≤ weighted i) :
    (∑ i ∈ s, actual i) ≤ ∑ i ∈ s, min (rv i) (weighted i) := by
  exact Finset.sum_le_sum (fun i hi => le_min (hr i hi) (hw i hi))

theorem mixed_energy_le_stream_min (s : Finset I) (rv weighted : I → ℝ) :
    (∑ i ∈ s, min (rv i) (weighted i)) ≤
      min (∑ i ∈ s, rv i) (∑ i ∈ s, weighted i) := by
  exact le_min (Finset.sum_le_sum (fun i _ => min_le_left _ _))
    (Finset.sum_le_sum (fun i _ => min_le_right _ _))

/-- Block operator-energy inequalities assemble at the complete input. -/
theorem assemble_block_energy (s : Finset I) (energy bound : I → ℝ) (x2 : ℝ)
    (h : ∀ i ∈ s, energy i ≤ bound i * x2) :
    (∑ i ∈ s, energy i) ≤ (∑ i ∈ s, bound i) * x2 := by
  calc _ ≤ ∑ i ∈ s, bound i * x2 := Finset.sum_le_sum h
    _ = _ := (Finset.sum_mul s bound x2).symm

theorem block_envelope_cap (s : Finset I) (bound : I → ℝ) (global : ℝ)
    (h : ∀ i ∈ s, bound i ≤ global) :
    (∑ i ∈ s, bound i) ≤ (s.card : ℝ) * global := by
  calc _ ≤ ∑ _i ∈ s, global := Finset.sum_le_sum h
    _ = _ := by simp

/-- Complete PSD block-join bound: with y_t = A_t^T u_t this gives
u^T C u <= (sum_t lambda_max C_tt) * ||u||^2. Joint signs remain in sum y. -/
theorem gram_block_energy {Y : Type*} [NormedAddCommGroup Y]
    (s : Finset I) (y : I → Y) (bound energy : I → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ bound i) (he : ∀ i ∈ s, 0 ≤ energy i)
    (hy : ∀ i ∈ s, ‖y i‖^2 ≤ bound i * energy i) :
    ‖∑ i ∈ s, y i‖^2 ≤ (∑ i ∈ s, bound i) * ∑ i ∈ s, energy i := by
  calc
    _ ≤ (∑ i ∈ s, ‖y i‖)^2 := by
      simpa [pow_two] using mul_self_le_mul_self (norm_nonneg _) (norm_sum_le s y)
    _ ≤ _ := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hb he hy

/-- Complete finite-product contact; both input errors and their interaction. -/
theorem pair_contact (x y a b ex ey : ℝ)
    (hx : |x-a| ≤ ex) (hy : |y-b| ≤ ey) :
    |x*y-a*b| ≤ |a| *ey + ex*|b| + ex*ey := by
  have hex : 0 ≤ ex := (abs_nonneg _).trans hx
  have hid : x*y-a*b = (a*(y-b) + (x-a)*b) + (x-a)*(y-b) := by ring
  rw [hid]
  calc _ ≤ (|a*(y-b)| + |(x-a)*b|) + |(x-a)*(y-b)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |a| *|y-b| + |x-a| *|b| + |x-a| *|y-b| := by simp [abs_mul]
    _ ≤ _ := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hx (abs_nonneg _)))
      (mul_le_mul hx hy (abs_nonneg _) hex)

theorem weighted_pair_contact (s : Finset I) (d x y a b ex ey : I → ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hx : ∀ i ∈ s, |x i-a i| ≤ ex i)
    (hy : ∀ i ∈ s, |y i-b i| ≤ ey i) :
    |∑ i ∈ s, d i * (x i*y i-a i*b i)| ≤
      ∑ i ∈ s, d i * (|a i| *ey i+ex i*|b i| +ex i*ey i) := by
  calc _ ≤ ∑ i ∈ s, |d i * (x i*y i-a i*b i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, d i * |x i*y i-a i*b i| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_mul, abs_of_nonneg (hd i hi)]
    _ ≤ _ := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
      (pair_contact _ _ _ _ _ _ (hx i hi) (hy i hi)) (hd i hi))

end
end VerificationKernel.Mechanics.Recovered.DirectedQuadraticRead

end

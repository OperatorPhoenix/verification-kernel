import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import VerificationKernel.Kernel.Composition.JointRealization

/-!
# Edit Gauge

A gated unit's write is unchanged when its up-read is scaled by `c` and its write direction by `c⁻¹`:
the costs that are functions of the unit's function are unchanged and the bare norm of the edit is not.
A last-MLP edit read through a bias-free RMSNorm keeps the ordered winner on an activation region
wherever its logit-difference contact stays below the margin.
-/

section

/-! The gauge of a gated unit and the costs of an edit (E1, Plan 2 Part B item 4), and the last-MLP
regional warranty (R3C), which is an instance of the ordered-replacement owner. The gate's activation is
any function: the gauge never meets it (SwiGLU is the SiLU instance). The warranty's normalization is
bias-free: its scale is one positive number shared by every logit, so it orders nothing. -/
namespace VerificationKernel.Mechanics.Recovered.EditGauge
open Matrix

noncomputable section

/-! ### The gauge -/

section Gauge

/-- **The gauge leaves the write unchanged** (E1-SWIGLU-GAUGE-WRITE, the collided form): with the gate's
value `sg` and the up-read `u` scaled by `c ≠ 0`, the write direction scaled by `c⁻¹` writes the same, and
so does an edit direction scaled the same way. -/
theorem gauge_write {D : Type*} [AddCommGroup D] [Module ℝ D] (c sg u : ℝ) (hc : c ≠ 0) (d Δd : D) :
    (sg * (c * u)) • (c⁻¹ • d) = (sg * u) • d ∧ (sg * (c * u)) • (c⁻¹ • Δd) = (sg * u) • Δd := by
  have key : ∀ v : D, (sg * (c * u)) • (c⁻¹ • v) = (sg * u) • v := fun v => by
    rw [smul_smul]
    congr 1
    field_simp
  exact ⟨key d, key Δd⟩

/-- **Two costs of an edit are gauge invariant** (E1-GAUGE-COSTS, the collided form): the product of the
up-read's norm and the edit's norm, and the edit's norm relative to the write direction's. -/
theorem gauge_costs {U D : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup D]
    [NormedSpace ℝ D] (c : ℝ) (hc : c ≠ 0) (u : U) (d Δd : D) :
    ‖c • u‖ * ‖c⁻¹ • Δd‖ = ‖u‖ * ‖Δd‖ ∧ ‖c⁻¹ • Δd‖ / ‖c⁻¹ • d‖ = ‖Δd‖ / ‖d‖ := by
  have hc' : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  refine ⟨?_, ?_⟩
  · rw [norm_smul, norm_smul, norm_inv, mul_mul_mul_comm, mul_inv_cancel₀ hc', one_mul]
  · rw [norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr (inv_ne_zero hc))]

/-- **The bare norm of the edit is not gauge invariant** (E1-FROBENIUS-NOT-INVARIANT, the collided form):
at `c = 2` the edit `Δd = 1` is the edit `2⁻¹ • 1` of the other parametrization, and the two norms differ. -/
theorem frobenius_not_gauge_invariant : ‖(2 : ℝ)⁻¹ • (1 : ℝ)‖ ≠ ‖(1 : ℝ)‖ := by
  norm_num

variable {U D : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup D]
  [NormedSpace ℝ D]

/-- The SiLU activation. -/
def silu (t : ℝ) : ℝ := t / (1 + Real.exp (-t))

/-- A gated unit's write at input `x`: the gate's activation at the gate read `w` times the up-read `u`,
on the write direction `d`. -/
def gluWrite (act : ℝ → ℝ) (w u : U) (d : D) (x : U) : D := (act (inner ℝ w x) * inner ℝ u x) • d

/-- The SwiGLU unit's write: the gated unit with the SiLU gate. -/
def swigluWrite (w u : U) (d : D) (x : U) : D := gluWrite silu w u d x

/-- The gauge leaves a gated unit's write unchanged at every input, for any gate activation. -/
theorem glu_gauge_invariant (act : ℝ → ℝ) (w u : U) (c : ℝ) (hc : c ≠ 0) (v : D) (x : U) :
    gluWrite act w (c • u) (c⁻¹ • v) x = gluWrite act w u v x := by
  unfold gluWrite
  rw [real_inner_smul_left]
  exact (gauge_write c (act (inner ℝ w x)) (inner ℝ u x) hc v v).1

/-- **The SwiGLU write and the three costs of an edit are gauge invariant** (E1): under
`(u, d) ↦ (c • u, c⁻¹ • d)` with `c ≠ 0` and the edit `Δd ↦ c⁻¹ • Δd`, the unit writes the same at every
input, the edited unit writes the same at every input, the edit's write has the same norm at every input,
and the two norm costs (`gauge_costs`) are unchanged. -/
theorem swiglu_gauge_invariant_write (w u : U) (d Δd : D) (c : ℝ) (hc : c ≠ 0) :
    (∀ x, swigluWrite w (c • u) (c⁻¹ • d) x = swigluWrite w u d x) ∧
      (∀ x, swigluWrite w (c • u) (c⁻¹ • d + c⁻¹ • Δd) x = swigluWrite w u (d + Δd) x) ∧
      (∀ x, ‖swigluWrite w (c • u) (c⁻¹ • Δd) x‖ = ‖swigluWrite w u Δd x‖) ∧
      ‖c • u‖ * ‖c⁻¹ • Δd‖ = ‖u‖ * ‖Δd‖ ∧ ‖c⁻¹ • Δd‖ / ‖c⁻¹ • d‖ = ‖Δd‖ / ‖d‖ := by
  refine ⟨fun x => glu_gauge_invariant silu w u c hc d x, fun x => ?_,
    fun x => congrArg norm (glu_gauge_invariant silu w u c hc Δd x), gauge_costs c hc u d Δd⟩
  rw [← smul_add]
  exact glu_gauge_invariant silu w u c hc (d + Δd) x

/-- A gated MLP's write is unchanged by a gauge on every unit: its function does not fix the units'
up-read and write-direction norms, so a cost of an edit that reads them is not a cost of the function. -/
theorem mlp_gauge_invariant {J : Type*} (s : Finset J) (act : ℝ → ℝ) (w u : J → U) (d : J → D)
    (c : J → ℝ) (hc : ∀ j ∈ s, c j ≠ 0) (x : U) :
    ∑ j ∈ s, gluWrite act (w j) (c j • u j) ((c j)⁻¹ • d j) x = ∑ j ∈ s, gluWrite act (w j) (u j) (d j) x :=
  Finset.sum_congr rfl fun j hj => glu_gauge_invariant act (w j) (u j) (c j) (hc j hj) (d j) x

/-- The witness whole: the edited unit `(1, 1 + 1)` and its gauge image at `c = 2` compute the same
function, and the bare norms of their two edits differ (`frobenius_not_gauge_invariant`). -/
theorem frobenius_gauge_witness :
    (∀ x : ℝ, swigluWrite (1 : ℝ) ((2 : ℝ) • (1 : ℝ)) ((2 : ℝ)⁻¹ • (1 : ℝ) + (2 : ℝ)⁻¹ • (1 : ℝ)) x =
        swigluWrite (1 : ℝ) (1 : ℝ) ((1 : ℝ) + 1) x) ∧ ‖(2 : ℝ)⁻¹ • (1 : ℝ)‖ ≠ ‖(1 : ℝ)‖ :=
  ⟨(swiglu_gauge_invariant_write (1 : ℝ) (1 : ℝ) (1 : ℝ) (1 : ℝ) 2 two_ne_zero).2.1,
    frobenius_not_gauge_invariant⟩

end Gauge

/-! ### The last-MLP regional warranty -/

section Warranty

variable {m h : ℕ}

/-- The bias-free RMSNorm scale of a residual: the root of its mean square plus `eps` (the scale of
`NormalizedRegionLift.scale` at `D = m` on the coordinates). -/
def rmsScale (eps : ℝ) (r : Fin m → ℝ) : ℝ := Real.sqrt (eps + (∑ i, r i ^ 2) / m)

theorem rmsScale_pos {eps : ℝ} (heps : 0 < eps) (r : Fin m → ℝ) : 0 < rmsScale eps r :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg heps
    (div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (r i)) (Nat.cast_nonneg m)))

/-- Token `b`'s logit through a bias-free RMSNorm with gain `γ` and a bias-free unembedding row `Uₑ b`. -/
def rmsLogit (Uₑ : ℕ → Fin m → ℝ) (γ : Fin m → ℝ) (eps : ℝ) (r : Fin m → ℝ) (b : ℕ) : ℝ :=
  Uₑ b ⬝ᵥ ((rmsScale eps r)⁻¹ • (γ * r))

/-- The logit is the gain-folded read of the residual times the shared inverse scale. -/
theorem rmsLogit_eq (Uₑ : ℕ → Fin m → ℝ) (γ : Fin m → ℝ) (eps : ℝ) (r : Fin m → ℝ) (b : ℕ) :
    rmsLogit Uₑ γ eps r b = ((γ * Uₑ b) ⬝ᵥ r) * (rmsScale eps r)⁻¹ := by
  unfold rmsLogit
  rw [dotProduct_smul, smul_eq_mul, mul_comm]
  congr 1
  simp only [dotProduct, Pi.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The logits' cost family (the first minimum of the negated logits is their first maximum) is the
gain-folded cost family times the shared inverse scale. -/
theorem neg_rmsLogit_eq (Uₑ : ℕ → Fin m → ℝ) (γ : Fin m → ℝ) (eps : ℝ) (r : Fin m → ℝ) :
    (fun b => -rmsLogit Uₑ γ eps r b) = fun b => (-((γ * Uₑ b) ⬝ᵥ r)) * (rmsScale eps r)⁻¹ := by
  funext b
  rw [rmsLogit_eq]
  ring

/-- A positive scale shared by every score keeps the complete first minimum (the `Prefix` counterpart of
`NormalizedSetDecision.first_max_positive_scale`). -/
theorem prefix_mul_pos (f : ℕ → ℝ) (κ : ℝ) (hκ : 0 < κ) (eligible : ℕ → Prop) (n a : ℕ) :
    ComponentChoiceFold.Prefix (fun b => f b * κ) eligible n (some a) ↔
      ComponentChoiceFold.Prefix f eligible n (some a) := by
  simp only [ComponentChoiceFold.prefix_some_iff, mul_lt_mul_iff_left₀ hκ, mul_le_mul_iff_left₀ hκ]

/-- **The last-MLP regional warranty** (R3C, the vector form). An instance of
`ComponentRealization.bounded_ordered_replacement` (`Composition/JointRealization.lean`), which closes the
plan's R3C statement (the collision of `plan2_lean/statements.json`): here its two score families are the
gain-folded reads of the residual before and after the edit and its bound is the edit's contact.

A bias-free last MLP with activation `a` writes `a ᵥ* W`; the edit `ΔW` adds `a ᵥ* ΔW` to the final
residual `r` (which holds the unedited write), and nothing reads the residual after it but a bias-free
RMSNorm and a bias-free unembedding. Where on every activation of the region `region` the edit's contact on
the target-less-rival read, `|(a ᵥ* ΔW) ⬝ᵥ (γ * (Uₑ t - Uₑ b))|`, is at most `bound b`, and at the residual
`bound b` lies below the target's gain-folded margin over `b` (strictly for an earlier rival), the target
`t` that is the complete first maximum of the logits before the edit is the complete first maximum after it,
at every activation of the region. The normalization's scale is one positive number per residual,
shared by every logit, so the order is read without it. -/
theorem last_mlp_regional_warranty (Uₑ : ℕ → Fin m → ℝ) (γ : Fin m → ℝ) {eps : ℝ} (heps : 0 < eps)
    (ΔW : Matrix (Fin h) (Fin m) ℝ) (region : Set (Fin h → ℝ)) (bound : ℕ → ℝ)
    (eligible : ℕ → Prop) (n t : ℕ)
    (hcontact : ∀ a ∈ region, ∀ b < n, eligible b → |(a ᵥ* ΔW) ⬝ᵥ (γ * (Uₑ t - Uₑ b))| ≤ bound b)
    (a : Fin h → ℝ) (ha : a ∈ region) (r : Fin m → ℝ)
    (orig : ComponentChoiceFold.Prefix (fun b => -rmsLogit Uₑ γ eps r b) eligible n (some t))
    (hearlier : ∀ b < n, eligible b → b < t → bound b < (γ * (Uₑ t - Uₑ b)) ⬝ᵥ r)
    (hlater : ∀ b < n, eligible b → t ≤ b → bound b ≤ (γ * (Uₑ t - Uₑ b)) ⬝ᵥ r) :
    ComponentChoiceFold.Prefix (fun b => -rmsLogit Uₑ γ eps (r + a ᵥ* ΔW) b) eligible n (some t) := by
  have hs : ∀ r' : Fin m → ℝ, 0 < (rmsScale eps r')⁻¹ := fun r' => inv_pos.mpr (rmsScale_pos heps r')
  rw [neg_rmsLogit_eq, prefix_mul_pos _ _ (hs _)] at orig ⊢
  have diff : ∀ b (v : Fin m → ℝ), (γ * (Uₑ t - Uₑ b)) ⬝ᵥ v = (γ * Uₑ t) ⬝ᵥ v - (γ * Uₑ b) ⬝ᵥ v :=
    fun b v => by rw [mul_sub, sub_dotProduct]
  refine ComponentRealization.bounded_ordered_replacement _ _ bound eligible n t orig ?_ ?_ ?_
  · intro b hb eb
    have hc := (neg_le_abs _).trans (hcontact a ha b hb eb)
    rw [dotProduct_comm, diff] at hc
    have ht := dotProduct_add (γ * Uₑ t) r (a ᵥ* ΔW)
    have hb' := dotProduct_add (γ * Uₑ b) r (a ᵥ* ΔW)
    linarith
  · intro b hb eb hbt
    have := hearlier b hb eb hbt
    rw [diff] at this
    linarith
  · intro b hb eb htb
    have := hlater b hb eb htb
    rw [diff] at this
    linarith

/-- The toy unembedding: one coordinate, token `0` reads `1` and every other token `-1`. -/
def toyU (b : ℕ) (_ : Fin 1) : ℝ := if b = 0 then 1 else -1

/-- The toy's original winner: at the residual `1` under unit gain token `0` is the first maximum of two. -/
theorem toy_original : ComponentChoiceFold.Prefix (fun b => -rmsLogit toyU (fun _ => 1) 1 (fun _ => 1) b)
    (fun _ => True) 2 (some 0) := by
  rw [neg_rmsLogit_eq, prefix_mul_pos _ _ (inv_pos.mpr (rmsScale_pos one_pos _)),
    ComponentChoiceFold.prefix_some_iff]
  refine ⟨by norm_num, trivial, fun b _ _ hlt => absurd hlt (Nat.not_lt_zero b), fun b hb _ _ => ?_⟩
  interval_cases b <;> simp [toyU, dotProduct]

/-- **The warranty applied** (a toy, closed): on the region of the one activation `1`, an edit writing
`-1/2` has contact `|(-1/2) * 2| = 1` against the margin `2`, and token `0` stays the first maximum. -/
theorem warranty_toy : ComponentChoiceFold.Prefix
    (fun b => -rmsLogit toyU (fun _ => 1) 1
      ((fun _ => 1) + (fun _ => (1 : ℝ)) ᵥ* (fun _ _ => -1 / 2 : Matrix (Fin 1) (Fin 1) ℝ)) b)
    (fun _ => True) 2 (some 0) :=
  last_mlp_regional_warranty (m := 1) (h := 1) toyU _ one_pos _ {fun _ => 1}
    (fun b => if b = 0 then 0 else 1) (fun _ => True) 2 0
    (fun a ha b hb _ => by
      rw [Set.mem_singleton_iff] at ha
      subst ha
      interval_cases b <;> norm_num [toyU, dotProduct, vecMul, abs_of_neg])
    _ rfl _ toy_original
    (fun b _ _ hlt => absurd hlt (Nat.not_lt_zero b))
    (fun b hb _ _ => by interval_cases b <;> simp [toyU, dotProduct])

/-- **The margin premise is not idle** (a planted failure, closed): the same unit and an edit writing `-3`
has contact `6` against the margin `2`, and token `0` is NOT the first maximum after it (the edited
residual is `-2`, so token `1` wins). -/
theorem warranty_margin_needed : ¬ ComponentChoiceFold.Prefix
    (fun b => -rmsLogit toyU (fun _ => 1) 1
      ((fun _ => 1) + (fun _ => (1 : ℝ)) ᵥ* (fun _ _ => -3 : Matrix (Fin 1) (Fin 1) ℝ)) b)
    (fun _ => True) 2 (some 0) := by
  rw [neg_rmsLogit_eq, prefix_mul_pos _ _ (inv_pos.mpr (rmsScale_pos one_pos _)),
    ComponentChoiceFold.prefix_some_iff]
  intro hp
  have h1 := hp.2.2.2 1 (by norm_num) trivial (by norm_num)
  simp [toyU, dotProduct, vecMul] at h1
  norm_num at h1

end Warranty

end

end VerificationKernel.Mechanics.Recovered.EditGauge

end

#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.gauge_write
#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.gauge_costs
#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.frobenius_not_gauge_invariant
#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.glu_gauge_invariant
#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.swiglu_gauge_invariant_write
#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.mlp_gauge_invariant
#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.frobenius_gauge_witness
#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.rmsScale_pos
#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.rmsLogit_eq
#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.neg_rmsLogit_eq
#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.prefix_mul_pos
#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.last_mlp_regional_warranty
#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.toy_original
#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.warranty_toy
#print axioms VerificationKernel.Mechanics.Recovered.EditGauge.warranty_margin_needed

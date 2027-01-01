import VerificationKernel.Kernel.Semantics.Simulation.ModeFidelity
import Mathlib.Tactic.Ring

/-!
# Reference transducers, additive defect fans, and realized frame refinement

Generalizes the defect band to an additive `fan`, introduces `DefectReference` to split realized
error into dialect defect plus reference/mode-gate remainder (`band_split`, `ofModes`), and
exhibits a zero-band witness showing that realized mode frames strictly refine output observations
(`realized_frames_refine`).
-/

namespace VerificationKernel.Mechanics.Recovered

section Reference

variable {S₁ S₂ E O₁ O₂ O₃ P : Type*} [PseudoMetricSpace P]

/-- **The defect fan** of an arbitrary per-event charge `d` against a suffix sensitivity `sens`. -/
def fan (d : E → ℝ) (sens : List E → ℝ) : List E → ℝ
  | [] => 0
  | e :: v => d e * sens v + fan d sens v

@[simp] theorem fan_nil (d : E → ℝ) (sens : List E → ℝ) : fan d sens [] = 0 := rfl

@[simp] theorem fan_cons (d : E → ℝ) (sens : List E → ℝ) (e : E) (v : List E) :
    fan d sens (e :: v) = d e * sens v + fan d sens v := rfl

/-- The fidelity law's band equals the fan of its defect against its sensitivity. -/
theorem DefectSimulation.band_eq_fan {I : Transducer S₁ E O₁ P} {R : Transducer S₂ E O₂ P}
    (D : DefectSimulation I R) (w : List E) : D.band w = fan D.defect D.sens w := by
  induction w with
  | nil => rfl
  | cons e v ih => rw [DefectSimulation.band_cons, fan_cons, ih]

/-- **Linearity of the fan in its charge.** -/
theorem fan_add (d₁ d₂ : E → ℝ) (sens : List E → ℝ) (w : List E) :
    fan (fun e => d₁ e + d₂ e) sens w = fan d₁ sens w + fan d₂ sens w := by
  induction w with
  | nil => simp
  | cons e v ih => rw [fan_cons, fan_cons, fan_cons, ih]; ring

/-- A charge vanishing on every event of `w` produces a zero fan. -/
theorem fan_eq_zero (d : E → ℝ) (sens : List E → ℝ) (w : List E) (h : ∀ e ∈ w, d e = 0) :
    fan d sens w = 0 := by
  induction w with
  | nil => rfl
  | cons e v ih =>
      rw [fan_cons, h e (by simp), zero_mul, zero_add]
      exact ih fun x hx => h x (by simp [hx])

/-- **A reference transducer `G` for a bounded-defect simulation `D`**: `G` shares the ideal
state and observation space, satisfies a triangle inequality for `D.disp`, and stays within
per-event remainder `rem e` of the ideal step on reachable read-back states. -/
structure DefectReference {I : Transducer S₁ E O₁ P} {R : Transducer S₂ E O₂ P}
    (D : DefectSimulation I R) (G : Transducer S₁ E O₃ P) where
  Dom : S₁ → Prop
  sens : List E → ℝ
  rem : E → ℝ
  obs_eq : ∀ s, G.obs s = I.obs s
  disp_triangle : ∀ x y z, D.disp x z ≤ D.disp x y + D.disp y z
  rem_step : ∀ t e, D.Inv t → D.disp (G.step (D.embed t) e) (I.step (D.embed t) e) ≤ rem e
  dom_ref : ∀ t e, D.Inv t → Dom (G.step (D.embed t) e)
  dom_real : ∀ t e, D.Inv t → Dom (D.embed (R.step t e))
  sens_nonneg : ∀ v, 0 ≤ sens v
  sens_lip : ∀ v x y, Dom x → Dom y →
    dist (G.obs (G.run x v)) (G.obs (G.run y v)) ≤ sens v * D.disp x y

namespace DefectReference

variable {I : Transducer S₁ E O₁ P} {R : Transducer S₂ E O₂ P} {D : DefectSimulation I R}
  {G : Transducer S₁ E O₃ P}

/-- View `R` as a bounded-defect simulation of `G` with defect `rem + D.defect`. -/
def toDefectSimulation (Gr : DefectReference D G) : DefectSimulation G R where
  Inv := D.Inv
  embed := D.embed
  Dom := Gr.Dom
  disp := D.disp
  defect := fun e => Gr.rem e + D.defect e
  sens := Gr.sens
  inv_step := D.inv_step
  obs_embed := fun t ht => (D.obs_embed t ht).trans (Gr.obs_eq _).symm
  dom_ideal := Gr.dom_ref
  dom_real := Gr.dom_real
  defect_step := fun t e ht => (Gr.disp_triangle _ (I.step (D.embed t) e) _).trans
    (add_le_add (Gr.rem_step t e ht) (D.defect_step t e ht))
  sens_nonneg := Gr.sens_nonneg
  sens_lip := Gr.sens_lip

/-- **Band decomposition**: the reference band splits into dialect fan plus remainder fan. -/
theorem band_split (Gr : DefectReference D G) (w : List E) :
    Gr.toDefectSimulation.band w = fan D.defect Gr.sens w + fan Gr.rem Gr.sens w := by
  rw [DefectSimulation.band_eq_fan, add_comm]
  exact fan_add Gr.rem D.defect Gr.sens w

/-- **Reference fidelity accumulation**: when `G` agrees with `I` at the endpoint, realized
observation error is bounded by dialect fan plus remainder fan. -/
theorem accumulation (Gr : DefectReference D G) (w : List E) {t : S₂} (ht : D.Inv t)
    (tangent : G.obs (G.run (D.embed t) w) = I.obs (I.run (D.embed t) w)) :
    dist (I.obs (I.run (D.embed t) w)) (R.obs (R.run t w)) ≤
      fan D.defect Gr.sens w + fan Gr.rem Gr.sens w := by
  rw [← tangent, ← Gr.band_split w]
  exact Gr.toDefectSimulation.accumulation w t ht

/-- The ideal transducer is its own reference with zero remainder. -/
def ideal (D : DefectSimulation I R) (tri : ∀ x y z, D.disp x z ≤ D.disp x y + D.disp y z)
    (hself : ∀ x, D.disp x x ≤ 0) : DefectReference D I where
  Dom := D.Dom
  sens := D.sens
  rem := fun _ => 0
  obs_eq := fun _ => rfl
  disp_triangle := tri
  rem_step := fun _ _ _ => hself _
  dom_ref := D.dom_ideal
  dom_real := D.dom_real
  sens_nonneg := D.sens_nonneg
  sens_lip := D.sens_lip

/-- The ideal reference recovers the original band `D.band w`. -/
theorem ideal_band (D : DefectSimulation I R) (tri : ∀ x y z, D.disp x z ≤ D.disp x y + D.disp y z)
    (hself : ∀ x, D.disp x x ≤ 0) (w : List E) :
    (ideal D tri hself).toDefectSimulation.band w = D.band w := by
  rw [band_split, fan_eq_zero (ideal D tri hself).rem (ideal D tri hself).sens w (fun _ _ => rfl),
    add_zero]
  exact (DefectSimulation.band_eq_fan D w).symm

end DefectReference

/-- Off a gate, a reference step matching the selected ideal mode incurs zero remainder. -/
theorem remainder_zero_of_mode {M : Type*} (A : ModeSystem S₁ E M) {out : S₁ → E → O₁}
    {obs : S₁ → P} {R : Transducer S₂ E O₂ P} (D : DefectSimulation (A.toTransducer out obs) R)
    {G : Transducer S₁ E O₃ P} (hself : ∀ x, D.disp x x ≤ 0) {e : E} {m : M} {t : S₂}
    (href : G.step (D.embed t) e = A.step m (D.embed t) e) (hsel : A.selector (D.embed t) = m) :
    D.disp (G.step (D.embed t) e) ((A.toTransducer out obs).step (D.embed t) e) ≤ 0 := by
  rw [href, ModeSystem.toTransducer_step, ModeSystem.next, hsel]
  exact hself _

open Classical in
/-- Indicator charge: `gate e` on `gates`, `0` off `gates`. -/
noncomputable def gateCharge (gates : Set E) (gate : E → ℝ) (e : E) : ℝ :=
  if e ∈ gates then gate e else 0

theorem gateCharge_of_mem {gates : Set E} {gate : E → ℝ} {e : E} (h : e ∈ gates) :
    gateCharge gates gate e = gate e := by
  simp [gateCharge, h]

theorem gateCharge_of_not_mem {gates : Set E} {gate : E → ℝ} {e : E} (h : e ∉ gates) :
    gateCharge gates gate e = 0 := by
  simp [gateCharge, h]

namespace DefectReference

/-- Reference built from certified off-gate modes plus a declared gate charge on `gates`. -/
noncomputable def ofModes {M : Type*} {A : ModeSystem S₁ E M} {out : S₁ → E → O₁} {obs : S₁ → P}
    {R : Transducer S₂ E O₂ P} (D : DefectSimulation (A.toTransducer out obs) R)
    (G : Transducer S₁ E O₃ P) (Dom : S₁ → Prop) (sens : List E → ℝ) (gates : Set E)
    (gate : E → ℝ) (mode : E → M)
    (obs_eq : ∀ s, G.obs s = obs s)
    (tri : ∀ x y z, D.disp x z ≤ D.disp x y + D.disp y z) (hself : ∀ x, D.disp x x ≤ 0)
    (ref_mode : ∀ t e, D.Inv t → e ∉ gates → G.step (D.embed t) e = A.step (mode e) (D.embed t) e)
    (certified : ∀ t e, D.Inv t → e ∉ gates → A.selector (D.embed t) = mode e)
    (gate_step : ∀ t e, D.Inv t → e ∈ gates →
      D.disp (G.step (D.embed t) e) (A.next (D.embed t) e) ≤ gate e)
    (dom_ref : ∀ t e, D.Inv t → Dom (G.step (D.embed t) e))
    (dom_real : ∀ t e, D.Inv t → Dom (D.embed (R.step t e))) (sens_nonneg : ∀ v, 0 ≤ sens v)
    (sens_lip : ∀ v x y, Dom x → Dom y →
      dist (G.obs (G.run x v)) (G.obs (G.run y v)) ≤ sens v * D.disp x y) :
    DefectReference D G where
  Dom := Dom
  sens := sens
  rem := gateCharge gates gate
  obs_eq := obs_eq
  disp_triangle := tri
  rem_step := fun t e ht => by
    by_cases he : e ∈ gates
    · rw [gateCharge_of_mem he]; exact gate_step t e ht he
    · rw [gateCharge_of_not_mem he]
      exact remainder_zero_of_mode A D hself (ref_mode t e ht he) (certified t e ht he)
  dom_ref := dom_ref
  dom_real := dom_real
  sens_nonneg := sens_nonneg
  sens_lip := sens_lip

/-- With no gate occurring in `w`, the reference band reduces to the dialect fan alone. -/
theorem ofModes_band_of_no_gate {M : Type*} {A : ModeSystem S₁ E M} {out : S₁ → E → O₁}
    {obs : S₁ → P} {R : Transducer S₂ E O₂ P} {D : DefectSimulation (A.toTransducer out obs) R}
    {G : Transducer S₁ E O₃ P} {gates : Set E} {gate : E → ℝ} (Gr : DefectReference D G)
    (hrem : Gr.rem = gateCharge gates gate) (w : List E) (nogate : ∀ e ∈ w, e ∉ gates) :
    Gr.toDefectSimulation.band w = fan D.defect Gr.sens w := by
  rw [band_split, hrem, fan_eq_zero _ _ w (fun e he => gateCharge_of_not_mem (nogate e he)),
    add_zero]

end DefectReference

end Reference

section FramesRefineRealized

/-- Witness ideal mode system: identity on `ℝ` with sign selector `0 < x`. -/
noncomputable def refineIdeal : ModeSystem ℝ Unit Bool where
  selector := fun x => decide (0 < x)
  step := fun _ x _ => x

/-- Witness realized mode system: same selector, shifting state by `-1` each step. -/
noncomputable def refineReal : ModeSystem ℝ Unit Bool where
  selector := fun x => decide (0 < x)
  step := fun _ x _ => x - 1

/-- **Realized frames refine the observation**: a zero-band simulation on a constant observation
can still exhibit distinct realized and ideal mode traces. -/
theorem realized_frames_refine :
    ∃ D : DefectSimulation (refineIdeal.toTransducer (fun _ _ => ()) (fun _ => (0 : ℝ)))
        (refineReal.toTransducer (fun _ _ => ()) (fun _ => (0 : ℝ))),
      D.band [()] = 0 ∧ D.embed (1 / 2) = 1 / 2 ∧
        refineReal.modeTrace (1 / 2) [()] ≠ refineIdeal.modeTrace (D.embed (1 / 2)) [()] := by
  refine ⟨{ Inv := fun _ => True, embed := id, Dom := fun _ => True,
            disp := fun x y => |x - y|, defect := fun _ => 1, sens := fun _ => 0,
            inv_step := fun _ _ _ => trivial, obs_embed := fun _ _ => rfl,
            dom_ideal := fun _ _ _ => trivial, dom_real := fun _ _ _ => trivial,
            defect_step := fun t e _ => by
              show |refineIdeal.next t e - refineReal.next t e| ≤ 1
              simp [ModeSystem.next, refineIdeal, refineReal],
            sens_nonneg := fun _ => le_rfl, sens_lip := fun _ _ _ _ _ => by simp },
    by simp, rfl, fun h => ?_⟩
  simp only [ModeSystem.modeTrace_cons, ModeSystem.modeTrace_nil, List.cons.injEq] at h
  obtain ⟨-, h4, -⟩ := h
  have h1 : refineReal.selector ((1 : ℝ) / 2 - 1) = false := decide_eq_false (by norm_num)
  have h2 : refineIdeal.selector ((1 : ℝ) / 2) = true := decide_eq_true (by norm_num)
  change refineReal.selector ((1 : ℝ) / 2 - 1) = refineIdeal.selector ((1 : ℝ) / 2) at h4
  rw [h1, h2] at h4
  exact Bool.false_ne_true h4

end FramesRefineRealized

end VerificationKernel.Mechanics.Recovered

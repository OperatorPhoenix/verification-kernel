import VerificationKernel.Kernel.Semantics.Simulation.ModeSystem
import VerificationKernel.Kernel.Semantics.Simulation.BandDecisionSharpness

/-!
# Mode fidelity: uniting mode systems and bounded-defect simulation

Lifts `ModeSystem` to an induced `Transducer`, introduces the observation-space no-gate predicate
`NoGateOn` (equivalent to `ModeSystem.IsGate` and to gap clearance for `firstMax`), and defines
`ModeFidelity`—proving mode agreement, mode-trace equality, frozen-mode accumulation, and output
decision preservation.
-/

namespace VerificationKernel.Mechanics.Recovered

namespace ModeSystem

variable {S S' E M O P : Type*}

/-- The transducer induced by a mode system: its step is the selected mode's map. -/
def toTransducer (A : ModeSystem S E M) (out : S → E → O) (obs : S → P) : Transducer S E O P where
  step := A.next
  out := out
  obs := obs

@[simp] theorem toTransducer_step (A : ModeSystem S E M) (out : S → E → O) (obs : S → P) (s : S)
    (e : E) : (A.toTransducer out obs).step s e = A.next s e := rfl

@[simp] theorem toTransducer_obs (A : ModeSystem S E M) (out : S → E → O) (obs : S → P) (s : S) :
    (A.toTransducer out obs).obs s = obs s := rfl

/-- The induced transducer runs the mode system. -/
theorem toTransducer_run (A : ModeSystem S E M) (out : S → E → O) (obs : S → P) (s : S)
    (w : List E) : (A.toTransducer out obs).run s w = A.run s w := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih => exact ih (A.next s e)

/-- Prefix form of `run_eq_modeRun`: a run whose applied prefix states all read mode `m` equals
the frozen run of `m`. -/
theorem run_eq_modeRun_of_prefix (A : ModeSystem S E M) {m : M} (w : List E) (s : S)
    (h : ∀ k < w.length, A.selector (A.run s (w.take k)) = m) : A.run s w = A.modeRun m s w := by
  induction w generalizing s with
  | nil => rfl
  | cons e w ih =>
      have h0 : A.selector s = m := by simpa using h 0 (Nat.succ_pos _)
      rw [run_cons, modeRun_cons, next, h0]
      exact ih (A.step m s e) fun k hk => by
        simpa [next, h0] using h (k + 1) (Nat.succ_lt_succ hk)

/-- Two mode systems over one mode type share the same mode trace when their selectors agree on
every prefix of `w`. -/
theorem modeTrace_eq_of_prefix (A : ModeSystem S E M) (B : ModeSystem S' E M) (w : List E)
    (s : S) (t : S')
    (h : ∀ k ≤ w.length, B.selector (B.run t (w.take k)) = A.selector (A.run s (w.take k))) :
    B.modeTrace t w = A.modeTrace s w := by
  induction w generalizing s t with
  | nil => simpa using h 0 le_rfl
  | cons e w ih =>
      have h0 : B.selector t = A.selector s := by simpa using h 0 (Nat.zero_le _)
      rw [modeTrace_cons, modeTrace_cons, h0,
        ih (A.next s e) (B.next t e) fun k hk => by simpa using h (k + 1) (Nat.succ_le_succ hk)]

end ModeSystem

section NoGate

variable {P M : Type*}

/-- **No gate on an observation set `N`**: `read` is constant on `N` at its value on `p`. -/
def NoGateOn (read : P → M) (p : P) (N : Set P) : Prop :=
  ∀ q ∈ N, read q = read p

/-- The read as a trivial mode system on observations. -/
def readModes (read : P → M) : ModeSystem P Unit M where
  selector := read
  step := fun _ q _ => q

/-- `NoGateOn` coincides with absence of `ModeSystem.IsGate` on `{p}` for constant perturbations
into `N`. -/
theorem noGateOn_iff_not_isGate (read : P → M) (p : P) (N : Set P) :
    NoGateOn read p N ↔ ∀ q ∈ N, ¬ (readModes read).IsGate {p} (fun _ => q) :=
  ⟨fun h q hq ⟨_, hs, hne⟩ => hne ((Set.mem_singleton_iff.1 hs) ▸ h q hq),
    fun h q hq => by_contra fun hne => h q hq ⟨p, Set.mem_singleton p, hne⟩⟩

variable {ι : Type*} [LinearOrder ι]

/-- **A gap clearance is a no-gate premise** on the closed `W`-ball around `p`. -/
theorem noGateOn_of_clearsGap [PseudoMetricSpace P] (Q : GapRead P ι) {p : P} {a : ι} {W : ℝ}
    (hσ : firstMax (Q.score p) Q.roster = some a) (clears : ClearsGap (Q.score p) Q.roster a W) :
    NoGateOn (fun q => firstMax (Q.score q) Q.roster) p (Metric.closedBall p W) := fun q hq => by
  dsimp only; rw [hσ]
  exact firstMax_stable_of_gaps hσ
    (fun b _ => (Q.gap_lip p q a b).trans (Metric.mem_closedBall'.1 hq)) clears

/-- **Per-rival clearance is equivalent to `NoGateOn`** on the per-rival gap box. -/
theorem noGateOn_rival_iff {σ : ι → ℝ} {L : Finset ι} {a : ι} {W : ι → ℝ}
    (hσ : firstMax σ L = some a) (hW : ∀ b ∈ L, b ≠ a → 0 ≤ W b) :
    NoGateOn (fun τ => firstMax τ L) σ
        {τ | ∀ b ∈ L, b ≠ a → |(σ a - σ b) - (τ a - τ b)| ≤ W b} ↔
      ClearsRivalGaps σ L a W := by
  rw [← firstMax_rival_gap_robust_iff hσ hW]
  exact ⟨fun h τ hτ => hσ ▸ h τ hτ, fun h τ hτ => by dsimp only; rw [hσ]; exact h τ hτ⟩

end NoGate

section ModeFidelity

variable {S₁ S₂ E M O₁ O₂ P : Type*} [PseudoMetricSpace P]

/-- **A mode-fidelity simulation**: two mode systems over the same events and modes where `B` is
a bounded-defect simulation of `A` and both selectors factor through a common observation read. -/
structure ModeFidelity (A : ModeSystem S₁ E M) (B : ModeSystem S₂ E M)
    (out₁ : S₁ → E → O₁) (out₂ : S₂ → E → O₂) (obs₁ : S₁ → P) (obs₂ : S₂ → P) extends
    DefectSimulation (A.toTransducer out₁ obs₁) (B.toTransducer out₂ obs₂) where
  read : P → M
  read_ideal : ∀ s, A.selector s = read (obs₁ s)
  read_real : ∀ t, B.selector t = read (obs₂ t)

namespace ModeFidelity

variable {A : ModeSystem S₁ E M} {B : ModeSystem S₂ E M} {out₁ : S₁ → E → O₁}
  {out₂ : S₂ → E → O₂} {obs₁ : S₁ → P} {obs₂ : S₂ → P}

/-- The read-back respects the mode at every reachable realized state. -/
theorem selector_embed (F : ModeFidelity A B out₁ out₂ obs₁ obs₂) {t : S₂} (ht : F.Inv t) :
    B.selector t = A.selector (F.embed t) := by
  rw [F.read_real, F.read_ideal]
  exact congrArg F.read (F.obs_embed t ht)

/-- Accumulation in the mode systems' runs. -/
theorem accumulation (F : ModeFidelity A B out₁ out₂ obs₁ obs₂) (w : List E) {t : S₂}
    (ht : F.Inv t) :
    dist (obs₁ (A.run (F.embed t) w)) (obs₂ (B.run t w)) ≤ F.toDefectSimulation.band w := by
  simpa only [ModeSystem.toTransducer_run, ModeSystem.toTransducer_obs] using
    F.toDefectSimulation.accumulation w t ht

/-- Where `F.read` has no gate on the band ball, realized and ideal runs read the same mode. -/
theorem mode_agreement (F : ModeFidelity A B out₁ out₂ obs₁ obs₂) (u : List E) {t : S₂}
    (ht : F.Inv t)
    (nogate : NoGateOn F.read (obs₁ (A.run (F.embed t) u))
      (Metric.closedBall (obs₁ (A.run (F.embed t) u)) (F.toDefectSimulation.band u))) :
    B.selector (B.run t u) = A.selector (A.run (F.embed t) u) := by
  rw [F.read_real, F.read_ideal]
  exact nogate _ (Metric.mem_closedBall'.2 (F.accumulation u ht))

/-- Reachability is preserved along realized runs. -/
theorem inv_run (F : ModeFidelity A B out₁ out₂ obs₁ obs₂) (u : List E) {t : S₂}
    (ht : F.Inv t) : F.Inv (B.run t u) := by
  induction u generalizing t with
  | nil => exact ht
  | cons e u ih => exact ih (F.inv_step t e ht)

/-- On a gate-free prefix, the read-back realized state has the ideal trajectory's mode. -/
theorem certified_of_noGate (F : ModeFidelity A B out₁ out₂ obs₁ obs₂) (u : List E) {t : S₂}
    (ht : F.Inv t)
    (nogate : NoGateOn F.read (obs₁ (A.run (F.embed t) u))
      (Metric.closedBall (obs₁ (A.run (F.embed t) u)) (F.toDefectSimulation.band u))) :
    A.selector (F.embed (B.run t u)) = A.selector (A.run (F.embed t) u) :=
  (F.selector_embed (F.inv_run u ht)).symm.trans (F.mode_agreement u ht nogate)

/-- **The mode-trace theorem**: no gate at any prefix implies identical mode traces. -/
theorem modeTrace_eq (F : ModeFidelity A B out₁ out₂ obs₁ obs₂) (w : List E) {t : S₂}
    (ht : F.Inv t)
    (nogate : ∀ k ≤ w.length, NoGateOn F.read (obs₁ (A.run (F.embed t) (w.take k)))
      (Metric.closedBall (obs₁ (A.run (F.embed t) (w.take k)))
        (F.toDefectSimulation.band (w.take k)))) :
    B.modeTrace t w = A.modeTrace (F.embed t) w :=
  ModeSystem.modeTrace_eq_of_prefix A B w (F.embed t) t
    (fun k hk => F.mode_agreement (w.take k) ht (nogate k hk))

/-- In one ideal mode with no gate on proper prefixes, both runs coincide with their frozen
mode runs and stay within `band w`. -/
theorem frozen_accumulation (F : ModeFidelity A B out₁ out₂ obs₁ obs₂) (w : List E) {t : S₂}
    (ht : F.Inv t) {m : M} (hm : ∀ k < w.length, A.selector (A.run (F.embed t) (w.take k)) = m)
    (nogate : ∀ k < w.length, NoGateOn F.read (obs₁ (A.run (F.embed t) (w.take k)))
      (Metric.closedBall (obs₁ (A.run (F.embed t) (w.take k)))
        (F.toDefectSimulation.band (w.take k)))) :
    A.run (F.embed t) w = A.modeRun m (F.embed t) w ∧ B.run t w = B.modeRun m t w ∧
      dist (obs₁ (A.modeRun m (F.embed t) w)) (obs₂ (B.modeRun m t w)) ≤
        F.toDefectSimulation.band w := by
  have hA := A.run_eq_modeRun_of_prefix w (F.embed t) hm
  have hB := B.run_eq_modeRun_of_prefix w t
    (fun k hk => (F.mode_agreement (w.take k) ht (nogate k hk)).trans (hm k hk))
  exact ⟨hA, hB, hA ▸ hB ▸ F.accumulation w ht⟩

/-- **Output decision via mode agreement**: for a `GapRead` first-max selector, gap clearance
certifies both the realized decision and output mode. -/
theorem output_decision {ι : Type*} [LinearOrder ι] {A : ModeSystem S₁ E (Option ι)}
    {B : ModeSystem S₂ E (Option ι)} (F : ModeFidelity A B out₁ out₂ obs₁ obs₂) (Q : GapRead P ι)
    (hread : ∀ p, F.read p = firstMax (Q.score p) Q.roster) (w : List E) {t : S₂}
    (ht : F.Inv t) {a : ι}
    (hideal : firstMax (Q.score (obs₁ (A.run (F.embed t) w))) Q.roster = some a)
    (clears : ClearsGap (Q.score (obs₁ (A.run (F.embed t) w))) Q.roster a
      (F.toDefectSimulation.band w)) :
    firstMax (Q.score (obs₂ (B.run t w))) Q.roster = some a ∧ B.selector (B.run t w) = some a := by
  have hng : NoGateOn F.read (obs₁ (A.run (F.embed t) w))
      (Metric.closedBall (obs₁ (A.run (F.embed t) w)) (F.toDefectSimulation.band w)) :=
    fun q hq => by rw [hread, hread]; exact noGateOn_of_clearsGap Q hideal clears q hq
  have h := F.mode_agreement w ht hng
  rw [F.read_real, F.read_ideal, hread, hread, hideal] at h
  exact ⟨h, by rw [F.read_real, hread, h]⟩

end ModeFidelity

end ModeFidelity

end VerificationKernel.Mechanics.Recovered

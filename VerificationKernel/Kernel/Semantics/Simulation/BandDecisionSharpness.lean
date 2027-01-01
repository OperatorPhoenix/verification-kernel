import VerificationKernel.Kernel.Semantics.Simulation.QuotientFirstMaxCycle
import VerificationKernel.Kernel.Semantics.Simulation.DecisionSelectorFrames
import VerificationKernel.Kernel.Semantics.Simulation.DefectFidelityCore

/-!
# Decision stability, sharp margin thresholds, and discrete dichotomy

First-max stability under uniform score bands (`ClearsBand`, constant `2W`), uniform gap bands
(`ClearsGap`, constant `W`), and per-rival gap bands (`ClearsRivalGaps`), together with sharp
necessity-and-sufficiency theorems (`firstMax_robust_iff`, `firstMax_gap_robust_iff`,
`firstMax_rival_gap_robust_iff`), `DecisionRead`/`GapRead` lifting to `DefectSimulation`, and the
discrete-metric observation dichotomy.
-/

namespace VerificationKernel.Mechanics.Recovered

open Transducer

section BandDecision

variable {ι : Type*} [LinearOrder ι]

/-- Shared sharpness conclusion: if a perturbed score vector `τ` keeping `firstMax τ L = some a`
whenever `0 ≤ m` shrinks the `a`-vs-`b` margin by `m`, then `σ a - σ b` clears `m` strictly
for `b < a` and weakly for `a < b`. -/
private lemma clears_of_perturbed_keep {σ τ : ι → ℝ} {L : Finset ι} {a b : ι} {m : ℝ}
    (hb : b ∈ L) (hab : σ b ≤ σ a) (hkeep : 0 ≤ m → firstMax τ L = some a)
    (hgap : τ a - τ b = σ a - σ b - m) :
    (b < a → m < σ a - σ b) ∧ (a < b → m ≤ σ a - σ b) := by
  constructor
  · intro hlt; by_contra hno
    obtain ⟨-, hτmax, hτtie⟩ := firstMax_spec (hkeep (by linarith))
    have h1 := hτmax b hb
    exact absurd (hτtie b hb (by linarith)) (not_le.2 hlt)
  · intro _; by_contra hno
    obtain ⟨-, hτmax, -⟩ := firstMax_spec (hkeep (by linarith))
    have h1 := hτmax b hb; linarith

/-- **Gap-bound criterion for `firstMax`**: lower bounds on every rival's gap from `a`—positive
for earlier rivals and nonnegative for later rivals—certify `firstMax τ L = some a`. -/
theorem firstMax_eq_some_of_gap_bounds {τ : ι → ℝ} {L : Finset ι} {a : ι} (ha : a ∈ L)
    (lower : ι → ℝ) (bounds : ∀ b ∈ L, b ≠ a → lower b ≤ τ a - τ b)
    (earlier : ∀ b ∈ L, b < a → 0 < lower b) (later : ∀ b ∈ L, a < b → 0 ≤ lower b) :
    firstMax τ L = some a := by
  classical
  rw [NormalizedSetDecision.firstMax_eq_some_iff_roster τ L ha]
  refine NormalizedSetDecision.first_max_of_gap_bounds (fun k : L => τ k)
    (fun k => if (k : ι) = a then 0 else lower k) ⟨a, ha⟩ ?_ ?_ ?_
  · intro k; dsimp only; split_ifs with hk
    · rw [hk, sub_self]
    · exact bounds k k.2 hk
  · intro k hk; rw [if_neg (ne_of_lt (show (k : ι) < a from hk))]; exact earlier k k.2 hk
  · intro k hk; rw [if_neg (ne_of_gt (show a < (k : ι) from hk))]; exact later k k.2 hk

/-- **Reduced roster**: if every rival outside `U` satisfies the gap bounds against `a`, then
`firstMax τ L` is `some w` with `w = a` or `w ∈ U`. -/
theorem firstMax_mem_of_gap_bounds {τ : ι → ℝ} {L : Finset ι} {a : ι} (ha : a ∈ L) (U : Finset ι)
    (lower : ι → ℝ) (bounds : ∀ b ∈ L, b ≠ a → b ∉ U → lower b ≤ τ a - τ b)
    (earlier : ∀ b ∈ L, b < a → b ∉ U → 0 < lower b) (later : ∀ b ∈ L, a < b → b ∉ U → 0 ≤ lower b) :
    ∃ w, firstMax τ L = some w ∧ (w = a ∨ w ∈ U) := by
  cases hw : firstMax τ L with
  | none =>
      rw [firstMax_eq_none_iff] at hw
      exact absurd (hw ▸ ha) (Finset.notMem_empty _)
  | some w =>
      refine ⟨w, rfl, by_contra fun hcon => ?_⟩
      obtain ⟨hwL, hmax, htie⟩ := firstMax_spec hw
      have hwa : w ≠ a := fun h => hcon (Or.inl h)
      have hwU : w ∉ U := fun h => hcon (Or.inr h)
      have hb := bounds w hwL hwa hwU
      have hle := hmax a ha
      rcases lt_trichotomy w a with hlt | heq | hgt
      · have := earlier w hwL hlt hwU; linarith
      · exact hwa heq
      · have := later w hwL hgt hwU
        exact absurd hgt (not_lt.2 (htie a ha (le_antisymm hle (by linarith))))

/-- **Floor decision clause**: given lower ideal-gap bounds `m`, per-rival gap deviations `W`,
and unresolved set `U`, (i) ideal `firstMax` is `a`, (ii) realized `firstMax` is `a` or in `U`,
and (iii) when `U = ∅`, realized `firstMax` is `a`. -/
theorem floor_decision {σ τ : ι → ℝ} {L : Finset ι} {a : ι} (ha : a ∈ L) (m W : ι → ℝ) (U : Finset ι)
    (hm : ∀ b ∈ L, b ≠ a → m b ≤ σ a - σ b)
    (hme : ∀ b ∈ L, b < a → 0 < m b) (hml : ∀ b ∈ L, a < b → 0 ≤ m b)
    (close : ∀ b ∈ L, b ≠ a → |(σ a - σ b) - (τ a - τ b)| ≤ W b)
    (cleared : ∀ b ∈ L, b ≠ a → b ∉ U → (b < a → W b < m b) ∧ (a < b → W b ≤ m b)) :
    firstMax σ L = some a ∧ (∃ w, firstMax τ L = some w ∧ (w = a ∨ w ∈ U)) ∧
      (U = ∅ → firstMax τ L = some a) := by
  have hband : ∃ w, firstMax τ L = some w ∧ (w = a ∨ w ∈ U) :=
    firstMax_mem_of_gap_bounds ha U (fun b => m b - W b)
      (fun b hb hba _ => by have := (abs_le.1 (close b hb hba)).2; have := hm b hb hba; linarith)
      (fun b hb hlt hbU => by have := (cleared b hb (ne_of_lt hlt) hbU).1 hlt; linarith)
      (fun b hb hgt hbU => by have := (cleared b hb (ne_of_gt hgt) hbU).2 hgt; linarith)
  refine ⟨firstMax_eq_some_of_gap_bounds ha m hm hme hml, hband, fun hU => ?_⟩
  obtain ⟨w, hw, rfl | hwU⟩ := hband
  · exact hw
  · exact absurd (hU ▸ hwU) (Finset.notMem_empty _)

/-- The ideal first maximum `a` **clears the band `W`**: its score exceeds every earlier rival
by more than `2W` and every later rival by at least `2W`. -/
def ClearsBand (σ : ι → ℝ) (L : Finset ι) (a : ι) (W : ℝ) : Prop :=
  ∀ b ∈ L, b ≠ a → (b < a → 2 * W < σ a - σ b) ∧ (a < b → 2 * W ≤ σ a - σ b)

/-- A strict margin above `2W` against every rival clears the band. -/
theorem clearsBand_of_margin {σ : ι → ℝ} {L : Finset ι} {a : ι} {W : ℝ}
    (margin : ∀ b ∈ L, b ≠ a → 2 * W < σ a - σ b) : ClearsBand σ L a W :=
  fun b hb hba => ⟨fun _ => margin b hb hba, fun _ => (margin b hb hba).le⟩

/-- **First-max stability under a score band**: perturbations `≤ W` per score preserve `firstMax`
whenever `a` clears the band `2W`. -/
theorem firstMax_stable {σ τ : ι → ℝ} {L : Finset ι} {a : ι} {W : ℝ}
    (hσ : firstMax σ L = some a) (close : ∀ b ∈ L, |σ b - τ b| ≤ W)
    (clears : ClearsBand σ L a W) : firstMax τ L = some a := by
  obtain ⟨ha, -, -⟩ := firstMax_spec hσ
  have ca := abs_le.1 (close a ha)
  exact firstMax_eq_some_of_gap_bounds ha (fun b => σ a - σ b - 2 * W)
    (fun b hb _ => by have cb := abs_le.1 (close b hb); linarith [ca.1, ca.2, cb.1, cb.2])
    (fun b hb hlt => by have := (clears b hb (ne_of_lt hlt)).1 hlt; linarith)
    (fun b hb hgt => by have := (clears b hb (ne_of_gt hgt)).2 hgt; linarith)

/-- **Sharpness of the `2W` score-band constant**: every `W`-close score vector keeps `firstMax`
at `a` iff `a` clears the band `W`. -/
theorem firstMax_robust_iff {σ : ι → ℝ} {L : Finset ι} {a : ι} {W : ℝ}
    (hσ : firstMax σ L = some a) :
    (∀ τ : ι → ℝ, (∀ b ∈ L, |σ b - τ b| ≤ W) → firstMax τ L = some a) ↔
      ClearsBand σ L a W := by
  refine ⟨fun robust b hb hba => ?_, fun clears τ close => firstMax_stable hσ close clears⟩
  let τ : ι → ℝ := fun i => if i = a then σ a - W else if i = b then σ b + W else σ i
  have hkeep : 0 ≤ 2 * W → firstMax τ L = some a := fun hW => robust τ fun i _ => by
    dsimp only [τ]
    split_ifs with hia hib
    · subst hia; exact abs_le.2 ⟨by linarith, by linarith⟩
    · subst hib; exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
  have hgap : τ a - τ b = σ a - σ b - 2 * W := by
    dsimp only [τ]; rw [if_pos rfl, if_neg hba, if_pos rfl]; ring
  exact clears_of_perturbed_keep hb ((firstMax_spec hσ).2.1 b hb) hkeep hgap

/-- The ideal first maximum `a` **clears the gap band `W`**: each gap `σ a - σ b` exceeds `W`
for earlier rivals and reaches `W` for later rivals. -/
def ClearsGap (σ : ι → ℝ) (L : Finset ι) (a : ι) (W : ℝ) : Prop :=
  ∀ b ∈ L, b ≠ a → (b < a → W < σ a - σ b) ∧ (a < b → W ≤ σ a - σ b)

/-- A score band `W` is equivalent to a gap band `2W`. -/
theorem clearsBand_iff_clearsGap {σ : ι → ℝ} {L : Finset ι} {a : ι} {W : ℝ} :
    ClearsBand σ L a W ↔ ClearsGap σ L a (2 * W) :=
  Iff.rfl

/-- **First-max stability under a uniform gap band `W`.** -/
theorem firstMax_stable_of_gaps {σ τ : ι → ℝ} {L : Finset ι} {a : ι} {W : ℝ}
    (hσ : firstMax σ L = some a) (close : ∀ b ∈ L, |(σ a - σ b) - (τ a - τ b)| ≤ W)
    (clears : ClearsGap σ L a W) : firstMax τ L = some a := by
  obtain ⟨ha, -, -⟩ := firstMax_spec hσ
  exact firstMax_eq_some_of_gap_bounds ha (fun b => σ a - σ b - W)
    (fun b hb _ => by have cb := abs_le.1 (close b hb); linarith [cb.1, cb.2])
    (fun b hb hlt => by have := (clears b hb (ne_of_lt hlt)).1 hlt; linarith)
    (fun b hb hgt => by have := (clears b hb (ne_of_gt hgt)).2 hgt; linarith)

/-- **Sharpness of the gap-band constant `W`.** -/
theorem firstMax_gap_robust_iff {σ : ι → ℝ} {L : Finset ι} {a : ι} {W : ℝ}
    (hσ : firstMax σ L = some a) :
    (∀ τ : ι → ℝ, (∀ b ∈ L, |(σ a - σ b) - (τ a - τ b)| ≤ W) → firstMax τ L = some a) ↔
      ClearsGap σ L a W := by
  refine ⟨fun robust b hb hba => ?_, fun clears τ close => firstMax_stable_of_gaps hσ close clears⟩
  let τ : ι → ℝ := fun i => if i = b then σ b + W else σ i
  have hkeep : 0 ≤ W → firstMax τ L = some a := fun hW => robust τ fun i _ => by
    dsimp only [τ]; rw [if_neg (Ne.symm hba)]
    split_ifs with hib
    · subst hib; exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
  have hgap : τ a - τ b = σ a - σ b - W := by
    dsimp only [τ]; rw [if_neg (Ne.symm hba), if_pos rfl]; ring
  exact clears_of_perturbed_keep hb ((firstMax_spec hσ).2.1 b hb) hkeep hgap

/-- **Attainment of the constant `2`**: on `{false, true}` (`false < true`), scores `(-1, 1)`
and `(0, 0)` differ by `1` per entry, have ideal margin `2 * 1`, and flip the tie to `false`. -/
theorem firstMax_band_attained :
    ∃ σ τ : Bool → ℝ, (∀ b ∈ (Finset.univ : Finset Bool), |σ b - τ b| ≤ 1) ∧
      σ true - σ false = 2 * 1 ∧ firstMax σ Finset.univ = some true ∧
      firstMax τ Finset.univ = some false := by
  refine ⟨fun b => if b then 1 else -1, fun _ => 0,
    fun b _ => by cases b <;> norm_num, by norm_num, ?_, ?_⟩
  · rw [firstMax_eq_some_iff]
    exact ⟨Finset.mem_univ _, fun b _ => by cases b <;> norm_num,
      fun b _ hb => by cases b <;> [norm_num at hb; exact le_rfl]⟩
  · rw [firstMax_eq_some_iff]
    exact ⟨Finset.mem_univ _, fun _ _ => le_rfl, fun b _ _ => by cases b <;> decide⟩

/-- The ideal first maximum `a` **clears a per-rival gap band `W b`**. -/
def ClearsRivalGaps (σ : ι → ℝ) (L : Finset ι) (a : ι) (W : ι → ℝ) : Prop :=
  ∀ b ∈ L, b ≠ a → (b < a → W b < σ a - σ b) ∧ (a < b → W b ≤ σ a - σ b)

/-- A uniform gap band is the constant per-rival band. -/
theorem clearsGap_iff_rivalGaps_const {σ : ι → ℝ} {L : Finset ι} {a : ι} {W : ℝ} :
    ClearsGap σ L a W ↔ ClearsRivalGaps σ L a (fun _ => W) :=
  Iff.rfl

/-- Any per-rival band dominated by `W₀` clears whenever the uniform band `W₀` clears. -/
theorem clearsRivalGaps_of_clearsGap {σ : ι → ℝ} {L : Finset ι} {a : ι} {W₀ : ℝ}
    {W : ι → ℝ} (hW : ∀ b ∈ L, b ≠ a → W b ≤ W₀) (clears : ClearsGap σ L a W₀) :
    ClearsRivalGaps σ L a W := fun b hb hba =>
  let ⟨h1, h2⟩ := clears b hb hba
  ⟨fun h => lt_of_le_of_lt (hW b hb hba) (h1 h), fun h => le_trans (hW b hb hba) (h2 h)⟩

/-- **First-max stability under per-rival gap bands `W b`.** -/
theorem firstMax_stable_of_rival_gaps {σ τ : ι → ℝ} {L : Finset ι} {a : ι} {W : ι → ℝ}
    (hσ : firstMax σ L = some a)
    (close : ∀ b ∈ L, b ≠ a → |(σ a - σ b) - (τ a - τ b)| ≤ W b)
    (clears : ClearsRivalGaps σ L a W) : firstMax τ L = some a := by
  obtain ⟨ha, -, -⟩ := firstMax_spec hσ
  exact firstMax_eq_some_of_gap_bounds ha (fun b => σ a - σ b - W b)
    (fun b hb hba => by have cb := abs_le.1 (close b hb hba); linarith [cb.1, cb.2])
    (fun b hb hlt => by have := (clears b hb (ne_of_lt hlt)).1 hlt; linarith)
    (fun b hb hgt => by have := (clears b hb (ne_of_gt hgt)).2 hgt; linarith)

/-- **Sharpness of per-rival gap bands** for nonnegative `W`. -/
theorem firstMax_rival_gap_robust_iff {σ : ι → ℝ} {L : Finset ι} {a : ι} {W : ι → ℝ}
    (hσ : firstMax σ L = some a) (hW : ∀ b ∈ L, b ≠ a → 0 ≤ W b) :
    (∀ τ : ι → ℝ, (∀ b ∈ L, b ≠ a → |(σ a - σ b) - (τ a - τ b)| ≤ W b) →
        firstMax τ L = some a) ↔
      ClearsRivalGaps σ L a W := by
  refine ⟨fun robust b hb hba => ?_,
    fun clears τ close => firstMax_stable_of_rival_gaps hσ close clears⟩
  let τ : ι → ℝ := fun i => if i = b then σ b + W b else σ i
  have hkeep : 0 ≤ W b → firstMax τ L = some a := fun _ => robust τ fun i hi hia => by
    dsimp only [τ]; rw [if_neg (Ne.symm hba)]
    have h0 := hW i hi hia
    split_ifs with hib
    · subst hib; exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact abs_le.2 ⟨by linarith, by linarith⟩
  have hgap : τ a - τ b = σ a - σ b - W b := by
    dsimp only [τ]; rw [if_neg (Ne.symm hba), if_pos rfl]; ring
  exact clears_of_perturbed_keep hb ((firstMax_spec hσ).2.1 b hb) hkeep hgap

end BandDecision

section DecisionReadDef

/-- A decision read whose individual scores are `1`-Lipschitz in the observation metric. -/
structure DecisionRead (P : Type*) [PseudoMetricSpace P] (ι : Type*) [LinearOrder ι] where
  score : P → ι → ℝ
  roster : Finset ι
  score_lip : ∀ p q i, |score p i - score q i| ≤ dist p q

/-- A decision read whose pairwise score differences are `1`-Lipschitz in the observation metric. -/
structure GapRead (P : Type*) [PseudoMetricSpace P] (ι : Type*) [LinearOrder ι] where
  score : P → ι → ℝ
  roster : Finset ι
  gap_lip : ∀ p q a b, |(score p a - score p b) - (score q a - score q b)| ≤ dist p q

end DecisionReadDef

section FidelityDecision

variable {S₁ S₂ E O₁ O₂ P : Type*} [PseudoMetricSpace P]

namespace DefectSimulation

variable {I : Transducer S₁ E O₁ P} {R : Transducer S₂ E O₂ P} {ι : Type*} [LinearOrder ι]

/-- **The decision theorem**: clearing twice the band preserves the realized `firstMax`. -/
theorem decision_agreement (D : DefectSimulation I R) (Q : DecisionRead P ι) (w : List E)
    {t : S₂} (ht : D.Inv t) {a : ι}
    (hideal : firstMax (Q.score (I.obs (I.run (D.embed t) w))) Q.roster = some a)
    (clears : ClearsBand (Q.score (I.obs (I.run (D.embed t) w))) Q.roster a (D.band w)) :
    firstMax (Q.score (R.obs (R.run t w))) Q.roster = some a :=
  firstMax_stable hideal (fun b _ => (Q.score_lip _ _ b).trans (D.accumulation w t ht)) clears

/-- The decision theorem from an ideal start at displacement at most `ε`. -/
theorem decision_agreement_from (D : DefectSimulation I R) (Q : DecisionRead P ι) (w : List E)
    {s : S₁} {t : S₂} (ht : D.Inv t) (hs : D.Dom s) (hts : D.Dom (D.embed t)) {ε : ℝ}
    (hε : D.disp s (D.embed t) ≤ ε) {a : ι}
    (hideal : firstMax (Q.score (I.obs (I.run s w))) Q.roster = some a)
    (clears : ClearsBand (Q.score (I.obs (I.run s w))) Q.roster a (D.sens w * ε + D.band w)) :
    firstMax (Q.score (R.obs (R.run t w))) Q.roster = some a :=
  firstMax_stable hideal
    (fun b _ => (Q.score_lip _ _ b).trans (D.accumulation_from w ht hs hts hε)) clears

/-- **The decision theorem, gap form**: for a `GapRead`, clearing `D.band w` once suffices. -/
theorem decision_agreement_of_gaps (D : DefectSimulation I R) (Q : GapRead P ι) (w : List E)
    {t : S₂} (ht : D.Inv t) {a : ι}
    (hideal : firstMax (Q.score (I.obs (I.run (D.embed t) w))) Q.roster = some a)
    (clears : ClearsGap (Q.score (I.obs (I.run (D.embed t) w))) Q.roster a (D.band w)) :
    firstMax (Q.score (R.obs (R.run t w))) Q.roster = some a :=
  firstMax_stable_of_gaps hideal (fun b _ => (Q.gap_lip _ _ a b).trans (D.accumulation w t ht)) clears

/-- **The decision theorem, gap form, from a displaced ideal start `≤ ε`.** -/
theorem decision_agreement_of_gaps_from (D : DefectSimulation I R) (Q : GapRead P ι) (w : List E)
    {s : S₁} {t : S₂} (ht : D.Inv t) (hs : D.Dom s) (hts : D.Dom (D.embed t)) {ε : ℝ}
    (hε : D.disp s (D.embed t) ≤ ε) {a : ι}
    (hideal : firstMax (Q.score (I.obs (I.run s w))) Q.roster = some a)
    (clears : ClearsGap (Q.score (I.obs (I.run s w))) Q.roster a (D.sens w * ε + D.band w)) :
    firstMax (Q.score (R.obs (R.run t w))) Q.roster = some a :=
  firstMax_stable_of_gaps hideal
    (fun b _ => (Q.gap_lip _ _ a b).trans (D.accumulation_from w ht hs hts hε)) clears

/-- **Observation separation**: when distinct observations lie at distance `≥ ε`, any band
strictly below `ε` forces exact observation equality. -/
theorem obs_eq_of_band_lt (D : DefectSimulation I R) {ε : ℝ}
    (sep : ∀ p q : P, p ≠ q → ε ≤ dist p q) (w : List E) {t : S₂} (ht : D.Inv t)
    (hW : D.band w < ε) : R.obs (R.run t w) = I.obs (I.run (D.embed t) w) := by
  by_contra hne
  linarith [sep _ _ (Ne.symm hne), D.accumulation w t ht]

/-- **Discrete-observation dichotomy**: on a `1`-separated observation space, either the realized
observation equals the ideal's, or both the distance and band are at least `1`. -/
theorem discrete_dichotomy (D : DefectSimulation I R)
    (discrete : ∀ p q : P, p ≠ q → 1 ≤ dist p q) (w : List E) {t : S₂} (ht : D.Inv t) :
    R.obs (R.run t w) = I.obs (I.run (D.embed t) w) ∨
      (1 ≤ dist (I.obs (I.run (D.embed t) w)) (R.obs (R.run t w)) ∧ 1 ≤ D.band w) := by
  by_cases heq : R.obs (R.run t w) = I.obs (I.run (D.embed t) w)
  · exact Or.inl heq
  · have h1 := discrete _ _ (Ne.symm heq)
    exact Or.inr ⟨h1, h1.trans (D.accumulation w t ht)⟩

end DefectSimulation

end FidelityDecision

end VerificationKernel.Mechanics.Recovered

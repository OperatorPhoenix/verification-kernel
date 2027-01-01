import VerificationKernel.Kernel.Decisions.NativeMargins
import Mathlib.Algebra.Order.Monoid.WithTop

/-!
# Source joins and boundary-support record elimination

Source recombinability (`SourceJoin`) and exact dynamic-programming elimination of compatible
complete records (`BoundarySupport`, `RecordTrace`, and `SourceBinding`).
-/

section

namespace VerificationKernel.Mechanics.Recovered.SourceJoin
open DecidingComposition.SourceCeiling ConditionedSupport
noncomputable section
variable {X L R : Type*}

def Recombinable (D : Set X) (left : X → L) (right : X → R) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∃ z ∈ D, left z = left x ∧ right z = right y

theorem product_guard (D : Set X) (left : X → L) (right : X → R)
    (join : Recombinable D left right) (P : L → Prop) (Q : R → Prop) :
    Recombinable {x | x ∈ D ∧ P (left x) ∧ Q (right x)} left right := fun x hx y hy =>
  let ⟨z, hz, hl, hr⟩ := join x hx.1 y hy.1
  ⟨z, ⟨hz, hl ▸ hx.2.1, hr ▸ hy.2.2⟩, hl, hr⟩

/-- A family of source-pulled-back product guards uses the same interface. -/
theorem guard_family {E : Type*} (D : Set X) (left : X → L) (right : X → R)
    (join : Recombinable D left right) (events : Finset E)
    (P : E → L → Prop) (Q : E → R → Prop) :
    Recombinable {x | x ∈ D ∧ (∀ e ∈ events, P e (left x)) ∧
      (∀ e ∈ events, Q e (right x))} left right :=
  product_guard D left right join (fun l => ∀ e ∈ events, P e l) (fun r => ∀ e ∈ events, Q e r)

variable [Fintype X]

theorem maximum_add (D : Set X) (base : D) (left : X → L) (right : X → R)
    (join : Recombinable D left right) (F : L → ℝ) (G : R → ℝ) :
    regionMaximum D base (fun x => F (left x) + G (right x)) =
      regionMaximum D base (fun x => F (left x)) + regionMaximum D base (fun x => G (right x)) := by
  refine le_antisymm ((regionMaximum_le_iff D base _ _).mpr fun x hx =>
      add_le_add (le_regionMaximum D base (fun z => F (left z)) x hx)
        (le_regionMaximum D base (fun z => G (right z)) x hx)) ?_
  obtain ⟨x, hx, hf⟩ := regionMaximum_attained D base (fun x => F (left x))
  obtain ⟨y, hy, hg⟩ := regionMaximum_attained D base (fun x => G (right x))
  obtain ⟨z, hz, hl, hr⟩ := join x hx y hy
  have h := le_regionMaximum D base (fun x => F (left x) + G (right x)) z hz
  rwa [hl, hr, ← hf, ← hg] at h

/-- Universal over readouts: recombinability is equivalent to additive region-maximum splitting. -/
theorem recombinable_iff_all_supports (D : Set X) (base : D) (left : X → L) (right : X → R) :
    Recombinable D left right ↔ ∀ (F : L → ℝ) (G : R → ℝ),
      regionMaximum D base (fun x => F (left x) + G (right x)) =
        regionMaximum D base (fun x => F (left x)) + regionMaximum D base (fun x => G (right x)) := by
  classical
  refine ⟨fun join F G => maximum_add D base left right join F G, fun universal x hx y hy => ?_⟩
  let F : L → ℝ := fun l => if l = left x then 0 else -1
  let G : R → ℝ := fun r => if r = right y then 0 else -1
  have hmax0 (f : X → ℝ) (w : X) (hw : w ∈ D) (h0 : f w = 0) (hle : ∀ z ∈ D, f z ≤ 0) :
      regionMaximum D base f = 0 :=
    le_antisymm ((regionMaximum_le_iff D base _ _).mpr hle)
      (h0 ▸ le_regionMaximum D base f w hw)
  have he := universal F G
  rw [hmax0 (fun z => F (left z)) x hx (by simp [F]) (fun _ _ => by dsimp [F]; split_ifs <;> norm_num),
      hmax0 (fun z => G (right z)) y hy (by simp [G]) (fun _ _ => by dsimp [G]; split_ifs <;> norm_num),
      add_zero] at he
  obtain ⟨z, hz, hatt⟩ := regionMaximum_attained D base (fun z => F (left z) + G (right z))
  have hsum : F (left z) + G (right z) = 0 := hatt.symm.trans he
  by_cases hl : left z = left x <;> by_cases hr : right z = right y
  · exact ⟨z, hz, hl, hr⟩
  all_goals norm_num [F, G, hl, hr] at hsum

/-- Compose inside each cell of a cover before taking the outer maximum. -/
theorem separated_cover_maximum {C : Type*} [Fintype C]
    (D : C → Set X) (base : ∀ c, D c) (x0 : X) (c0 : C)
    (left : X → L) (right : X → R) (join : ∀ c, Recombinable (D c) left right)
    (cover : ∀ x, ∃ c, x ∈ D c) (F : L → ℝ) (G : R → ℝ) :
    finiteMaximum x0 (fun x => F (left x) + G (right x)) =
      finiteMaximum c0 (fun c => regionMaximum (D c) (base c) (fun x => F (left x)) +
        regionMaximum (D c) (base c) (fun x => G (right x))) := by
  rw [complete_cover_maximum D base x0 c0 _ cover]
  exact congrArg (finiteMaximum c0) (funext fun c => maximum_add (D c) (base c) left right (join c) F G)

end
end VerificationKernel.Mechanics.Recovered.SourceJoin

end

section

namespace VerificationKernel.Mechanics.Recovered.BoundarySupport
open Finset ConditionedSupport
noncomputable section
variable {Q R : Type*}

structure Stage (Q R : Type*) where
  rows : Finset R
  left : R → Q
  right : R → Q
  read : R → ℝ

def profile (s : Stage Q R) (a b : Q) : WithBot ℝ := by
  classical
  exact s.rows.sup (fun r => if s.left r = a ∧ s.right r = b then ↑(s.read r) else ⊥)

def join [Fintype Q] (F G : Q → Q → WithBot ℝ) (a c : Q) : WithBot ℝ :=
  univ.sup (fun b => F a b + G b c)

def evaluate [Fintype Q] : List (Stage Q R) → Q → Q → WithBot ℝ
  | [], a, b => by classical exact if a = b then 0 else ⊥
  | s :: ss, a, b => join (profile s) (evaluate ss) a b

inductive Realizes : List (Stage Q R) → Q → Q → ℝ → Prop
  | nil (a : Q) : Realizes [] a a 0
  | cons {s : Stage Q R} {ss : List (Stage Q R)} {a b : Q} {r : R} {t : ℝ}
      (hr : r ∈ s.rows) (hl : s.left r = a) (tail : Realizes ss (s.right r) b t) :
      Realizes (s :: ss) a b (s.read r + t)

theorem sup_attained_of_ne_bot {I : Type*} (s : Finset I) (f : I → WithBot ℝ)
    (h : s.sup f ≠ ⊥) : ∃ i ∈ s, s.sup f = f i :=
  Finset.exists_mem_eq_sup s (Finset.nonempty_iff_ne_empty.mpr fun he => by simp [he] at h) f

theorem record_le (s : Stage Q R) (a b : Q) (r : R) (hr : r ∈ s.rows)
    (hl : s.left r = a) (hu : s.right r = b) :
    (s.read r : WithBot ℝ) ≤ profile s a b := by
  classical
  simpa only [profile, hl, hu, and_self, if_true] using
    Finset.le_sup (f := fun z => if s.left z = a ∧ s.right z = b then (s.read z : WithBot ℝ) else ⊥) hr

theorem profile_attained (s : Stage Q R) (a b : Q) (h : profile s a b ≠ ⊥) :
    ∃ r ∈ s.rows, s.left r = a ∧ s.right r = b ∧ profile s a b = ↑(s.read r) := by
  classical
  obtain ⟨r, hr, he⟩ := sup_attained_of_ne_bot s.rows _ h
  change profile s a b = (if s.left r = a ∧ s.right r = b then ↑(s.read r) else ⊥) at he
  split_ifs at he with hb
  · exact ⟨r, hr, hb.1, hb.2, he⟩
  · exact (h he).elim

variable [Fintype Q]

theorem realizes_le {ss : List (Stage Q R)} {a b : Q} {v : ℝ}
    (h : Realizes ss a b v) : (v : WithBot ℝ) ≤ evaluate ss a b := by
  induction h with
  | nil a => simp [evaluate]
  | @cons s ss a b r t hr hl tail ih =>
    have hm := add_le_add (record_le s a (s.right r) r hr hl rfl) ih
    change (s.read r : WithBot ℝ) + ↑t ≤ _
    exact hm.trans (Finset.le_sup (f := fun c => profile s a c + evaluate ss c b) (mem_univ _))

theorem evaluate_attained (ss : List (Stage Q R)) (a b : Q)
    (h : evaluate ss a b ≠ ⊥) : ∃ v, Realizes ss a b v ∧ evaluate ss a b = ↑v := by
  classical
  induction ss generalizing a b with
  | nil =>
    by_cases hab : a = b
    · subst b; exact ⟨0, .nil a, by simp [evaluate]⟩
    · simp [evaluate, hab] at h
  | cons s ss ih =>
    obtain ⟨m, _, he⟩ := sup_attained_of_ne_bot univ (fun m => profile s a m + evaluate ss m b) h
    change evaluate (s :: ss) a b = profile s a m + evaluate ss m b at he
    have hn : profile s a m + evaluate ss m b ≠ ⊥ := he ▸ h
    obtain ⟨r, hr, hl, hu, hv⟩ := profile_attained s a m (WithBot.add_ne_bot.mp hn).1
    obtain ⟨v, hp, hw⟩ := ih m b (WithBot.add_ne_bot.mp hn).2
    exact ⟨s.read r + v, .cons hr hl (hu.symm ▸ hp), by rw [he, hv, hw, ← WithBot.coe_add]⟩

theorem evaluate_le_iff (ss : List (Stage Q R)) (a b : Q) (M : ℝ) :
    evaluate ss a b ≤ ↑M ↔ ∀ v, Realizes ss a b v → v ≤ M := by
  refine ⟨fun hb v hv => WithBot.coe_le_coe.mp ((realizes_le hv).trans hb), fun hb => ?_⟩
  by_cases h : evaluate ss a b = ⊥
  · simp [h]
  · obtain ⟨v, hv, he⟩ := evaluate_attained ss a b h
    rw [he, WithBot.coe_le_coe]; exact hb v hv

theorem evaluate_eq_bot_iff (ss : List (Stage Q R)) (a b : Q) :
    evaluate ss a b = ⊥ ↔ ¬ ∃ v, Realizes ss a b v :=
  ⟨fun hb ⟨v, hv⟩ => by have ht := realizes_le hv; simp [hb] at ht,
    fun hn => by_contra fun h => let ⟨v, hv, _⟩ := evaluate_attained ss a b h; hn ⟨v, hv⟩⟩

/-- Both directions concern the original source, not just local projections. -/
theorem source_bound_iff {X : Type*} (D : Set X) (f : X → ℝ)
    (ss : List (Stage Q R)) (a b : Q)
    (forward : ∀ x ∈ D, Realizes ss a b (f x))
    (reverse : ∀ v, Realizes ss a b v → ∃ x ∈ D, f x = v) (M : ℝ) :
    evaluate ss a b ≤ ↑M ↔ ∀ x ∈ D, f x ≤ M := by
  rw [evaluate_le_iff]
  exact ⟨fun hb x hx => hb (f x) (forward x hx),
    fun hb v hv => let ⟨x, hx, he⟩ := reverse v hv; he ▸ hb x hx⟩

theorem original_attained {X : Type*} (D : Set X) (f : X → ℝ)
    (ss : List (Stage Q R)) (a b : Q)
    (reverse : ∀ v, Realizes ss a b v → ∃ x ∈ D, f x = v)
    (h : evaluate ss a b ≠ ⊥) : ∃ x ∈ D, evaluate ss a b = ↑(f x) :=
  let ⟨v, hv, he⟩ := evaluate_attained ss a b h
  let ⟨x, hx, hf⟩ := reverse v hv
  ⟨x, hx, hf.symm ▸ he⟩

theorem equals_original_support {X : Type*} [Fintype X] (D : Set X) (base : D)
    (f : X → ℝ) (ss : List (Stage Q R)) (a b : Q)
    (forward : ∀ x ∈ D, Realizes ss a b (f x))
    (reverse : ∀ v, Realizes ss a b v → ∃ x ∈ D, f x = v) :
    evaluate ss a b = ↑(regionMaximum D base f) :=
  le_antisymm
    ((source_bound_iff D f ss a b forward reverse _).mpr (le_regionMaximum D base f))
    (let ⟨x, hx, he⟩ := regionMaximum_attained D base f; he ▸ realizes_le (forward x hx))

end
end VerificationKernel.Mechanics.Recovered.BoundarySupport

end

section

namespace VerificationKernel.Mechanics.Recovered.BoundarySupport
noncomputable section
variable {Q R X : Type*}

def RecordTrace : List (Stage Q R) → List R → Q → Q → ℝ → Prop
  | [], [], a, b, v => a = b ∧ v = 0
  | s :: ss, r :: rs, a, b, v => r ∈ s.rows ∧ s.left r = a ∧
      ∃ t, RecordTrace ss rs (s.right r) b t ∧ v = s.read r + t
  | _, _, _, _, _ => False

theorem realizes_iff_trace (ss : List (Stage Q R)) (a b : Q) (v : ℝ) :
    Realizes ss a b v ↔ ∃ rs, RecordTrace ss rs a b v := by
  constructor
  · intro h
    induction h with
    | nil a => exact ⟨[], rfl, rfl⟩
    | @cons s ss a b r t hr hl _ ih =>
      obtain ⟨rs, ht⟩ := ih; exact ⟨r :: rs, hr, hl, t, ht, rfl⟩
  · rintro ⟨rs, h⟩
    induction ss generalizing rs a b v with
    | nil =>
      cases rs with
      | nil => obtain ⟨rfl, rfl⟩ := h; exact .nil a
      | cons => exact h.elim
    | cons s ss ih =>
      cases rs with
      | nil => exact h.elim
      | cons r rs =>
        obtain ⟨hr, hl, t, ht, rfl⟩ := h
        exact .cons hr hl (ih _ _ _ _ ht)

structure SourceBinding (D : Set X) (f : X → ℝ) (ss : List (Stage Q R)) (a b : Q) where
  encode : X → List R
  decode : List R → X
  admitted : ∀ x ∈ D, RecordTrace ss (encode x) a b (f x)
  original_roundtrip : ∀ x ∈ D, decode (encode x) = x
  realized : ∀ rs v, RecordTrace ss rs a b v →
    decode rs ∈ D ∧ encode (decode rs) = rs ∧ f (decode rs) = v

variable [Fintype Q]

theorem evaluate_trace_attained (ss : List (Stage Q R)) (a b : Q)
    (h : evaluate ss a b ≠ ⊥) :
    ∃ rs v, RecordTrace ss rs a b v ∧ evaluate ss a b = ↑v :=
  let ⟨v, hv, he⟩ := evaluate_attained ss a b h
  let ⟨rs, ht⟩ := (realizes_iff_trace ss a b v).mp hv
  ⟨rs, v, ht, he⟩

theorem bound_from_binding {D : Set X} {f : X → ℝ} {ss : List (Stage Q R)} {a b : Q}
    (binding : SourceBinding D f ss a b) (M : ℝ) :
    evaluate ss a b ≤ ↑M ↔ ∀ x ∈ D, f x ≤ M :=
  source_bound_iff D f ss a b
    (fun x hx => (realizes_iff_trace ss a b (f x)).mpr ⟨binding.encode x, binding.admitted x hx⟩)
    (fun v hv => let ⟨rs, ht⟩ := (realizes_iff_trace ss a b v).mp hv
      ⟨binding.decode rs, (binding.realized rs v ht).1, (binding.realized rs v ht).2.2⟩) M

/-- The maximizing original has exactly the retained ordered record payload. -/
theorem bound_attained_same_records {D : Set X} {f : X → ℝ}
    {ss : List (Stage Q R)} {a b : Q} (binding : SourceBinding D f ss a b)
    (h : evaluate ss a b ≠ ⊥) :
    ∃ rs, binding.decode rs ∈ D ∧ binding.encode (binding.decode rs) = rs ∧
      RecordTrace ss rs a b (f (binding.decode rs)) ∧
      evaluate ss a b = ↑(f (binding.decode rs)) :=
  let ⟨rs, v, ht, he⟩ := evaluate_trace_attained ss a b h
  let ⟨hd, hr, hf⟩ := binding.realized rs v ht
  ⟨rs, hd, hr, hf.symm ▸ ht, hf.symm ▸ he⟩

end
end VerificationKernel.Mechanics.Recovered.BoundarySupport

end

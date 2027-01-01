import VerificationKernel.Kernel.Source.CompleteRecords.JoinAndBoundarySupport
import VerificationKernel.Kernel.Source.CompleteRecords.SourceFrontierAndSubstitution

/-!
# Joint word images and compiled frontier traces

Word-step dynamic programs (`JointWordImage`: `WordTrace`, choice restriction, potential
telescoping, exhaustive reachability sets) and compilation of `SourceFrontier` factor lists into
verified `BoundarySupport.SourceBinding` instances (`encode_trace`, `decode_trace`,
`compiled_support_iff`).
-/

section

namespace VerificationKernel.Mechanics.Recovered.JointWordImage
open BoundarySupport
noncomputable section
variable {Q A : Type*} [Fintype Q]

structure Step (Q A : Type*) where
  choices : Finset A
  next : Q → A → Q
  charge : Q → A → ℝ

def stage (s : Step Q A) : Stage Q (Q × A) := by
  classical
  exact ⟨Finset.univ.product s.choices, Prod.fst,
    fun r => s.next r.1 r.2, fun r => s.charge r.1 r.2⟩

def WordTrace : List (Step Q A) → List A → Q → Q → ℝ → Prop
  | [], [], a, b, v => a = b ∧ v = 0
  | s :: ss, x :: xs, a, b, v => x ∈ s.choices ∧
      ∃ t, WordTrace ss xs (s.next a x) b t ∧ v = s.charge a x + t
  | _, _, _, _, _ => False

/-- Exact correspondence between compiled stage realizations and admitted common word traces. -/
theorem realizes_iff_words (ss : List (Step Q A)) (a b : Q) (v : ℝ) :
    Realizes (ss.map stage) a b v ↔ ∃ xs, WordTrace ss xs a b v := by
  classical
  induction ss generalizing a b v with
  | nil =>
    refine ⟨fun h => by cases h; exact ⟨[], rfl, rfl⟩, fun ⟨xs, h⟩ => ?_⟩
    cases xs with
    | nil => obtain ⟨rfl, rfl⟩ := h; exact .nil a
    | cons => exact h.elim
  | cons s ss ih =>
    constructor
    · intro h
      cases h with
      | @cons _ _ _ _ r t hr hl ht =>
        have ha : r.1 = a := hl
        obtain ⟨xs, hxs⟩ := (ih _ _ _).mp ht
        exact ⟨r.2 :: xs, (Finset.mem_product.mp hr).2, t,
          by simpa only [stage, ha] using hxs, by simp only [stage, ha]⟩
    · rintro ⟨xs, h⟩
      cases xs with
      | nil => exact h.elim
      | cons x xs =>
        obtain ⟨hx, t, ht, rfl⟩ := h
        exact Realizes.cons (r := (a, x)) (Finset.mem_product.mpr ⟨Finset.mem_univ a, hx⟩) rfl
          ((ih _ _ _).mpr ⟨xs, ht⟩)

theorem words_bound_iff (ss : List (Step Q A)) (a b : Q) (M : ℝ) :
    evaluate (ss.map stage) a b ≤ ↑M ↔
      ∀ xs v, WordTrace ss xs a b v → v ≤ M := by
  rw [evaluate_le_iff]
  exact ⟨fun h xs v hv => h v ((realizes_iff_words ss a b v).mpr ⟨xs, hv⟩),
    fun h v hv => let ⟨xs, hx⟩ := (realizes_iff_words ss a b v).mp hv; h xs v hx⟩

theorem attained_words (ss : List (Step Q A)) (a b : Q)
    (h : evaluate (ss.map stage) a b ≠ ⊥) :
    ∃ xs v, WordTrace ss xs a b v ∧ evaluate (ss.map stage) a b = ↑v :=
  let ⟨v, hv, he⟩ := evaluate_attained (ss.map stage) a b h
  let ⟨xs, hx⟩ := (realizes_iff_words ss a b v).mp hv
  ⟨xs, v, hx, he⟩

def shift (P : Q → ℝ) (s : Step Q A) : Step Q A :=
  { s with charge := fun a x => s.charge a x + P (s.next a x) - P a }

def SameMotion (s t : Step Q A) : Prop :=
  s.choices = t.choices ∧ s.next = t.next

def restrictChoices (s : Step Q A) (allow : A → Prop) : Step Q A := by
  classical
  exact { s with choices := s.choices.filter allow }

omit [Fintype Q] in
/-- Filtering step choices retains exactly the word traces satisfying `List.Forall₂ allow`. -/
theorem restricted_trace_iff (ss : List (Step Q A))
    (allow : Step Q A → A → Prop) (xs : List A) (a b : Q) (v : ℝ) :
    WordTrace (ss.map fun s => restrictChoices s (allow s)) xs a b v ↔
      WordTrace ss xs a b v ∧ List.Forall₂ allow ss xs := by
  classical
  induction ss generalizing xs a b v with
  | nil => cases xs <;> simp [WordTrace]
  | cons s ss ih =>
    cases xs with
    | nil => simp [WordTrace]
    | cons x xs =>
      refine ⟨fun ⟨hx, t, ht, hv⟩ => ?_, fun ⟨⟨hx, t, ht, hv⟩, conds⟩ => ?_⟩
      · obtain ⟨hxc, hxa⟩ := Finset.mem_filter.mp hx
        obtain ⟨tail, conds⟩ := (ih xs (s.next a x) b t).mp ht
        exact ⟨⟨hxc, t, tail, hv⟩, .cons hxa conds⟩
      · cases conds with
        | cons head tail =>
          exact ⟨Finset.mem_filter.mpr ⟨hx, head⟩, t, (ih xs (s.next a x) b t).mpr ⟨ht, tail⟩, hv⟩

omit [Fintype Q] in
theorem condition_excludes_return {X : Type*} (D : Set X)
    (ss : List (Step Q A)) (allow : Step Q A → A → Prop)
    (words : X → List A) (a : Q) (returned : X → Q) (charge : X → ℝ)
    (target : Q → Prop)
    (source : ∀ x ∈ D, WordTrace ss (words x) a (returned x) (charge x))
    (excluded : ¬ ∃ xs b v,
      WordTrace (ss.map fun s => restrictChoices s (allow s)) xs a b v ∧ target b) :
    ∀ x ∈ D, List.Forall₂ allow ss (words x) → ¬ target (returned x) := fun x hx conds hit =>
  excluded ⟨words x, returned x, charge x,
    (restricted_trace_iff ss allow (words x) a (returned x) (charge x)).mpr ⟨source x hx, conds⟩, hit⟩

omit [Fintype Q] in
theorem transfer_charge {ss ts : List (Step Q A)}
    (motion : List.Forall₂ SameMotion ss ts) {xs : List A} {a b : Q} {v : ℝ}
    (path : WordTrace ss xs a b v) : ∃ w, WordTrace ts xs a b w := by
  induction motion generalizing xs a b v with
  | nil =>
    cases xs with
    | nil => obtain ⟨rfl, rfl⟩ := path; exact ⟨0, rfl, rfl⟩
    | cons => exact path.elim
  | @cons s t ss ts same _ ih =>
    cases xs with
    | nil => exact path.elim
    | cons x xs =>
      obtain ⟨hx, _, hu, _⟩ := path
      obtain ⟨w, hw⟩ := ih hu
      exact ⟨t.charge a x + w, same.1 ▸ hx, w, same.2 ▸ hw, rfl⟩

omit [Fintype Q] in
theorem reachable_iff_of_motion {ss ts : List (Step Q A)}
    (motion : List.Forall₂ SameMotion ss ts) (xs : List A) (a b : Q) :
    (∃ v, WordTrace ss xs a b v) ↔ ∃ w, WordTrace ts xs a b w := by
  have hsym : List.Forall₂ SameMotion ts ss := by
    induction motion with
    | nil => exact .nil
    | cons h _ ih => exact .cons ⟨h.1.symm, h.2.symm⟩ ih
  exact ⟨fun ⟨_, hv⟩ => transfer_charge motion hv, fun ⟨_, hw⟩ => transfer_charge hsym hw⟩

omit [Fintype Q] in
/-- Potential shifting telescopes along any admitted word trace. -/
theorem contact_telescope (P : Q → ℝ) (ss : List (Step Q A))
    (xs : List A) (a b : Q) (v : ℝ) (h : WordTrace ss xs a b v) :
    WordTrace (ss.map (shift P)) xs a b (v + P b - P a) := by
  induction ss generalizing xs a b v with
  | nil =>
    cases xs with
    | nil => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, by ring⟩
    | cons => exact h.elim
  | cons s ss ih =>
    cases xs with
    | nil => exact h.elim
    | cons x xs =>
      obtain ⟨hx, t, ht, rfl⟩ := h
      exact ⟨hx, t + P b - P (s.next a x), ih xs _ _ _ ht, by dsimp [shift]; ring⟩

omit [Fintype Q] in
theorem observed_charge_bounds {B : Type*} (P : Q → ℝ)
    (ss : List (Step Q A)) (a : Q) (observe : Q → B)
    (lower upper : Q → ℝ) (L U : B → ℝ)
    (contacts : ∀ xs b w, WordTrace (ss.map (shift P)) xs a b w →
      lower b ≤ w ∧ w ≤ upper b)
    (join : ∀ b, (∃ xs v, WordTrace ss xs a b v) →
      L (observe b) ≤ lower b - P b + P a ∧
      upper b - P b + P a ≤ U (observe b))
    {xs : List A} {b : Q} {v : ℝ} (path : WordTrace ss xs a b v) :
    L (observe b) ≤ v ∧ v ≤ U (observe b) := by
  obtain ⟨hl, hu⟩ := contacts xs b _ (contact_telescope P ss xs a b v path)
  obtain ⟨jl, ju⟩ := join b ⟨xs, v, path⟩
  exact ⟨by linarith, by linarith⟩

omit [Fintype Q] in
/-- Forward reachable state sets under admitted step choices. -/
def reach : List (Step Q A) → Set Q → Set Q
  | [], R => R
  | s :: ss, R => reach ss {q | ∃ p ∈ R, ∃ x ∈ s.choices, s.next p x = q}

omit [Fintype Q] in
theorem mem_reach_iff (ss : List (Step Q A)) (R : Set Q) (b : Q) :
    b ∈ reach ss R ↔ ∃ a ∈ R, ∃ xs v, WordTrace ss xs a b v := by
  induction ss generalizing R with
  | nil =>
    refine ⟨fun hb => ⟨b, hb, [], 0, rfl, rfl⟩, fun ⟨_, ha, xs, _, h⟩ => ?_⟩
    cases xs with
    | nil => obtain ⟨rfl, _⟩ := h; exact ha
    | cons => exact h.elim
  | cons s ss ih =>
    rw [reach, ih]
    refine ⟨fun ⟨_, ⟨p, hp, x, hx, rfl⟩, xs, v, h⟩ =>
        ⟨p, hp, x :: xs, s.charge p x + v, hx, v, h, rfl⟩,
      fun ⟨a, ha, xs, _, h⟩ => ?_⟩
    cases xs with
    | nil => exact h.elim
    | cons x xs => obtain ⟨hx, t, ht, _⟩ := h; exact ⟨s.next a x, ⟨a, ha, x, hx, rfl⟩, xs, t, ht⟩

omit [Fintype Q] in
theorem image_eq_reach {X : Type*} (D : Set X) (ss : List (Step Q A)) (a : Q)
    (words : X → List A) (returned : X → Q) (charge : X → ℝ)
    (forward : ∀ x ∈ D, WordTrace ss (words x) a (returned x) (charge x))
    (reverse : ∀ xs b v, WordTrace ss xs a b v → ∃ x ∈ D, returned x = b) :
    returned '' D = reach ss {a} := by
  ext b; rw [mem_reach_iff]
  refine ⟨fun ⟨x, hx, he⟩ => he ▸ ⟨a, Set.mem_singleton a, words x, charge x, forward x hx⟩,
    fun ⟨_, ha', xs, v, h⟩ => ?_⟩
  rw [Set.mem_singleton_iff] at ha'; subst ha'
  exact reverse xs b v h

omit [Fintype Q] in
theorem not_reach_excluded {X : Type*} (D : Set X) (ss : List (Step Q A)) (a : Q)
    (words : X → List A) (returned : X → Q) (charge : X → ℝ)
    (forward : ∀ x ∈ D, WordTrace ss (words x) a (returned x) (charge x))
    {b : Q} (hb : b ∉ reach ss {a}) : ∀ x ∈ D, returned x ≠ b := fun x hx he =>
  hb ((mem_reach_iff ss {a} b).mpr ⟨a, Set.mem_singleton a, words x, charge x, he ▸ forward x hx⟩)

end
end VerificationKernel.Mechanics.Recovered.JointWordImage

end

section

namespace VerificationKernel.Mechanics.Recovered.SourceFrontier
open Finset BoundarySupport
noncomputable section
variable {V : Type*} {A : V → Type*} [Fintype V] [∀ v, Fintype (A v)]

def stage (d : ∀ v, A v) (P : Set V) (h : Factor A) (t : List (Factor A)) :
    Stage (∀ v, A v) (∀ v, A v) := by
  classical
  exact { rows := univ.filter (fun r => mask d (bag P h t) r = r ∧ h.valid r)
          left := mask d (frontier P (h :: t))
          right := mask d (frontier (P ∪ h.scope) t)
          read := h.read }

theorem stage_mem (d : ∀ v, A v) (P : Set V) (h : Factor A) (t : List (Factor A))
    (r : ∀ v, A v) :
    r ∈ (stage d P h t).rows ↔ mask d (bag P h t) r = r ∧ h.valid r := by
  classical
  simp [stage]

def compile (d : ∀ v, A v) : Set V → List (Factor A) → List (Stage (∀ v, A v) (∀ v, A v))
  | _, [] => []
  | P, h :: t => stage d P h t :: compile d (P ∪ h.scope) t

theorem encode_trace (d : ∀ v, A v) (P : Set V) (F : List (Factor A)) (x : ∀ v, A v)
    (hx : valid F x) :
    RecordTrace (compile d P F) (encode d P F x) (mask d (frontier P F) x) d (total F x) := by
  induction F generalizing P with
  | nil => simp [compile, encode, RecordTrace, frontier, vars, total, mask_empty]
  | cons f fs ih =>
    have ha := agree_mono (scope_subset_bag P f fs) (mask_agrees d x (bag P f fs))
    refine ⟨(stage_mem d P f fs _).mpr ⟨mask_mask d x Set.Subset.rfl, (f.valid_local _ x ha).mpr hx.1⟩,
      mask_mask d x (frontier_subset_bag P f fs), total fs x, ?_, ?_⟩
    · change RecordTrace _ _ (mask d (frontier (P ∪ f.scope) fs) (mask d (bag P f fs) x)) d _
      rw [mask_mask d x (next_frontier_subset_bag P f fs)]
      exact ih _ hx.2
    · change f.read x + total fs x = f.read (mask d (bag P f fs) x) + total fs x
      rw [f.read_local _ x ha]

theorem decode_trace (d : ∀ v, A v) (P : Set V) (F : List (Factor A))
    (rs : List (∀ v, A v)) (q : ∀ v, A v) (v : ℝ)
    (h : RecordTrace (compile d P F) rs q d v) :
    valid F (decode d P F rs) ∧ encode d P F (decode d P F rs) = rs ∧
      total F (decode d P F rs) = v ∧ mask d (frontier P F) (decode d P F rs) = q := by
  induction F generalizing P rs q v with
  | nil =>
    cases rs with
    | nil => obtain ⟨hq, hv⟩ := h; exact ⟨trivial, rfl, hv.symm, by simp [frontier, vars, mask_empty, hq]⟩
    | cons => exact h.elim
  | cons f fs ih =>
    cases rs with
    | nil => exact h.elim
    | cons r rs =>
      obtain ⟨hr, hl, t, ht, hv⟩ := h
      obtain ⟨hm, hf⟩ := (stage_mem d P f fs r).mp hr
      obtain ⟨hyv, hye, hyt, hyq⟩ := ih (P ∪ f.scope) rs _ t ht
      let y := decode d (P ∪ f.scope) fs rs
      let z := overlay (bag P f fs) r y
      have hhead : Agree (bag P f fs) z r := overlay_agrees _ _ _
      have htail : Agree (vars fs) z y :=
        overlay_tail_agrees d (bag P f fs) (vars fs) r y (by rw [bag_inter_tail]; exact hyq.symm)
      have hscope := agree_mono (scope_subset_bag P f fs) hhead
      refine ⟨⟨(f.valid_local z r hscope).mpr hf, (valid_congr fs z y htail).mpr hyv⟩, ?_, ?_, ?_⟩
      · change mask d (bag P f fs) z :: encode d (P ∪ f.scope) fs z = r :: rs
        rw [mask_eq_of_agree d _ z r hhead, hm, encode_congr d (P ∪ f.scope) fs z y htail, hye]
      · change f.read z + total fs z = v
        rw [f.read_local z r hscope, total_congr fs z y htail, hyt, hv]; rfl
      · exact (mask_eq_of_agree d _ z r (agree_mono (frontier_subset_bag P f fs) hhead)).trans hl

/-- Coverage yields a full `SourceBinding` for compiled factor lists. -/
def binding (d : ∀ v, A v) (F : List (Factor A)) (cover : vars F = Set.univ) :
    SourceBinding {x | valid F x} (total F) (compile d ∅ F) d d where
  encode := encode d ∅ F
  decode := decode d ∅ F
  admitted x hx := by simpa [frontier, mask_empty] using encode_trace d ∅ F x hx
  original_roundtrip x _ := by rw [decode_encode, cover, mask_univ]
  realized rs v h := let ⟨hv, he, ht, _⟩ := decode_trace d ∅ F rs d v h; ⟨hv, he, ht⟩

theorem compiled_support_iff [DecidableEq V] (d : ∀ v, A v) (F : List (Factor A))
    (cover : vars F = Set.univ) (M : ℝ) :
    evaluate (compile d ∅ F) d d ≤ ↑M ↔ ∀ x, valid F x → total F x ≤ M :=
  bound_from_binding (binding d F cover) M

end
end VerificationKernel.Mechanics.Recovered.SourceFrontier

end

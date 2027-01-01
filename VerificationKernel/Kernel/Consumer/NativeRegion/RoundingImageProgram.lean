import VerificationKernel.Kernel.Consumer.NativeRegion.RoundingImageCore

/-! Source interval program and inductive soundness bounds for binary and unary wire operations. -/

section
namespace VerificationKernel.Mechanics.Recovered.OrderedRoundingImage

/-! ## The source's interval program and its induction over the source THE OWNER'S PROGRAM. -/

/-- A store: element ↦ value. -/
abbrev WireStore := ℕ → ℝ
/-- A bank of stores: wire ↦ store. -/
abbrev WireBank := ℕ → WireStore

/-- `v` lies elementwise between `l` and `h`. -/
def Bracketed (l v h : WireStore) : Prop := ∀ e, l e ≤ v e ∧ v e ≤ h e

/-- A source writer with its interval rule: the wire it writes, the wires it reads, its element map, and the rule's two
endpoint stores. -/
structure IntervalWriter where
  dest : ℕ
  reads : List ℕ
  eval : WireBank → WireStore
  rule : WireBank → WireBank → WireStore × WireStore

/-- The rule encloses the writer at every bank bracketed on the writer's reads. -/
def IntervalWriter.Sound (w : IntervalWriter) : Prop :=
  ∀ lo x hi : WireBank, (∀ r ∈ w.reads, Bracketed (lo r) (x r) (hi r)) →
    Bracketed (w.rule lo hi).1 (w.eval x) (w.rule lo hi).2

/-- The realized run: each writer stores its element map, in source order. -/
def nativeRun : List IntervalWriter → WireBank → WireBank
  | [], x => x
  | w :: ws, x => nativeRun ws (Function.update x w.dest (w.eval x))

/-- The interval run: each writer stores its rule's two endpoint stores, in the same order. -/
def intervalRun : List IntervalWriter → WireBank → WireBank → WireBank × WireBank
  | [], lo, hi => (lo, hi)
  | w :: ws, lo, hi =>
      intervalRun ws (Function.update lo w.dest (w.rule lo hi).1) (Function.update hi w.dest (w.rule lo hi).2)

/-- **The induction over the source.** Where every writer's rule is sound, a bank bracketed at every wire at the start
stays bracketed by the interval run at every wire after every writer: every realized store lies in its enclosure. -/
theorem run_enclosure : ∀ (W : List IntervalWriter), (∀ w ∈ W, w.Sound) → ∀ lo x hi : WireBank,
    (∀ r, Bracketed (lo r) (x r) (hi r)) →
    ∀ r, Bracketed ((intervalRun W lo hi).1 r) (nativeRun W x r) ((intervalRun W lo hi).2 r)
  | [], _, _, _, _, h => h
  | w :: ws, hW, lo, x, hi, h => by
      apply run_enclosure ws (fun v hv => hW v (List.mem_cons_of_mem _ hv))
      intro r
      by_cases hr : r = w.dest
      · subst hr
        simp only [Function.update_self]
        exact hW w List.mem_cons_self lo x hi (fun r _ => h r)
      · simp only [Function.update_of_ne hr]
        exact h r

/-- A unary rule encloses its map. -/
def USound (op : WireStore → WireStore) (rule : WireStore → WireStore → WireStore × WireStore) : Prop :=
  ∀ l v h, Bracketed l v h → Bracketed (rule l h).1 (op v) (rule l h).2

/-- A binary rule encloses its map. -/
def BSound (op : WireStore → WireStore → WireStore)
    (rule : WireStore → WireStore → WireStore → WireStore → WireStore × WireStore) : Prop :=
  ∀ l v h l' v' h', Bracketed l v h → Bracketed l' v' h' → Bracketed (rule l h l' h').1 (op v v') (rule l h l' h').2

/-- A store clipped at its extent `n`. -/
def clipAt (n : ℕ) (s : WireStore) : WireStore := fun e => if e < n then s e else 0

open Classical in
/-- The owner's point line and the extent, around a unary rule. -/
noncomputable def uRule (n : ℕ) (op : WireStore → WireStore) (rule : WireStore → WireStore → WireStore × WireStore)
    (l h : WireStore) : WireStore × WireStore :=
  if l = h then (clipAt n (op l), clipAt n (op l)) else (clipAt n (rule l h).1, clipAt n (rule l h).2)

open Classical in
/-- The owner's point line and the extent, around a binary rule. -/
noncomputable def bRule (n : ℕ) (op : WireStore → WireStore → WireStore)
    (rule : WireStore → WireStore → WireStore → WireStore → WireStore × WireStore) (l h l' h' : WireStore) :
    WireStore × WireStore :=
  if l = h ∧ l' = h' then (clipAt n (op l l'), clipAt n (op l l'))
  else (clipAt n (rule l h l' h').1, clipAt n (rule l h l' h').2)

theorem bracketed_clipAt (n : ℕ) {l v h : WireStore} (hb : Bracketed l v h) :
    Bracketed (clipAt n l) (clipAt n v) (clipAt n h) := by
  intro e
  unfold clipAt
  split_ifs
  · exact hb e
  · exact ⟨le_rfl, le_rfl⟩

theorem bracketed_point {l v : WireStore} (hb : Bracketed l v l) : v = l :=
  funext fun e => le_antisymm (hb e).2 (hb e).1

theorem uRule_sound (n : ℕ) (op : WireStore → WireStore) (rule : WireStore → WireStore → WireStore × WireStore)
    (hs : USound op rule) : USound (fun v => clipAt n (op v)) (uRule n op rule) := by
  intro l v h hb
  unfold uRule
  split_ifs with hp
  · subst hp
    rw [bracketed_point hb]
    exact fun _ => ⟨le_rfl, le_rfl⟩
  · exact bracketed_clipAt n (hs l v h hb)

theorem bRule_sound (n : ℕ) (op : WireStore → WireStore → WireStore)
    (rule : WireStore → WireStore → WireStore → WireStore → WireStore × WireStore) (hs : BSound op rule) :
    BSound (fun v v' => clipAt n (op v v')) (bRule n op rule) := by
  intro l v h l' v' h' hb hb'
  unfold bRule
  split_ifs with hp
  · obtain ⟨rfl, rfl⟩ := hp
    rw [bracketed_point hb, bracketed_point hb']
    exact fun _ => ⟨le_rfl, le_rfl⟩
  · exact bracketed_clipAt n (hs l v h l' v' h' hb hb')

/-- A unary writer. -/
noncomputable def unaryWriter (dest src n : ℕ) (op : WireStore → WireStore)
    (rule : WireStore → WireStore → WireStore × WireStore) : IntervalWriter where
  dest := dest
  reads := [src]
  eval x := clipAt n (op (x src))
  rule lo hi := uRule n op rule (lo src) (hi src)

/-- A binary writer. -/
noncomputable def binaryWriter (dest a b n : ℕ) (op : WireStore → WireStore → WireStore)
    (rule : WireStore → WireStore → WireStore → WireStore → WireStore × WireStore) : IntervalWriter where
  dest := dest
  reads := [a, b]
  eval x := clipAt n (op (x a) (x b))
  rule lo hi := bRule n op rule (lo a) (hi a) (lo b) (hi b)

theorem unaryWriter_sound (dest src n : ℕ) (op : WireStore → WireStore)
    (rule : WireStore → WireStore → WireStore × WireStore) (hs : USound op rule) :
    (unaryWriter dest src n op rule).Sound := by
  intro lo x hi hr
  exact uRule_sound n op rule hs (lo src) (x src) (hi src) (hr src List.mem_cons_self)

theorem binaryWriter_sound (dest a b n : ℕ) (op : WireStore → WireStore → WireStore)
    (rule : WireStore → WireStore → WireStore → WireStore → WireStore × WireStore) (hs : BSound op rule) :
    (binaryWriter dest a b n op rule).Sound := by
  intro lo x hi hr
  exact bRule_sound n op rule hs (lo a) (x a) (hi a) (lo b) (x b) (hi b) (hr a List.mem_cons_self)
    (hr b (List.mem_cons_of_mem _ List.mem_cons_self))

/-- The endpoint rule of a unary map: the lesser and the greater of the map at the two endpoints. -/
def uEnd (op : WireStore → WireStore) (l h : WireStore) : WireStore × WireStore :=
  (fun e => min (op l e) (op h e), fun e => max (op l e) (op h e))

/-- The endpoint rule of a binary map. -/
def bEnd (op : WireStore → WireStore → WireStore) (l h l' h' : WireStore) : WireStore × WireStore :=
  (fun e => min (op l l' e) (op h h' e), fun e => max (op l l' e) (op h h' e))

/-- Elementwise order of two stores. -/
def StoreLE (v w : WireStore) : Prop := ∀ e, v e ≤ w e

/-- The endpoint rule encloses a map each of whose elements is monotone or antitone in its operand. -/
theorem uEnd_sound (op : WireStore → WireStore)
    (dir : ∀ e, (∀ v w, StoreLE v w → op v e ≤ op w e) ∨ (∀ v w, StoreLE v w → op w e ≤ op v e)) :
    USound op (uEnd op) := by
  intro l v h hb e
  have hl : StoreLE l v := fun i => (hb i).1
  have hh : StoreLE v h := fun i => (hb i).2
  rcases dir e with m | m
  · exact ⟨(min_le_left _ _).trans (m l v hl), (m v h hh).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (m v h hh), (m l v hl).trans (le_max_left _ _)⟩

/-- The endpoint rule encloses a binary map monotone in both operands. -/
theorem bEnd_sound (op : WireStore → WireStore → WireStore)
    (mono : ∀ e v w v' w', StoreLE v w → StoreLE v' w' → op v v' e ≤ op w w' e) : BSound op (bEnd op) := by
  intro l v h l' v' h' hb hb' e
  exact ⟨(min_le_left _ _).trans (mono e l v l' v' (fun i => (hb i).1) (fun i => (hb' i).1)),
    (mono e v h v' h' (fun i => (hb i).2) (fun i => (hb' i).2)).trans (le_max_right _ _)⟩

/-- A tap's operand: a read element, or the padding zero. -/
def opnd (v : WireStore) : Option ℕ → ℝ
  | none => 0
  | some i => v i

/-- The accumulated element (linear and convolution): each tap's rounded product in source order, then the rounded
bias. -/
def accVal (R : ℝ → ℝ) (taps : List (ℝ × Option ℕ)) (bias : Option ℝ) (v : WireStore) : ℝ :=
  match bias with
  | none => roundedSum R 0 (taps.map fun t => R (t.1 * opnd v t.2))
  | some b => R (roundedSum R 0 (taps.map fun t => R (t.1 * opnd v t.2)) + b)

/-- The owner's lower accumulation: each tap's lesser rounded endpoint product, in the same order, then the bias. -/
def accLo (R : ℝ → ℝ) (taps : List (ℝ × Option ℕ)) (bias : Option ℝ) (l h : WireStore) : ℝ :=
  match bias with
  | none => roundedSum R 0 (taps.map fun t => min (R (t.1 * opnd l t.2)) (R (t.1 * opnd h t.2)))
  | some b => R (roundedSum R 0 (taps.map fun t => min (R (t.1 * opnd l t.2)) (R (t.1 * opnd h t.2))) + b)

/-- The owner's upper accumulation. -/
def accHi (R : ℝ → ℝ) (taps : List (ℝ × Option ℕ)) (bias : Option ℝ) (l h : WireStore) : ℝ :=
  match bias with
  | none => roundedSum R 0 (taps.map fun t => max (R (t.1 * opnd l t.2)) (R (t.1 * opnd h t.2)))
  | some b => R (roundedSum R 0 (taps.map fun t => max (R (t.1 * opnd l t.2)) (R (t.1 * opnd h t.2))) + b)

theorem tap_bracket (R : ℝ → ℝ) (hR : Monotone R) (w : ℝ) {l x h : ℝ} (hl : l ≤ x) (hh : x ≤ h) :
    min (R (w * l)) (R (w * h)) ≤ R (w * x) ∧ R (w * x) ≤ max (R (w * l)) (R (w * h)) := by
  rcases le_total 0 w with hw | hw
  · exact ⟨(min_le_left _ _).trans (hR (mul_le_mul_of_nonneg_left hl hw)),
      (hR (mul_le_mul_of_nonneg_left hh hw)).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (hR (mul_le_mul_of_nonpos_left hh hw)),
      (hR (mul_le_mul_of_nonpos_left hl hw)).trans (le_max_left _ _)⟩

theorem opnd_bracketed {l v h : WireStore} (hb : Bracketed l v h) (i : Option ℕ) :
    opnd l i ≤ opnd v i ∧ opnd v i ≤ opnd h i := by
  cases i with
  | none => exact ⟨le_rfl, le_rfl⟩
  | some i => exact hb i

/-- **The accumulated element is enclosed** by the two endpoint accumulations: each tap's product lies between its rounded endpoint products according to the weight's sign, and the ordered rounded sum is monotone (`rounded_sum_mono`). -/
theorem acc_bracketed (R : ℝ → ℝ) (hR : Monotone R) (taps : List (ℝ × Option ℕ)) (bias : Option ℝ)
    {l v h : WireStore} (hb : Bracketed l v h) :
    accLo R taps bias l h ≤ accVal R taps bias v ∧ accVal R taps bias v ≤ accHi R taps bias l h := by
  have lo : List.Forall₂ (· ≤ ·) (taps.map fun t => min (R (t.1 * opnd l t.2)) (R (t.1 * opnd h t.2)))
      (taps.map fun t => R (t.1 * opnd v t.2)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun t _ =>
      (tap_bracket R hR t.1 (opnd_bracketed hb t.2).1 (opnd_bracketed hb t.2).2).1
  have hi : List.Forall₂ (· ≤ ·) (taps.map fun t => R (t.1 * opnd v t.2))
      (taps.map fun t => max (R (t.1 * opnd l t.2)) (R (t.1 * opnd h t.2))) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun t _ =>
      (tap_bracket R hR t.1 (opnd_bracketed hb t.2).1 (opnd_bracketed hb t.2).2).2
  have s1 := rounded_sum_mono R hR lo (le_refl (0 : ℝ))
  have s2 := rounded_sum_mono R hR hi (le_refl (0 : ℝ))
  cases bias with
  | none => exact ⟨s1, s2⟩
  | some b => exact ⟨hR (add_le_add s1 le_rfl), hR (add_le_add s2 le_rfl)⟩

/-- The accumulated map from a tap table. -/
def accOp (R : ℝ → ℝ) (taps : ℕ → List (ℝ × Option ℕ)) (bias : ℕ → Option ℝ) (v : WireStore) : WireStore :=
  fun e => accVal R (taps e) (bias e) v

/-- The owner's rule for the accumulated map. -/
def accRule (R : ℝ → ℝ) (taps : ℕ → List (ℝ × Option ℕ)) (bias : ℕ → Option ℝ) (l h : WireStore) :
    WireStore × WireStore :=
  (fun e => accLo R (taps e) (bias e) l h, fun e => accHi R (taps e) (bias e) l h)

theorem acc_sound (R : ℝ → ℝ) (hR : Monotone R) (taps : ℕ → List (ℝ × Option ℕ)) (bias : ℕ → Option ℝ) :
    USound (accOp R taps bias) (accRule R taps bias) :=
  fun _ _ _ hb e => acc_bracketed R hR (taps e) (bias e) hb

/-- An elementwise map through a native kernel `g` (a sigmoid, the tanh). -/
def codOp (g : ℝ → ℝ) (v : WireStore) : WireStore := fun e => g (v e)
/-- The owner's codomain rule. -/
def codRule (a b : ℝ) (_ _ : WireStore) : WireStore × WireStore := (fun _ => a, fun _ => b)

theorem cod_sound (g : ℝ → ℝ) (a b : ℝ) (hg : ∀ t, a ≤ g t ∧ g t ≤ b) : USound (codOp g) (codRule a b) :=
  fun _ v _ _ e => hg (v e)

/-- The rounded gain product of a per-channel gain. -/
def mulOp (R : ℝ → ℝ) (ch : ℕ → ℕ) (v g : WireStore) : WireStore := fun e => R (v e * g (ch e))
/-- The owner's corner rule: the rounded product at the four corners. -/
def mulRule (R : ℝ → ℝ) (ch : ℕ → ℕ) (l h l' h' : WireStore) : WireStore × WireStore :=
  (fun e => min (min (R (l e * l' (ch e))) (R (l e * h' (ch e)))) (min (R (h e * l' (ch e))) (R (h e * h' (ch e)))),
   fun e => max (max (R (l e * l' (ch e))) (R (l e * h' (ch e)))) (max (R (h e * l' (ch e))) (R (h e * h' (ch e)))))

theorem mul_between {a b x : ℝ} (hx : a ≤ x ∧ x ≤ b) (y : ℝ) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx.1 hy),
      (mul_le_mul_of_nonneg_right hx.2 hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx.2 hy),
      (mul_le_mul_of_nonpos_right hx.1 hy).trans (le_max_left _ _)⟩

/-- A product over a box lies between its least and greatest corner products. -/
theorem corner_bracket {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have h1 := mul_between hx y
  have ha : min (a * c) (a * d) ≤ a * y ∧ a * y ≤ max (a * c) (a * d) := by
    simpa only [mul_comm] using mul_between hy a
  have hb : min (b * c) (b * d) ≤ b * y ∧ b * y ≤ max (b * c) (b * d) := by
    simpa only [mul_comm] using mul_between hy b
  constructor
  · exact le_trans (le_min ((min_le_left _ _).trans ha.1) ((min_le_right _ _).trans hb.1)) h1.1
  · exact h1.2.trans (max_le (ha.2.trans (le_max_left _ _)) (hb.2.trans (le_max_right _ _)))

theorem mul_sound (R : ℝ → ℝ) (hR : Monotone R) (ch : ℕ → ℕ) : BSound (mulOp R ch) (mulRule R ch) := by
  intro l v h l' v' h' hb hb' e
  have hc := corner_bracket (hb e) (hb' (ch e))
  simp only [mulRule, mulOp]
  constructor
  · rw [← hR.map_min, ← hR.map_min, ← hR.map_min]
    exact hR hc.1
  · rw [← hR.map_max, ← hR.map_max, ← hR.map_max]
    exact hR hc.2

end VerificationKernel.Mechanics.Recovered.OrderedRoundingImage
end

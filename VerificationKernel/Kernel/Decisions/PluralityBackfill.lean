import Mathlib.Tactic

/-! Strict plurality under one changed layer and stable first-class backfill on ranked tokens. -/

namespace VerificationKernel.Mechanics.Recovered.PluralityBackfill

section Votes
variable {K : Type*} [DecidableEq K]

/-- base counts every other layer. The slot can abstain. -/
def passes (base : K → ℕ) (g : K) (slot : Option K) : Prop :=
  ∀ o, o ≠ g → base o + (if slot = some o then 1 else 0) <
    base g + (if slot = some g then 1 else 0)

theorem count_slot (before after : List (Option K)) (slot : Option K) (o : K) :
    (before ++ slot :: after).count (some o) =
      (before ++ after).count (some o) + (if slot = some o then 1 else 0) := by
  by_cases h : slot = some o <;> simp [h, Nat.add_assoc]

theorem gold_pass_iff (base : K → ℕ) (g : K) :
    passes base g (some g) ↔ ∀ o, o ≠ g → base o ≤ base g := by
  constructor
  · intro h o ho
    simpa [ho.symm] using h o ho
  · intro h o ho
    simpa [ho.symm] using h o ho

theorem slot_monotone (base : K → ℕ) (g : K) (old : Option K) (ho : old ≠ some g) :
    passes base g old → passes base g (some g) := by
  intro h
  apply (gold_pass_iff base g).mpr
  intro o hne
  have prior := h o hne
  simp [ho] at prior
  omega

theorem loss_antitone (base : K → ℕ) (g : K) (replacement : Option K)
    (h : replacement ≠ some g) : ¬passes base g (some g) → ¬passes base g replacement :=
  mt (slot_monotone base g replacement h)

/-- Exact fail-to-pass frontier. Withdrawing the leading rival's vote can cross
a one-vote deficit as well as a tie. All the other rivals still matter. -/
theorem slot_flip_iff (base : K → ℕ) (g : K) (old : Option K) (ho : old ≠ some g) :
    (¬passes base g old ∧ passes base g (some g)) ↔
      (∀ o, o ≠ g → base o ≤ base g) ∧
      ∃ o, o ≠ g ∧ base g ≤ base o + (if old = some o then 1 else 0) := by
  rw [gold_pass_iff]
  simp [passes, ho, not_forall, not_lt, and_comm]

theorem abstention_tie (base : K → ℕ) (g : K) :
    (¬passes base g none ∧ passes base g (some g)) ↔
      (∀ o, o ≠ g → base o ≤ base g) ∧ ∃ o, o ≠ g ∧ base o = base g := by
  rw [slot_flip_iff base g none (by simp)]
  simp only [reduceCtorEq, if_false, Nat.add_zero]
  constructor
  · rintro ⟨h, o, ho, hr⟩
    exact ⟨h, o, ho, le_antisymm (h o ho) hr⟩
  · rintro ⟨h, o, ho, eq⟩
    exact ⟨h, o, ho, eq.ge⟩

end Votes

section Tokens
variable {C K : Type*} [DecidableEq C]

/-- none denotes an empty or discarded class. Scan in original rank order. -/
def firstClasses (seen : List C) (xs : List (Option C)) : List C :=
  match xs with
  | [] => []
  | none :: tail => firstClasses seen tail
  | some c :: tail =>
    if c ∈ seen then firstClasses seen tail else c :: firstClasses (c :: seen) tail

private theorem member (c : C) (seen : List C) (xs : List (Option C)) :
    c ∈ firstClasses seen xs ↔ c ∉ seen ∧ some c ∈ xs := by
  induction xs generalizing seen with
  | nil => simp [firstClasses]
  | cons tok xs ih =>
    cases tok with
    | none => simp [firstClasses, ih]
    | some d =>
      by_cases h : d ∈ seen <;> by_cases eq : c = d <;> simp_all [firstClasses]

theorem stable_order (seen : List C) (xs : List (Option C)) :
    ((firstClasses seen xs).map some).Sublist xs ∧ (firstClasses seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => simp [firstClasses]
  | cons tok xs ih =>
    cases tok with
    | none => exact ⟨(ih seen).1.cons _, (ih seen).2⟩
    | some c =>
      by_cases h : c ∈ seen
      · simpa only [firstClasses, if_pos h] using
          And.intro ((ih seen).1.cons (some c)) (ih seen).2
      · simp only [firstClasses, if_neg h, List.map_cons, List.nodup_cons]
        exact ⟨(ih (c :: seen)).1.cons_cons _, by simp [member], (ih (c :: seen)).2⟩

/-- State after a raw prefix. The membership clause identifies the exact first
representative at the join, including when the suffix repeats a prefix class. -/
private theorem scan_append (seen : List C) (xs : List (Option C)) :
    ∃ visited : List C, (∀ c, c ∈ visited ↔ c ∈ seen ∨ some c ∈ xs) ∧
      ∀ ys, firstClasses seen (xs ++ ys) = firstClasses seen xs ++ firstClasses visited ys := by
  induction xs generalizing seen with
  | nil => exact ⟨seen, by simp, by simp [firstClasses]⟩
  | cons tok xs ih =>
    cases tok with
    | none =>
      obtain ⟨v, hm, hs⟩ := ih seen
      exact ⟨v, by simpa using hm, by simpa [firstClasses] using hs⟩
    | some d =>
      by_cases hd : d ∈ seen
      · obtain ⟨v, hm, hs⟩ := ih seen
        refine ⟨v, ?_, by simpa [firstClasses, hd] using hs⟩
        intro c
        rw [hm]
        simp only [List.mem_cons, Option.some.injEq]
        grind
      · obtain ⟨v, hm, hs⟩ := ih (d :: seen)
        refine ⟨v, ?_, fun ys => by simp [firstClasses, hd, hs]⟩
        intro c
        rw [hm]
        simp only [List.mem_cons, Option.some.injEq]
        tauto

theorem first_representative (xs ys : List (Option C)) (c : C) (fresh : some c ∉ xs) :
    ∃ rest, firstClasses [] (xs ++ some c :: ys) = firstClasses [] xs ++ c :: rest := by
  obtain ⟨seen, hm, hs⟩ := scan_append [] xs
  have hc : c ∉ seen := by simpa [hm] using fresh
  exact ⟨firstClasses (c :: seen) ys, by rw [hs]; simp [firstClasses, hc]⟩

private theorem first_name (name : C → Option K) (seen : List C) (xs : List (Option C))
    (hs : ∀ c ∈ seen, name c = none) :
    (firstClasses seen xs).findSome? name = xs.findSome? (fun c => c.bind name) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons tok xs ih =>
    cases tok with
    | none => simpa [firstClasses, List.findSome?] using ih seen hs
    | some c =>
      by_cases hc : c ∈ seen
      · simp [firstClasses, hc, List.findSome?, hs c hc, ih seen hs]
      · cases eq : name c with
        | some o => simp [firstClasses, hc, List.findSome?, eq]
        | none =>
          have hs' : ∀ d ∈ c :: seen, name d = none := by
            intro d hd
            rcases List.mem_cons.mp hd with rfl | hd
            · exact eq
            · exact hs _ hd
          simp [firstClasses, hc, List.findSome?, eq, ih (c :: seen) hs']

/-- Only k minus the number of retained prefix classes can be backfilled.
The rest of the class stream comes from raw ranks strictly past k. -/
theorem backfill_read (name : C → Option K) (xs : List (Option C)) (k : ℕ) :
    let pre := firstClasses [] (xs.take k)
    let clean := firstClasses [] xs
    (clean.take k).findSome? name =
      ((xs.take k).findSome? (fun c => c.bind name)).or
        (((clean.drop pre.length).take (k-pre.length)).findSome? name) := by
  dsimp only
  obtain ⟨v, _, hs⟩ := scan_append [] (xs.take k)
  have hj := hs (xs.drop k)
  rw [List.take_append_drop] at hj
  have len := (stable_order [] (xs.take k)).1.length_le
  rw [List.length_map] at len
  have fits := len.trans (List.length_take_le k xs)
  rw [hj, List.drop_left, List.take_append, List.take_of_length_le fits, List.findSome?_append,
    first_name name [] _ (by simp)]

theorem already_voting (name : C → Option K) (xs : List (Option C)) (k : ℕ) (o : K)
    (h : (xs.take k).findSome? (fun c => c.bind name) = some o) :
    ((firstClasses [] xs).take k).findSome? name = some o := by
  rw [backfill_read, h]
  rfl

theorem changed_iff (name : C → Option K) (xs : List (Option C)) (k : ℕ) :
    let pre := firstClasses [] (xs.take k)
    let clean := firstClasses [] xs
    let raw := (xs.take k).findSome? (fun c => c.bind name)
    let extra := ((clean.drop pre.length).take (k-pre.length)).findSome? name
    (clean.take k).findSome? name ≠ raw ↔ raw = none ∧ extra ≠ none := by
  dsimp only
  rw [backfill_read]
  cases (xs.take k).findSome? (fun c => c.bind name) <;> simp

/-- A fixed parser may cite several options at the first naming rank.
Here none means uncited, some none is an ambiguous citation, and some (some o)
is unique. An ambiguous first citation also stops the scan. -/
theorem ambiguous_prefix_abstains (citation : C → Option (Option K))
    (xs : List (Option C)) (k : ℕ)
    (h : (xs.take k).findSome? (fun c => c.bind citation) = some none) :
    (((firstClasses [] xs).take k).findSome? citation).join = none := by
  rw [already_voting citation xs k none h]
  rfl

/-- At k=2 a naming class at raw rank 4 is unreachable after two distinct
non-naming classes. Inserting an empty and a duplicate can instead expose it. -/
theorem tail_cutoff_witness :
    ((firstClasses [] [some 0, some 1, none, some 2]).take 2).findSome?
        (fun c : ℕ => if c = 2 then some true else none) = none ∧
    ((firstClasses [] [some 0, none, some 0, some 2]).take 2).findSome?
        (fun c : ℕ => if c = 2 then some true else none) = some true := by decide

end Tokens
end VerificationKernel.Mechanics.Recovered.PluralityBackfill

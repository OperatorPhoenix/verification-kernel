import VerificationKernel.Kernel.Consumer.NativeRegion.NativeSwitchAtoms

/-! Nested-grid return laws, nonzero lower bounds, and native switch partition closure. -/

section
namespace VerificationKernel.Mechanics.Recovered.NativeSwitchPartition
open OrderedRoundingImage

/-- Rounding cannot create finer arithmetic than an inherited nested grid. -/
theorem nested_grid_return (h g x y : ℝ) (a b c : ℤ)
    (hh : 0<h) (hx : x=g*a) (hy : y=h*b)
    (nested : h=g*c ∨ g=h*c) (store : |y-x|≤h/2) :
    ∃ k : ℤ, y=g*k := by
  rcases nested with hc | hc
  · refine ⟨c*b, ?_⟩
    rw [hy,hc]
    push_cast
    ring
  · have hx' : x=h*((c*a : ℤ) : ℝ) := by
      rw [hx,hc]
      push_cast
      ring
    have same := aligned_integral_increment h 0 x y 0 b (c*a)
      hh (by simp) hy hx' (by simpa using store)
    simp only [zero_add] at same
    exact ⟨a, same.trans hx⟩

/-- A nonzero point of a source grid cannot occupy its open zero gap. -/
theorem grid_nonzero_lower (g y : ℝ) (a : ℤ)
    (hg : 0<g) (hy : y=g*a) : y=0 ∨ g≤|y| := by
  by_cases hz : y=0
  · exact Or.inl hz
  · right
    by_contra hn
    have small : |y|<g := lt_of_not_ge hn
    rw [hy,abs_mul,abs_of_pos hg] at small
    have bound : |(a : ℝ)|<1 := by nlinarith
    have ab := abs_lt.mp bound
    have lo : (-1:ℤ)<a := by exact_mod_cast ab.1
    have hi : a<(1:ℤ) := by exact_mod_cast ab.2
    have zero : a=0 := by omega
    apply hz
    simp [hy,zero]

/-- Response guard from the owned source-grid gap: if the rounding fixes zero and both smallest nonzero words and is monotone on the admitted arithmetic, then the rounded value preserves sign across the grid gap. -/
theorem grid_round_sign (R : ℝ → ℝ) (hR : Monotone R)
    (g z : ℝ) (a : ℤ) (hg : 0<g) (hz : z=g*a)
    (zero : R 0=0) (pos : R g=g) (neg : R (-g) = -g) :
    (0<R z ↔ 0<z) ∧ (R z=0 ↔ z=0) := by
  have forward : 0<R z → 0<z := by
    intro h
    by_contra hn
    have hc := hR (le_of_not_gt hn)
    rw [zero] at hc
    linarith
  have positive : 0<z → 0<R z := by
    intro h
    rcases grid_nonzero_lower g z a hg hz with h0 | hab
    · linarith
    · rw [abs_of_pos h] at hab
      have hc := hR hab
      rw [pos] at hc
      linarith
  refine ⟨⟨forward,positive⟩, ?_⟩
  constructor
  · intro h
    rcases lt_trichotomy z 0 with hn | h0 | hp
    · rcases grid_nonzero_lower g z a hg hz with h0 | hab
      · exact h0
      · rw [abs_of_neg hn] at hab
        have hc := hR (show z≤ -g by linarith)
        rw [neg,h] at hc
        linarith
    · exact h0
    · have hc := positive hp
      rw [h] at hc
      linarith
  · intro h
    simpa [h] using zero

/-- Carry the actual returned parity to the next store on the SAME grid. -/
theorem aligned_next_parity (h s p y r : ℝ) (a b c : ℤ)
    (hh : 0<h) (hs : s=h*a) (hy : y=h*b)
    (hp : p=h*((c : ℝ)+r)) (hr : 0≤r ∧ r<1)
    (store : |y-(s+p)|≤h/2) (tie : r=1/2 → b%2=0) :
    b%2=if r<1/2 then (a+c)%2 else if 1/2<r then (a+c+1)%2 else 0 := by
  have law := aligned_variable_increment h s p y r a b c hh hs hy hp hr store tie
  by_cases low : r<1/2
  · simp only [low,if_true,Int.add_zero] at law ⊢
    rw [hy,hs] at law
    have eqR : (b : ℝ)=(a+c : ℤ) := by push_cast; nlinarith
    have eqZ : b=a+c := by exact_mod_cast eqR
    rw [eqZ]
  · by_cases high : 1/2<r
    · simp only [low,high,if_false,if_true] at law ⊢
      rw [hy,hs] at law
      push_cast at law
      have eqR : (b : ℝ)=(a+c+1 : ℤ) := by push_cast; nlinarith
      have eqZ : b=a+c+1 := by exact_mod_cast eqR
      rw [eqZ]
    · simp only [low,high,if_false]
      exact tie (by linarith)

/-- The integer action of one admitted strict or half increment cell.
The source still supplies its stored product and actual common grid. -/
def gridStep (cell : ℤ × Bool) (a : ℤ) : ℤ :=
  a + cell.1 + if cell.2 then (a + cell.1) % 2 else 0

/-- Complete ordered composition of the admitted grid actions. -/
def gridRun : List (ℤ × Bool) → ℤ → ℤ
  | [], a => a
  | cell :: cells, a => gridRun cells (gridStep cell a)

/-- Native even ties commute with an even shift of the actual prefix. -/
theorem gridStep_even_translation (cell : ℤ × Bool) (a z : ℤ) :
    gridStep cell (a + 2*z) = gridStep cell a + 2*z := by
  rcases cell with ⟨k, half⟩
  cases half <;> simp only [gridStep, Bool.false_eq_true, if_false, if_true] <;> omega

/-- The same translation identity survives every private intermediate store. -/
theorem gridRun_even_translation (cells : List (ℤ × Bool)) (a z : ℤ) :
    gridRun cells (a + 2*z) = gridRun cells a + 2*z := by
  induction cells generalizing a with
  | nil => simp [gridRun]
  | cons cell cells ih =>
    simp only [gridRun, gridStep_even_translation]
    exact ih _

/-- Compose already consolidated blocks in their actual source order. -/
theorem gridRun_append (left right : List (ℤ × Bool)) (a : ℤ) :
    gridRun (left ++ right) a = gridRun right (gridRun left a) := by
  induction left generalizing a with
  | nil => rfl
  | cons cell cells ih => simpa only [List.cons_append,gridRun] using ih (gridStep cell a)

/-- Full numerical prefix plus its parity suffices for this conditional block.
This does not claim that parity alone is sufficient source/future state. -/
theorem gridRun_parity_offset (cells : List (ℤ × Bool)) (a : ℤ) :
    gridRun cells a = a + (gridRun cells (a % 2) - a % 2) := by
  have h := gridRun_even_translation cells (a % 2) (a / 2)
  have split : a % 2 + 2 * (a / 2) = a := by omega
  rw [split] at h
  omega

/-- Two evaluations of the derived integer law determine its complete block
return. They are not two source examples and do not replace native admission. -/
theorem gridRun_two_read (cells : List (ℤ × Bool)) (a : ℤ) :
    gridRun cells a = a + gridRun cells 0 +
      (gridRun cells 1 - gridRun cells 0 - 1) * (a % 2) := by
  have h := gridRun_parity_offset cells a
  have parity : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases parity with h0 | h1
  · simp only [h0, sub_zero, mul_zero, add_zero] at h ⊢
    exact h
  · simp only [h1, mul_one] at h ⊢
    omega

/-- A higher-grain block needs only the two returned values of its
constituents. Exact expansion remains available through gridRun_append. -/
theorem gridRun_composed_two_read (left right : List (ℤ × Bool)) (a : ℤ) :
    gridRun (left ++ right) a = a + gridRun right (gridRun left 0) +
      (gridRun right (gridRun left 1) - gridRun right (gridRun left 0) - 1) * (a % 2) := by
  simpa only [gridRun_append] using gridRun_two_read (left ++ right) a

/-- Bind a strict source product cell using the already proved native
increment theorem. Finite stores and the uniform grid remain source premises. -/
theorem aligned_strict_gridStep (h s p y : ℝ) (a b k : ℤ)
    (hh : 0<h) (hs : s=h*a) (hy : y=h*b)
    (store : |y-(s+p)|≤h/2) (cell : |p-h*k|<h/2) :
    y=h*(gridStep (k,false) a : ℤ) := by
  have hy' := aligned_grid_increment h s p y (h*k) a b k hh hs hy rfl store cell
  rw [hy',hs]
  simp only [gridStep,Bool.false_eq_true,if_false,add_zero]
  push_cast
  ring

/-- Bind an actual even native tie. The parity is the entering source prefix,
not an independent Boolean choice in the enclosing feasibility problem. -/
theorem aligned_half_gridStep (h s p y : ℝ) (a b k : ℤ)
    (hh : 0<h) (hs : s=h*a) (hy : y=h*b)
    (hp : p=h*((k : ℝ)+1/2)) (store : |y-(s+p)|≤h/2) (tie : b%2=0) :
    y=h*(gridStep (k,true) a : ℤ) := by
  have hy' := aligned_half_increment h s p y a b k hh hs hy hp store tie
  rw [hy',hs]
  simp only [gridStep,if_true]
  push_cast
  ring

/-- A native step cannot magnify a zero-to-two grid-unit difference. -/
theorem gridStep_small_gap (cell : ℤ × Bool) (a b : ℤ)
    (gap : 0 ≤ b-a ∧ b-a ≤ 2) :
    0 ≤ gridStep cell b - gridStep cell a ∧
      gridStep cell b - gridStep cell a ≤ 2 := by
  rcases cell with ⟨k, half⟩
  cases half <;> simp only [gridStep, Bool.false_eq_true, if_false, if_true] <;> omega

/-- Every block's incoming-parity correction is at most one grid unit. -/
theorem gridRun_small_gap (cells : List (ℤ × Bool)) (a b : ℤ)
    (gap : 0 ≤ b-a ∧ b-a ≤ 2) :
    0 ≤ gridRun cells b - gridRun cells a ∧
      gridRun cells b - gridRun cells a ≤ 2 := by
  induction cells generalizing a b with
  | nil => exact gap
  | cons cell cells ih =>
    exact ih _ _ (gridStep_small_gap cell a b gap)

theorem gridRun_coefficient_bound (cells : List (ℤ × Bool)) :
    -1 ≤ gridRun cells 1 - gridRun cells 0 - 1 ∧
      gridRun cells 1 - gridRun cells 0 - 1 ≤ 1 := by
  have h := gridRun_small_gap cells 0 1 (by omega)
  omega

/-- Equal entering parity gives equal returned parity, while full numerical
prefixes can still differ by arbitrary even multiples of the native grid. -/
theorem gridRun_parity_congr (cells : List (ℤ × Bool)) (a b : ℤ)
    (same : a % 2 = b % 2) :
    gridRun cells a % 2 = gridRun cells b % 2 := by
  have ha := gridRun_parity_offset cells a
  have hb := gridRun_parity_offset cells b
  rw [same] at ha
  omega

/-- One actual half cell resets parity. Do not reset the numerical prefix. -/
theorem gridStep_half_even (k a : ℤ) : gridStep (k,true) a % 2 = 0 := by
  simp only [gridStep, if_true]
  omega

/-- Any admitted half cell removes incoming parity from later parity reads.
The two-read numerical law still retains the incoming full prefix. -/
theorem gridRun_half_parity (cells : List (ℤ × Bool))
    (half : ∃ k, (k,true) ∈ cells) (a b : ℤ) :
    gridRun cells a % 2 = gridRun cells b % 2 := by
  induction cells generalizing a b with
  | nil => simp at half
  | cons cell cells ih =>
    obtain ⟨k,hk⟩ := half
    rcases List.mem_cons.mp hk with he | ht
    · subst cell
      exact gridRun_parity_congr cells _ _ (by rw [gridStep_half_even,gridStep_half_even])
    · exact ih ⟨k,ht⟩ _ _

/-- With a half cell, the two entering parity classes have identical or
exactly two-grid-separated returns. This is an exact alternative, not slack. -/
theorem gridRun_half_gap (cells : List (ℤ × Bool))
    (half : ∃ k, (k,true) ∈ cells) :
    gridRun cells 1 - gridRun cells 0 = 0 ∨
      gridRun cells 1 - gridRun cells 0 = 2 := by
  have gap := gridRun_small_gap cells 0 1 (by omega)
  have parity := gridRun_half_parity cells half 0 1
  omega

/-- Pull an integer lower threshold through a uniform native rounding grid. -/
theorem grid_cell_lower_threshold (d z : ℝ) (n l : ℤ) (hd : 0 < d)
    (lower : d*((n : ℝ)-1/2) ≤ z) (upper : z ≤ d*((n : ℝ)+1/2))
    (left_tie : z=d*((n : ℝ)-1/2) → n%2=0)
    (right_tie : z=d*((n : ℝ)+1/2) → n%2=0) :
    l ≤ n ↔ d*((l : ℝ)-1/2)<z ∨ (z=d*((l : ℝ)-1/2) ∧ l%2=0) := by
  constructor
  · intro h
    by_cases strict : d*((l : ℝ)-1/2)<z
    · exact Or.inl strict
    · have same : l=n := by
        by_contra different
        have gap : l+1≤n := by omega
        have gapR : (l : ℝ)+1≤n := by exact_mod_cast gap
        nlinarith
      subst l
      have edge : z=d*((n : ℝ)-1/2) := by linarith
      exact Or.inr ⟨edge,left_tie edge⟩
  · intro h
    by_contra bad
    have gap : n+1≤l := by omega
    have gapR : (n : ℝ)+1≤l := by exact_mod_cast gap
    rcases h with strict | ⟨edge,even⟩
    · nlinarith
    · have adjacent : n+1=l := by
        by_contra different
        have gap2 : n+2≤l := by omega
        have gap2R : (n : ℝ)+2≤l := by exact_mod_cast gap2
        nlinarith
      have adjacentR : (n : ℝ)+1=l := by exact_mod_cast adjacent
      have actual_edge : z=d*((n : ℝ)+1/2) := by nlinarith
      have actual_even := right_tie actual_edge
      omega

/-- The upper threshold follows from the same law under exact sign reversal.
No independent product or rounding choice is introduced. -/
theorem grid_cell_upper_threshold (d z : ℝ) (n u : ℤ) (hd : 0 < d)
    (lower : d*((n : ℝ)-1/2) ≤ z) (upper : z ≤ d*((n : ℝ)+1/2))
    (left_tie : z=d*((n : ℝ)-1/2) → n%2=0)
    (right_tie : z=d*((n : ℝ)+1/2) → n%2=0) :
    n ≤ u ↔ z<d*((u : ℝ)+1/2) ∨ (z=d*((u : ℝ)+1/2) ∧ u%2=0) := by
  have low : d*(((-n : ℤ) : ℝ)-1/2) ≤ -z := by push_cast; nlinarith
  have high : -z ≤ d*(((-n : ℤ) : ℝ)+1/2) := by push_cast; nlinarith
  have ltie : -z=d*(((-n : ℤ) : ℝ)-1/2) → (-n)%2=0 := by
    intro h
    push_cast at h
    have hn := right_tie (by nlinarith)
    omega
  have rtie : -z=d*(((-n : ℤ) : ℝ)+1/2) → (-n)%2=0 := by
    intro h
    push_cast at h
    have hn := left_tie (by nlinarith)
    omega
  have law := grid_cell_lower_threshold d (-z) (-n) (-u) hd low high ltie rtie
  constructor
  · intro h
    have reverse : -u≤-n := by omega
    rcases law.mp reverse with strict | ⟨edge,even⟩
    · left; push_cast at strict; nlinarith
    · right; push_cast at edge
      exact ⟨by nlinarith, by omega⟩
  · intro h
    have reverse : -u≤-n := by
      apply law.mpr
      rcases h with strict | ⟨edge,even⟩
      · left; push_cast; nlinarith
      · right; constructor
        · push_cast; nlinarith
        · omega
    omega

/-- A whole interval of native product words has two exact precursor bounds.
This is a parameterized interval law, not enumeration of native outcomes. -/
theorem grid_cell_interval_preimage (d z : ℝ) (n l u : ℤ) (hd : 0 < d)
    (lower : d*((n : ℝ)-1/2) ≤ z) (upper : z ≤ d*((n : ℝ)+1/2))
    (left_tie : z=d*((n : ℝ)-1/2) → n%2=0)
    (right_tie : z=d*((n : ℝ)+1/2) → n%2=0) :
    (l≤n ∧ n≤u) ↔
      (d*((l : ℝ)-1/2)<z ∨ (z=d*((l : ℝ)-1/2) ∧ l%2=0)) ∧
      (z<d*((u : ℝ)+1/2) ∨ (z=d*((u : ℝ)+1/2) ∧ u%2=0)) := by
  rw [grid_cell_lower_threshold d z n l hd lower upper left_tie right_tie,
      grid_cell_upper_threshold d z n u hd lower upper left_tie right_tie]

/-- A coarse native cell, including its actual returned parity, selects a
complete interval of finer product indices. Both endpoints use the SAME k. -/
theorem grid_return_indices_iff (n k b m : ℤ) :
    (2*m*k-m ≤ n ∧ n ≤ 2*m*k+m ∧
      (n=2*m*k-m → b%2=0) ∧ (n=2*m*k+m → b%2=0)) ↔
    (2*m*k-m+b%2 ≤ n ∧ n ≤ 2*m*k+m-b%2) := by
  omega

/-- Pull a complete product/addition cell through the native product precursor. -/
theorem nested_grid_cell_preimage (d z : ℝ) (n k b m : ℤ) (hd : 0<d)
    (lower : d*((n : ℝ)-1/2) ≤ z) (upper : z ≤ d*((n : ℝ)+1/2))
    (left_tie : z=d*((n : ℝ)-1/2) → n%2=0)
    (right_tie : z=d*((n : ℝ)+1/2) → n%2=0) :
    (2*m*k-m ≤ n ∧ n ≤ 2*m*k+m ∧
      (n=2*m*k-m → b%2=0) ∧ (n=2*m*k+m → b%2=0)) ↔
      (d*(((2*m*k-m+b%2 : ℤ) : ℝ)-1/2)<z ∨
        (z=d*(((2*m*k-m+b%2 : ℤ) : ℝ)-1/2) ∧ (2*m*k-m+b%2)%2=0)) ∧
      (z<d*(((2*m*k+m-b%2 : ℤ) : ℝ)+1/2) ∨
        (z=d*(((2*m*k+m-b%2 : ℤ) : ℝ)+1/2) ∧ (2*m*k+m-b%2)%2=0)) := by
  rw [grid_return_indices_iff]
  exact grid_cell_interval_preimage d z n (2*m*k-m+b%2) (2*m*k+m-b%2)
    hd lower upper left_tie right_tie

/-- Once exact product preimages establish each conditional increment, remove the product record from the complete field. -/
theorem common_input_parity_field {I : Type*} [Fintype I]
    (q w p s y a c eps : I → ℝ) (x : ℝ)
    (increments : ∀ i, y i=s i+a i+c i*eps i) :
    (∑ i, q i*((p i-w i*x)+(y i-s i-p i))) =
      (∑ i, q i*a i) - (∑ i, q i*w i)*x + ∑ i, q i*c i*eps i := by
  calc
    _ = ∑ i, ((q i*a i-q i*w i*x)+q i*c i*eps i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [increments i]
      ring
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_mul]

/-- At the next grain, the source product and its SAME contact cancel. -/
theorem common_input_increment_read {I : Type*} [Fintype I]
    (q w p s y a c eps : I → ℝ) (x : ℝ)
    (increments : ∀ i, y i=s i+a i+c i*eps i) :
    (∑ i, q i*(w i*x)) + (∑ i, q i*((p i-w i*x)+(y i-s i-p i))) =
      (∑ i, q i*a i) + ∑ i, q i*c i*eps i := by
  rw [common_input_parity_field q w p s y a c eps x increments]
  simp_rw [← mul_assoc]
  rw [Finset.sum_mul]
  ring

/-- Eliminate the unobserved product record with BOTH boundary directions. -/
theorem increment_boundary_relation (R : ℝ → ℝ) (cell : ℝ → ℝ → Prop)
    (D : Set ℝ) (w x s y v : ℝ)
    (exact_cell : ∀ p z, cell p z ↔ z∈D ∧ R z=p)
    (product_finite : w*x∈D) (sum_finite : s+R (w*x)∈D)
    (increment : R (s+R (w*x))=s+v) :
    (∃ p, cell p (w*x) ∧ cell y (s+p)) ↔ y=s+v := by
  constructor
  · rintro ⟨p,hp,hy⟩
    have hp' := ((exact_cell p _).mp hp).2
    rw [← hp'] at hy
    exact ((exact_cell y _).mp hy).2.symm.trans increment
  · intro hy
    exact ⟨R (w*x), (exact_cell _ _).mpr ⟨product_finite,rfl⟩,
      (exact_cell _ _).mpr ⟨sum_finite,increment.trans hy.symm⟩⟩

/-- A counterfactual preserving the complete current write preserves every
deterministic later read on that original. -/
theorem silent_written_state {T X O : Type*} (later : T → X → O) (t : T)
    {actual omitted : X} (h : actual=omitted) :
    later t actual=later t omitted := prefix_preserves_determinacy (later t) h

end VerificationKernel.Mechanics.Recovered.NativeSwitchPartition

end

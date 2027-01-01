import VerificationKernel.Kernel.Consumer.NativeRegion.RoundingImageElemOps

/-! Point and open switch atoms, rounding membership, and aligned opposite/integral increment bounds. -/

section

/-! Point and open atoms of one original. Rounding and source membership
premises remain explicit. A response sign and its consumed write are different reads. -/
namespace VerificationKernel.Mechanics.Recovered.NativeSwitchPartition
open OrderedRoundingImage

/-- After clearing a native cell's rational denominators, its strict/closed edge is an integer inequality. -/
theorem symbolic_cell_edge (rank half closed parity edge : ℤ)
    (decompose : rank = 2*half + closed - parity)
    (binary : 0 ≤ parity ∧ parity ≤ 1) :
    (0 ≤ edge ∧ (edge = 0 → rank % 2 = closed % 2)) ↔ parity ≤ edge := by
  omega

/-- Both native edges share one returned word and one parity; independent
closure choices would not be an exact rounding relation. -/
theorem symbolic_cell_pair (rank half closed parity lower upper : ℤ)
    (decompose : rank = 2*half + closed - parity)
    (binary : 0 ≤ parity ∧ parity ≤ 1) :
    ((0 ≤ lower ∧ (lower = 0 → rank % 2 = closed % 2)) ∧
      (0 ≤ upper ∧ (upper = 0 → rank % 2 = closed % 2))) ↔
      parity ≤ lower ∧ parity ≤ upper := by
  rw [symbolic_cell_edge rank half closed parity lower decompose binary,
    symbolic_cell_edge rank half closed parity upper decompose binary]

/-- Every native rank has a representation in the symbolic parity relation;
the auxiliary variables are not a restriction to selected words. -/
theorem symbolic_rank_exists (rank closed : ℤ) :
    ∃ half parity : ℤ, 0 ≤ parity ∧ parity ≤ 1 ∧
      rank = 2*half + closed - parity := by
  refine ⟨(rank - closed + (closed-rank)%2)/2, (closed-rank)%2, ?_, ?_, ?_⟩ <;> omega

/-- Independently compiled reads of one stored rank have the SAME parity and half. -/
theorem symbolic_rank_unique (rank closed h k p q : ℤ)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (first : rank = 2*h+closed-p) (second : rank = 2*k+closed-q) :
    h = k ∧ p = q := by omega

/-- On one chart and one actual parity, all linked helpers give one affine
read of the stored rank. Their coefficients need not have the same sign. -/
theorem chart_parity_read (rank half closed parity : ℤ)
    (a b c d e lower : ℝ) (decompose : rank = 2*half+closed-parity) :
    a*(rank:ℝ)+b*(half:ℝ)+c*(parity:ℝ)+d*((rank:ℝ)-lower)+e =
      (a+b/2+d)*(rank:ℝ)+
        (b*((parity:ℝ)-(closed:ℝ))/2+c*(parity:ℝ)-d*lower+e) := by
  have hr : (rank:ℝ)=2*(half:ℝ)+(closed:ℝ)-(parity:ℝ) := by
    exact_mod_cast decompose
  rw [hr]
  ring

/-- Restrict both interval ends to the SAME rank parity. This skips words,
not source conditions; the source relation must still be retained. -/
theorem parity_interval (lo hi rank half closed parity : ℤ)
    (bounds : lo≤rank ∧ rank≤hi) (decompose : rank=2*half+closed-parity) :
    lo+(closed-parity-lo)%2 ≤ rank ∧
      rank ≤ hi-(hi-(closed-parity))%2 := by omega

/-- Endpoint support of a complete chart/parity read. This is not joint
attainment across different words or an original-source feasibility theorem. -/
theorem chart_parity_read_upper (rank half closed parity : ℤ)
    (a b c d e lower lo hi : ℝ) (decompose : rank=2*half+closed-parity)
    (hl : lo≤(rank:ℝ)) (hh : (rank:ℝ)≤hi) :
    a*(rank:ℝ)+b*(half:ℝ)+c*(parity:ℝ)+d*((rank:ℝ)-lower)+e ≤
      max ((a+b/2+d)*lo+(b*((parity:ℝ)-(closed:ℝ))/2+c*(parity:ℝ)-d*lower+e))
          ((a+b/2+d)*hi+(b*((parity:ℝ)-(closed:ℝ))/2+c*(parity:ℝ)-d*lower+e)) := by
  rw [chart_parity_read rank half closed parity a b c d e lower decompose]
  exact affine_le_endpoint hl hh

/-- A rank correction and the native contact share ONE returned word. -/
theorem chart_native_contact_upper
    (a b h v l u price rank precursor lo hi : ℝ)
    (hl : lo ≤ rank) (hh : rank ≤ hi)
    (cellLower : h*rank+l ≤ precursor) (cellUpper : precursor ≤ h*rank+u) :
    a*rank+b+price*(h*rank+v-precursor) ≤
      max (a*lo+(b+price*(v-(if 0≤price then l else u))))
          (a*hi+(b+price*(v-(if 0≤price then l else u)))) := by
  have contact : price*(h*rank+v-precursor) ≤
      price*(v-(if 0≤price then l else u)) := by
    by_cases hp : 0≤price
    · simp only [if_pos hp]
      have bound := mul_le_mul_of_nonneg_left cellLower hp
      nlinarith
    · simp only [if_neg hp]
      have bound := mul_le_mul_of_nonpos_left cellUpper (le_of_lt (lt_of_not_ge hp))
      nlinarith
  calc
    a*rank+b+price*(h*rank+v-precursor) ≤
        a*rank+(b+price*(v-(if 0≤price then l else u))) := by linarith
    _ ≤ _ := affine_le_endpoint hl hh

/-- Divide a complete integer affine row by a positive common coefficient
factor. The constant is floored, not divided in the real relaxation. -/
theorem integer_row_division (g z b : ℤ) (positive : 0 < g) :
    0 ≤ g*z+b ↔ 0 ≤ z+b/g := by
  calc
    0 ≤ g*z+b ↔ 0 ≤ (g*z+b)/g := (Int.ediv_nonneg_iff_of_pos positive).symm
    _ ↔ 0 ≤ z+b/g := by
      rw [show g*z+b = b+z*g by ring,
        Int.add_mul_ediv_right b z (ne_of_gt positive)]
      omega

/-- A binary selector times one bounded integer has an exact linear relation. -/
theorem binary_product_iff (b x z lower upper : ℤ)
    (hb : b = 0 ∨ b = 1) (hx : lower ≤ x ∧ x ≤ upper) :
    z = b*x ↔ lower*b ≤ z ∧ z ≤ upper*b ∧
      x-upper*(1-b) ≤ z ∧ z ≤ x-lower*(1-b) := by
  rcases hb with rfl | rfl <;> simp <;> omega

/-- Pull both quotient-cell edges through the SAME positive native divisor. -/
theorem positive_division_cell (numerator divisor lower upper : ℝ)
    (closed : Prop) (positive : 0 < divisor) :
    (lower ≤ numerator/divisor ∧ numerator/divisor ≤ upper ∧
      (numerator/divisor=lower ∨ numerator/divisor=upper → closed)) ↔
    (lower*divisor ≤ numerator ∧ numerator ≤ upper*divisor ∧
      (numerator=lower*divisor ∨ numerator=upper*divisor → closed)) := by
  simp only [le_div_iff₀ positive, div_le_iff₀ positive,
    div_eq_iff (ne_of_gt positive)]

/-- Every bounded rank has its low bit and a bounded remaining quotient. -/
theorem bounded_rank_bit (rank lower upper : ℤ)
    (bounds : lower ≤ rank ∧ rank ≤ upper) :
    ∃ half bit : ℤ, 0 ≤ half ∧ half ≤ (upper-lower)/2 ∧
      (bit = 0 ∨ bit = 1) ∧ rank = lower+bit+2*half := by
  refine ⟨(rank-lower)/2, (rank-lower)%2, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Join all bit-selected products on ONE operand before reconstructing a varying native rank product. -/
theorem shared_rank_product {I : Type*} [Fintype I]
    (bits weight : I → ℤ) (rank base x product lower upper : ℤ)
    (hb : ∀ i, bits i = 0 ∨ bits i = 1)
    (hx : lower ≤ x ∧ x ≤ upper)
    (hr : rank = base + ∑ i, weight i * bits i) :
    product = rank*x ↔ ∃ selected : I → ℤ,
      (∀ i, lower*bits i ≤ selected i ∧ selected i ≤ upper*bits i ∧
        x-upper*(1-bits i) ≤ selected i ∧ selected i ≤ x-lower*(1-bits i)) ∧
      product = base*x + ∑ i, weight i * selected i := by
  have expand : rank*x = base*x + ∑ i, weight i*(bits i*x) := by
    rw [hr, add_mul, Finset.sum_mul]
    simp only [mul_assoc]
  constructor
  · intro h
    refine ⟨fun i => bits i*x, ?_, ?_⟩
    · intro i
      exact (binary_product_iff (bits i) x (bits i*x) lower upper (hb i) hx).mp rfl
    · exact h.trans expand
  · rintro ⟨selected, hs, hp⟩
    have same : selected = fun i => bits i*x := by
      funext i
      exact (binary_product_iff (bits i) x (selected i) lower upper (hb i) hx).mpr (hs i)
    rw [same] at hp
    exact hp.trans expand.symm

/-- A complete integer selector bank chooses one chart. In particular, a
fractional convex combination is not an admitted native record. -/
theorem one_chart_selected {I : Type*} [Fintype I] [DecidableEq I]
    (choice : I → ℤ) (binary : ∀ i, choice i = 0 ∨ choice i = 1)
    (total : ∑ i, choice i = 1) :
    ∃ i, choice i = 1 ∧ ∀ j, j ≠ i → choice j = 0 := by
  have exists_one : ∃ i, choice i = 1 := by
    by_contra no
    have zero : ∀ i, choice i = 0 := by
      intro i
      rcases binary i with h | h
      · exact h
      · exact False.elim (no ⟨i,h⟩)
    simp only [zero, Finset.sum_const_zero] at total
    omega
  obtain ⟨i, hi⟩ := exists_one
  refine ⟨i, hi, ?_⟩
  have rest : ∑ j ∈ Finset.univ.erase i, choice j = 0 := by
    have h := Finset.sum_erase_add Finset.univ choice (Finset.mem_univ i)
    rw [hi, total] at h
    omega
  have nonneg : ∀ j, 0 ≤ choice j := by
    intro j; rcases binary j with h | h <;> omega
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp rest
  intro j hji
  exact hz j (by simp [hji])

/-- Exact finite-chart compilation. -/
theorem joint_chart_iff {I : Type*} [Fintype I] [DecidableEq I]
    (lower upper : I → ℤ) (slope offset : I → ℚ) (rank : ℤ) (value : ℚ) :
    (∃ i, lower i ≤ rank ∧ rank ≤ upper i ∧
      value = slope i*(rank:ℚ)+offset i) ↔
    ∃ choice part : I → ℤ,
      (∀ i, choice i = 0 ∨ choice i = 1) ∧ (∑ i, choice i)=1 ∧
      (∑ i, part i)=rank ∧
      (∀ i, lower i*choice i ≤ part i ∧ part i ≤ upper i*choice i) ∧
      value=∑ i, (slope i*(part i:ℚ)+offset i*(choice i:ℚ)) := by
  constructor
  · rintro ⟨i, hlo, hhi, hv⟩
    refine ⟨(fun j => if j=i then 1 else 0),
      (fun j => if j=i then rank else 0), ?_, ?_, ?_, ?_, ?_⟩
    · intro j; by_cases h : j=i <;> simp [h]
    · simp
    · simp
    · intro j; by_cases h : j=i
      · subst j; simpa using And.intro hlo hhi
      · simp [h]
    · simpa [Finset.sum_add_distrib] using hv
  · rintro ⟨choice, part, hb, ht, hr, hp, hv⟩
    obtain ⟨i, hi, hz⟩ := one_chart_selected choice hb ht
    have pz : ∀ j, j≠i → part j=0 := by
      intro j h
      have hbound := hp j
      rw [hz j h] at hbound
      simp only [mul_zero] at hbound
      omega
    have pr : part i=rank := by
      have hsum : (∑ j, part j)=part i :=
        Finset.sum_eq_single i (fun j _ h => pz j h)
          (fun h => False.elim (h (Finset.mem_univ i)))
      omega
    have bounds := hp i
    rw [hi, mul_one, mul_one, pr] at bounds
    refine ⟨i, bounds.1, bounds.2, ?_⟩
    rw [hv, Finset.sum_eq_single i]
    · simp [pr,hi]
    · intro j _ h; simp [pz j h,hz j h]
    · intro h; exact False.elim (h (Finset.mem_univ i))

/-- Compile every admitted unary read with ONE native input selector bank. -/
theorem shared_finite_packet_iff {I J : Type*} [Fintype I] [DecidableEq I]
    (ranks : I → ℤ) (columns : I → J → ℚ) (rank : ℤ) (values : J → ℚ) :
    (∃ i, rank = ranks i ∧ ∀ j, values j = columns i j) ↔
    ∃ choice : I → ℤ,
      (∀ i, choice i = 0 ∨ choice i = 1) ∧ (∑ i, choice i) = 1 ∧
      rank = ∑ i, ranks i * choice i ∧
      ∀ j, values j = ∑ i, columns i j * (choice i : ℚ) := by
  constructor
  · rintro ⟨i, hr, hv⟩
    refine ⟨(fun k => if k=i then 1 else 0), ?_, ?_, ?_, ?_⟩
    · intro k; by_cases h : k=i <;> simp [h]
    · simp
    · simpa using hr
    · intro j; simpa using hv j
  · rintro ⟨choice, hb, ht, hr, hv⟩
    obtain ⟨i, hi, hz⟩ := one_chart_selected choice hb ht
    refine ⟨i, ?_, ?_⟩
    · rw [hr, Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ h; simp [hz j h]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    · intro j
      rw [hv j, Finset.sum_eq_single i]
      · simp [hi]
      · intro k _ h; simp [hz k h]
      · intro h; exact False.elim (h (Finset.mem_univ i))

/-- Distinct native carrier ranks make a selector bank a FUNCTION of the shared original. -/
theorem shared_finite_choice_unique {I : Type*} [Fintype I] [DecidableEq I]
    (ranks : I → ℤ) (distinct : Function.Injective ranks) (rank : ℤ)
    (first second : I → ℤ)
    (fb : ∀ i, first i = 0 ∨ first i = 1) (ft : ∑ i, first i = 1)
    (fr : rank = ∑ i, ranks i * first i)
    (sb : ∀ i, second i = 0 ∨ second i = 1) (st : ∑ i, second i = 1)
    (sr : rank = ∑ i, ranks i * second i) : first = second := by
  obtain ⟨i, hi, hz⟩ := one_chart_selected first fb ft
  obtain ⟨j, hj, jz⟩ := one_chart_selected second sb st
  have ri : rank = ranks i := by
    rw [fr, Finset.sum_eq_single i]
    · simp [hi]
    · intro k _ h; simp [hz k h]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  have rj : rank = ranks j := by
    rw [sr, Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ h; simp [jz k h]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  have same : i = j := distinct (ri.symm.trans rj)
  subst j
  funext k
  by_cases h : k = i
  · subst k; exact hi.trans hj.symm
  · exact (hz k h).trans (jz k h).symm

/-- No radius-r local supplier can see both original columns until their supports meet. -/
theorem separated_footprints (d r s : ℕ) (gap : 2*r < d) :
    ¬ (s ≤ r ∧ d ≤ s+r) := by omega

/-- The second block starts from the actual partial sum reached by the first. -/
theorem append_partial (R : ℝ → ℝ) (a : ℝ) (xs ys : List ℝ) :
    roundedSum R a (xs++ys) = roundedSum R (roundedSum R a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simpa [roundedSum] using ih (R (a+x))

theorem same_inlet_pair {T W O : Type*} (plus minus : T → W)
    (consumer : W × W → O) {s t : T} (hp : plus s=plus t) (hm : minus s=minus t) :
    consumer (plus s, minus s) = consumer (plus t, minus t) :=
  prefix_preserves_determinacy consumer (Prod.ext hp hm)

/-- A finite sign certificate transports across an entire real original atom
when both stored operands agree with its representative. -/
theorem atom_guard {T W I : Type*} (domain : Set T) (cell : I → Set T)
    (rep : I → T) (plus minus : T → W) (test : W × W → ℝ) (on : I → Prop)
    (cover : ∀ t∈domain, ∃ i, t∈cell i)
    (same : ∀ i t, t∈cell i → plus t=plus (rep i) ∧ minus t=minus (rep i))
    (price : ∀ i, on i ↔ 0 < test (plus (rep i),minus (rep i))) :
    ∀ t∈domain, ∃ i, t∈cell i ∧ (on i ↔ 0 < test (plus t,minus t)) := by
  intro t ht
  obtain ⟨i,hi⟩ := cover t ht
  obtain ⟨hp,hm⟩ := same i t hi
  exact ⟨i,hi,by rw [same_inlet_pair plus minus test hp hm]; exact price i⟩

/-- A fixed nearest-grid increment costs only the term's own variation,
regardless of the partial sum's variation. -/
theorem translated_contact (R : ℝ → ℝ) (s t p q v : ℝ)
    (hs : R (s+p)=s+v) (ht : R (t+q)=t+v) :
    (R (s+p)-(s+p))-(R (t+q)-(t+q))=q-p := by rw [hs,ht];ring

theorem strict_cell_increment (R : ℝ → ℝ) (s p v g : ℝ)
    (nearest : ∀ x, s+v-g/2<x → x<s+v+g/2 → R x=s+v)
    (lo : v-g/2<p) (hi : p<v+g/2) : R (s+p)=s+v :=
  nearest _ (by linarith) (by linarith)

/-- Bind the owned strict-cell increment using the native output grid and the actual prefix's alignment. -/
theorem aligned_grid_increment (h s p y v : ℝ) (a b c : ℤ)
    (hh : 0<h) (hs : s=h*a) (hy : y=h*b) (hv : v=h*c)
    (store : |y-(s+p)|≤h/2) (cell : |p-v|<h/2) : y=s+v := by
  have hd : y-s-v=h*((b-a-c : ℤ) : ℝ) := by
    rw [hs,hy,hv]
    push_cast
    ring
  have he : |y-s-v|<h := by
    have ht := abs_add_le (y-(s+p)) (p-v)
    have hr : (y-(s+p))+(p-v)=y-s-v := by ring
    rw [hr] at ht
    linarith
  rw [hd,abs_mul,abs_of_pos hh] at he
  have bound : |((b-a-c : ℤ) : ℝ)|<1 := by nlinarith
  have bounds := abs_lt.mp bound
  have lo : (-1:ℤ)<b-a-c := by exact_mod_cast bounds.1
  have hi : b-a-c<(1:ℤ) := by exact_mod_cast bounds.2
  have hz : b-a-c=0 := by omega
  rw [hz,Int.cast_zero,mul_zero] at hd
  linarith

/-- A half-cell retains the incoming prefix's parity. The native tie premise
is not supplied by a round-to-nearest rule with a different tie convention. -/
theorem aligned_half_increment (h s p y : ℝ) (a b c : ℤ)
    (hh : 0<h) (hs : s=h*a) (hy : y=h*b)
    (hp : p=h*((c : ℝ)+1/2)) (store : |y-(s+p)|≤h/2)
    (even : b%2=0) : y=s+h*((c+(a+c)%2 : ℤ) : ℝ) := by
  have hd : y-(s+p)=h*(((b-a-c : ℤ) : ℝ)-1/2) := by
    rw [hs,hy,hp]
    push_cast
    ring
  rw [hd,abs_mul,abs_of_pos hh] at store
  have bound : |((b-a-c : ℤ) : ℝ)-1/2|≤1/2 := by nlinarith
  have bounds := abs_le.mp bound
  have loR : (0:ℝ)≤((b-a-c : ℤ) : ℝ) := by linarith
  have hiR : ((b-a-c : ℤ) : ℝ)≤1 := by linarith
  have lo : (0:ℤ)≤b-a-c := by exact_mod_cast loR
  have hi : b-a-c≤(1:ℤ) := by exact_mod_cast hiR
  have hb : b=a+c+(a+c)%2 := by omega
  rw [hy,hs,hb]
  push_cast
  ring

/-- The whole variable-increment rule. The product's source assignment and
the actual prefix are retained; this is not a free parity/argument pair. -/
theorem aligned_variable_increment (h s p y r : ℝ) (a b c : ℤ)
    (hh : 0<h) (hs : s=h*a) (hy : y=h*b)
    (hp : p=h*((c : ℝ)+r)) (hr : 0≤r ∧ r<1)
    (store : |y-(s+p)|≤h/2) (tie : r=1/2 → b%2=0) :
    y=s+h*((c+(if r<1/2 then 0 else if 1/2<r then 1 else (a+c)%2) : ℤ) : ℝ) := by
  by_cases low : r<1/2
  · simp only [low,if_true,Int.add_zero]
    apply aligned_grid_increment h s p y (h*c) a b c hh hs hy rfl store
    rw [hp]
    have he : h*((c : ℝ)+r)-h*c=h*r := by ring
    rw [he,abs_mul,abs_of_pos hh,abs_of_nonneg hr.1]
    nlinarith
  · by_cases high : 1/2<r
    · simp only [low,high,if_false,if_true]
      apply aligned_grid_increment h s p y (h*((c+1 : ℤ) : ℝ)) a b (c+1) hh hs hy rfl store
      rw [hp]
      have he : h*((c : ℝ)+r)-h*((c+1 : ℤ) : ℝ)=h*(r-1) := by push_cast;ring
      rw [he,abs_mul,abs_of_pos hh,abs_of_neg (by linarith : r-1<0)]
      nlinarith
    · have half : r=1/2 := by linarith
      simp only [low,high,if_false]
      exact aligned_half_increment h s p y a b c hh hs hy (by simpa [half] using hp) store (tie half)

/-- Opposite strict increments share their actual prefix. Their two native
contacts cancel in the complete paired read, without fixing the prefix word. -/
theorem aligned_opposite_strict (h s p plus minus v : ℝ) (a b d c : ℤ)
    (hh : 0<h) (hs : s=h*a) (hplus : plus=h*b) (hminus : minus=h*d)
    (hv : v=h*c) (plus_store : |plus-(s+p)|≤h/2)
    (minus_store : |minus-(s-p)|≤h/2) (cell : |p-v|<h/2) :
    plus+minus=2*s := by
  have hp := aligned_grid_increment h s p plus v a b c hh hs hplus hv plus_store cell
  have hm := aligned_grid_increment h s (-p) minus (-v) a d (-c) hh hs hminus
    (by rw [hv];push_cast;ring) (by simpa only [sub_eq_add_neg] using minus_store)
    (by simpa only [neg_sub_neg,abs_sub_comm] using cell)
  rw [hp,hm]
  ring

/-- At opposite half cells it is the SAME prefix parity that cancels. Allowing
two independent adverse parities would lose this exact collective identity. -/
theorem aligned_opposite_half (h s p plus minus : ℝ) (a b d c : ℤ)
    (hh : 0<h) (hs : s=h*a) (hplus : plus=h*b) (hminus : minus=h*d)
    (hp : p=h*((c : ℝ)+1/2)) (plus_store : |plus-(s+p)|≤h/2)
    (minus_store : |minus-(s-p)|≤h/2) (plus_even : b%2=0) (minus_even : d%2=0) :
    plus+minus=2*s := by
  have np : -p=h*(((-c-1 : ℤ) : ℝ)+1/2) := by rw [hp];push_cast;ring
  have hl := aligned_half_increment h s p plus a b c hh hs hplus hp plus_store plus_even
  have hr := aligned_half_increment h s (-p) minus a d (-c-1) hh hs hminus np
    (by simpa only [sub_eq_add_neg] using minus_store) minus_even
  have hz : (c+(a+c)%2)+((-c-1)+(a+(-c-1))%2)=0 := by omega
  have hzR : ((c+(a+c)%2 : ℤ) : ℝ)+(((-c-1)+(a+(-c-1))%2 : ℤ) : ℝ)=0 := by
    exact_mod_cast hz
  rw [hl,hr]
  calc
    _ = 2*s+h*(((c+(a+c)%2 : ℤ) : ℝ)+(((-c-1)+(a+(-c-1))%2 : ℤ) : ℝ)) := by ring
    _ = 2*s := by rw [hzR];ring

/-- An integral stored product on the output grid makes this addition exact.
The product's own rounding contact is not removed. -/
theorem aligned_integral_increment (h s p y : ℝ) (a b c : ℤ)
    (hh : 0<h) (hs : s=h*a) (hy : y=h*b) (hp : p=h*c)
    (store : |y-(s+p)|≤h/2) : y=s+p :=
  aligned_grid_increment h s p y p a b c hh hs hy hp store (by simp; linarith)

end VerificationKernel.Mechanics.Recovered.NativeSwitchPartition
end

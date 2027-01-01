import VerificationKernel.Kernel.Consumer.DirectResidual
import VerificationKernel.Kernel.Consumer.FiniteTransport
import VerificationKernel.Kernel.Consumer.OriginalSupport
import VerificationKernel.Kernel.Discovery.Observation
import VerificationKernel.Kernel.Numerics.NativeAlgebra
import VerificationKernel.Kernel.Numerics.PolynomialKnot
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Terminal Read

Read the terminal source defect and retain the conditions for the competing outputs.
-/

section

/-! TH: complete native heads on a common terminal-state carrier. The knot
cover is conditional on the supplied source pieces, not source reachability. -/
namespace VerificationKernel.Mechanics.Recovered.TerminalHeadCover
open Finset

/-- An incoming contact changes the later normalization's error production. -/
theorem normalization_contact (xi U mu eC eN E alpha beta : ℝ)
    (hC : |eC|≤E) (ha : 0≤alpha)
    (hN : |eN|≤alpha*|U+eC-mu|+beta) :
    |xi*eC+eN|≤(|xi|+alpha)*E+alpha*|U-mu|+beta := by
  have tri : |U+eC-mu|≤|U-mu|+|eC| := by
    convert abs_add_le (U-mu) eC using 1 <;> congr 1 <;> ring
  have hn := mul_le_mul_of_nonneg_left tri ha
  have hc := mul_le_mul_of_nonneg_left hC (add_nonneg (abs_nonneg xi) ha)
  have all := abs_add_le (xi*eC) eN
  rw [abs_mul] at all
  nlinarith

/-- Complete signed projection; separate absolute prices apply only to contacts. -/
theorem projected_contacts {I : Type*} [Fintype I]
    (w y yn R : I → ℝ) (e gamma c : ℝ)
    (hg : 0≤gamma) (hR : ∀ i, |yn i-y i|≤R i)
    (he : |e|≤gamma*(∑ i, |w i| * yn i)+c) :
    |(∑ i, w i*(yn i-y i))+e| ≤
      c+gamma*(∑ i, |w i| * y i)+(1+gamma)*(∑ i, |w i| * R i) := by
  have hd : |∑ i, w i*(yn i-y i)|≤∑ i, |w i| * R i := by
    refine (joint_le_separate univ w (fun i => yn i-y i)).trans ?_
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hR i) (abs_nonneg _)
  have hpoint (i : I) : yn i≤y i+R i := by
    have h := (le_abs_self (yn i-y i)).trans (hR i)
    linarith
  have hs := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hpoint i) (abs_nonneg (w i))
  simp only [mul_add,sum_add_distrib] at hs
  have hge := mul_le_mul_of_nonneg_left hs hg
  have ht := abs_add_le (∑ i, w i*(yn i-y i)) e
  nlinarith

/-- Exact column-event update at its source root; no fitted branch constants. -/
theorem affine_event (a b delta rho u : ℝ) :
    (a-rho*delta)+(b+delta)*u=(a+b*u)+delta*(u-rho) := by ring

/-- Reuse the owned finite bracket, with a complete lower property on each
cell. In applications that property is QN's concave supported chord. -/
theorem source_knot_cover (T : Finset ℝ) (f : ℝ → ℝ) (lo hi target : ℝ)
    (cells : ∀ p q, lo≤p → p≤q → q≤hi →
      (∀ t ∈ T, ¬(p<t ∧ t<q)) →
      ∀ x, p≤x → x≤q → min (f p) (f q)≤f x)
    (ends : ∀ r ∈ knotCandidates T lo hi, target≤f r)
    (x : ℝ) (hx0 : lo≤x) (hx1 : x≤hi) : target≤f x := by
  obtain ⟨p,hp,q,hq,hlp,hpx,hxq,hqu,hfree⟩ := exists_knot_bracket T hx0 hx1
  exact (le_min (ends p hp) (ends q hq)).trans
    (cells p q hlp (hpx.trans hxq) hqu hfree x hpx hxq)

/-- A complete native-supported read has the required cell property whenever
its joined arguments and nonnegative radii have the same affine parameter. -/
theorem complete_affine_cell {I : Type*} [Fintype I]
    (l k b a0 a1 E0 E1 : I → ℝ) (c t : ℝ)
    (hk : ∀ i, 0≤k i) (hE0 : ∀ i, 0≤E0 i) (hE1 : ∀ i, 0≤E1 i)
    (ht0 : 0≤t) (ht1 : t≤1) :
    min (c+∑ i, QuadraticNativePullback.lower (l i) (k i) (b i) (a0 i) (E0 i))
      (c+∑ i, QuadraticNativePullback.lower (l i) (k i) (b i) (a1 i) (E1 i)) ≤
      c+∑ i, QuadraticNativePullback.lower (l i) (k i) (b i)
        ((1-t)*a0 i+t*a1 i) ((1-t)*E0 i+t*E1 i) := by
  apply QuadraticNativePullback.complete_safe_chord l k b a0 a1 E0 E1 _ c t _
    hk hE0 hE1
  · intro i
    exact add_nonneg (mul_nonneg (by linarith) (hE0 i)) (mul_nonneg ht0 (hE1 i))
  · exact ht0
  · exact ht1
  · intro i; exact le_refl _
  · exact min_le_left _ _
  · exact min_le_right _ _

end VerificationKernel.Mechanics.Recovered.TerminalHeadCover

end

section

/-! TD: keep the complete signed source defect and changing native price.
The remaining uniform source bound is a hypothesis, not an endpoint inference. -/
namespace VerificationKernel.Mechanics.Recovered.TerminalSourceDefect
open Finset QuadraticNativePullback

noncomputable def loss (l k A E d eta : ℝ) : ℝ :=
  k*d^2-(l-2*k*A)*d+k*(2*E*eta+eta^2)+
    (E+eta)*|l-2*k*(A+d)|-E*|l-2*k*A|

theorem supported_gap (l k b A E d eta : ℝ) :
    lower l k b A E-lower l k b (A+d) (E+eta)=loss l k A E d eta := by
  dsimp [lower,form,loss]
  ring

theorem complete_supported_gap {I : Type*} [Fintype I]
    (l k b A E d eta : I → ℝ) (c : ℝ) :
    (c+∑ i, lower (l i) (k i) (b i) (A i) (E i))-
      (c+∑ i, lower (l i) (k i) (b i) (A i+d i) (E i+eta i)) =
        ∑ i, loss (l i) (k i) (A i) (E i) (d i) (eta i) := by
  have h := sum_congr (s₁:=univ) rfl fun (i : I) _ =>
    supported_gap (l i) (k i) (b i) (A i) (E i) (d i) (eta i)
  rw [sum_sub_distrib] at h
  linarith

/-- The full source defect, not endpoint agreement, supplies the transfer. -/
theorem source_transfer {I : Type*} [Fintype I]
    (l k b A E d eta : I → ℝ) (c margin target actual : ℝ)
    (baseline : target+margin≤c+∑ i, lower (l i) (k i) (b i) (A i) (E i))
    (source : (∑ i, loss (l i) (k i) (A i) (E i) (d i) (eta i))≤margin)
    (nativeHead : (c+∑ i, lower (l i) (k i) (b i) (A i+d i) (E i+eta i))≤actual) :
    target≤actual := by
  have h := complete_supported_gap l k b A E d eta c
  linarith

end VerificationKernel.Mechanics.Recovered.TerminalSourceDefect

end

section

namespace VerificationKernel.Mechanics.Recovered.SharedProjectionTransport
noncomputable section

variable {H S T : Type*} [AddCommGroup H] [Module ℝ H]
  [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℝ T]

/-- Both branches use one realized state. The observed native residual is paid with its sign. -/
theorem native_sibling (A : H →ₗ[ℝ] S) (B : H →ₗ[ℝ] T) (K : S →ₗ[ℝ] H)
    (undo : Function.LeftInverse K A) (h : H) (s bs es : S) (t bt et : T)
    (obs : s = A h + bs + es) (partner : t = B h + bt + et) :
    t = bt + B (K (s - bs)) + et - B (K es) := by
  rw [obs, partner]
  have cancel : A h + bs + es - bs = A h + es := by abel
  rw [cancel, map_add, undo h, map_add]
  abel

/-- The ideal paired chart is precisely a graph over the admitted source image.
The premise P can carry a rectifier cone or all earlier realization constraints. -/
theorem chart_graph (A : H →ₗ[ℝ] S) (B : H →ₗ[ℝ] T) (K : S →ₗ[ℝ] H)
    (undo : Function.LeftInverse K A) (P : H → Prop) (s bs : S) (t bt : T) :
    (∃ h, P h ∧ s = A h + bs ∧ t = B h + bt) ↔
    P (K (s-bs)) ∧ A (K (s-bs)) = s-bs ∧ t = B (K (s-bs)) + bt := by
  constructor
  · rintro ⟨h, hp, rfl, rfl⟩
    simp [undo h, hp]
  · rintro ⟨hp, hs, ht⟩
    exact ⟨K (s-bs), hp, by rw [hs]; abel, ht⟩

/-- The complete native chart eliminates the hidden state but keeps its
source predicate. P must retain actual writer/contact and upstream equations;
this equivalence never declares independently supplied contacts realizable. -/
theorem native_chart_graph (A : H →ₗ[ℝ] S) (B : H →ₗ[ℝ] T) (K : S →ₗ[ℝ] H)
    (undo : Function.LeftInverse K A) (P : H → Prop)
    (s bs es : S) (t bt et : T) :
    (∃ h, P h ∧ s = A h + bs + es ∧ t = B h + bt + et) ↔
      P (K (s - bs - es)) ∧ A (K (s - bs - es)) = s - bs - es ∧
        t = B (K (s - bs - es)) + bt + et := by
  simpa only [sub_add_eq_sub_sub, add_assoc] using
    (chart_graph A B K undo P s (bs + es) t (bt + et))

/-- The decoded controller must lie on its ONE shared rectified preparation.
Keep the epigraph and the collective zero equality together. The remaining P
still carries native writers and the upstream source, never free contacts. -/
theorem native_prepared_chart_graph {I : Type*} [Fintype I]
    (A : (I → ℝ) →ₗ[ℝ] S) (B : (I → ℝ) →ₗ[ℝ] T)
    (K : S →ₗ[ℝ] (I → ℝ)) (undo : Function.LeftInverse K A)
    (P : (I → ℝ) → Prop) (z : I → ℝ) (s bs es : S) (t bt et : T) :
    (∃ h, ((∀ i, h i = max (z i) 0) ∧ P h) ∧
      s = A h + bs + es ∧ t = B h + bt + et) ↔
      let h := K (s - bs - es)
      (((∀ i, 0 ≤ h i ∧ z i ≤ h i) ∧ (∑ i, h i * (h i - z i)) = 0) ∧ P h) ∧
        A h = s - bs - es ∧ t = B h + bt + et := by
  simpa only [SourceConstraintTransport.collective_positive_graph] using
    (native_chart_graph A B K undo (fun h => (∀ i, h i = max (z i) 0) ∧ P h)
      s bs es t bt et)

/-- Recover a hidden amplitude cap from the retained sibling's own numerical observations. -/
theorem source_cap (m base coupling : ℝ) (small : coupling < 1)
    (source : m ≤ base + coupling * m) : m ≤ base / (1-coupling) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-coupling)).mpr
  nlinarith

/-- The target's ordered error and the transported observed error have distinct costs. -/
theorem partner_band (target center targetError readError targetCap readCap : ℝ)
    (source : target = center + targetError - readError)
    (h₁ : |targetError| ≤ targetCap) (h₂ : |readError| ≤ readCap) :
    center - (targetCap + readCap) ≤ target ∧ target ≤ center + (targetCap + readCap) := by
  obtain ⟨h₁a,h₁b⟩ := abs_le.mp h₁
  obtain ⟨h₂a,h₂b⟩ := abs_le.mp h₂
  constructor <;> linarith

/-- Crossing two separately realized messages can be impossible for every common source. -/
theorem excluded_cross {X O : Type*} (left : X → O) (right : X → ℝ) (seen : O)
    (lo hi foreign : ℝ) (price : ∀ x, left x = seen → lo ≤ right x ∧ right x ≤ hi)
    (outside : foreign < lo ∨ hi < foreign) :
    ¬ ∃ x, left x = seen ∧ right x = foreign := by
  rintro ⟨x,h,r⟩
  have bound := price x h
  rcases outside with h | h <;> linarith [bound.1, bound.2]

/-- Replace several internal reads by proved region transports along one original trajectory.
The last observation may jointly demand an ordered choice and an arbitrary second observable. -/
theorem along_procedure {X : Type*} (x : ℕ → X) (step : ℕ → X → X) (region : ℕ → X → Prop)
    (n : ℕ) (start : region 0 (x 0)) (actual : ∀ i < n, x (i+1) = step i (x i))
    (advance : ∀ i < n, ∀ z, region i z → region (i+1) (step i z)) :
    region n (x n) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have prev := ih (fun i h => actual i (by omega)) (fun i h => advance i (by omega))
    rw [actual n (by omega)]
    exact advance n (by omega) _ prev

end
end VerificationKernel.Mechanics.Recovered.SharedProjectionTransport

end

section

namespace VerificationKernel.Mechanics.Recovered.ControllerReturnChart
noncomputable section

/-- Every native site may have its own monotone direction. A whole channel still has
order-convex fibers. This is why two endpoint evaluations can preserve its entire stored return. -/
theorem channel_interval {α I β : Type*} [Preorder α] [PartialOrder β]
    (site : I → α → β) (directions : ∀ i, Monotone (site i) ∨ Antitone (site i))
    {lo z hi : α} (left : lo ≤ z) (right : z ≤ hi)
    (same : ∀ i, site i lo = site i hi) : ∀ i, site i z = site i lo := by
  intro i
  rcases directions i with h | h
  · exact le_antisymm ((h right).trans_eq (same i).symm) (h left)
  · exact le_antisymm (h left) ((same i).le.trans (h right))

/-- A product of conditional scalar response cells exactly fixes the complete returned field. -/
theorem whole_field_iff {C I α β : Type*} (site : C → I → α → β)
    (cell : C → Set α) (reference : C → I → β)
    (exact : ∀ c x, x ∈ cell c ↔ ∀ i, site c i x = reference c i)
    (controls : C → α) :
    (∀ c, controls c ∈ cell c) ↔ (fun c i => site c i (controls c)) = reference := by
  constructor
  · intro h
    funext c i
    exact (exact c (controls c)).mp (h c) i
  · intro h c
    exact (exact c (controls c)).mpr (fun i => congrFun (congrFun h c) i)

/-- Original-row rescue and a certified omission can coexist within one update. -/
theorem gated_replacement {C I α β : Type*} (source candidate : C → α) (read : C → Prop)
    [DecidablePred read] (site : C → I → α → β)
    (can_omit : ∀ c, ¬read c → ∀ i, site c i (candidate c) = site c i (source c)) :
    (fun c i => site c i (if read c then source c else candidate c)) =
    (fun c i => site c i (source c)) := by
  funext c i
  by_cases h : read c
  · simp [h]
  · simpa [h] using can_omit c h i

/-- The later controller observes the previously reconstructed state. No independent
choice of four separately attainable arrivals is part of this induction. -/
theorem coupled_tapes {S : Type*} (source recovered : ℕ → S)
    (originalStep replacement : ℕ → S → S) (n : ℕ) (start : source 0 = recovered 0)
    (src : ∀ i < n, source (i+1) = originalStep i (source i))
    (run : ∀ i < n, recovered (i+1) = replacement i (recovered i))
    (localEq : ∀ i < n, replacement i (source i) = originalStep i (source i)) :
    ∀ i ≤ n, source i = recovered i := by
  intro i hi
  induction i with
  | zero => exact start
  | succ i ih =>
    have h : i < n := by omega
    rw [src i h, run i h, ← ih (by omega), localEq i h]

/-- A proposed controller profile is checked on its own causally returned states.
The conclusion retains the actual profile as well as the complete trajectory:
equal returned states alone need not identify the controls that produced them.
Take S to include every carried native/state/refusal observation required by the
enclosing procedure. Source and candidate step equations are substantive premises. -/
theorem profile_realization_iff {S H : Type*} (source candidate : ℕ → S)
    (prepare : ℕ → S → H) (update : ℕ → S → H → S) (profile : ℕ → H)
    (n : ℕ) (start : source 0 = candidate 0)
    (src : ∀ i < n, source (i+1) = update i (source i) (prepare i (source i)))
    (run : ∀ i < n, candidate (i+1) = update i (candidate i) (profile i)) :
    (∀ i < n, prepare i (candidate i) = profile i) ↔
      (∀ i ≤ n, source i = candidate i) ∧
      (∀ i < n, prepare i (source i) = profile i) := by
  constructor
  · intro guards
    have same := coupled_tapes candidate source
      (fun i x => update i x (profile i))
      (fun i x => update i x (prepare i x)) n start.symm run src
      (fun i hi => by rw [guards i hi])
    refine ⟨fun i hi => (same i hi).symm, ?_⟩
    intro i hi
    rw [← same i (by omega)]
    exact guards i hi
  · rintro ⟨same, guards⟩ i hi
    rw [← same i (by omega)]
    exact guards i hi

end
end VerificationKernel.Mechanics.Recovered.ControllerReturnChart

end

section

/-! A complete three-eligible-score consumer on one source. The extreme points
are attained in the margin enclosure. Source attainment is a separate premise. -/
namespace VerificationKernel.Mechanics.Recovered.ThreeScoreFiber
noncomputable section

/-- The ordered first winner among the three stored eligible scores. -/
def pick (a b c : ℝ) : Fin 3 :=
  if b ≤ a ∧ c ≤ a then 0 else if a < b ∧ c ≤ b then 1 else 2

theorem anchored_pick (a b c : ℝ) :
    pick a b c = pick 0 (-(a-b)) (-(a-c)) := by
  have h₁ : b ≤ a ↔ -(a-b) ≤ 0 := by constructor <;> intro h <;> linarith
  have h₂ : c ≤ a ↔ -(a-c) ≤ 0 := by constructor <;> intro h <;> linarith
  have h₃ : a < b ↔ 0 < -(a-b) := by constructor <;> intro h <;> linarith
  have h₄ : c ≤ b ↔ -(a-c) ≤ -(a-b) := by constructor <;> intro h <;> linarith
  simp only [pick, h₁, h₂, h₃, h₄]

/-- A pre-store real difference at any common winning index is recovered from
two exact anchored margins. Post-subtraction stores stay inside the observer. -/
theorem relative_operands {I : Type*} (score : I → ℝ) (anchor winner rival : I) :
    (score anchor - score winner) - (score anchor - score rival) =
      score rival - score winner := by ring

theorem same_consumer {I Y : Type*} (s t : I → ℝ) (a w : I)
    (h : ∀ i, s a - s i = t a - t i) (consume : (I → ℝ) → Y) :
    consume (fun i => s i - s w) = consume (fun i => t i - t w) := by
  congr 1
  funext i
  rw [← relative_operands s a w i, ← relative_operands t a w i, h w, h i]

structure Bands where
  xl : ℝ
  xh : ℝ
  yl : ℝ
  yh : ℝ
  dl : ℝ
  dh : ℝ

def Admits (b : Bands) (x y : ℝ) : Prop :=
  b.xl ≤ x ∧ x ≤ b.xh ∧ b.yl ≤ y ∧ y ≤ b.yh ∧ b.dl ≤ y-x ∧ y-x ≤ b.dh

def lowX (b : Bands) := max b.xl (b.yl-b.dh)
def lowY (b : Bands) := max b.yl (b.xl+b.dl)
def highX (b : Bands) := min b.xh (b.yh-b.dl)
def highY (b : Bands) := min b.yh (b.xh+b.dh)

theorem coordinate_bounds {b : Bands} {x y : ℝ} (h : Admits b x y) :
    lowX b ≤ x ∧ lowY b ≤ y ∧ x ≤ highX b ∧ y ≤ highY b := by
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  simp only [lowX, lowY, highX, highY, max_le_iff, le_min_iff]
  exact ⟨⟨h₁,by linarith⟩,⟨h₃,by linarith⟩,⟨h₂,by linarith⟩,⟨h₄,by linarith⟩⟩

theorem extreme_points {b : Bands} {x y : ℝ} (h : Admits b x y) :
    Admits b (lowX b) (lowY b) ∧ Admits b (highX b) (highY b) := by
  obtain ⟨lx,ly,hx,hy⟩ := coordinate_bounds h
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  have hd : b.dl ≤ b.dh := le_trans h₅ h₆
  have ld : b.dl ≤ lowY b-lowX b := by
    have a := le_max_right b.yl (b.xl+b.dl)
    have c := le_max_left b.yl (b.xl+b.dl)
    unfold lowX lowY
    rcases le_total b.xl (b.yl-b.dh) with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have lu : lowY b-lowX b ≤ b.dh := by
    have a := le_max_right b.xl (b.yl-b.dh)
    have c := le_max_left b.xl (b.yl-b.dh)
    unfold lowX lowY
    rcases le_total b.yl (b.xl+b.dl) with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have ud : b.dl ≤ highY b-highX b := by
    have a := min_le_right b.xh (b.yh-b.dl)
    have c := min_le_left b.xh (b.yh-b.dl)
    unfold highX highY
    rcases le_total b.yh (b.xh+b.dh) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have uu : highY b-highX b ≤ b.dh := by
    have a := min_le_right b.yh (b.xh+b.dh)
    have c := min_le_left b.yh (b.xh+b.dh)
    unfold highX highY
    rcases le_total b.xh (b.yh-b.dl) with h|h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  exact ⟨⟨le_max_left _ _,lx.trans h₂,le_max_left _ _,ly.trans h₄,ld,lu⟩,
         ⟨h₁.trans hx,min_le_left _ _,h₃.trans hy,min_le_left _ _,ud,uu⟩⟩

/-- Any isotone read has sharp extremes on this relaxation. -/
theorem monotone_envelope {b : Bands} (f : ℝ → ℝ → ℝ)
    (mono : ∀ x y u v, x≤u → y≤v → f x y ≤ f u v)
    {x y : ℝ} (h : Admits b x y) :
    f (lowX b) (lowY b) ≤ f x y ∧ f x y ≤ f (highX b) (highY b) := by
  obtain ⟨lx,ly,hx,hy⟩ := coordinate_bounds h
  exact ⟨mono _ _ _ _ lx ly, mono _ _ _ _ hx hy⟩

def probability (temp x y : ℝ) : ℝ := 1 / (1 + Real.exp (-x/temp) + Real.exp (-y/temp))

theorem probability_mono {temp x y u v : ℝ} (ht : 0 < temp) (hx : x ≤ u) (hy : y ≤ v) :
    probability temp x y ≤ probability temp u v := by
  have a := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx) ht.le)
  have b := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hy) ht.le)
  unfold probability
  apply one_div_le_one_div_of_le
  · positivity
  · linarith

end
end VerificationKernel.Mechanics.Recovered.ThreeScoreFiber

end

section

/-! Three positive weights, a common denominator, and its two compensated
addition contacts. Source admission supplies the binades and actual stores. -/
namespace VerificationKernel.Mechanics.Recovered.ThreeWeightPolicy

/-- Nearest even on a grid of spacing two, in the input lattice units. -/
def even2 (n : ℤ) : ℤ :=
  4 * (n / 4) + (if n % 4 ≤ 1 then 0 else if n % 4 = 2 then 2 else 4)

/-- Nearest even on a grid of spacing four in the same units. -/
def even4 (n : ℤ) : ℤ :=
  8 * (n / 8) + (if n % 8 ≤ 2 then 0 else if n % 8 ≤ 5 then 4 else 8)

theorem first_contact (n : ℤ) : -1 ≤ n - even2 n ∧ n - even2 n ≤ 1 := by
  unfold even2
  split_ifs <;> omega

theorem second_contact (n : ℤ) : -2 ≤ n - even4 n ∧ n - even4 n ≤ 2 := by
  unfold even4
  split_ifs <;> omega

/-- The native low word needs only seven integer values over both additions. -/
theorem low_word (x y : ℤ) :
    -3 ≤ ((x-even2 x) + ((even2 x+y)-even4 (even2 x+y))) ∧
    ((x-even2 x) + ((even2 x+y)-even4 (even2 x+y))) ≤ 3 := by
  have h := first_contact x
  have k := second_contact (even2 x+y)
  omega

/-- If the ordered residual and its sum are exactly representable, the high
word and the two recovered residuals reconstruct the original pre-round sum. -/
theorem compensated_total (x y : ℤ) :
    even4 (even4 (even2 x+y) + ((x-even2 x) + ((even2 x+y)-even4 (even2 x+y)))) =
      even4 (x+y) := by
  congr 1
  ring

/-- Losing mass in a shared divisor changes the winner probability jointly. -/
theorem winner_mixed (z a b : ℝ) (hz : 0 < z) (ha : 0 < z+a)
    (hb : 0 < z+b) (hab : 0 < z+a+b) :
    1/(z+a+b) - 1/(z+a) - 1/(z+b) + 1/z =
      a*b*(2*z+a+b)/(z*(z+a)*(z+b)*(z+a+b)) := by
  field_simp [ne_of_gt hz, ne_of_gt ha, ne_of_gt hb, ne_of_gt hab]
  ring

/-- A rival's own error also occurs in the denominator. -/
theorem rival_contact (z m a b f g : ℝ) (hz : z ≠ 0) (hd : z+(a+b+f) ≠ 0) :
    (m+a)/(z+(a+b+f)) + g - m/z =
      ((1 - m/z)*a - (m/z)*b - (m/z)*f)/(z+(a+b+f)) + g := by
  have h := VerificationKernel.Mechanics.Recovered.query_split z m (a+b+f) a hz hd
  calc
    _ = ((m+a)/(z+(a+b+f)) - m/z) + g := by ring
    _ = _ := by rw [h]; ring

/-- Two equally bounded rival weight contacts cost one full weight error in
the numerator of the normalized rival, since the coefficients sum to one. -/
theorem rival_weight_budget {p a b e : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : |a| ≤ e) (hb : |b| ≤ e) : |(1-p)*a-p*b| ≤ e := by
  calc
    _ ≤ |(1-p)*a| + |p*b| := abs_sub _ _
    _ = (1-p)*|a| + p*|b| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp'), abs_of_nonneg hp]
    _ ≤ (1-p)*e + p*e := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp'))
                                      (mul_le_mul_of_nonneg_left hb hp)
    _ = e := by ring

/-- A lower derivative bound proved directly by tilting the same input. -/
theorem exp_gap {x y L : ℝ} (hxy : x ≤ y) (hL : L ≤ Real.exp x) :
    L*(y-x) ≤ Real.exp y - Real.exp x := by
  have hl := mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hxy)
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  have he : Real.exp x * Real.exp (y-x) = Real.exp y := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hh
  linarith

/-- The common stored divisor applies to both rivals; final stores alone
consume the two division-error allowances after the positive mass gap. -/
theorem normalized_gap {a b d u v δ ε : ℝ} (hd : 0 < d)
    (hg : δ ≤ b-a) (hu : |u| ≤ ε) (hv : |v| ≤ ε) :
    δ/d - 2*ε ≤ (b/d+v) - (a/d+u) := by
  have hm := div_le_div_of_nonneg_right hg hd.le
  rw [sub_div] at hm
  obtain ⟨_, h₁⟩ := abs_le.mp hu
  obtain ⟨h₂, _⟩ := abs_le.mp hv
  linarith

theorem total_probability_contact (a b f g₀ g₁ g₂ : ℝ) (hd : 1+a+b+f ≠ 0) :
    (1/(1+a+b+f)+g₀) + (a/(1+a+b+f)+g₁) + (b/(1+a+b+f)+g₂) - 1 =
      -f/(1+a+b+f) + g₀+g₁+g₂ := by
  field_simp [hd]
  ring

/-- The complete finite roster shares one stored divisor. Its sum discrepancy
and every final division contact remain; exact unit mass is not assumed. -/
theorem finite_probability_contact {I : Type*} (roster : Finset I)
    (weight contact : I → ℝ) (mass residual : ℝ) (nonzero : mass ≠ 0)
    (shared : mass = (∑ i ∈ roster, weight i) + residual) :
    (∑ i ∈ roster, (weight i / mass + contact i)) - 1 =
      -residual / mass + ∑ i ∈ roster, contact i := by
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  have h : (∑ i ∈ roster, weight i) = mass - residual := by linarith
  rw [h]
  field_simp
  ring

/-- RC-Q3 with the two actual division contacts; every member uses the SAME
mass change. Native exponential and summation laws are separate premises. -/
theorem finite_probability_transport (w₀ w₁ z₀ z₁ e₀ e₁ : ℝ)
    (h₀ : z₀ ≠ 0) (h₁ : z₁ ≠ 0) :
    (w₁ / z₁ + e₁) - (w₀ / z₀ + e₀) =
      ((w₁ - w₀) - (w₀ / z₀) * (z₁ - z₀)) / z₁ + (e₁ - e₀) := by
  have hz : z₀ + (z₁ - z₀) = z₁ := by ring
  have hw : w₀ + (w₁ - w₀) = w₁ := by ring
  have h := VerificationKernel.Mechanics.Recovered.query_split z₀ w₀ (z₁-z₀) (w₁-w₀) h₀ (by rwa [hz])
  rw [hz, hw] at h
  calc
    _ = (w₁ / z₁ - w₀ / z₀) + (e₁ - e₀) := by ring
    _ = _ := by rw [h]

end VerificationKernel.Mechanics.Recovered.ThreeWeightPolicy

end

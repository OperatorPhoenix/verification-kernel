import VerificationKernel.Kernel.Decisions.NativeMargins
import VerificationKernel.Kernel.Decisions.RequiredState
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
# Selected Transition

Pull back decision regions along actual selected transitions and preserve observations by induction through the relevant histories.
-/

section

/-! Explicit mutually dependent component laws assemble on the realized source image.
The existing lockstep theorem supplies finite futures; no source representative is
chosen to execute the constructed transition. -/

namespace VerificationKernel.Mechanics.Recovered.JointClosure

variable {X ι E O P : Type*} {Q : ι → Type*}

def joint (q : ∀ i, X → Q i) (x : X) : ∀ i, Q i := fun i => q i x

def program (U : ∀ i, (∀ j, Q j) → E → Q i)
    (out : (∀ i, Q i) → E → O) (obs : (∀ i, Q i) → P) :
    Transducer (∀ i, Q i) E O P where
  step z e i := U i z e
  out := out
  obs := obs

/-- Component laws may consume the entire joint current state. -/
theorem joint_step (C : Transducer X E O P) (I : X → Prop) (q : ∀ i, X → Q i)
    (U : ∀ i, (∀ j, Q j) → E → Q i)
    (hstep : ∀ x e, I x → ∀ i, q i (C.step x e) = U i (joint q x) e)
    (x : X) (e : E) (hx : I x) :
    joint q (C.step x e) = fun i => U i (joint q x) e :=
  funext (hstep x e hx)

/-- The same joint state law holds after every finite word. -/
theorem joint_run (C : Transducer X E O P) (I : X → Prop) (q : ∀ i, X → Q i)
    (U : ∀ i, (∀ j, Q j) → E → Q i)
    (out : (∀ i, Q i) → E → O) (obs : (∀ i, Q i) → P)
    (hinv : ∀ x e, I x → I (C.step x e))
    (hstep : ∀ x e, I x → ∀ i, q i (C.step x e) = U i (joint q x) e)
    (x : X) (w : List E) (hx : I x) :
    joint q (C.run x w) = (program U out obs).run (joint q x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
      rw [Transducer.run_cons, Transducer.run_cons, ih _ (hinv x e hx)]
      rw [joint_step C I q U hstep x e hx]
      rfl

theorem joint_fullTrace (C : Transducer X E O P) (I : X → Prop) (q : ∀ i, X → Q i)
    (U : ∀ i, (∀ j, Q j) → E → Q i)
    (out : (∀ i, Q i) → E → O) (obs : (∀ i, Q i) → P)
    (hinv : ∀ x e, I x → I (C.step x e))
    (hstep : ∀ x e, I x → ∀ i, q i (C.step x e) = U i (joint q x) e)
    (hout : ∀ x e, I x → C.out x e = out (joint q x) e)
    (hobs : ∀ x, I x → C.obs x = obs (joint q x))
    (x : X) (w : List E) (hx : I x) :
    C.fullTrace x w = (program U out obs).fullTrace (joint q x) w := by
  have h := lockstep_trace C (program U out obs) I (joint q) id id id
    hinv (joint_step C I q U hstep) hout hobs x w hx
  have ht : C.trace x w = (program U out obs).trace (joint q x) w := by simpa using h
  exact Prod.ext (hobs x hx) ht

/-- The image is joint, with one common admitted source witness. -/
def Realized (I : X → Prop) (q : ∀ i, X → Q i) (z : ∀ i, Q i) : Prop :=
  ∃ x, I x ∧ joint q x = z

def RealizedState (I : X → Prop) (q : ∀ i, X → Q i) :=
  {z : ∀ i, Q i // Realized I q z}

def lift (I : X → Prop) (q : ∀ i, X → Q i) (x : X) (hx : I x) : RealizedState I q :=
  ⟨joint q x, x, hx, rfl⟩

theorem realized_closed (C : Transducer X E O P) (I : X → Prop) (q : ∀ i, X → Q i)
    (U : ∀ i, (∀ j, Q j) → E → Q i)
    (hinv : ∀ x e, I x → I (C.step x e))
    (hstep : ∀ x e, I x → ∀ i, q i (C.step x e) = U i (joint q x) e)
    (z : ∀ i, Q i) (hz : Realized I q z) (e : E) :
    Realized I q (fun i => U i z e) := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨C.step x e, hinv x e hx, joint_step C I q U hstep x e hx⟩

/-- Runtime fields are supplied functions on z; witness reasoning appears only in proofs. -/
def realizedProgram (C : Transducer X E O P) (I : X → Prop) (q : ∀ i, X → Q i)
    (U : ∀ i, (∀ j, Q j) → E → Q i)
    (out : (∀ i, Q i) → E → O) (obs : (∀ i, Q i) → P)
    (hinv : ∀ x e, I x → I (C.step x e))
    (hstep : ∀ x e, I x → ∀ i, q i (C.step x e) = U i (joint q x) e) :
    Transducer (RealizedState I q) E O P where
  step z e := ⟨fun i => U i z.val e, realized_closed C I q U hinv hstep z.val z.property e⟩
  out z e := out z.val e
  obs z := obs z.val

theorem realized_projection_step (C : Transducer X E O P) (I : X → Prop)
    (q : ∀ i, X → Q i) (U : ∀ i, (∀ j, Q j) → E → Q i)
    (out : (∀ i, Q i) → E → O) (obs : (∀ i, Q i) → P)
    (hinv : ∀ x e, I x → I (C.step x e))
    (hstep : ∀ x e, I x → ∀ i, q i (C.step x e) = U i (joint q x) e)
    (z : RealizedState I q) (e : E) :
    ((realizedProgram C I q U out obs hinv hstep).step z e).val =
      (program U out obs).step z.val e := rfl

theorem realized_projection_trace (C : Transducer X E O P) (I : X → Prop)
    (q : ∀ i, X → Q i) (U : ∀ i, (∀ j, Q j) → E → Q i)
    (out : (∀ i, Q i) → E → O) (obs : (∀ i, Q i) → P)
    (hinv : ∀ x e, I x → I (C.step x e))
    (hstep : ∀ x e, I x → ∀ i, q i (C.step x e) = U i (joint q x) e)
    (z : RealizedState I q) (w : List E) :
    (realizedProgram C I q U out obs hinv hstep).fullTrace z w =
      (program U out obs).fullTrace z.val w :=
  DecidingComposition.projection_fullTrace _ _ Subtype.val
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) z w

theorem realized_fullTrace (C : Transducer X E O P) (I : X → Prop) (q : ∀ i, X → Q i)
    (U : ∀ i, (∀ j, Q j) → E → Q i)
    (out : (∀ i, Q i) → E → O) (obs : (∀ i, Q i) → P)
    (hinv : ∀ x e, I x → I (C.step x e))
    (hstep : ∀ x e, I x → ∀ i, q i (C.step x e) = U i (joint q x) e)
    (hout : ∀ x e, I x → C.out x e = out (joint q x) e)
    (hobs : ∀ x, I x → C.obs x = obs (joint q x))
    (x : X) (w : List E) (hx : I x) :
    C.fullTrace x w =
      (realizedProgram C I q U out obs hinv hstep).fullTrace (lift I q x hx) w := by
  rw [realized_projection_trace]
  exact joint_fullTrace C I q U out obs hinv hstep hout hobs x w hx

/-- No current or emitted observation can distinguish equal joint states at any finite horizon. -/
theorem joint_fiber_future (C : Transducer X E O P) (I : X → Prop) (q : ∀ i, X → Q i)
    (U : ∀ i, (∀ j, Q j) → E → Q i)
    (out : (∀ i, Q i) → E → O) (obs : (∀ i, Q i) → P)
    (hinv : ∀ x e, I x → I (C.step x e))
    (hstep : ∀ x e, I x → ∀ i, q i (C.step x e) = U i (joint q x) e)
    (hout : ∀ x e, I x → C.out x e = out (joint q x) e)
    (hobs : ∀ x, I x → C.obs x = obs (joint q x))
    (x y : X) (hx : I x) (hy : I y) (hq : joint q x = joint q y) (w : List E) :
    C.fullTrace x w = C.fullTrace y w := by
  rw [joint_fullTrace C I q U out obs hinv hstep hout hobs x w hx,
    joint_fullTrace C I q U out obs hinv hstep hout hobs y w hy, hq]

end VerificationKernel.Mechanics.Recovered.JointClosure

end

section

/-! A selector on preserved observations closes the owned event simulation.
Selected events themselves remain in the protected trace. -/

namespace VerificationKernel.Mechanics.Recovered.SelectedContinuation
variable {X Q E O P : Type*}

def closeLoop (C : Transducer X E O P) (policy : P → E) : Transducer X Unit (E × O) P where
  step x _ := C.step x (policy (C.obs x))
  out x _ := (policy (C.obs x), C.out x (policy (C.obs x)))
  obs := C.obs

theorem selected_step (C : Transducer X E O P) (R : Transducer Q E O P)
    (I : X → Prop) (q : X → Q) (policy : P → E)
    (hstep : ∀ x e, I x → q (C.step x e) = R.step (q x) e)
    (hobs : ∀ x, I x → C.obs x = R.obs (q x)) (x : X) (e : Unit) (hx : I x) :
    q ((closeLoop C policy).step x e) = (closeLoop R policy).step (q x) e := by
  change q (C.step x (policy (C.obs x))) = R.step (q x) (policy (R.obs (q x)))
  rw [hstep x _ hx, hobs x hx]

theorem selected_output (C : Transducer X E O P) (R : Transducer Q E O P)
    (I : X → Prop) (q : X → Q) (policy : P → E)
    (hout : ∀ x e, I x → C.out x e = R.out (q x) e)
    (hobs : ∀ x, I x → C.obs x = R.obs (q x)) (x : X) (e : Unit) (hx : I x) :
    (closeLoop C policy).out x e = (closeLoop R policy).out (q x) e := by
  change (policy (C.obs x), C.out x (policy (C.obs x))) =
    (policy (R.obs (q x)), R.out (q x) (policy (R.obs (q x))))
  rw [hout x _ hx, hobs x hx]

theorem selected_run (C : Transducer X E O P) (R : Transducer Q E O P)
    (I : X → Prop) (q : X → Q) (policy : P → E)
    (hinv : ∀ x e, I x → I (C.step x e))
    (hstep : ∀ x e, I x → q (C.step x e) = R.step (q x) e)
    (hobs : ∀ x, I x → C.obs x = R.obs (q x)) (x : X) (w : List Unit) (hx : I x) :
    q ((closeLoop C policy).run x w) = (closeLoop R policy).run (q x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
      rw [Transducer.run_cons, Transducer.run_cons,
        ih ((closeLoop C policy).step x e) (hinv x (policy (C.obs x)) hx),
        selected_step C R I q policy hstep hobs x e hx]

theorem selected_fullTrace (C : Transducer X E O P) (R : Transducer Q E O P)
    (I : X → Prop) (q : X → Q) (policy : P → E)
    (hinv : ∀ x e, I x → I (C.step x e))
    (hstep : ∀ x e, I x → q (C.step x e) = R.step (q x) e)
    (hout : ∀ x e, I x → C.out x e = R.out (q x) e)
    (hobs : ∀ x, I x → C.obs x = R.obs (q x)) (x : X) (w : List Unit) (hx : I x) :
    (closeLoop C policy).fullTrace x w = (closeLoop R policy).fullTrace (q x) w := by
  have h := lockstep_trace (closeLoop C policy) (closeLoop R policy) I q id id id
    (fun x _ hx => hinv x (policy (C.obs x)) hx)
    (selected_step C R I q policy hstep hobs)
    (selected_output C R I q policy hout hobs) hobs x w hx
  have ht : (closeLoop C policy).trace x w = (closeLoop R policy).trace (q x) w := by
    simpa using h
  exact Prod.ext (hobs x hx) ht

/-- Joint component laws apply unchanged when the next event is selected from their readout. -/
theorem joint_selected_fullTrace {ι : Type*} {V : ι → Type*}
    (C : Transducer X E O P) (I : X → Prop) (q : ∀ i, X → V i)
    (U : ∀ i, (∀ j, V j) → E → V i)
    (out : (∀ i, V i) → E → O) (obs : (∀ i, V i) → P) (policy : P → E)
    (hinv : ∀ x e, I x → I (C.step x e))
    (hstep : ∀ x e, I x → ∀ i, q i (C.step x e) = U i (JointClosure.joint q x) e)
    (hout : ∀ x e, I x → C.out x e = out (JointClosure.joint q x) e)
    (hobs : ∀ x, I x → C.obs x = obs (JointClosure.joint q x))
    (x : X) (w : List Unit) (hx : I x) :
    (closeLoop C policy).fullTrace x w =
      (closeLoop (JointClosure.program U out obs) policy).fullTrace (JointClosure.joint q x) w :=
  selected_fullTrace C _ I (JointClosure.joint q) policy hinv
    (JointClosure.joint_step C I q U hstep) hout hobs x w hx

/-- Actual selected histories remain on the same realized joint image. -/
theorem realized_selected_fullTrace {ι : Type*} {V : ι → Type*}
    (C : Transducer X E O P) (I : X → Prop) (q : ∀ i, X → V i)
    (U : ∀ i, (∀ j, V j) → E → V i)
    (out : (∀ i, V i) → E → O) (obs : (∀ i, V i) → P) (policy : P → E)
    (hinv : ∀ x e, I x → I (C.step x e))
    (hstep : ∀ x e, I x → ∀ i, q i (C.step x e) = U i (JointClosure.joint q x) e)
    (hout : ∀ x e, I x → C.out x e = out (JointClosure.joint q x) e)
    (hobs : ∀ x, I x → C.obs x = obs (JointClosure.joint q x))
    (x : X) (w : List Unit) (hx : I x) :
    (closeLoop C policy).fullTrace x w =
      (closeLoop (JointClosure.realizedProgram C I q U out obs hinv hstep) policy).fullTrace
        (JointClosure.lift I q x hx) w := by
  have hc := joint_selected_fullTrace C I q U out obs policy hinv hstep hout hobs x w hx
  have hr := selected_fullTrace (JointClosure.realizedProgram C I q U out obs hinv hstep)
    (JointClosure.program U out obs) (fun _ => True) Subtype.val policy
    (fun _ _ _ => True.intro) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (JointClosure.lift I q x hx) w True.intro
  exact hc.trans hr.symm

end VerificationKernel.Mechanics.Recovered.SelectedContinuation

end

section

/-! Invariant-relative decision and path pullback for the same realized source.
First-hit correspondence and a conditional rank theorem keep termination explicit. -/

namespace VerificationKernel.Mechanics.Recovered.DecisionPullback
variable {X Q : Type*}

/-- Restriction to I is essential: no claim is made about unsupported source states. -/
theorem region_pullback (F : X → X) (U : Q → Q) (I : Set X) (q : X → Q)
    (hinv : ∀ x ∈ I, F x ∈ I) (hstep : ∀ x ∈ I, q (F x) = U (q x))
    (A : Set Q) (n : ℕ) :
    I ∩ (F^[n]) ⁻¹' (q ⁻¹' A) = I ∩ q ⁻¹' ((U^[n]) ⁻¹' A) := by
  ext x
  change (x ∈ I ∧ q (F^[n] x) ∈ A) ↔ (x ∈ I ∧ U^[n] (q x) ∈ A)
  exact and_congr_right fun hx => by rw [iterate_image F U I q hinv hstep x hx n]

/-- Every time condition is evaluated along one orbit from the same initial state. -/
def pathRegion (F : X → X) (A : ℕ → Set X) (n : ℕ) : Set X :=
  {x | ∀ t, t ≤ n → F^[t] x ∈ A t}

theorem path_pullback (F : X → X) (U : Q → Q) (I : Set X) (q : X → Q)
    (hinv : ∀ x ∈ I, F x ∈ I) (hstep : ∀ x ∈ I, q (F x) = U (q x))
    (A : ℕ → Set Q) (n : ℕ) :
    I ∩ pathRegion F (fun t => q ⁻¹' A t) n = I ∩ q ⁻¹' pathRegion U A n := by
  ext x
  change (x ∈ I ∧ ∀ t, t ≤ n → q (F^[t] x) ∈ A t) ↔
    (x ∈ I ∧ ∀ t, t ≤ n → U^[t] (q x) ∈ A t)
  apply and_congr_right
  intro hx
  simp only [iterate_image F U I q hinv hstep x hx]

/-- Path feasibility uses one common source witness, not independent witnesses for its edges. -/
theorem path_witness_iff (F : X → X) (U : Q → Q) (I : Set X) (q : X → Q)
    (hinv : ∀ x ∈ I, F x ∈ I) (hstep : ∀ x ∈ I, q (F x) = U (q x))
    (A : ℕ → Set Q) (n : ℕ) :
    (∃ x ∈ I, x ∈ pathRegion F (fun t => q ⁻¹' A t) n) ↔
      ∃ z ∈ q '' I, z ∈ pathRegion U A n := by
  constructor
  · rintro ⟨x, hx, hp⟩
    refine ⟨q x, ⟨x, hx, rfl⟩, ?_⟩
    intro t ht
    rw [← iterate_image F U I q hinv hstep x hx t]
    exact hp t ht
  · rintro ⟨z, ⟨x, hx, rfl⟩, hp⟩
    refine ⟨x, hx, ?_⟩
    intro t ht
    change q (F^[t] x) ∈ A t
    rw [iterate_image F U I q hinv hstep x hx t]
    exact hp t ht

section Selected
variable {E O P : Type*}
open SelectedContinuation

def selectedUpdate (C : Transducer X E O P) (policy : P → E) (x : X) : X :=
  (closeLoop C policy).step x ()

theorem selected_run_eq_iterate (C : Transducer X E O P) (policy : P → E)
    (x : X) (n : ℕ) :
    (closeLoop C policy).run x (List.replicate n ()) = (selectedUpdate C policy)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, Transducer.run_cons, ih, Function.iterate_succ_apply]
      rfl

/-- The owned joint law can be supplied as hstep; complete selector inputs belong in P. -/
theorem selected_path_pullback (C : Transducer X E O P) (R : Transducer Q E O P)
    (I : Set X) (q : X → Q) (policy : P → E)
    (hinv : ∀ x e, x ∈ I → C.step x e ∈ I)
    (hstep : ∀ x e, x ∈ I → q (C.step x e) = R.step (q x) e)
    (hobs : ∀ x ∈ I, C.obs x = R.obs (q x)) (A : ℕ → Set Q) (n : ℕ) :
    I ∩ pathRegion (selectedUpdate C policy) (fun t => q ⁻¹' A t) n =
      I ∩ q ⁻¹' pathRegion (selectedUpdate R policy) A n :=
  path_pullback (selectedUpdate C policy) (selectedUpdate R policy) I q
    (fun x hx => hinv x (policy (C.obs x)) hx)
    (fun x hx => selected_step C R I q policy hstep hobs x () hx) A n

end Selected

def FirstHit (F : X → X) (H : Set X) (x : X) (n : ℕ) : Prop :=
  F^[n] x ∈ H ∧ ∀ k, k < n → F^[k] x ∉ H

theorem firstHit_iff (F : X → X) (U : Q → Q) (I : Set X) (q : X → Q)
    (hinv : ∀ x ∈ I, F x ∈ I) (hstep : ∀ x ∈ I, q (F x) = U (q x))
    (H : Set Q) (x : X) (hx : x ∈ I) (n : ℕ) :
    FirstHit F (q ⁻¹' H) x n ↔ FirstHit U H (q x) n := by
  simp only [FirstHit, Set.mem_preimage, iterate_image F U I q hinv hstep x hx]

theorem rank_firstHit (F : X → X) (I H : Set X) (ρ : X → ℕ)
    (hinv : ∀ x ∈ I, F x ∈ I)
    (hdec : ∀ x ∈ I, x ∉ H → ρ (F x) < ρ x) (x : X) (hx : x ∈ I) :
    ∃ n, n ≤ ρ x ∧ FirstHit F H x n := by
  classical
  obtain ⟨n, hn, hH⟩ := rank_reaches_halt F I H ρ hinv hdec x hx
  have hex : ∃ k, F^[k] x ∈ H := ⟨n, hH⟩
  refine ⟨Nat.find hex, (Nat.find_min' hex hH).trans hn, Nat.find_spec hex, ?_⟩
  exact fun k hk => Nat.find_min hex hk

/-- Only decreases on the actual source image are needed; no off-image rank claim. -/
theorem source_rank_firstHit (F : X → X) (U : Q → Q) (I : Set X) (q : X → Q)
    (hinv : ∀ x ∈ I, F x ∈ I) (hstep : ∀ x ∈ I, q (F x) = U (q x))
    (H : Set Q) (ρ : Q → ℕ)
    (hdec : ∀ x ∈ I, q x ∉ H → ρ (U (q x)) < ρ (q x)) (x : X) (hx : x ∈ I) :
    ∃ n, n ≤ ρ (q x) ∧ FirstHit F (q ⁻¹' H) x n := by
  apply rank_firstHit F I (q ⁻¹' H) (fun y => ρ (q y)) hinv _ x hx
  intro y hy hn
  rw [hstep y hy]
  exact hdec y hy hn

end VerificationKernel.Mechanics.Recovered.DecisionPullback

end

section

/-! Reuse the accepted dynamic recovery law at a higher grain. The second map's
domain must admit the first map's realized image; no global intermediate closure
or hidden source representative is assumed. -/
namespace VerificationKernel.Mechanics.Recovered.RecoveryHierarchy
open DecisionPullback SelectedContinuation
variable {X Q R : Type*}

theorem composed_step (F : X → X) (U : Q → Q) (V : R → R)
    (I : Set X) (J : Set Q) (q : X → Q) (p : Q → R)
    (hmap : ∀ x ∈ I, q x ∈ J)
    (hq : ∀ x ∈ I, q (F x) = U (q x)) (hp : ∀ z ∈ J, p (U z) = V (p z))
    (x : X) (hx : x ∈ I) : (p ∘ q) (F x) = V ((p ∘ q) x) := by
  change p (q (F x)) = V (p (q x))
  rw [hq x hx, hp (q x) (hmap x hx)]

theorem composed_iterate (F : X → X) (U : Q → Q) (V : R → R)
    (I : Set X) (J : Set Q) (q : X → Q) (p : Q → R)
    (hinv : ∀ x ∈ I, F x ∈ I) (hmap : ∀ x ∈ I, q x ∈ J)
    (hq : ∀ x ∈ I, q (F x) = U (q x)) (hp : ∀ z ∈ J, p (U z) = V (p z))
    (x : X) (hx : x ∈ I) (n : ℕ) : (p ∘ q) (F^[n] x) = V^[n] ((p ∘ q) x) :=
  iterate_image F V I (p ∘ q) hinv (composed_step F U V I J q p hmap hq hp) x hx n

theorem composed_path_pullback (F : X → X) (U : Q → Q) (V : R → R)
    (I : Set X) (J : Set Q) (q : X → Q) (p : Q → R)
    (hinv : ∀ x ∈ I, F x ∈ I) (hmap : ∀ x ∈ I, q x ∈ J)
    (hq : ∀ x ∈ I, q (F x) = U (q x)) (hp : ∀ z ∈ J, p (U z) = V (p z))
    (A : ℕ → Set R) (n : ℕ) :
    I ∩ pathRegion F (fun t => (p ∘ q) ⁻¹' A t) n =
      I ∩ (p ∘ q) ⁻¹' pathRegion V A n :=
  path_pullback F V I (p ∘ q) hinv (composed_step F U V I J q p hmap hq hp) A n

theorem composed_firstHit_iff (F : X → X) (U : Q → Q) (V : R → R)
    (I : Set X) (J : Set Q) (q : X → Q) (p : Q → R)
    (hinv : ∀ x ∈ I, F x ∈ I) (hmap : ∀ x ∈ I, q x ∈ J)
    (hq : ∀ x ∈ I, q (F x) = U (q x)) (hp : ∀ z ∈ J, p (U z) = V (p z))
    (H : Set R) (x : X) (hx : x ∈ I) (n : ℕ) :
    FirstHit F ((p ∘ q) ⁻¹' H) x n ↔ FirstHit V H ((p ∘ q) x) n :=
  firstHit_iff F V I (p ∘ q) hinv (composed_step F U V I J q p hmap hq hp) H x hx n

/-- Rank descent is needed only on the highest actual source image. -/
theorem composed_rank_firstHit (F : X → X) (U : Q → Q) (V : R → R)
    (I : Set X) (J : Set Q) (q : X → Q) (p : Q → R)
    (hinv : ∀ x ∈ I, F x ∈ I) (hmap : ∀ x ∈ I, q x ∈ J)
    (hq : ∀ x ∈ I, q (F x) = U (q x)) (hp : ∀ z ∈ J, p (U z) = V (p z))
    (H : Set R) (ρ : R → ℕ)
    (hdec : ∀ x ∈ I, (p ∘ q) x ∉ H → ρ (V ((p ∘ q) x)) < ρ ((p ∘ q) x))
    (x : X) (hx : x ∈ I) :
    ∃ n, n ≤ ρ ((p ∘ q) x) ∧ FirstHit F ((p ∘ q) ⁻¹' H) x n :=
  source_rank_firstHit F V I (p ∘ q) hinv
    (composed_step F U V I J q p hmap hq hp) H ρ hdec x hx

/-- Safety closure is required on the realized image, not on invented tuples. -/
theorem safety_preimage_closed (F : X → X) (U : Q → Q) (I : Set X) (q : X → Q)
    (hinv : ∀ x ∈ I, F x ∈ I) (hq : ∀ x ∈ I, q (F x) = U (q x))
    (B : Set Q) (hB : ∀ z ∈ q '' I, z ∈ B → U z ∈ B) :
    ∀ x ∈ I ∩ q ⁻¹' B, F x ∈ I ∩ q ⁻¹' B := by
  rintro x ⟨hx, hb⟩
  refine ⟨hinv x hx, ?_⟩
  change q (F x) ∈ B
  rw [hq x hx]
  exact hB (q x) ⟨x, hx, rfl⟩ hb

theorem safety_all_times (F : X → X) (U : Q → Q) (I : Set X) (q : X → Q)
    (hinv : ∀ x ∈ I, F x ∈ I) (hq : ∀ x ∈ I, q (F x) = U (q x))
    (B : Set Q) (hB : ∀ z ∈ q '' I, z ∈ B → U z ∈ B)
    (x : X) (hx : x ∈ I) (hb : q x ∈ B) (n : ℕ) : q (F^[n] x) ∈ B :=
  (iterate_mem F (I ∩ q ⁻¹' B) (safety_preimage_closed F U I q hinv hq B hB)
    x ⟨hx, hb⟩ n).2

theorem composed_safety_all_times (F : X → X) (U : Q → Q) (V : R → R)
    (I : Set X) (J : Set Q) (q : X → Q) (p : Q → R)
    (hinv : ∀ x ∈ I, F x ∈ I) (hmap : ∀ x ∈ I, q x ∈ J)
    (hq : ∀ x ∈ I, q (F x) = U (q x)) (hp : ∀ z ∈ J, p (U z) = V (p z))
    (B : Set R) (hB : ∀ z ∈ (p ∘ q) '' I, z ∈ B → V z ∈ B)
    (x : X) (hx : x ∈ I) (hb : (p ∘ q) x ∈ B) (n : ℕ) : (p ∘ q) (F^[n] x) ∈ B :=
  safety_all_times F V I (p ∘ q) hinv
    (composed_step F U V I J q p hmap hq hp) B hB x hx hb n

theorem composed_selected_fullTrace {E O P : Type*}
    (C : Transducer X E O P) (M : Transducer Q E O P) (T : Transducer R E O P)
    (I : Set X) (J : Set Q) (q : X → Q) (p : Q → R) (policy : P → E)
    (hinv : ∀ x e, x ∈ I → C.step x e ∈ I) (hmap : ∀ x ∈ I, q x ∈ J)
    (hq : ∀ x e, x ∈ I → q (C.step x e) = M.step (q x) e)
    (hp : ∀ z e, z ∈ J → p (M.step z e) = T.step (p z) e)
    (houtq : ∀ x e, x ∈ I → C.out x e = M.out (q x) e)
    (houtp : ∀ z e, z ∈ J → M.out z e = T.out (p z) e)
    (hobsq : ∀ x ∈ I, C.obs x = M.obs (q x))
    (hobsp : ∀ z ∈ J, M.obs z = T.obs (p z))
    (x : X) (w : List Unit) (hx : x ∈ I) :
    (closeLoop C policy).fullTrace x w = (closeLoop T policy).fullTrace ((p ∘ q) x) w :=
  selected_fullTrace C T I (p ∘ q) policy hinv
    (fun x e hx => by
      change p (q (C.step x e)) = T.step (p (q x)) e
      rw [hq x e hx, hp (q x) e (hmap x hx)])
    (fun x e hx => (houtq x e hx).trans (houtp (q x) e (hmap x hx)))
    (fun x hx => (hobsq x hx).trans (hobsp (q x) (hmap x hx))) x w hx

end VerificationKernel.Mechanics.Recovered.RecoveryHierarchy

end

section

/-! Native action identity closes only the actual selected transitions.
Protected observations, admitted successors and halting have separate premises. -/
namespace VerificationKernel.Mechanics.Recovered.CertifiedContinuation
open DecisionPullback SelectedContinuation
variable {X Q E O P : Type*}

def selectState (C : Transducer X E O P) (choose : X → E) : Transducer X Unit (E × O) P where
  step x _ := C.step x (choose x)
  out x _ := (choose x, C.out x (choose x))
  obs := C.obs

theorem selectState_closeLoop (C : Transducer X E O P) (policy : P → E) :
    selectState C (fun x => policy (C.obs x)) = closeLoop C policy := rfl

theorem selected_step (C : Transducer X E O P) (R : Transducer Q E O P)
    (I : Set X) (q : X → Q) (sourceChoose : X → E) (choose : Q → E)
    (hchoice : ∀ x ∈ I, sourceChoose x = choose (q x))
    (hstep : ∀ x ∈ I, q (C.step x (sourceChoose x)) = R.step (q x) (sourceChoose x))
    (x : X) (hx : x ∈ I) :
    q (C.step x (sourceChoose x)) = R.step (q x) (choose (q x)) := by
  rw [hstep x hx, hchoice x hx]

theorem selected_output (C : Transducer X E O P) (R : Transducer Q E O P)
    (I : Set X) (q : X → Q) (sourceChoose : X → E) (choose : Q → E)
    (hchoice : ∀ x ∈ I, sourceChoose x = choose (q x))
    (hout : ∀ x ∈ I, C.out x (sourceChoose x) = R.out (q x) (sourceChoose x))
    (x : X) (hx : x ∈ I) (u : Unit) :
    (selectState C sourceChoose).out x u = (selectState R choose).out (q x) u := by
  change (sourceChoose x, C.out x (sourceChoose x)) = (choose (q x), R.out (q x) (choose (q x)))
  rw [hout x hx, hchoice x hx]

theorem selected_fullTrace (C : Transducer X E O P) (R : Transducer Q E O P)
    (I : Set X) (q : X → Q) (sourceChoose : X → E) (choose : Q → E)
    (hchoice : ∀ x ∈ I, sourceChoose x = choose (q x))
    (hinv : ∀ x ∈ I, C.step x (sourceChoose x) ∈ I)
    (hstep : ∀ x ∈ I, q (C.step x (sourceChoose x)) = R.step (q x) (sourceChoose x))
    (hout : ∀ x ∈ I, C.out x (sourceChoose x) = R.out (q x) (sourceChoose x))
    (hobs : ∀ x ∈ I, C.obs x = R.obs (q x)) (x : X) (hx : x ∈ I) (w : List Unit) :
    (selectState C sourceChoose).fullTrace x w = (selectState R choose).fullTrace (q x) w := by
  have ht := lockstep_trace (selectState C sourceChoose) (selectState R choose) I q id id id
    (fun y _ hy => hinv y hy)
    (fun y _ hy => selected_step C R I q sourceChoose choose hchoice hstep y hy)
    (fun y u hy => selected_output C R I q sourceChoose choose hchoice hout y hy u)
    hobs x w hx
  have ht' : (selectState C sourceChoose).trace x w = (selectState R choose).trace (q x) w := by
    simpa using ht
  exact Prod.ext (hobs x hx) ht'

/-- The complete native certificate supplies selection equality; all future
premises still concern the actual source and its selected event. -/
theorem native_fullTrace (C : Transducer X E O P) (R : Transducer Q E O P)
    (I : Set X) (q : X → Q) (sourceChoose : X → E) (choose : Q → E)
    (score : X → E → ℝ)
    (hmax : ∀ x ∈ I, ∀ e, score x e ≤ score x (sourceChoose x))
    (hcert : ∀ x ∈ I, ∀ e, e ≠ choose (q x) → score x e < score x (choose (q x)))
    (hinv : ∀ x ∈ I, C.step x (sourceChoose x) ∈ I)
    (hstep : ∀ x ∈ I, q (C.step x (sourceChoose x)) = R.step (q x) (sourceChoose x))
    (hout : ∀ x ∈ I, C.out x (sourceChoose x) = R.out (q x) (sourceChoose x))
    (hobs : ∀ x ∈ I, C.obs x = R.obs (q x)) (x : X) (hx : x ∈ I) (w : List Unit) :
    (selectState C sourceChoose).fullTrace x w = (selectState R choose).fullTrace (q x) w :=
  selected_fullTrace C R I q sourceChoose choose
    (fun y hy => NativeSelection.all_rivals_choice_eq (score y) (sourceChoose y)
      (choose (q y)) (hmax y hy) (hcert y hy)) hinv hstep hout hobs x hx w

theorem joint_selected_fullTrace {ι : Type*} {V : ι → Type*}
    (C : Transducer X E O P) (I : Set X) (q : ∀ i, X → V i)
    (U : ∀ i, (∀ j, V j) → E → V i) (out : (∀ i, V i) → E → O)
    (obs : (∀ i, V i) → P) (sourceChoose : X → E) (choose : (∀ i, V i) → E)
    (hchoice : ∀ x ∈ I, sourceChoose x = choose (JointClosure.joint q x))
    (hinv : ∀ x ∈ I, C.step x (sourceChoose x) ∈ I)
    (hstep : ∀ x ∈ I, ∀ i, q i (C.step x (sourceChoose x)) =
      U i (JointClosure.joint q x) (sourceChoose x))
    (hout : ∀ x ∈ I, C.out x (sourceChoose x) = out (JointClosure.joint q x) (sourceChoose x))
    (hobs : ∀ x ∈ I, C.obs x = obs (JointClosure.joint q x))
    (x : X) (hx : x ∈ I) (w : List Unit) :
    (selectState C sourceChoose).fullTrace x w =
      (selectState (JointClosure.program U out obs) choose).fullTrace (JointClosure.joint q x) w :=
  selected_fullTrace C (JointClosure.program U out obs) I (JointClosure.joint q) sourceChoose choose hchoice hinv
    (fun y hy => funext (hstep y hy)) hout hobs x hx w

theorem selected_iterate (C : Transducer X E O P) (R : Transducer Q E O P)
    (I : Set X) (q : X → Q) (sourceChoose : X → E) (choose : Q → E)
    (hchoice : ∀ x ∈ I, sourceChoose x = choose (q x))
    (hinv : ∀ x ∈ I, C.step x (sourceChoose x) ∈ I)
    (hstep : ∀ x ∈ I, q (C.step x (sourceChoose x)) = R.step (q x) (sourceChoose x))
    (x : X) (hx : x ∈ I) (n : ℕ) :
    q ((fun y => C.step y (sourceChoose y))^[n] x) =
      (fun z => R.step z (choose z))^[n] (q x) :=
  iterate_image _ _ I q hinv (selected_step C R I q sourceChoose choose hchoice hstep) x hx n

theorem selected_action_observation (C : Transducer X E O P) (R : Transducer Q E O P)
    (I : Set X) (q : X → Q) (sourceChoose : X → E) (choose : Q → E)
    (hchoice : ∀ x ∈ I, sourceChoose x = choose (q x))
    (hinv : ∀ x ∈ I, C.step x (sourceChoose x) ∈ I)
    (hstep : ∀ x ∈ I, q (C.step x (sourceChoose x)) = R.step (q x) (sourceChoose x))
    (hobs : ∀ x ∈ I, C.obs x = R.obs (q x)) (x : X) (hx : x ∈ I) (n : ℕ) :
    (sourceChoose ((fun y => C.step y (sourceChoose y))^[n] x),
      C.obs ((fun y => C.step y (sourceChoose y))^[n] x)) =
    (choose ((fun z => R.step z (choose z))^[n] (q x)),
      R.obs ((fun z => R.step z (choose z))^[n] (q x))) := by
  have hi := iterate_mem (fun y => C.step y (sourceChoose y)) I hinv x hx n
  rw [hchoice _ hi, hobs _ hi, selected_iterate C R I q sourceChoose choose hchoice hinv hstep x hx n]

theorem selected_path_witness (C : Transducer X E O P) (R : Transducer Q E O P)
    (I : Set X) (q : X → Q) (sourceChoose : X → E) (choose : Q → E)
    (hchoice : ∀ x ∈ I, sourceChoose x = choose (q x))
    (hinv : ∀ x ∈ I, C.step x (sourceChoose x) ∈ I)
    (hstep : ∀ x ∈ I, q (C.step x (sourceChoose x)) = R.step (q x) (sourceChoose x))
    (A : ℕ → Set Q) (n : ℕ) :
    (∃ x ∈ I, x ∈ pathRegion (fun y => C.step y (sourceChoose y)) (fun k => q ⁻¹' A k) n) ↔
    ∃ z ∈ q '' I, z ∈ pathRegion (fun y => R.step y (choose y)) A n :=
  path_witness_iff _ _ I q hinv (selected_step C R I q sourceChoose choose hchoice hstep) A n

/-- A retained joint tuple always has one actual successor witness. -/
theorem selected_image_closed (C : Transducer X E O P) (R : Transducer Q E O P)
    (I : Set X) (q : X → Q) (sourceChoose : X → E) (choose : Q → E)
    (hchoice : ∀ x ∈ I, sourceChoose x = choose (q x))
    (hinv : ∀ x ∈ I, C.step x (sourceChoose x) ∈ I)
    (hstep : ∀ x ∈ I, q (C.step x (sourceChoose x)) = R.step (q x) (sourceChoose x)) :
    ∀ z ∈ q '' I, R.step z (choose z) ∈ q '' I := by
  rintro z ⟨x, hx, rfl⟩
  exact ⟨C.step x (sourceChoose x), hinv x hx,
    selected_step C R I q sourceChoose choose hchoice hstep x hx⟩

/-- Source and recovered stop sets need agree only on admitted source states. -/
theorem guarded_firstHit_iff (F : X → X) (U : Q → Q) (I : Set X) (q : X → Q)
    (hinv : ∀ x ∈ I, F x ∈ I) (hstep : ∀ x ∈ I, q (F x) = U (q x))
    (H_X : Set X) (H_Q : Set Q) (hstop : ∀ x ∈ I, x ∈ H_X ↔ q x ∈ H_Q)
    (x : X) (hx : x ∈ I) (n : ℕ) :
    FirstHit F H_X x n ↔ FirstHit U H_Q (q x) n := by
  have he (k : ℕ) : F^[k] x ∈ H_X ↔ U^[k] (q x) ∈ H_Q := by
    rw [hstop _ (iterate_mem F I hinv x hx k), iterate_image F U I q hinv hstep x hx k]
  simp only [FirstHit, he]

theorem guarded_rank_firstHit (F : X → X) (U : Q → Q) (I : Set X) (q : X → Q)
    (hinv : ∀ x ∈ I, F x ∈ I) (hstep : ∀ x ∈ I, q (F x) = U (q x))
    (H_X : Set X) (H_Q : Set Q) (hstop : ∀ x ∈ I, x ∈ H_X ↔ q x ∈ H_Q)
    (rank : Q → ℕ) (hdec : ∀ x ∈ I, q x ∉ H_Q → rank (U (q x)) < rank (q x))
    (x : X) (hx : x ∈ I) : ∃ n, n ≤ rank (q x) ∧ FirstHit F H_X x n := by
  obtain ⟨n, hn, hh⟩ := source_rank_firstHit F U I q hinv hstep H_Q rank hdec x hx
  exact ⟨n, hn, (guarded_firstHit_iff F U I q hinv hstep H_X H_Q hstop x hx n).mpr
    ((firstHit_iff F U I q hinv hstep H_Q x hx n).mp hh)⟩

end VerificationKernel.Mechanics.Recovered.CertifiedContinuation

end

import VerificationKernel.Kernel.Semantics.Simulation
import Mathlib.Tactic

/-!
# Causal Wiring

Compose procedures with typed ports, actual feedback and the private state of each participant.
-/

section

/-! Typed wiring and causal feedback at the complete-state grain. These are
composition rules for the owned transducer, not a native compiler theorem.
Exact means the declared protected interface; all source premises remain paid
by the leaf certificates. No unproved source admission is an axiom here. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentWiring

abbrev Proc (Q I O : Type) := Q → I → O × Q

def imagePair {Q R O : Type} (h : Q → R) (p : O × Q) : O × R := (p.1,h p.2)

def Realizes {Q R I O : Type} (f : Proc Q I O) (g : Proc R I O) (h : Q → R) : Prop :=
  ∀ q i, imagePair h (f q i) = g (h q) i

def serial {Q I M O : Type} (f : Proc Q I M) (g : Proc Q M O) : Proc Q I O :=
  fun q i => g (f q i).2 (f q i).1

def input {Q I J O : Type} (bind : I → J) (f : Proc Q J O) : Proc Q I O :=
  fun q i => f q (bind i)

def guarded {Q I O : Type} (test : Q → I → Bool)
    (f g : Proc Q I O) : Proc Q I O := fun q i => if test q i then f q i else g q i

def shared {Q I A B : Type} (f : Proc Q I A) (g : Proc Q I B) : Proc Q I (A × B) :=
  fun q i => (((f q i).1,(g q i).1),q)

def Stationary {Q I O : Type} (f : Proc Q I O) : Prop := ∀ q i, (f q i).2 = q

def feedback {Q I O M : Type} (f : Proc Q (I × M) (O × M)) : Proc (Q × M) I O :=
  fun q i => let p := f q.1 (i,q.2); (p.1.1,(p.2,p.1.2))

def liftImage {Q R M : Type} (h : Q → R) : Q × M → R × M := fun q => (h q.1,q.2)

theorem serial_realizes {Q R I M O : Type} {h : Q → R}
    {f : Proc Q I M} {f' : Proc R I M} {g : Proc Q M O} {g' : Proc R M O}
    (hf : Realizes f f' h) (hg : Realizes g g' h) :
    Realizes (serial f g) (serial f' g') h := by
  intro q i
  have hfo := congrArg Prod.fst (hf q i)
  have hfs := congrArg Prod.snd (hf q i)
  change (f q i).1 = (f' (h q) i).1 at hfo
  change h (f q i).2 = (f' (h q) i).2 at hfs
  simpa only [serial, hfo, hfs] using hg (f q i).2 (f q i).1

theorem input_realizes {Q R I J O : Type} {h : Q → R}
    (bind : I → J) {f : Proc Q J O} {g : Proc R J O} (hf : Realizes f g h) :
    Realizes (input bind f) (input bind g) h := fun q i => hf q (bind i)

theorem guarded_realizes {Q R I O : Type} {h : Q → R}
    (test : Q → I → Bool) (test' : R → I → Bool)
    {f g : Proc Q I O} {f' g' : Proc R I O}
    (ht : ∀ q i, test q i = test' (h q) i)
    (hf : Realizes f f' h) (hg : Realizes g g' h) :
    Realizes (guarded test f g) (guarded test' f' g') h := by
  intro q i
  simp only [guarded, ← ht q i]
  split
  · exact hf q i
  · exact hg q i

theorem shared_realizes {Q R I A B : Type} {h : Q → R}
    {f : Proc Q I A} {f' : Proc R I A} {g : Proc Q I B} {g' : Proc R I B}
    (hf : Realizes f f' h) (hg : Realizes g g' h) :
    Realizes (shared f g) (shared f' g') h := by
  intro q i
  have ha := congrArg Prod.fst (hf q i)
  have hb := congrArg Prod.fst (hg q i)
  change (f q i).1 = (f' (h q) i).1 at ha
  change (g q i).1 = (g' (h q) i).1 at hb
  simp only [shared, imagePair, ha, hb]

theorem shared_stationary {Q I A B : Type} (f : Proc Q I A) (g : Proc Q I B) :
    Stationary (shared f g) := fun _ _ => rfl

theorem shared_keeps_child_states {Q I A B : Type}
    (f : Proc Q I A) (g : Proc Q I B) (hf : Stationary f) (hg : Stationary g)
    (q : Q) (i : I) : (shared f g q i).2 = (f q i).2 ∧
      (shared f g q i).2 = (g q i).2 := ⟨(hf q i).symm,(hg q i).symm⟩

theorem feedback_realizes {Q R I O M : Type} {h : Q → R}
    {f : Proc Q (I × M) (O × M)} {g : Proc R (I × M) (O × M)}
    (hf : Realizes f g h) : Realizes (feedback f) (feedback g) (liftImage h) := by
  intro q i
  have ho := congrArg Prod.fst (hf q.1 (i,q.2))
  have hs := congrArg Prod.snd (hf q.1 (i,q.2))
  change (f q.1 (i,q.2)).1 = (g (h q.1) (i,q.2)).1 at ho
  change h (f q.1 (i,q.2)).2 = (g (h q.1) (i,q.2)).2 at hs
  simp only [feedback, imagePair, liftImage, ho, hs]

theorem realizes_trans {Q R T I O : Type} {h : Q → R} {k : R → T}
    {f : Proc Q I O} {g : Proc R I O} {t : Proc T I O}
    (hf : Realizes f g h) (hg : Realizes g t k) : Realizes f t (k ∘ h) := by
  intro q i
  have a := congrArg (imagePair k) (hf q i)
  exact a.trans (hg (h q) i)

/-- A finite derivation tree over the existing constructor operators. Leaf
premises are proved source contracts; no leaf oracle or statement axiom is
introduced. Shared nodes admit only read-only children, including references. -/
inductive Derives : {Q R I O : Type} → (Q → R) → Proc Q I O → Proc R I O → Prop
  | leaf {Q R I O : Type} {h : Q → R} {f : Proc Q I O} {g : Proc R I O}
      (proof : Realizes f g h) : Derives h f g
  | serial {Q R I M O : Type} {h : Q → R}
      {f : Proc Q I M} {f' : Proc R I M} {g : Proc Q M O} {g' : Proc R M O}
      (left : Derives h f f') (right : Derives h g g') :
      Derives h (ComponentWiring.serial f g) (ComponentWiring.serial f' g')
  | input {Q R I J O : Type} {h : Q → R} (bind : I → J)
      {f : Proc Q J O} {g : Proc R J O} (child : Derives h f g) :
      Derives h (ComponentWiring.input bind f) (ComponentWiring.input bind g)
  | guarded {Q R I O : Type} {h : Q → R}
      (test : Q → I → Bool) (test' : R → I → Bool)
      {f g : Proc Q I O} {f' g' : Proc R I O}
      (guardProof : ∀ q i, test q i = test' (h q) i)
      (left : Derives h f f') (right : Derives h g g') :
      Derives h (ComponentWiring.guarded test f g) (ComponentWiring.guarded test' f' g')
  | shared {Q R I A B : Type} {h : Q → R}
      {f : Proc Q I A} {f' : Proc R I A} {g : Proc Q I B} {g' : Proc R I B}
      (left : Derives h f f') (right : Derives h g g')
      (sf : Stationary f) (sf' : Stationary f') (sg : Stationary g) (sg' : Stationary g') :
      Derives h (ComponentWiring.shared f g) (ComponentWiring.shared f' g')
  | feedback {Q R I O M : Type} {h : Q → R}
      {f : Proc Q (I × M) (O × M)} {g : Proc R (I × M) (O × M)}
      (body : Derives h f g) : Derives (liftImage h) (ComponentWiring.feedback f) (ComponentWiring.feedback g)
  | promote {Q R T I O : Type} {h : Q → R} {k : R → T}
      {f : Proc Q I O} {g : Proc R I O} {t : Proc T I O}
      (child : Derives h f g) (parent : Derives k g t) : Derives (k ∘ h) f t

theorem recursive_closure {Q R I O : Type} {h : Q → R}
    {f : Proc Q I O} {g : Proc R I O} (d : Derives h f g) : Realizes f g h := by
  induction d with
  | leaf proof => exact proof
  | serial _ _ ih₁ ih₂ => exact serial_realizes ih₁ ih₂
  | input bind _ ih => exact input_realizes bind ih
  | guarded test test' hg _ _ ih₁ ih₂ => exact guarded_realizes test test' hg ih₁ ih₂
  | shared _ _ _ _ _ _ ih₁ ih₂ => exact shared_realizes ih₁ ih₂
  | feedback _ ih => exact feedback_realizes ih
  | promote _ _ ih₁ ih₂ => exact realizes_trans ih₁ ih₂

def transducer {Q I O : Type} (f : Proc Q I O) : Transducer Q I O Q where
  step q i := (f q i).2
  out q i := (f q i).1
  obs := id

theorem protected_history {Q R I O : Type} {h : Q → R}
    {f : Proc Q I O} {g : Proc R I O} (d : Derives h f g) (q : Q) (w : List I) :
    ((transducer f).trace q w).map (fun p => (p.1,h p.2)) =
      (transducer g).trace (h q) w := by
  have he := recursive_closure d
  have hi : ∀ q i, h (f q i).2 = (g (h q) i).2 :=
    fun q i => congrArg Prod.snd (he q i)
  have ho : ∀ q i, (f q i).1 = (g (h q) i).1 :=
    fun q i => congrArg Prod.fst (he q i)
  have ht := lockstep_trace (transducer f) (transducer g) (fun _ => True)
    h id id h (fun _ _ _ => True.intro) (fun q i _ => hi q i)
    (fun q i _ => ho q i) (fun _ _ => rfl) q w True.intro
  simpa using ht

/-- Effectful children cannot use the read-only shared node merely because
their present outputs are equal. -/
theorem discarded_write_control :
    let write : Proc Bool Unit Unit := fun _ _ => ((),true)
    let read : Proc Bool Unit Unit := fun q _ => ((),q)
    (write false ()).1 = (read false ()).1 ∧
      (shared write read false ()).2 ≠ (write false ()).2 := by decide

end VerificationKernel.Mechanics.Recovered.ComponentWiring

end

section

/-! Ownership-preserving lifts for heterogeneous whole procedures. A product
state is an explicit disjoint private-state contract, never a claim that two
physical writers commute. Shared writes require the enclosing joint law. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentStateProduct
open ComponentWiring

def left {Q S I O : Type} (f : Proc Q I O) : Proc (Q × S) I O :=
  fun q i => let p := f q.1 i; (p.1,(p.2,q.2))
def right {Q S I O : Type} (f : Proc S I O) : Proc (Q × S) I O :=
  fun q i => let p := f q.2 i; (p.1,(q.1,p.2))
def observe {Q I O V : Type} (f : Proc Q I O) (view : O → V) : Proc Q I V :=
  fun q i => let p := f q i; (view p.1,p.2)

theorem left_realizes {Q R S T I O : Type} {h : Q → R} (k : S → T)
    {f : Proc Q I O} {g : Proc R I O} (hf : Realizes f g h) :
    Realizes (left (S:=S) f) (left (S:=T) g) (Prod.map h k) := by
  intro q i
  have ho := congrArg Prod.fst (hf q.1 i)
  have hs := congrArg Prod.snd (hf q.1 i)
  change (f q.1 i).1 = (g (h q.1) i).1 at ho
  change h (f q.1 i).2 = (g (h q.1) i).2 at hs
  simp only [left, imagePair, Prod.map, ho, hs]

theorem right_realizes {Q R S T I O : Type} (h : Q → R) {k : S → T}
    {f : Proc S I O} {g : Proc T I O} (hf : Realizes f g k) :
    Realizes (right (Q:=Q) f) (right (Q:=R) g) (Prod.map h k) := by
  intro q i
  have ho := congrArg Prod.fst (hf q.2 i)
  have hs := congrArg Prod.snd (hf q.2 i)
  change (f q.2 i).1 = (g (k q.2) i).1 at ho
  change k (f q.2 i).2 = (g (k q.2) i).2 at hs
  simp only [right, imagePair, Prod.map, ho, hs]

theorem sequential_private_states {Q R S T I M O : Type} {h : Q → R} {k : S → T}
    {f : Proc Q I M} {f' : Proc R I M} {g : Proc S M O} {g' : Proc T M O}
    (hf : Realizes f f' h) (hg : Realizes g g' k) :
    Realizes (serial (left f) (right g)) (serial (left f') (right g')) (Prod.map h k) :=
  serial_realizes (left_realizes k hf) (right_realizes h hg)

theorem observe_realizes {Q R I O V : Type} {h : Q → R}
    {f : Proc Q I O} {g : Proc R I O} (hf : Realizes f g h) (view : O → V) :
    Realizes (observe f view) (observe g view) h := by
  intro q i
  have ho := congrArg Prod.fst (hf q i)
  have hs := congrArg Prod.snd (hf q i)
  change (f q i).1 = (g (h q) i).1 at ho
  change h (f q i).2 = (g (h q) i).2 at hs
  simp only [observe, imagePair, ho, hs]

theorem observe_keeps_successor {Q I O V : Type} (f : Proc Q I O) (view : O → V)
    (q : Q) (i : I) : (observe f view q i).2 = (f q i).2 := rfl

end VerificationKernel.Mechanics.Recovered.ComponentStateProduct

end

section

/-! The actual public grammar at the grain of completed invocations. Domains
are types (including admitted subtypes); private states are explicit products.
Leaf correspondence is a supplied *proved premise*, not a new axiom. Native
source readers discharge it outside this mathematical compiler theorem. -/
namespace VerificationKernel.Mechanics.Recovered.ComponentHierarchy
open ComponentWiring

def privateSerial {Q S I M O : Type} (f : Proc Q I M) (g : Proc S M O) : Proc (Q × S) I O :=
  serial (ComponentStateProduct.left f) (ComponentStateProduct.right g)

def privateShared {Q S I A B : Type} (f : Proc Q I A) (g : Proc S I B) : Proc (Q × S) I (A × B) :=
  shared (ComponentStateProduct.left f) (ComponentStateProduct.right g)

def privateGuard {Q S I O : Type} (test : I → Bool) (f : Proc Q I O) (g : Proc S I O) : Proc (Q × S) I O :=
  guarded (fun _ i => test i) (ComponentStateProduct.left f) (ComponentStateProduct.right g)

theorem private_shared_realizes {Q R S T I A B : Type} {h : Q → R} {k : S → T}
    {f : Proc Q I A} {f' : Proc R I A} {g : Proc S I B} {g' : Proc T I B}
    (hf : Realizes f f' h) (hg : Realizes g g' k) :
    Realizes (privateShared f g) (privateShared f' g') (Prod.map h k) :=
  shared_realizes (ComponentStateProduct.left_realizes k hf) (ComponentStateProduct.right_realizes h hg)

theorem private_guard_realizes {Q R S T I O : Type} {h : Q → R} {k : S → T}
    {f : Proc Q I O} {f' : Proc R I O} {g : Proc S I O} {g' : Proc T I O}
    (test test' : I → Bool) (ht : ∀ i, test i = test' i)
    (hf : Realizes f f' h) (hg : Realizes g g' k) :
    Realizes (privateGuard test f g) (privateGuard test' f' g') (Prod.map h k) :=
  guarded_realizes _ _ (fun _ i => ht i) (ComponentStateProduct.left_realizes k hf) (ComponentStateProduct.right_realizes h hg)

theorem guarded_unchosen {Q S I O : Type} (test : I → Bool)
    (f : Proc Q I O) (g : Proc S I O) (q : Q × S) (i : I) :
    (test i = true → (privateGuard test f g q i).2.2 = q.2) ∧
    (test i = false → (privateGuard test f g q i).2.1 = q.1) := by
  constructor <;> intro ht <;> simp [privateGuard, guarded, ht, ComponentStateProduct.left, ComponentStateProduct.right]

inductive Builds : {Q R I O : Type} → (Q → R) → Proc Q I O → Proc R I O → Prop
  | source {Q R I O} {h : Q → R} {f : Proc Q I O} {g : Proc R I O}
      (proof : Realizes f g h) : Builds h f g
  | input {Q R I J O} {h : Q → R} (bind : I → J)
      {f : Proc Q J O} {g : Proc R J O} (child : Builds h f g) :
      Builds h (ComponentWiring.input bind f) (ComponentWiring.input bind g)
  | sequence {Q R S T I M O} {h : Q → R} {k : S → T}
      {f : Proc Q I M} {f' : Proc R I M} {g : Proc S M O} {g' : Proc T M O}
      (a : Builds h f f') (b : Builds k g g') :
      Builds (Prod.map h k) (privateSerial f g) (privateSerial f' g')
  | shared {Q R S T I A B} {h : Q → R} {k : S → T}
      {f : Proc Q I A} {f' : Proc R I A} {g : Proc S I B} {g' : Proc T I B}
      (a : Builds h f f') (b : Builds k g g')
      (sf : Stationary f) (sf' : Stationary f') (sg : Stationary g) (sg' : Stationary g') :
      Builds (Prod.map h k) (privateShared f g) (privateShared f' g')
  | guarded {Q R S T I O} {h : Q → R} {k : S → T}
      {f : Proc Q I O} {f' : Proc R I O} {g : Proc S I O} {g' : Proc T I O}
      (test test' : I → Bool) (ht : ∀ i, test i = test' i)
      (a : Builds h f f') (b : Builds k g g') :
      Builds (Prod.map h k) (privateGuard test f g) (privateGuard test' f' g')
  | observe {Q R I O V} {h : Q → R} {f : Proc Q I O} {g : Proc R I O}
      (view : O → V) (a : Builds h f g) : Builds h (ComponentStateProduct.observe f view) (ComponentStateProduct.observe g view)
  | feedback {Q R I O M} {h : Q → R}
      {f : Proc Q (I × M) (O × M)} {g : Proc R (I × M) (O × M)}
      (a : Builds h f g) : Builds (liftImage h) (ComponentWiring.feedback f) (ComponentWiring.feedback g)
  | promote {Q R I O} {h : Q → R} {f : Proc Q I O} {g : Proc R I O}
      (a : Builds h f g) : Builds h f g

theorem recursive_sound {Q R I O : Type} {h : Q → R}
    {f : Proc Q I O} {g : Proc R I O} (tree : Builds h f g) : Realizes f g h := by
  induction tree with
  | source hp => exact hp
  | input bind _ ih => exact input_realizes bind ih
  | sequence _ _ ih₁ ih₂ => exact ComponentStateProduct.sequential_private_states ih₁ ih₂
  | shared _ _ _ _ _ _ ih₁ ih₂ => exact private_shared_realizes ih₁ ih₂
  | guarded test test' ht _ _ ih₁ ih₂ => exact private_guard_realizes test test' ht ih₁ ih₂
  | observe view _ ih => exact ComponentStateProduct.observe_realizes ih view
  | feedback _ ih => exact feedback_realizes ih
  | promote _ ih => exact ih

theorem actual_histories {Q R I O : Type} {h : Q → R}
    {f : Proc Q I O} {g : Proc R I O} (tree : Builds h f g) (q : Q) (w : List I) :
    ((transducer f).trace q w).map (fun p => (p.1,h p.2)) = (transducer g).trace (h q) w :=
  protected_history (Derives.leaf (recursive_sound tree)) q w

end VerificationKernel.Mechanics.Recovered.ComponentHierarchy

end

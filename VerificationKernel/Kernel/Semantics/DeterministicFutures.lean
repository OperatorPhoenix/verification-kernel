/-!
# Deterministic Futures

Totalized outcome doctrines, typed deterministic systems, finite-horizon signatures, and future congruence.
-/

/-! Totalized outcome doctrines, functorial mapping, and constructor-exact relation lifting. -/

section

universe uDoctrine uState uState' uState''

namespace VerificationKernel.Mechanics.Core

/-- The ambient typed outcome doctrine. Structural exclusion is a literal
two-valued declaration; its constructor witness remains proof irrelevant. -/
structure OutcomeDoctrine where
  Color : Type uDoctrine
  Generator : Color → Type uDoctrine
  LiveTag : {c : Color} → Generator c → Type uDoctrine
  target : {c : Color} → (a : Generator c) → LiveTag a → Color
  LiveLabel : {c : Color} → (a : Generator c) → LiveTag a → Type uDoctrine
  NonliveTag : {c : Color} → Generator c → Type uDoctrine
  NonlivePayload : {c : Color} → (a : Generator c) → NonliveTag a → Type uDoctrine
  hasExclusion : {c : Color} → Generator c → Bool

namespace OutcomeDoctrine

/-- Totalized outcome of one primitive generator on a color-indexed carrier.
The Boolean doctrine field makes structural exclusion explicitly absent or
present; its equality witness is proposition-valued and proof irrelevant. -/
inductive Outcome (D : OutcomeDoctrine.{uDoctrine}) (X : D.Color → Type uState)
    {c : D.Color} (a : D.Generator c) : Type (max uDoctrine uState) where
  | live (tag : D.LiveTag a) (label : D.LiveLabel a tag) (next : X (D.target a tag))
  | nonlive (tag : D.NonliveTag a) (payload : D.NonlivePayload a tag)
  | excluded (witness : D.hasExclusion a = true)

namespace Outcome

variable {D : OutcomeDoctrine.{uDoctrine}} {X : D.Color → Type uState}
  {Y : D.Color → Type uState'} {c : D.Color} {a : D.Generator c}

/-- Functorial action on live successor states. Labels, nonlive payloads, and
the structural-exclusion point are retained literally. -/
def map (f : (d : D.Color) → X d → Y d) : D.Outcome X a → D.Outcome Y a
  | .live tag label next => .live tag label (f _ next)
  | .nonlive tag payload => .nonlive tag payload
  | .excluded witness => .excluded witness

@[simp] theorem map_live (f : (d : D.Color) → X d → Y d) (tag : D.LiveTag a)
    (label : D.LiveLabel a tag) (next : X (D.target a tag)) :
    map f (.live tag label next) = .live tag label (f _ next) := rfl

@[simp] theorem map_nonlive (f : (d : D.Color) → X d → Y d) (tag : D.NonliveTag a)
    (payload : D.NonlivePayload a tag) :
    map f (.nonlive tag payload) = .nonlive tag payload := rfl

@[simp] theorem map_excluded (f : (d : D.Color) → X d → Y d) (witness : D.hasExclusion a = true) :
    map f (.excluded witness) = .excluded witness := rfl

@[simp] theorem map_id (u : D.Outcome X a) : map (fun _ x => x) u = u := by
  cases u <;> rfl

@[simp] theorem map_comp {Z : D.Color → Type uState''} (f : (d : D.Color) → X d → Y d)
    (g : (d : D.Color) → Y d → Z d) (u : D.Outcome X a) :
    map (fun d x => g d (f d x)) u = map g (map f u) := by
  cases u <;> rfl

/-- Constructor-exact heterogeneous lifting of a color-indexed relation.
No constructor relates distinct tags, labels, payloads, or semantic outcomes to exclusion. -/
inductive Rel (R : (d : D.Color) → X d → Y d → Prop) :
    D.Outcome X a → D.Outcome Y a → Prop where
  | live (tag : D.LiveTag a) (label : D.LiveLabel a tag)
      {x : X (D.target a tag)} {y : Y (D.target a tag)} (related : R _ x y) :
      Rel R (.live tag label x) (.live tag label y)
  | nonlive (tag : D.NonliveTag a) (payload : D.NonlivePayload a tag) :
      Rel R (.nonlive tag payload) (.nonlive tag payload)
  | excluded (left right : D.hasExclusion a = true) :
      Rel R (.excluded left) (.excluded right)

theorem Rel.mono {R S : (d : D.Color) → X d → Y d → Prop}
    (h : ∀ d x y, R d x y → S d x y) {u : D.Outcome X a} {v : D.Outcome Y a} :
    Rel R u v → Rel S u v
  | .live tag label related => .live tag label (h _ _ _ related)
  | .nonlive tag payload => .nonlive tag payload
  | .excluded left right => .excluded left right

/-- Graph relations are preserved by the outcome map. -/
theorem rel_graph (f : (d : D.Color) → X d → Y d) (u : D.Outcome X a) :
    Rel (fun d x y => f d x = y) u (map f u) := by
  cases u with
  | live tag label next => exact .live tag label rfl
  | nonlive tag payload => exact .nonlive tag payload
  | excluded witness => exact .excluded witness witness

/-- Exact kernel law for constructor-indexed relation lifting. -/
theorem rel_kernel_iff_map_eq (f : (d : D.Color) → X d → Y d) (u v : D.Outcome X a) :
    Rel (fun d x y => f d x = f d y) u v ↔ map f u = map f v := by
  constructor
  · intro huv
    cases huv with
    | live tag label related =>
        exact congrArg (fun next => (.live tag label next : D.Outcome Y a)) related
    | nonlive _ _ => rfl
    | excluded _ _ => rfl
  · intro h
    cases u <;> cases v <;> simp only [map_live, map_nonlive, map_excluded] at h
    · injection h with hTag hLabel hNext; subst hTag; subst hLabel
      exact .live _ _ (eq_of_heq hNext)
    · cases h
    · cases h
    · cases h
    · injection h with hTag hPayload; subst hTag; subst hPayload
      exact .nonlive _ _
    · cases h
    · cases h
    · cases h
    · exact .excluded _ _

/-- Equality is the special case of the exact relation lifting. -/
theorem rel_eq_iff_eq (u v : D.Outcome X a) :
    Rel (fun _ x y => x = y) u v ↔ u = v := by
  simpa using rel_kernel_iff_map_eq (f := fun _ x => x) u v

end Outcome
end OutcomeDoctrine
end VerificationKernel.Mechanics.Core

end

/-! Generator rosters, typed deterministic systems, morphisms, graph fibers, and choice-free attempt classification. -/

section

universe uDoctrine uObservation uState

namespace VerificationKernel.Mechanics.Core

/-- A literal selected grammar inside one ambient outcome doctrine. Membership
is proposition-valued, so two witnesses cannot create distinct generator names. -/
structure GeneratorRoster (D : OutcomeDoctrine.{uDoctrine}) where
  Admitted : {c : D.Color} → D.Generator c → Prop

namespace GeneratorRoster

/-- The proof-irrelevant subtype of generators admitted by a roster. -/
abbrev Generator {D : OutcomeDoctrine.{uDoctrine}} (G : GeneratorRoster D) (c : D.Color) :=
  {a : D.Generator c // G.Admitted a}

end GeneratorRoster

/-- Fixed names and value types for the distinguished observations of one outcome doctrine. -/
structure ObservationDoctrine (D : OutcomeDoctrine.{uDoctrine}) where
  Name : D.Color → Type uObservation
  Value : {c : D.Color} → Name c → Type uObservation

/-- A deterministic system for one fixed typed outcome and observation doctrine,
whose carrier is already closed under every declared live successor. -/
structure DeterministicSystem (D : OutcomeDoctrine.{uDoctrine}) (G : GeneratorRoster D)
    (O : ObservationDoctrine D) where
  State : D.Color → Type uState
  observe : {c : D.Color} → (i : O.Name c) → State c → O.Value i
  evaluate : {c : D.Color} → (a : G.Generator c) → State c → D.Outcome State a.1

namespace DeterministicSystem

variable {D : OutcomeDoctrine} {G : GeneratorRoster D} {O : ObservationDoctrine D}
  {X : DeterministicSystem D G O} {Y : DeterministicSystem D G O}
  {Z : DeterministicSystem D G O} {W : DeterministicSystem D G O}

/-- A morphism preserves every distinguished observation and commutes with every totalized evaluator. -/
structure Hom (X : DeterministicSystem D G O) (Y : DeterministicSystem D G O) where
  toState : (c : D.Color) → X.State c → Y.State c
  observe_naturality : ∀ {c : D.Color} (i : O.Name c) (x : X.State c),
    Y.observe i (toState c x) = X.observe i x
  evaluate_naturality : ∀ {c : D.Color} (a : G.Generator c) (x : X.State c),
    OutcomeDoctrine.Outcome.map toState (X.evaluate a x) = Y.evaluate a (toState c x)

/-- System morphisms are equal when their state maps agree pointwise. -/
theorem Hom.ext {f g : Hom X Y} (h : ∀ c x, f.toState c x = g.toState c x) : f = g := by
  cases f with | mk f _ _ =>
  cases g with | mk g _ _ =>
  have hfg : f = g := funext fun c => funext (h c)
  cases hfg; rfl

/-- Identity deterministic-system morphism. -/
def Hom.id (X : DeterministicSystem D G O) : Hom X X where
  toState := fun _ x => x
  observe_naturality := fun _ _ => rfl
  evaluate_naturality := fun a x => OutcomeDoctrine.Outcome.map_id (X.evaluate a x)

/-- Composition of deterministic-system morphisms. -/
def Hom.comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  toState := fun c x => g.toState c (f.toState c x)
  observe_naturality := fun i x => (g.observe_naturality i _).trans (f.observe_naturality i x)
  evaluate_naturality := fun a x => by
    rw [OutcomeDoctrine.Outcome.map_comp, f.evaluate_naturality, g.evaluate_naturality]

@[simp] theorem Hom.id_toState (c : D.Color) (x : X.State c) :
    (Hom.id X).toState c x = x := rfl

@[simp] theorem Hom.comp_toState (g : Hom Y Z) (f : Hom X Y) (c : D.Color) (x : X.State c) :
    (Hom.comp g f).toState c x = g.toState c (f.toState c x) := rfl

theorem Hom.comp_assoc (h : Hom Z W) (g : Hom Y Z) (f : Hom X Y) :
    Hom.comp h (Hom.comp g f) = Hom.comp (Hom.comp h g) f :=
  Hom.ext fun _ _ => rfl

theorem Hom.id_comp (f : Hom X Y) : Hom.comp (Hom.id Y) f = f :=
  Hom.ext fun _ _ => rfl

theorem Hom.comp_id (f : Hom X Y) : Hom.comp f (Hom.id X) = f :=
  Hom.ext fun _ _ => rfl

/-- Graph fiber of one declared live branch, retaining label and successor as data. -/
structure LiveFiber (X : DeterministicSystem D G O) {c : D.Color}
    (a : G.Generator c) (tag : D.LiveTag a.1) where
  source : X.State c
  label : D.LiveLabel a.1 tag
  next : X.State (D.target a.1 tag)
  realizes : X.evaluate a source = .live tag label next

/-- Graph fiber of one exact nonlive disposition tag. -/
structure NonliveFiber (X : DeterministicSystem D G O) {c : D.Color}
    (a : G.Generator c) (tag : D.NonliveTag a.1) where
  source : X.State c
  payload : D.NonlivePayload a.1 tag
  realizes : X.evaluate a source = .nonlive tag payload

/-- Graph fiber of structural exclusion, separate from semantic nonlive dispositions. -/
structure ExcludedFiber (X : DeterministicSystem D G O) {c : D.Color} (a : G.Generator c) where
  source : X.State c
  witness : D.hasExclusion a.1 = true
  realizes : X.evaluate a source = .excluded witness

/-- Choice-free attempted domain containing the live and semantic nonlive graph fibers. -/
inductive AttemptedDomain (X : DeterministicSystem D G O) {c : D.Color} (a : G.Generator c) where
  | live (tag : D.LiveTag a.1) (entry : LiveFiber X a tag)
  | nonlive (tag : D.NonliveTag a.1) (entry : NonliveFiber X a tag)

namespace AttemptedDomain

variable {c : D.Color} {a : G.Generator c}

/-- Carrier projection of the attempted graph domain. -/
def source (entry : AttemptedDomain X a) : X.State c :=
  match entry with
  | .live _ fiber => fiber.source
  | .nonlive _ fiber => fiber.source

/-- Exact totalized outcome retained by an attempted-domain entry. -/
def outcome (entry : AttemptedDomain X a) : D.Outcome X.State a.1 :=
  match entry with
  | .live tag fiber => .live tag fiber.label fiber.next
  | .nonlive tag fiber => .nonlive tag fiber.payload

/-- Every attempted-domain entry is a graph point of the evaluator. -/
theorem realizes (entry : AttemptedDomain X a) :
    X.evaluate a entry.source = entry.outcome := by
  cases entry with
  | live _ fiber => exact fiber.realizes
  | nonlive _ fiber => exact fiber.realizes

end AttemptedDomain

/-- Exhaustive choice-free classification of a source state as attempted or structurally excluded. -/
inductive AttemptClassification (X : DeterministicSystem D G O) {c : D.Color} (a : G.Generator c) where
  | attempted (entry : AttemptedDomain X a)
  | excluded (entry : ExcludedFiber X a)

/-- Classify a source by directly inspecting its totalized evaluator. -/
def classifyAttempt (X : DeterministicSystem D G O) {c : D.Color} (a : G.Generator c)
    (x : X.State c) : AttemptClassification X a := by
  cases h : X.evaluate a x with
  | live tag label next => exact .attempted (.live tag ⟨x, label, next, h⟩)
  | nonlive tag payload => exact .attempted (.nonlive tag ⟨x, payload, h⟩)
  | excluded witness => exact .excluded ⟨x, witness, h⟩

end DeterministicSystem
end VerificationKernel.Mechanics.Core

end

/-! Finite-horizon signature carriers, canonical truncations, depth signatures, and complete finite futures. -/

section

universe uSemantic uState

namespace VerificationKernel.Mechanics.Core
namespace DeterministicSystem

variable {D : OutcomeDoctrine.{uSemantic}} {G : GeneratorRoster D}
  {O : ObservationDoctrine.{uSemantic, uSemantic} D}

/-- The product of all distinguished observation values at one color. -/
abbrev PresentObservation (O : ObservationDoctrine.{uSemantic, uSemantic} D)
    (c : D.Color) : Type uSemantic :=
  (i : O.Name c) → O.Value (c := c) i

/-- The present observation tuple of a state. -/
def presentSignature (X : DeterministicSystem D G O) {c : D.Color}
    (x : X.State c) : PresentObservation O c :=
  fun i => X.observe i x

/-- Recursive finite-horizon signature carrier recording the present observation tuple
and the adaptive product over the admitted primitive-generator roster. -/
def Horizon (D : OutcomeDoctrine.{uSemantic}) (G : GeneratorRoster D)
    (O : ObservationDoctrine.{uSemantic, uSemantic} D) : Nat -> D.Color -> Type uSemantic
  | 0, c => PresentObservation O c
  | Nat.succ n, c =>
      Prod (PresentObservation O c) ((a : G.Generator c) -> D.Outcome (Horizon D G O n) a.1)

@[simp] theorem horizon_zero (c : D.Color) :
    Horizon D G O 0 c = PresentObservation O c := rfl

@[simp] theorem horizon_succ (n : Nat) (c : D.Color) :
    Horizon D G O (Nat.succ n) c =
      Prod (PresentObservation O c) ((a : G.Generator c) -> D.Outcome (Horizon D G O n) a.1) := rfl

/-- Depth-`n` future signature of a state, mapping only live successors via `Outcome.map`. -/
def depthSignature (X : DeterministicSystem D G O) :
    (n : Nat) -> (c : D.Color) -> X.State c -> Horizon D G O n c
  | 0, _, x => presentSignature X x
  | Nat.succ n, _, x =>
      (presentSignature X x, fun a => OutcomeDoctrine.Outcome.map (depthSignature X n) (X.evaluate a x))

@[simp] theorem depthSignature_zero (X : DeterministicSystem D G O) (c : D.Color) (x : X.State c) :
    depthSignature X 0 c x = presentSignature X x := rfl

@[simp] theorem depthSignature_succ (X : DeterministicSystem D G O) (n : Nat)
    (c : D.Color) (x : X.State c) :
    depthSignature X (Nat.succ n) c x =
      (presentSignature X x, fun a => OutcomeDoctrine.Outcome.map (depthSignature X n) (X.evaluate a x)) := rfl

/-- Canonical truncation from horizon `n + 1` to horizon `n`. -/
def truncate (D : OutcomeDoctrine.{uSemantic}) (G : GeneratorRoster D)
    (O : ObservationDoctrine.{uSemantic, uSemantic} D) :
    (n : Nat) -> (c : D.Color) -> Horizon D G O (Nat.succ n) c -> Horizon D G O n c
  | 0, _, signature => signature.1
  | Nat.succ n, _, signature =>
      (signature.1, fun a => OutcomeDoctrine.Outcome.map (truncate D G O n) (signature.2 a))

@[simp] theorem truncate_zero (c : D.Color) (signature : Horizon D G O 1 c) :
    truncate D G O 0 c signature = signature.1 := rfl

@[simp] theorem truncate_succ (n : Nat) (c : D.Color)
    (signature : Horizon D G O (Nat.succ (Nat.succ n)) c) :
    truncate D G O (Nat.succ n) c signature =
      (signature.1, fun a => OutcomeDoctrine.Outcome.map (truncate D G O n) (signature.2 a)) := rfl

/-- Horizon truncation commutes with every system's recursively defined finite-depth signature. -/
@[simp] theorem truncate_depthSignature (X : DeterministicSystem D G O) (n : Nat)
    (c : D.Color) (x : X.State c) :
    truncate D G O n c (depthSignature X (Nat.succ n) c x) = depthSignature X n c x := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      refine Prod.ext rfl (funext fun a => ?_)
      change OutcomeDoctrine.Outcome.map (truncate D G O n)
          (OutcomeDoctrine.Outcome.map (depthSignature X (Nat.succ n)) (X.evaluate a x)) =
        OutcomeDoctrine.Outcome.map (depthSignature X n) (X.evaluate a x)
      rw [← OutcomeDoctrine.Outcome.map_comp]
      have hfn : (fun d y => truncate D G O n d (depthSignature X (Nat.succ n) d y)) =
          depthSignature X n := funext fun d => funext fun y => ih d y
      rw [hfn]

/-- The countable product of all finite-horizon signature carriers. -/
def CompleteFiniteFuture (D : OutcomeDoctrine.{uSemantic}) (G : GeneratorRoster D)
    (O : ObservationDoctrine.{uSemantic, uSemantic} D) (c : D.Color) : Type uSemantic :=
  (n : Nat) → Horizon D G O n c

/-- The complete finite-future signature `tau = (sigma_n)_{n < omega}`. -/
def completeSignature (X : DeterministicSystem D G O) (c : D.Color) (x : X.State c) :
    CompleteFiniteFuture D G O c :=
  fun n => depthSignature X n c x

@[simp] theorem completeSignature_apply (X : DeterministicSystem D G O) (c : D.Color)
    (x : X.State c) (n : Nat) :
    completeSignature X c x n = depthSignature X n c x := rfl

/-- The finite horizons selected by a complete system signature form the canonical truncation-compatible tower. -/
@[simp] theorem completeSignature_compatible (X : DeterministicSystem D G O) (c : D.Color)
    (x : X.State c) (n : Nat) :
    truncate D G O n c (completeSignature X c x (Nat.succ n)) = completeSignature X c x n :=
  truncate_depthSignature X n c x

end DeterministicSystem
end VerificationKernel.Mechanics.Core

end

/-! Finite-depth equivalence relations, kernel characterization, future congruence, and maximality. -/

section

universe uSemantic uState uIndex

namespace VerificationKernel.Mechanics.Core
namespace DeterministicSystem

variable {D : OutcomeDoctrine.{uSemantic}} {G : GeneratorRoster D}
  {O : ObservationDoctrine.{uSemantic, uSemantic} D} {X : DeterministicSystem D G O}

/-- A color-indexed binary relation on one deterministic system. -/
abbrev RelationFamily (X : DeterministicSystem D G O) :=
  (c : D.Color) → X.State c → X.State c → Prop

/-- Equality of every distinguished present observation. -/
def PresentEquivalent (X : DeterministicSystem D G O) (c : D.Color) (x y : X.State c) : Prop :=
  ∀ i : O.Name c, X.observe i x = X.observe i y

/-- One future-refinement step comparing outcomes via `Outcome.Rel`. -/
def FutureStep (X : DeterministicSystem D G O) (R : RelationFamily X) : RelationFamily X :=
  fun c x y =>
    PresentEquivalent X c x y ∧
      ∀ a : G.Generator c, OutcomeDoctrine.Outcome.Rel R (X.evaluate a x) (X.evaluate a y)

/-- Finite-depth relation tower, beginning at present equality. -/
def DepthRelation (X : DeterministicSystem D G O) : Nat → RelationFamily X
  | 0 => PresentEquivalent X
  | Nat.succ n => FutureStep X (DepthRelation X n)

/-- Equality at every admitted finite horizon. -/
def FutureEquivalent (X : DeterministicSystem D G O) : RelationFamily X :=
  fun c x y => ∀ n, DepthRelation X n c x y

@[simp] theorem depthRelation_zero (c : D.Color) (x y : X.State c) :
    DepthRelation X 0 c x y ↔ PresentEquivalent X c x y := Iff.rfl

@[simp] theorem depthRelation_succ (n : Nat) (c : D.Color) (x y : X.State c) :
    DepthRelation X (Nat.succ n) c x y ↔ FutureStep X (DepthRelation X n) c x y := Iff.rfl

/-- The future step is monotone in its successor relation. -/
theorem futureStep_mono {R S : RelationFamily X} (h : ∀ c x y, R c x y → S c x y) :
    ∀ c x y, FutureStep X R c x y → FutureStep X S c x y :=
  fun _ _ _ hxy => ⟨hxy.1, fun a => OutcomeDoctrine.Outcome.Rel.mono h (hxy.2 a)⟩

private theorem outcomeRel_iff_map_eq_gen {Y : D.Color → Type uSemantic}
    (R : (c : D.Color) → X.State c → X.State c → Prop) (f : (c : D.Color) → X.State c → Y c)
    (hR : ∀ c x y, R c x y ↔ f c x = f c y) {c : D.Color} {a : D.Generator c}
    (u v : D.Outcome X.State a) :
    OutcomeDoctrine.Outcome.Rel R u v ↔
      OutcomeDoctrine.Outcome.map f u = OutcomeDoctrine.Outcome.map f v :=
  ⟨fun huv => (OutcomeDoctrine.Outcome.rel_kernel_iff_map_eq f u v).1
      (OutcomeDoctrine.Outcome.Rel.mono (fun d x y hxy => (hR d x y).1 hxy) huv),
   fun huv => OutcomeDoctrine.Outcome.Rel.mono (fun d x y hxy => (hR d x y).2 hxy)
      ((OutcomeDoctrine.Outcome.rel_kernel_iff_map_eq f u v).2 huv)⟩

/-- Relation lifting against a pointwise kernel is exactly equality after outcome mapping. -/
theorem outcomeRel_iff_map_eq (R : (c : D.Color) → X.State c → X.State c → Prop)
    (f : (c : D.Color) → X.State c → Horizon D G O 0 c)
    (hR : ∀ c x y, R c x y ↔ f c x = f c y) {c : D.Color} {a : D.Generator c}
    (u v : D.Outcome X.State a) :
    OutcomeDoctrine.Outcome.Rel R u v ↔
      OutcomeDoctrine.Outcome.map f u = OutcomeDoctrine.Outcome.map f v :=
  outcomeRel_iff_map_eq_gen R f hR u v

/-- Finite-depth relation is exactly the kernel of the depth signature. -/
theorem finiteDepthKernel (n : Nat) (c : D.Color) (x y : X.State c) :
    DepthRelation X n c x y ↔ depthSignature X n c x = depthSignature X n c y := by
  induction n generalizing c x y with
  | zero => exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  | succ n ih =>
      constructor
      · intro h
        exact Prod.ext (funext h.1) (funext fun a =>
          (outcomeRel_iff_map_eq_gen _ (depthSignature X n) ih _ _).1 (h.2 a))
      · intro h
        exact ⟨fun i => congrFun (congrArg Prod.fst h) i, fun a =>
          (outcomeRel_iff_map_eq_gen _ (depthSignature X n) ih _ _).2
            (congrFun (congrArg Prod.snd h) a)⟩

theorem depthRelation_refl (n : Nat) (c : D.Color) (x : X.State c) :
    DepthRelation X n c x x :=
  (finiteDepthKernel n c x x).2 rfl

theorem depthRelation_symm (n : Nat) {c : D.Color} {x y : X.State c}
    (h : DepthRelation X n c x y) : DepthRelation X n c y x :=
  (finiteDepthKernel n c y x).2 ((finiteDepthKernel n c x y).1 h).symm

theorem depthRelation_trans (n : Nat) {c : D.Color} {x y z : X.State c}
    (hxy : DepthRelation X n c x y) (hyz : DepthRelation X n c y z) :
    DepthRelation X n c x z :=
  (finiteDepthKernel n c x z).2
    (((finiteDepthKernel n c x y).1 hxy).trans ((finiteDepthKernel n c y z).1 hyz))

/-- Every successor horizon refines the preceding horizon. -/
theorem depthRelation_succ_implies (n : Nat) {c : D.Color} {x y : X.State c}
    (h : DepthRelation X (Nat.succ n) c x y) : DepthRelation X n c x y := by
  induction n generalizing c x y with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, fun a => OutcomeDoctrine.Outcome.Rel.mono (fun _ _ _ => ih) (h.2 a)⟩

theorem futureEquivalent_refl (c : D.Color) (x : X.State c) : FutureEquivalent X c x x :=
  fun n => depthRelation_refl n c x

theorem futureEquivalent_symm {c : D.Color} {x y : X.State c}
    (h : FutureEquivalent X c x y) : FutureEquivalent X c y x :=
  fun n => depthRelation_symm n (h n)

theorem futureEquivalent_trans {c : D.Color} {x y z : X.State c}
    (hxy : FutureEquivalent X c x y) (hyz : FutureEquivalent X c y z) :
    FutureEquivalent X c x z :=
  fun n => depthRelation_trans n (hxy n) (hyz n)

/-- Constructor-exact outcome lifting commutes with a nonempty pointwise intersection. -/
theorem outcomeRel_forall_iff {ι : Type uIndex} (i0 : ι)
    (R : ι → (c : D.Color) → X.State c → X.State c → Prop) {c : D.Color} {a : D.Generator c}
    (u v : D.Outcome X.State a) :
    OutcomeDoctrine.Outcome.Rel (fun d x y => ∀ i, R i d x y) u v ↔
      ∀ i, OutcomeDoctrine.Outcome.Rel (R i) u v := by
  refine ⟨fun huv i => OutcomeDoctrine.Outcome.Rel.mono (fun _ _ _ hxy => hxy i) huv, fun h => ?_⟩
  cases h0 : h i0 with
  | live tag label _ => exact .live tag label fun i => by cases h i with | live _ _ hi => exact hi
  | nonlive tag payload => exact .nonlive tag payload
  | excluded left right => exact .excluded left right

/-- The future step commutes pointwise with every explicitly nonempty intersection of relation families. -/
theorem futureStep_forall_iff {ι : Type uIndex} (i0 : ι) (R : ι → RelationFamily X)
    (c : D.Color) (x y : X.State c) :
    FutureStep X (fun d u v => ∀ i, R i d u v) c x y ↔ ∀ i, FutureStep X (R i) c x y :=
  ⟨fun h i => ⟨h.1, fun a => OutcomeDoctrine.Outcome.Rel.mono (fun _ _ _ huv => huv i) (h.2 a)⟩,
   fun h => ⟨(h i0).1, fun a =>
     (outcomeRel_forall_iff i0 R (X.evaluate a x) (X.evaluate a y)).2 fun i => (h i).2 a⟩⟩

/-- The all-finite-horizon relation is a fixed point of one-step future refinement. -/
theorem futureEquivalent_iff_step (c : D.Color) (x y : X.State c) :
    FutureEquivalent X c x y ↔ FutureStep X (FutureEquivalent X) c x y := by
  refine ⟨fun h => ⟨h 0, fun a =>
    (outcomeRel_forall_iff 0 (fun n => DepthRelation X n) (X.evaluate a x) (X.evaluate a y)).2
      fun n => (h (Nat.succ n)).2 a⟩, fun h n => ?_⟩
  cases n with
  | zero => exact h.1
  | succ n => exact ⟨h.1, fun a => OutcomeDoctrine.Outcome.Rel.mono (fun _ _ _ huv => huv n) (h.2 a)⟩

/-- Complete finite-future equality is exactly future equivalence. -/
theorem futureEquivalent_iff_completeSignature_eq (c : D.Color) (x y : X.State c) :
    FutureEquivalent X c x y ↔ completeSignature X c x = completeSignature X c y :=
  ⟨fun h => funext fun n => (finiteDepthKernel n c x y).1 (h n),
   fun h n => (finiteDepthKernel n c x y).2 (congrFun h n)⟩

/-- A structural congruence is defined independently of observations. -/
structure IsStructuralCongruence (X : DeterministicSystem D G O) (R : RelationFamily X) : Prop where
  refl : ∀ c x, R c x x
  symm : ∀ c x y, R c x y → R c y x
  trans : ∀ c x y z, R c x y → R c y z → R c x z
  stable : ∀ {c : D.Color} (a : G.Generator c) {x y : X.State c},
    R c x y → OutcomeDoctrine.Outcome.Rel R (X.evaluate a x) (X.evaluate a y)

/-- Soundness adds the declared present-observation bound. -/
structure IsSoundFutureCongruence (X : DeterministicSystem D G O) (R : RelationFamily X) : Prop
    extends IsStructuralCongruence X R where
  observes : ∀ {c : D.Color} {x y : X.State c}, R c x y → PresentEquivalent X c x y

/-- The all-finite-horizon relation is a sound structural congruence. -/
theorem futureEquivalent_sound : IsSoundFutureCongruence X (FutureEquivalent X) where
  refl := futureEquivalent_refl
  symm := fun _ _ _ => futureEquivalent_symm
  trans := fun _ _ _ _ => futureEquivalent_trans
  stable := fun {_} a {_ _} hxy => ((futureEquivalent_iff_step _ _ _).1 hxy).2 a
  observes := fun {_ _ _} hxy => hxy 0

/-- Every sound typed future congruence lies inside the complete-future relation. -/
theorem soundCongruence_le_futureEquivalent {R : RelationFamily X}
    (hR : IsSoundFutureCongruence X R) :
    ∀ c x y, R c x y → FutureEquivalent X c x y := by
  intro c x y hxy n
  induction n generalizing c x y with
  | zero => exact hR.observes hxy
  | succ n ih =>
      exact ⟨hR.observes hxy,
        fun a => OutcomeDoctrine.Outcome.Rel.mono (fun d u v => ih d u v) (hR.stable a hxy)⟩

end DeterministicSystem
end VerificationKernel.Mechanics.Core

end

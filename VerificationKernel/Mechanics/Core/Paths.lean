import VerificationKernel.Mechanics.Core.System

/-!
# Literal typed paths and realized histories

Assistant-level encoding of `FMF-LOCAL-004`.

The path syntax is the free, proof-erased syntax on admitted live branches.
It retains literal generator and live-tag provenance and never quotients paths
by equality of their realized endpoint action.  Realized histories then keep
semantic attempts separate from structural exclusion:

* `LIVE` is a completed live thread;
* `NONLIVE_STOPPED` is a live prefix followed by one exact semantic nonlive
  outcome; and
* `EXCLUDED` is an availability/query witness and is not an attempted trace.

No stopped or excluded record contains a successor beyond its stopping/query
position.
-/

universe uDoctrine uObservation uState

namespace VerificationKernel.Mechanics.Core

variable
    {D : OutcomeDoctrine.{uDoctrine}}
    {G : GeneratorRoster D}
    {O : ObservationDoctrine.{uDoctrine, uObservation} D}
    {X : DeterministicSystem.{uDoctrine, uState, uObservation} D G O}

/-- One literal admitted live branch leaving `source`.  The target color is
computed from the retained generator and live tag; no target-equality witness
is stored. -/
structure LiveEdge
    (G : GeneratorRoster D)
    (source : D.Color) where
  generator : G.Generator source
  tag : D.LiveTag generator.1

namespace LiveEdge

/-- Target color of a literal live edge. -/
def target
    {source : D.Color}
    (edge : LiveEdge G source) :
    D.Color :=
  D.target edge.generator.1 edge.tag

end LiveEdge

/-- Proof-erased free typed live-path syntax.

`cons edge tail` executes `edge` first and then `tail`.  Since this is an
inductive syntax rather than an endpoint-map quotient, literal generator/tag
words, word length, and factorization remain data. -/
inductive Path
    (G : GeneratorRoster D) :
    D.Color -> D.Color -> Type uDoctrine where
  | nil (c : D.Color) : Path G c c
  | cons
      {c d : D.Color}
      (edge : LiveEdge G c)
      (tail : Path G edge.target d) :
      Path G c d

namespace Path

variable
    {c d e f : D.Color}
    {G : GeneratorRoster D}

/-- The one-edge literal path. -/
def single
    (edge : LiveEdge G c) :
    Path G c edge.target :=
  .cons edge (.nil edge.target)

/-- Execute `left` first, then `right`. -/
def append :
    {c d e : D.Color} ->
    Path G c d -> Path G d e -> Path G c e
  | _, _, _, .nil _, right => right
  | _, _, _, .cons edge tail, right => .cons edge (append tail right)

/-- Composition in the requested convention: `q comp p` means execute `p`
first and then `q`, i.e. the mathematical composite `q o p`. -/
def comp
    (q : Path G d e)
    (p : Path G c d) :
    Path G c e :=
  append p q

/-- Literal word length. -/
def length :
    {c d : D.Color} -> Path G c d -> Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ tail => tail.length + 1

@[simp] theorem nil_append
    (right : Path G c d) :
    append (.nil c) right = right :=
  rfl

@[simp] theorem append_nil
    (path : Path G c d) :
    append path (.nil d) = path := by
  induction path with
  | nil _ =>
      rfl
  | cons edge tail ih =>
      exact congrArg (fun suffix => Path.cons edge suffix) ih

theorem append_assoc
    (first : Path G c d)
    (second : Path G d e)
    (third : Path G e f) :
    append (append first second) third =
      append first (append second third) := by
  induction first with
  | nil _ =>
      rfl
  | cons edge tail ih =>
      exact congrArg (fun suffix => Path.cons edge suffix) (ih second)

@[simp] theorem comp_identity_after
    (path : Path G c d) :
    comp (.nil d) path = path :=
  append_nil path

@[simp] theorem comp_identity_before
    (path : Path G c d) :
    comp path (.nil c) = path :=
  rfl

theorem comp_assoc
    (third : Path G e f)
    (second : Path G d e)
    (first : Path G c d) :
    comp third (comp second first) =
      comp (comp third second) first :=
  append_assoc first second third

@[simp] theorem length_nil :
    length (.nil c : Path G c c) = 0 :=
  rfl

@[simp] theorem length_cons
    (edge : LiveEdge G c)
    (tail : Path G edge.target d) :
    length (.cons edge tail) = length tail + 1 :=
  rfl

@[simp] theorem length_append
    (left : Path G c d)
    (right : Path G d e) :
    length (append left right) = length left + length right := by
  induction left with
  | nil _ =>
      exact (Nat.zero_add _).symm
  | cons edge tail ih =>
      change
        length (append tail right) + 1 =
          (length tail + 1) + length right
      rw [ih]
      exact Nat.add_right_comm _ _ _

@[simp] theorem length_comp
    (q : Path G d e)
    (p : Path G c d) :
    length (comp q p) = length p + length q :=
  length_append p q

/-- A literal factorization of a path through an intermediate color.  Both
factors remain data; the equation only certifies that they reconstruct the
given syntax. -/
structure Factorization
    (path : Path G c e) where
  middle : D.Color
  left : Path G c middle
  right : Path G middle e
  factors : append left right = path

/-- Factorization at the source identity. -/
def factorAtSource
    (path : Path G c d) :
    Factorization path where
  middle := c
  left := .nil c
  right := path
  factors := rfl

/-- Factorization at the target identity. -/
def factorAtTarget
    (path : Path G c d) :
    Factorization path where
  middle := d
  left := path
  right := .nil d
  factors := append_nil path

end Path

/-- A realized completed-live trajectory for one literal path and initial
state.  Every constructor retains the emitted label and intermediate successor.
The evaluator equality is proposition-valued, so its proof is erased from
thread identity. -/
inductive LiveThread
    (X : DeterministicSystem.{uDoctrine, uState, uObservation} D G O) :
    {c d : D.Color} -> Path G c d -> X.State c ->
      Type (max uDoctrine uState) where
  | nil
      {c : D.Color}
      (x : X.State c) :
      LiveThread X (.nil c) x
  | cons
      {c d : D.Color}
      (edge : LiveEdge G c)
      (tailPath : Path G edge.target d)
      {x : X.State c}
      (label : D.LiveLabel edge.generator.1 edge.tag)
      (next : X.State edge.target)
      (realizes :
        X.evaluate edge.generator x =
          .live edge.tag label next)
      (tail : LiveThread X tailPath next) :
      LiveThread X (.cons edge tailPath) x

namespace LiveThread

variable
    {c d e f : D.Color}
    {p : Path G c d}
    {q : Path G d e}
    {r : Path G e f}
    {x : X.State c}

/-- Ending state of a completed live thread. -/
def finish :
    {c d : D.Color} ->
    {path : Path G c d} ->
    {start : X.State c} ->
    LiveThread X path start ->
    X.State d
  | _, _, _, _, .nil start => start
  | _, _, _, _, .cons _ _ _ _ _ tail => finish tail

/-- Number of realized live steps, definitionally tied to the literal path. -/
def length
    {path : Path G c d}
    {start : X.State c}
    (_thread : LiveThread X path start) :
    Nat :=
  path.length

/-- Every nonempty realized thread exposes the evaluator equation for its
literal first generator/tag. -/
theorem head_realizes
    {edge : LiveEdge G c}
    {tailPath : Path G edge.target d}
    {start : X.State c}
    (thread : LiveThread X (.cons edge tailPath) start) :
    Exists fun label : D.LiveLabel edge.generator.1 edge.tag =>
      Exists fun next : X.State edge.target =>
        X.evaluate edge.generator start =
          .live edge.tag label next := by
  cases thread with
  | cons _ _ label next realizes _ =>
      exact Exists.intro label (Exists.intro next realizes)

/-- Realize a one-edge thread directly from the graph fiber of an evaluator. -/
def ofLiveFiber
    {a : G.Generator c}
    {tag : D.LiveTag a.1}
    (entry : DeterministicSystem.LiveFiber X a tag) :
    LiveThread X
      (Path.single ({ generator := a, tag := tag } : LiveEdge G c))
      entry.source :=
  .cons
    ({ generator := a, tag := tag } : LiveEdge G c)
    (.nil (D.target a.1 tag))
    entry.label
    entry.next
    entry.realizes
    (.nil entry.next)

/-- Concatenate realized threads in the same order as `Path.append`. -/
def append :
    {c d : D.Color} ->
    {path : Path G c d} ->
    {start : X.State c} ->
    (left : LiveThread X path start) ->
    {e : D.Color} ->
    {suffix : Path G d e} ->
    (right : LiveThread X suffix left.finish) ->
    LiveThread X (Path.append path suffix) start
  | _, _, _, _, .nil _, _, _, right =>
      right
  | _, _, _, _, .cons edge tailPath label next realizes tail,
      _, suffix, right =>
      .cons edge (Path.append tailPath suffix) label next realizes
        (append tail right)

/-- Transport a thread only along literal path equality. -/
def castPath
    {path path' : Path G c d}
    {start : X.State c}
    (h : path = path')
    (thread : LiveThread X path start) :
    LiveThread X path' start :=
  h ▸ thread

/-- Transport the initial state index without altering trajectory data. -/
def castStart
    {path : Path G c d}
    {start start' : X.State c}
    (h : start = start')
    (thread : LiveThread X path start) :
    LiveThread X path start' :=
  h ▸ thread

/-- Determinism makes a realized label/state trajectory unique for a fixed
literal path and initial state. -/
theorem unique
    {path : Path G c d}
    {start : X.State c}
    (left right : LiveThread X path start) :
    left = right := by
  induction left with
  | nil _ =>
      cases right
      rfl
  | cons edge tailPath label next realizes tail ih =>
      cases right with
      | cons _ _ label' next' realizes' tail' =>
          have outcomeEq :
              (OutcomeDoctrine.Outcome.live
                edge.tag label next :
                D.Outcome X.State edge.generator.1) =
              .live edge.tag label' next' :=
            realizes.symm.trans realizes'
          injection outcomeEq with tagEq labelEq nextEq
          cases labelEq
          cases nextEq
          have tailEq : tail = tail' := ih tail'
          subst tailEq
          rfl

instance instSubsingleton
    {path : Path G c d}
    {start : X.State c} :
    Subsingleton (LiveThread X path start) :=
  ⟨unique⟩

/-- Concatenation ends where its right-hand thread ends. -/
@[simp] theorem finish_append
    (left : LiveThread X p x)
    (right : LiveThread X q left.finish) :
    (append left right).finish = right.finish := by
  induction left with
  | nil _ =>
      rfl
  | cons edge tailPath label next realizes tail ih =>
      exact ih right

@[simp] theorem length_append
    (left : LiveThread X p x)
    (right : LiveThread X q left.finish) :
    (append left right).length = left.length + right.length :=
  Path.length_append p q

@[simp] theorem append_nil_thread
    (thread : LiveThread X p x) :
    castPath (Path.append_nil p)
      (append thread (.nil thread.finish)) =
    thread :=
  Subsingleton.elim _ _

@[simp] theorem nil_append_thread
    (thread : LiveThread X p x) :
    append (.nil x) thread = thread :=
  rfl

theorem append_assoc_thread
    (first : LiveThread X p x)
    (second : LiveThread X q first.finish)
    (third : LiveThread X r second.finish) :
    castPath (Path.append_assoc p q r)
      (append (append first second)
        (castStart (finish_append first second).symm third)) =
    append first (append second third) :=
  Subsingleton.elim _ _

end LiveThread

/-- A completed live history.  Its endpoint color, literal word, realized
labels, intermediate states, and ending state are all recoverable from the
stored path and thread. -/
structure CompletedLive
    (X : DeterministicSystem.{uDoctrine, uState, uObservation} D G O)
    {c : D.Color}
    (start : X.State c) where
  endpointColor : D.Color
  path : Path G c endpointColor
  thread : LiveThread X path start

namespace CompletedLive

variable
    {c : D.Color}
    {start : X.State c}

/-- Ending live state. -/
def finish
    (record : CompletedLive X start) :
    X.State record.endpointColor :=
  record.thread.finish

/-- Literal live-word length. -/
def length
    (record : CompletedLive X start) :
    Nat :=
  record.path.length

/-- Empty completed history at a state. -/
def identity
    (start : X.State c) :
    CompletedLive X start where
  endpointColor := c
  path := .nil c
  thread := .nil start

end CompletedLive

/-- An attempted trace which stops at its first exact semantic nonlive
outcome.  There is deliberately no target color or successor-state field after
the attempted generator. -/
structure NonliveStopped
    (X : DeterministicSystem.{uDoctrine, uState, uObservation} D G O)
    {c : D.Color}
    (start : X.State c) where
  livePrefix : CompletedLive X start
  generator : G.Generator livePrefix.endpointColor
  disposition : D.NonliveTag generator.1
  payload : D.NonlivePayload generator.1 disposition
  realizes :
    X.evaluate generator livePrefix.finish =
      .nonlive disposition payload

namespace NonliveStopped

variable
    {c : D.Color}
    {start : X.State c}

/-- State at which the final semantic attempt is made. -/
def stopPosition
    (record : NonliveStopped X start) :
    X.State record.livePrefix.endpointColor :=
  record.livePrefix.finish

/-- Number of completed live steps before the nonlive attempt. -/
def stoppingDepth
    (record : NonliveStopped X start) :
    Nat :=
  record.livePrefix.length

/-- Word length including the final attempted generator. -/
def attemptedLength
    (record : NonliveStopped X start) :
    Nat :=
  record.stoppingDepth + 1

/-- The stored disposition and payload are exactly the evaluator result at the
stopping position. -/
theorem evaluator_eq
    (record : NonliveStopped X start) :
    X.evaluate record.generator record.stopPosition =
      .nonlive record.disposition record.payload :=
  record.realizes

end NonliveStopped

/-- Structural availability/query record.  It has a live prefix and exact
exclusion witness, but it is not an attempted trace and has no successor. -/
structure ExcludedQuery
    (X : DeterministicSystem.{uDoctrine, uState, uObservation} D G O)
    {c : D.Color}
    (start : X.State c) where
  livePrefix : CompletedLive X start
  generator : G.Generator livePrefix.endpointColor
  witness : D.hasExclusion generator.1 = true
  realizes :
    X.evaluate generator livePrefix.finish =
      .excluded witness

namespace ExcludedQuery

variable
    {c : D.Color}
    {start : X.State c}

/-- State at which availability is queried. -/
def queryPosition
    (record : ExcludedQuery X start) :
    X.State record.livePrefix.endpointColor :=
  record.livePrefix.finish

/-- Number of completed live steps before the structural query. -/
def queryDepth
    (record : ExcludedQuery X start) :
    Nat :=
  record.livePrefix.length

/-- The stored structural marker is exactly the evaluator result at the query
position. -/
theorem evaluator_eq
    (record : ExcludedQuery X start) :
    X.evaluate record.generator record.queryPosition =
      .excluded record.witness :=
  record.realizes

end ExcludedQuery

/-- The complete finite realized-history/availability record, with the three
semantically distinct constructors required by the deterministic core. -/
inductive History
    (X : DeterministicSystem.{uDoctrine, uState, uObservation} D G O)
    {c : D.Color}
    (start : X.State c) :
    Type (max uDoctrine uState) where
  | LIVE
      (record : CompletedLive X start)
  | NONLIVE_STOPPED
      (record : NonliveStopped X start)
  | EXCLUDED
      (record : ExcludedQuery X start)

/-- Attempted-trace semantics has exactly two constructors.  In particular,
there is no constructor accepting an `ExcludedQuery`. -/
inductive AttemptedTrace
    (X : DeterministicSystem.{uDoctrine, uState, uObservation} D G O)
    {c : D.Color}
    (start : X.State c) :
    Type (max uDoctrine uState) where
  | LIVE
      (record : CompletedLive X start)
  | NONLIVE_STOPPED
      (record : NonliveStopped X start)

namespace AttemptedTrace

variable
    {c : D.Color}
    {start : X.State c}

/-- Forget only the attempted-trace wrapper; no semantic data are erased. -/
def toHistory :
    AttemptedTrace X start -> History X start
  | .LIVE record => .LIVE record
  | .NONLIVE_STOPPED record => .NONLIVE_STOPPED record

end AttemptedTrace

namespace History

variable
    {c : D.Color}
    {start : X.State c}

/-- Partial projection to attempted-trace semantics.  Structural exclusion is
the unique constructor mapped to `none`. -/
def toAttempted? :
    History X start -> Option (AttemptedTrace X start)
  | .LIVE record => some (.LIVE record)
  | .NONLIVE_STOPPED record => some (.NONLIVE_STOPPED record)
  | .EXCLUDED _ => none

@[simp] theorem live_toAttempted
    (record : CompletedLive X start) :
    toAttempted? (.LIVE record) = some (.LIVE record) :=
  rfl

@[simp] theorem stopped_toAttempted
    (record : NonliveStopped X start) :
    toAttempted? (.NONLIVE_STOPPED record) =
      some (.NONLIVE_STOPPED record) :=
  rfl

@[simp] theorem excluded_not_attempted
    (record : ExcludedQuery X start) :
    toAttempted? (.EXCLUDED record) = none :=
  rfl

end History

end VerificationKernel.Mechanics.Core

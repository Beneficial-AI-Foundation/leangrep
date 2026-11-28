import Leangrep.RegexAutomata.Nfa.Thompson.Builder
import Leangrep.RegexAutomata.Nfa.Thompson.LiteralTrie
import LeangrepProofs.RegexSyntax.Hir
import LeangrepProofs.RegexAutomata.Nfa.Thompson.Nfa

/-!
# The builder's semantics, and the invariant of a compiled fragment (PLAN.md P20.13)

`Builder.Step`, `Builder.Path` and `Builder.PathTo` give the moves of a thread over the states of a
`Builder` (`Builder.State`, before `build` removes the empty states): `empty` is an epsilon step,
`union` and `unionReverse` have the same set of alternates, `captureStart` and `captureEnd` are
epsilon steps. They are the moves of `NFA.Step` (`Nfa.lean`) before the renumbering; the lemma that
`Builder.build` keeps the paths between the states it keeps is the task P20.13c's.

**The fragment invariant** (`Frag`). The compiler (`Compiler.lean`) builds a `ThompsonRef`, a
sub-graph with a `start` and an `end`, by pushing states and patching: `end` has one outgoing
edge that a later `patch` sets (a `byteRange`, `look`, `empty` or capture state: its stored `next` is
a placeholder) or adds (a union state: one alternate). `Frag sts r lo hi R` says, for the states
`lo ≤ u < hi` that the fragment pushed:
* every edge stays inside the range, except the one `patch r.end t` makes (`closed`);
* for every target `t` outside the range and every array `sts'` that agrees with `sts` patched
  at `r.end` to `t` *on the range*, the paths from `start` that reach `t` for the first time at
  `e` are exactly the pairs `R s e` (`sem`, `PathTo`).
Only the range's own states are read, so the invariant survives the builder growing afterwards:
more states pushed, other states patched (`Frag.mono`). A fragment that is part of a bigger one
is read in the bigger one's graph through the same `t`: the loop-backs of repetitions and the later
patches of its `end` cannot confuse it, because a path is cut at its first arrival at `t`.

Structure after lean-regex (`reference/lean-regex`, commit `b268c97`, Apache-2.0):
`correctness/RegexCorrectness/NFA/Semantics/Path.lean` (`NFA.Step`, `NFA.Path`: a relation per kind
of state and its reflexive-transitive closure) and
`correctness/RegexCorrectness/NFA/Semantics/ProofData.lean` with `ProofData/` (the invariant of a
compiled sub-automaton that survives later growth of the array: here `Frag.mono`, where lean-regex
has `NFA.le` and `ProofData`). Nothing is copied: that NFA is built by continuation, not by
patching, has no byte ranges, sparse states or look-around matchers, and its library needs Mathlib
(D-020).

Main definitions: `Builder.State.succs`, `Builder.Step`, `Builder.Path`, `Builder.PathTo`,
`Builder.patchState`, `Builder.patchAt`, `Builder.Frag`, `Builder.Compiled`.
-/
namespace Leangrep.RegexAutomata.Nfa.Thompson
open Leangrep.RegexSyntax Leangrep.RegexSyntax.Hir
open Leangrep.RegexAutomata.Util.Look (LookMatcher)

namespace Builder

/-- The states a builder state moves to (the stored `next` of a state not yet patched included). -/
def State.succs : Builder.State → List StateID
  | .empty next => [next]
  | .byteRange t => [t.next]
  | .sparse ts => ts.toList.map (·.next)
  | .look _ next => [next]
  | .captureStart _ _ next => [next]
  | .captureEnd _ _ next => [next]
  | .union alts => alts.toList
  | .unionReverse alts => alts.toList
  | .fail | .match _ => []

/-- One move of a thread from `(state, position)` over a builder's states `sts`. Byte moves read
`hay`; look moves ask `lm` with `hs` as the haystack's logical start. `empty` and the two capture
states move without reading; `union` and `unionReverse` move to any alternate. After
`Builder.patch`, a state moves to the target it was patched to. -/
inductive Step (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (sts : Array Builder.State) :
    StateID × Nat → StateID × Nat → Prop
  | empty (sid next : StateID) (i : Nat) (h : sts[sid.asUsize]? = some (.empty next)) :
      Step lm hay hs sts (sid, i) (next, i)
  | byteRange (sid : StateID) (t : Transition) (i : Nat) (b : UInt8)
      (h : sts[sid.asUsize]? = some (.byteRange t)) (hb : BytesAt hay i [b])
      (hr : t.start ≤ b ∧ b ≤ t.end) : Step lm hay hs sts (sid, i) (t.next, i + 1)
  | sparse (sid : StateID) (ts : Array Transition) (t : Transition) (i : Nat) (b : UInt8)
      (h : sts[sid.asUsize]? = some (.sparse ts)) (ht : t ∈ ts.toList) (hb : BytesAt hay i [b])
      (hr : t.start ≤ b ∧ b ≤ t.end) : Step lm hay hs sts (sid, i) (t.next, i + 1)
  | look (sid : StateID) (l : Look) (next : StateID) (i : Nat)
      (h : sts[sid.asUsize]? = some (.look l next)) (hl : lm.matches l hay i hs = true) :
      Step lm hay hs sts (sid, i) (next, i)
  | captureStart (sid : StateID) (pid : PatternID) (g : SmallIndex) (next : StateID) (i : Nat)
      (h : sts[sid.asUsize]? = some (.captureStart pid g next)) :
      Step lm hay hs sts (sid, i) (next, i)
  | captureEnd (sid : StateID) (pid : PatternID) (g : SmallIndex) (next : StateID) (i : Nat)
      (h : sts[sid.asUsize]? = some (.captureEnd pid g next)) :
      Step lm hay hs sts (sid, i) (next, i)
  | union (sid : StateID) (alts : Array StateID) (next : StateID) (i : Nat)
      (h : sts[sid.asUsize]? = some (.union alts)) (hn : next ∈ alts.toList) :
      Step lm hay hs sts (sid, i) (next, i)
  | unionReverse (sid : StateID) (alts : Array StateID) (next : StateID) (i : Nat)
      (h : sts[sid.asUsize]? = some (.unionReverse alts)) (hn : next ∈ alts.toList) :
      Step lm hay hs sts (sid, i) (next, i)

/-- Zero or more moves. -/
inductive Path (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (sts : Array Builder.State) :
    StateID × Nat → StateID × Nat → Prop
  | refl (x : StateID × Nat) : Path lm hay hs sts x x
  | step (x y z : StateID × Nat) (h1 : Step lm hay hs sts x y) (h2 : Path lm hay hs sts y z) :
      Path lm hay hs sts x z

/-- One or more moves from `x` that first reach the state `t` with their last move, at position
`e`: no state before the last, `x` included, is `t`. It is what a fragment's `end` exit reads:
the target `t` of the patch is where the fragment's part of a path stops. -/
inductive PathTo (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (sts : Array Builder.State)
    (t : StateID) : StateID × Nat → Nat → Prop
  | last (x : StateID × Nat) (e : Nat) (hx : x.1 ≠ t) (h : Step lm hay hs sts x (t, e)) :
      PathTo lm hay hs sts t x e
  | step (x y : StateID × Nat) (e : Nat) (hx : x.1 ≠ t) (h : Step lm hay hs sts x y)
      (h2 : PathTo lm hay hs sts t y e) : PathTo lm hay hs sts t x e

/-- What `Builder.patch` does to the state it patches: set its `next`, or add an alternate. A
match, fail or sparse state is left alone (`patch` panics on a sparse one). -/
def patchState (t : StateID) : Builder.State → Builder.State
  | .empty _ => .empty t
  | .byteRange trans => .byteRange { trans with next := t }
  | .look lk _ => .look lk t
  | .union alts => .union (alts.push t)
  | .unionReverse alts => .unionReverse (alts.push t)
  | .captureStart pid gi _ => .captureStart pid gi t
  | .captureEnd pid gi _ => .captureEnd pid gi t
  | st => st

/-- The states after `patch f t`. -/
def patchAt (sts : Array Builder.State) (f t : StateID) : Array Builder.State :=
  sts.modify f.asUsize (patchState t)

theorem patchAt_size (sts : Array Builder.State) (f t : StateID) :
    (patchAt sts f t).size = sts.size := by
  simp [patchAt]

theorem patchAt_getElem? (sts : Array Builder.State) (f t : StateID) (u : Nat) :
    (patchAt sts f t)[u]? = if f.asUsize = u then (sts[u]?).map (patchState t) else sts[u]? := by
  simp only [patchAt, Array.getElem?_modify]

/-- A move starts at a state of `sts` and ends at one of its successors. -/
theorem Step.succ {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {u v : StateID} {i j : Nat} (h : Step lm hay hs sts (u, i) (v, j)) :
    ∃ st, sts[u.asUsize]? = some st ∧ v ∈ st.succs := by
  cases h with
  | empty _ next _ h => exact ⟨_, h, by simp [State.succs]⟩
  | byteRange _ t _ _ h => exact ⟨_, h, by simp [State.succs]⟩
  | sparse _ ts t _ _ h ht => exact ⟨_, h, by simp [State.succs]; exact ⟨t, by simpa using ht, rfl⟩⟩
  | look _ l next _ h => exact ⟨_, h, by simp [State.succs]⟩
  | captureStart _ _ _ next _ h => exact ⟨_, h, by simp [State.succs]⟩
  | captureEnd _ _ _ next _ h => exact ⟨_, h, by simp [State.succs]⟩
  | union _ alts next _ h hn => exact ⟨_, h, by simpa [State.succs] using hn⟩
  | unionReverse _ alts next _ h hn => exact ⟨_, h, by simpa [State.succs] using hn⟩

/-- A path that first reaches `t` is a path. -/
theorem PathTo.toPath {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {t : StateID} {x : StateID × Nat} {e : Nat} (h : PathTo lm hay hs sts t x e) :
    Path lm hay hs sts x (t, e) := by
  induction h with
  | last x e _ h => exact .step _ _ _ h (.refl _)
  | step x y e _ h _ ih => exact .step _ _ _ h ih

/-- The first arrival at the exit `t1` of a region cuts a path to `t` in two. `X` is the region (it
holds `x`'s state, and not `t` or `t1`); every move out of it stays in it or goes to `t1`. -/
theorem PathTo.split {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    (X : StateID → Prop) (t1 t : StateID) (htt1 : t ≠ t1) (ht : ¬ X t) (ht1 : ¬ X t1)
    (hX : ∀ u i v j, X u → Step lm hay hs sts (u, i) (v, j) → X v ∨ v = t1)
    {x : StateID × Nat} {e : Nat} (hx : X x.1) (h : PathTo lm hay hs sts t x e) :
    ∃ k, PathTo lm hay hs sts t1 x k ∧ PathTo lm hay hs sts t (t1, k) e := by
  induction h with
  | last x e hxt h =>
    rcases hX x.1 x.2 t e hx h with h' | h'
    · exact absurd h' ht
    · exact absurd h' htt1
  | step x y e hxt h h2 ih =>
    rcases hX x.1 x.2 y.1 y.2 hx h with h' | h'
    · obtain ⟨k, hk1, hk2⟩ := ih h'
      exact ⟨k, .step x y k (fun hc => ht1 (hc ▸ hx)) h hk1, hk2⟩
    · refine ⟨y.2, .last x y.2 (fun hc => ht1 (hc ▸ hx)) ?_, ?_⟩
      · rw [← h']; exact h
      · rw [← h']; exact h2

/-- Conversely, a path from `x` to `t1` inside the region, followed by a path from `t1` to `t`, is a
path to `t` that never meets `t` before its end. -/
theorem PathTo.append {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    (X : StateID → Prop) (t1 t : StateID) (ht : ¬ X t)
    (hX : ∀ u i v j, X u → Step lm hay hs sts (u, i) (v, j) → X v ∨ v = t1)
    {x : StateID × Nat} {k e : Nat} (hx : X x.1) (h1 : PathTo lm hay hs sts t1 x k)
    (h2 : PathTo lm hay hs sts t (t1, k) e) : PathTo lm hay hs sts t x e := by
  induction h1 with
  | last x k hxt1 h =>
    exact .step x (t1, k) e (fun hc => ht (hc ▸ hx)) h h2
  | step x y k hxt1 h h1 ih =>
    rcases hX x.1 x.2 y.1 y.2 hx h with h' | h'
    · exact .step x y e (fun hc => ht (hc ▸ hx)) h (ih h' h2)
    · exact absurd h' (by
        intro h''
        -- `y` is `t1`, which `PathTo t1 y k` forbids at its start
        cases h1 with
        | last _ _ hy _ => exact hy h''
        | step _ _ _ hy _ _ => exact hy h'')

/-- The states `lo ≤ u < hi`. -/
def InRange (lo hi : Nat) (sid : StateID) : Prop := lo ≤ sid.asUsize ∧ sid.asUsize < hi

/-- The invariant of a fragment `r` that pushed the states `lo ≤ u < hi` of `sts` (PLAN.md P20.13):
its edges stay in the range but for the exit patch of `r.end` (`closed`), and for every `t`
outside the range and every array that agrees with `patchAt sts r.end t` on the range, the paths
from `r.start` at `s` that first reach `t` at `e` are the pairs `R s e` (`sem`). `end` is not a
sparse state (`Builder.patch` panics on one). -/
structure Frag (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (sts : Array Builder.State)
    (r : ThompsonRef) (lo hi : Nat) (R : Nat → Nat → Prop) : Prop where
  hi_le : hi ≤ sts.size
  start_mem : InRange lo hi r.start
  end_mem : InRange lo hi r.end
  end_not_sparse : ∀ ts, sts[r.end.asUsize]? ≠ some (.sparse ts)
  closed : ∀ (t : StateID) (u : Nat), lo ≤ u → u < hi → ∀ st, (patchAt sts r.end t)[u]? = some st →
    ∀ n ∈ st.succs, InRange lo hi n ∨ n = t
  sem : ∀ (t : StateID) (sts' : Array Builder.State), ¬ InRange lo hi t →
    (∀ u, lo ≤ u → u < hi → sts'[u]? = (patchAt sts r.end t)[u]?) →
    ∀ s e, PathTo lm hay hs sts' t (r.start, s) e ↔ R s e

/-- The invariant only reads the range: it holds in any array that has the same states there. -/
theorem Frag.mono {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts sts2 : Array Builder.State}
    {r : ThompsonRef} {lo hi : Nat} {R : Nat → Nat → Prop} (h : Frag lm hay hs sts r lo hi R)
    (hle : hi ≤ sts2.size) (hag : ∀ u, lo ≤ u → u < hi → sts2[u]? = sts[u]?) :
    Frag lm hay hs sts2 r lo hi R := by
  have key : ∀ (t : StateID) u, lo ≤ u → u < hi →
      (patchAt sts2 r.end t)[u]? = (patchAt sts r.end t)[u]? := by
    intro t u h1 h2
    rw [patchAt_getElem?, patchAt_getElem?, hag u h1 h2]
  refine ⟨hle, h.start_mem, h.end_mem, ?_, ?_, ?_⟩
  · intro ts hc
    exact h.end_not_sparse ts (by rw [← hag _ h.end_mem.1 h.end_mem.2]; exact hc)
  · intro t u h1 h2 st hst
    exact h.closed t u h1 h2 st (by rw [← key t u h1 h2]; exact hst)
  · intro t sts' ht hag' s e
    exact h.sem t sts' ht (fun u h1 h2 => by rw [hag' u h1 h2, key t u h1 h2]) s e

/-- Two fragments one after the other: `r1` pushed `lo ≤ u < m`, then `r2` pushed `m ≤ u < hi`
without touching the first's states (`hag`), and `r1.end` is patched to `r2.start`. The result is
a fragment from `r1.start` to `r2.end` whose language is the composition of the two. This is the
heart of `cConcat`. After lean-regex's `compile` of a concatenation (`NFA/Compile.lean`: there
the second part is compiled first and its start is the first's `next`). -/
theorem Frag.append {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {A B : Array Builder.State}
    {r1 r2 : ThompsonRef} {lo m hi : Nat} {R1 R2 : Nat → Nat → Prop}
    (h1 : Frag lm hay hs A r1 lo m R1) (h2 : Frag lm hay hs B r2 m hi R2)
    (hag : ∀ u, lo ≤ u → u < m → B[u]? = A[u]?) :
    Frag lm hay hs (patchAt B r1.end r2.start) ⟨r1.start, r2.end⟩ lo hi
      (fun s e => ∃ k, R1 s k ∧ R2 k e) := by
  have e1 := h1.end_mem
  have e2 := h2.end_mem
  have s1 := h1.start_mem
  have s2 := h2.start_mem
  unfold InRange at e1 e2 s1 s2
  have hne : r1.end.asUsize ≠ r2.end.asUsize := by omega
  -- the states of the combined array, on each half of the range
  have agree1 : ∀ (t : StateID) (X : Array Builder.State),
      (∀ u, lo ≤ u → u < hi → X[u]? = (patchAt (patchAt B r1.end r2.start) r2.end t)[u]?) →
      ∀ u, lo ≤ u → u < m → X[u]? = (patchAt A r1.end r2.start)[u]? := by
    intro t X hX u hu1 hu2
    rw [hX u hu1 (by omega), patchAt_getElem?, patchAt_getElem?, patchAt_getElem?, hag u hu1 hu2]
    have : r2.end.asUsize ≠ u := by omega
    simp [this]
  have agree2 : ∀ (t : StateID) (X : Array Builder.State),
      (∀ u, lo ≤ u → u < hi → X[u]? = (patchAt (patchAt B r1.end r2.start) r2.end t)[u]?) →
      ∀ u, m ≤ u → u < hi → X[u]? = (patchAt B r2.end t)[u]? := by
    intro t X hX u hu1 hu2
    rw [hX u (by omega) hu2, patchAt_getElem?, patchAt_getElem?, patchAt_getElem?]
    have : r1.end.asUsize ≠ u := by omega
    simp [this]
  have nr1 : ¬ InRange lo m r2.start := by unfold InRange; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [patchAt_size]; exact h2.hi_le
  · show lo ≤ r1.start.asUsize ∧ r1.start.asUsize < hi
    omega
  · show lo ≤ r2.end.asUsize ∧ r2.end.asUsize < hi
    omega
  · intro ts hc
    rw [patchAt_getElem?] at hc
    have : r1.end.asUsize ≠ r2.end.asUsize := hne
    simp [this] at hc
    exact h2.end_not_sparse ts hc
  · intro t u hu1 hu2 st hst n hn
    by_cases hum : u < m
    · have := agree1 t _ (fun _ _ _ => rfl) u hu1 hum
      rw [this] at hst
      rcases h1.closed r2.start u hu1 hum st hst n hn with h | h
      · exact Or.inl ⟨h.1, by have := h.2; omega⟩
      · exact Or.inl (h ▸ ⟨by omega, s2.2⟩)
    · have := agree2 t _ (fun _ _ _ => rfl) u (by omega) hu2
      rw [this] at hst
      rcases h2.closed t u (by omega) hu2 st hst n hn with h | h
      · exact Or.inl ⟨by have := h.1; omega, h.2⟩
      · exact Or.inr h
  · intro t sts' ht hagr s e
    have ht1 : ¬ InRange lo m t := fun h => ht ⟨h.1, by have := h.2; omega⟩
    have ht2 : ¬ InRange m hi t := fun h => ht ⟨by have := h.1; omega, h.2⟩
    have hag1 := agree1 t sts' hagr
    have hag2 := agree2 t sts' hagr
    have hX : ∀ (u : StateID) i (v : StateID) j, InRange lo m u →
        Step lm hay hs sts' (u, i) (v, j) → InRange lo m v ∨ v = r2.start := by
      intro u i v j hu hstep
      obtain ⟨st, hst, hv⟩ := hstep.succ
      rw [hag1 _ hu.1 hu.2] at hst
      exact h1.closed r2.start u.asUsize hu.1 hu.2 st hst v hv
    have htt1 : t ≠ r2.start := fun h => ht (h ▸ ⟨by omega, s2.2⟩)
    constructor
    · intro hp
      obtain ⟨k, hk1, hk2⟩ := PathTo.split (InRange lo m) r2.start t htt1 ht1 nr1 hX
        (x := (r1.start, s)) s1 hp
      exact ⟨k, (h1.sem r2.start sts' nr1 hag1 s k).1 hk1, (h2.sem t sts' ht2 hag2 k e).1 hk2⟩
    · rintro ⟨k, hk1, hk2⟩
      exact PathTo.append (InRange lo m) r2.start t ht1 hX (x := (r1.start, s)) s1
        ((h1.sem r2.start sts' nr1 hag1 s k).2 hk1) ((h2.sem t sts' ht2 hag2 k e).2 hk2)

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Builder.Frag.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Frag.append

/-- A state ID made from `n` has the value `n`. -/
theorem _root_.Leangrep.RegexAutomata.StateID.new_asUsize {n : Nat} {id : StateID}
    (h : StateID.new n = .ok id) : id.asUsize = n := by
  unfold StateID.new at h
  split at h
  · rename_i i hi
    injection h with h
    subst h
    unfold SmallIndex.new at hi
    split at hi
    · rename_i hle
      injection hi with hi
      subst hi
      have : n < 2 ^ 32 := by
        have : (SmallIndex.MAX.val.toNat) = 0x7FFF_FFFE := by decide
        omega
      simp [StateID.asUsize, SmallIndex.asUsize, Nat.mod_eq_of_lt this]
    · cases hi
  · cases h

/-- `Builder.add`, which is private: the body of the port's definition, for the public adders
(`addEmpty`, `addRange`, `addLook`, … are `rfl` to it). -/
def addSpec (state : Builder.State) : BuilderM StateID := fun self => do
  let id ← match StateID.new self.states.size with
    | .ok id => pure id
    | .error _ => throw (BuildError.tooManyStates self.states.size)
  let self := { self with memoryStates := self.memoryStates + state.memoryUsage,
                          states := self.states.push state }
  self.checkSizeLimit
  return (id, self)

theorem addEmpty_eq : Builder.addEmpty = addSpec (.empty .ZERO) := rfl
theorem addRange_eq (trans : Transition) : Builder.addRange trans = addSpec (.byteRange trans) := rfl
theorem addLook_eq (next : StateID) (look : Look) :
    Builder.addLook next look = addSpec (.look look next) := rfl

/-- A successful add pushes the state, and gives its index. -/
theorem addSpec_ok {st : Builder.State} {s s' : Builder} {id : StateID}
    (h : addSpec st s = .ok (id, s')) :
    s'.states = s.states.push st ∧ id.asUsize = s.states.size ∧ s'.reverse = s.reverse ∧
      s'.lookMatcher = s.lookMatcher := by
  unfold addSpec at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h
  · rename_i id' hid
    split at h <;> first
      | (cases h; done)
      | (injection h with h; injection h with h1 h2; subst h1; subst h2
         exact ⟨rfl, StateID.new_asUsize hid, rfl, rfl⟩)
  · cases h

/-- A successful `patch` that does not patch a sparse state sets the one exit edge, as `patchAt`
says. -/
theorem patch_ok {f t : StateID} {s s2 : Builder} {a : Unit}
    (hns : ∀ ts, s.states[f.asUsize]? ≠ some (.sparse ts))
    (h : Builder.patch f t s = .ok (a, s2)) :
    s2.states = patchAt s.states f t ∧ s2.reverse = s.reverse ∧ s2.lookMatcher = s.lookMatcher := by
  have hpo : ∀ x : State, (match x with
        | State.empty next => State.empty t
        | State.byteRange trans => State.byteRange { start := trans.start, «end» := trans.end, next := t }
        | State.look lk next => State.look lk t
        | State.union alternates => State.union (alternates.push t)
        | State.unionReverse alternates => State.unionReverse (alternates.push t)
        | State.captureStart pid gi next => State.captureStart pid gi t
        | State.captureEnd pid gi next => State.captureEnd pid gi t
        | st => st) = patchState t x := by intro x; cases x <;> rfl
  unfold Builder.patch at h
  dsimp only at h
  generalize hq : s.states[f.asUsize]? = q at h hns
  have key : ∀ s' : Builder, s'.states = s.states.modify f.asUsize (patchState t) → s'.reverse = s.reverse → s'.lookMatcher = s.lookMatcher → s2 = s' → s2.states = patchAt s.states f t ∧ s2.reverse = s.reverse ∧ s2.lookMatcher = s.lookMatcher := by
    intro s' h1 h2 h3 h4; subst h4; exact ⟨h1, h2, h3⟩
  rcases q with _ | q
  · simp only [Bind.bind, Except.bind, pure, Except.pure] at h
    simp at h
    rw [← h]; refine ⟨?_, rfl, rfl⟩; rfl
  · cases q <;> simp [Bind.bind, Except.bind, pure, Except.pure] at h
    all_goals first
      | (rw [← h]; refine ⟨?_, rfl, rfl⟩; rfl)
      | (exact absurd rfl (hns _))
      | (split at h <;> first
          | (cases h; done)
          | (injection h with h; injection h with _ h2; rw [← h2]; exact ⟨rfl, rfl, rfl⟩))

/-- What a fragment's compilation guarantees about the builder: it only pushed states and
patched its own (`frame`), kept the direction, and the states it pushed are a fragment of `R`
(`Frag`). `lo` is the number of states before and `hi` after. -/
structure Compiled (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (R : Nat → Nat → Prop)
    (s s' : Builder) (r : ThompsonRef) : Prop where
  grows : s.states.size ≤ s'.states.size
  frame : ∀ u, u < s.states.size → s'.states[u]? = s.states[u]?
  reverse_eq : s'.reverse = s.reverse
  lookMatcher_eq : s'.lookMatcher = s.lookMatcher
  frag : Frag lm hay hs s'.states r s.states.size s'.states.size R

/-- All the moves of a state that has one exit go to it. -/
theorem PathTo.single {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {u t : StateID} {s e : Nat} (hut : u ≠ t)
    (hall : ∀ y, Step lm hay hs sts (u, s) y → y.1 = t) :
    PathTo lm hay hs sts t (u, s) e ↔ Step lm hay hs sts (u, s) (t, e) := by
  constructor
  · intro h
    cases h with
    | last _ _ _ h => exact h
    | step _ y _ _ h h2 => exact absurd (hall y h) (by
        cases h2 with
        | last _ _ hy _ => exact hy
        | step _ _ _ hy _ _ => exact hy)
  · intro h
    exact .last _ _ hut h

/-- A fragment of one state that has one exit: `st` at index `n`, an `id` with value `n`. -/
theorem Frag.single {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {st : Builder.State} {id : StateID} {R : Nat → Nat → Prop} (hid : sts[id.asUsize]? = some st)
    (hns : ∀ ts, st ≠ .sparse ts) (hsucc : ∀ t, (patchState t st).succs = [t])
    (hsem : ∀ (t : StateID) (sts' : Array Builder.State), sts'[id.asUsize]? = some (patchState t st) →
      ∀ s e, Step lm hay hs sts' (id, s) (t, e) ↔ R s e) :
    Frag lm hay hs sts ⟨id, id⟩ id.asUsize (id.asUsize + 1) R := by
  have hlt : id.asUsize < sts.size := by
    rcases Nat.lt_or_ge id.asUsize sts.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hid
  have hpa : ∀ t, (patchAt sts id t)[id.asUsize]? = some (patchState t st) := by
    intro t; simp [patchAt_getElem?, hid]
  refine ⟨by omega, ⟨Nat.le_refl _, show id.asUsize < id.asUsize + 1 by omega⟩,
    ⟨Nat.le_refl _, show id.asUsize < id.asUsize + 1 by omega⟩, ?_, ?_, ?_⟩
  · intro ts hc; rw [hid] at hc; exact hns ts (Option.some.inj hc)
  · intro t u h1 h2 st' hst n hn
    have : u = id.asUsize := by omega
    subst this
    rw [hpa] at hst
    cases hst
    rw [hsucc] at hn
    exact Or.inr (by simpa using hn)
  · intro t sts' ht hag s e
    have hne : id ≠ t := fun h => ht (h ▸ ⟨Nat.le_refl _, by omega⟩)
    have h1 : sts'[id.asUsize]? = some (patchState t st) := by
      rw [hag _ (Nat.le_refl _) (by omega), hpa]
    rw [PathTo.single hne ?_]
    · exact hsem t sts' h1 s e
    · intro y hy
      obtain ⟨st', hst', hy'⟩ := Step.succ hy
      rw [h1] at hst'
      cases hst'
      rw [hsucc] at hy'
      simpa using hy'

/-- The only move of an `empty` state. -/
theorem step_empty_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {id t : StateID} {s e : Nat} (h : sts[id.asUsize]? = some (.empty t)) :
    Step lm hay hs sts (id, s) (t, e) ↔ e = s := by
  constructor
  · intro hst
    cases hst <;> simp_all
  · rintro rfl; exact .empty _ _ _ h

/-- The only move of a `byteRange` state: a byte in its range. -/
theorem step_byteRange_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {id t : StateID} {tr : Transition} {s e : Nat} (h : sts[id.asUsize]? = some (.byteRange tr))
    (ht : tr.next = t) :
    Step lm hay hs sts (id, s) (t, e) ↔
      ∃ b, BytesAt hay s [b] ∧ tr.start ≤ b ∧ b ≤ tr.end ∧ e = s + 1 := by
  constructor
  · intro hst
    cases hst <;> simp_all
    all_goals
      rename_i _ b hr _ hb
      exact ⟨b, hb, hr.1, hr.2⟩
  · rintro ⟨b, hb, h1, h2, rfl⟩; subst ht; exact .byteRange _ _ _ b h hb ⟨h1, h2⟩

/-- The only move of a `look` state: the assertion holds here. -/
theorem step_look_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {id t : StateID} {l : Look} {s e : Nat} (h : sts[id.asUsize]? = some (.look l t)) :
    Step lm hay hs sts (id, s) (t, e) ↔ lm.matches l hay s hs = true ∧ e = s := by
  constructor
  · intro hst
    cases hst <;> simp_all
  · rintro ⟨hl, rfl⟩; exact .look _ _ _ _ h hl

/-- A compilation that pushes one state (`st`, index `id`) and patches nothing: a fragment of one
state with one exit. -/
theorem Compiled.pushSingle {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {s s1 : Builder}
    {st : Builder.State} {id : StateID} {R : Nat → Nat → Prop}
    (hst : s1.states = s.states.push st) (hid : id.asUsize = s.states.size)
    (hrev : s1.reverse = s.reverse) (hlm : s1.lookMatcher = s.lookMatcher)
    (hns : ∀ ts, st ≠ .sparse ts) (hsucc : ∀ t, (patchState t st).succs = [t])
    (hsem : ∀ (t : StateID) (sts' : Array Builder.State), sts'[id.asUsize]? = some (patchState t st) →
      ∀ s e, Step lm hay hs sts' (id, s) (t, e) ↔ R s e) :
    Compiled lm hay hs R s s1 ⟨id, id⟩ := by
  have hsz : s1.states.size = s.states.size + 1 := by simp [hst]
  have hget : s1.states[id.asUsize]? = some st := by simp [hst, hid]
  have hf := Frag.single (lm := lm) (hay := hay) (hs := hs) hget hns hsucc hsem
  refine ⟨by omega, ?_, hrev, hlm, ?_⟩
  · intro u hu; simp [hst, Array.getElem?_push, show u ≠ s.states.size by omega]
  · rw [← hid, hsz, hid] at *
    simpa [hid, hsz] using hf

/-- The same fragment for an equivalent relation. -/
theorem Frag.congr {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {r : ThompsonRef} {lo hi : Nat} {R R' : Nat → Nat → Prop}
    (h : Frag lm hay hs sts r lo hi R) (hR : ∀ a b, R a b ↔ R' a b) :
    Frag lm hay hs sts r lo hi R' :=
  { h with sem := fun t sts' ht hag s e => (h.sem t sts' ht hag s e).trans (hR s e) }

theorem Compiled.congr {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {R R' : Nat → Nat → Prop}
    {s s' : Builder} {r : ThompsonRef} (h : Compiled lm hay hs R s s' r)
    (hR : ∀ a b, R a b ↔ R' a b) : Compiled lm hay hs R' s s' r :=
  { h with frag := h.frag.congr hR }

/-- Two compilations in a row, and a patch of the first one's `end` to the second one's `start`
(`hp`, `Builder.patch`'s result by `patch_ok`): one compilation of the composition. -/
theorem Compiled.append {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {R1 R2 : Nat → Nat → Prop}
    {s s1 s2 s3 : Builder} {r1 r2 : ThompsonRef}
    (h1 : Compiled lm hay hs R1 s s1 r1) (h2 : Compiled lm hay hs R2 s1 s2 r2)
    (hp : s3.states = patchAt s2.states r1.end r2.start) (hrev : s3.reverse = s2.reverse)
    (hlm : s3.lookMatcher = s2.lookMatcher) :
    Compiled lm hay hs (fun a b => ∃ k, R1 a k ∧ R2 k b) s s3 ⟨r1.start, r2.end⟩ := by
  have hsz : s3.states.size = s2.states.size := by rw [hp, patchAt_size]
  have hend := h1.frag.end_mem
  refine ⟨by have := h1.grows; have := h2.grows; omega, ?_, by rw [hrev, h2.reverse_eq, h1.reverse_eq],
    by rw [hlm, h2.lookMatcher_eq, h1.lookMatcher_eq], ?_⟩
  · intro u hu
    have hne : ¬ r1.end.asUsize = u := by have := hend.1; omega
    rw [hp, patchAt_getElem?]
    simp only [hne, ite_false]
    rw [h2.frame u (by have := h1.grows; omega), h1.frame u hu]
  · have hf := Frag.append h1.frag h2.frag (fun u _ hu => h2.frame u hu)
    rw [hsz, hp]
    exact hf

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Builder.Compiled.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Compiled.append

end Builder

/-- Sparse states hold their transitions in order: each ends before the next starts, and none is
backwards. -/
def Builder.SortedTrans (ts : Array Transition) : Prop :=
  ts.toList.Pairwise (fun a b => a.end < b.start) ∧ ∀ t ∈ ts.toList, t.start ≤ t.end

/-- Every sparse state of the array holds sorted transitions (`NFA.WF.sparse_sorted` of the built NFA
comes from it). -/
def Builder.SparseSorted (sts : Array Builder.State) : Prop :=
  ∀ (u : Nat) (ts : Array Transition), sts[u]? = some (Builder.State.sparse ts) → Builder.SortedTrans ts

/-- `Builder.Compiled`, and the sparse states stay sorted: the shape of every fragment lemma from
here on. -/
def Builder.CompiledS (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (R : Nat → Nat → Prop)
    (s s' : Builder) (r : ThompsonRef) : Prop :=
  Builder.Compiled lm hay hs R s s' r ∧ (Builder.SparseSorted s.states → Builder.SparseSorted s'.states)

namespace Builder

/-- A move that starts at a state whose entry is the same in another array is a move there. -/
theorem Step.congr {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts1 sts2 : Array Builder.State}
    {x y : StateID × Nat} (h : Step lm hay hs sts1 x y)
    (hag : sts1[x.1.asUsize]? = sts2[x.1.asUsize]?) : Step lm hay hs sts2 x y := by
  cases h with
  | empty sid next i h => exact .empty _ _ _ (hag.symm.trans h)
  | byteRange sid t i b h hb hr => exact .byteRange _ _ _ _ (hag.symm.trans h) hb hr
  | sparse sid ts t i b h ht hb hr => exact .sparse _ _ _ _ _ (hag.symm.trans h) ht hb hr
  | look sid l next i h hl => exact .look _ _ _ _ (hag.symm.trans h) hl
  | captureStart sid pid g next i h => exact .captureStart _ _ _ _ _ (hag.symm.trans h)
  | captureEnd sid pid g next i h => exact .captureEnd _ _ _ _ _ (hag.symm.trans h)
  | union sid alts next i h hn => exact .union _ _ _ _ (hag.symm.trans h) hn
  | unionReverse sid alts next i h hn => exact .unionReverse _ _ _ _ (hag.symm.trans h) hn

/-- A path that stays in a region `Y` until it first reaches `t` does not see the states outside
`Y`: it is a path in any array that agrees on `Y`. -/
theorem PathTo.congr_region {lm : LookMatcher} {hay : ByteArray} {hs : Nat}
    {sts1 sts2 : Array Builder.State} (Y : StateID → Prop) (t : StateID)
    (hag : ∀ i, Y i → sts1[i.asUsize]? = sts2[i.asUsize]?)
    (hY : ∀ w i v j, Y w → Step lm hay hs sts1 (w, i) (v, j) → Y v ∨ v = t)
    {x : StateID × Nat} {e : Nat} (hx : Y x.1) (h : PathTo lm hay hs sts1 t x e) :
    PathTo lm hay hs sts2 t x e := by
  induction h with
  | last x e hx' h => exact .last x e hx' (h.congr (hag _ hx))
  | step x y e hx' h h2 ih =>
    rcases hY x.1 x.2 y.1 y.2 hx h with hy | hy
    · exact .step x y e hx' (h.congr (hag _ hx)) (ih hy)
    · exfalso
      cases h2 with
      | last _ _ hy' _ => exact hy' hy
      | step _ _ _ hy' _ _ => exact hy' hy

/-- The only moves of a `union` state: to an alternate, reading nothing. -/
theorem step_union_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {id v : StateID} {alts : Array StateID} {s e : Nat} (h : sts[id.asUsize]? = some (.union alts)) :
    Step lm hay hs sts (id, s) (v, e) ↔ v ∈ alts.toList ∧ e = s := by
  constructor
  · intro hst
    cases hst <;> simp_all
  · rintro ⟨hv, rfl⟩; exact .union _ _ _ _ h hv

/-- A path from a union state is a path from one of its alternates, when no alternate is `t`. -/
theorem pathTo_union_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {u t : StateID} {alts : Array StateID} {s e : Nat} (h : sts[u.asUsize]? = some (.union alts))
    (hut : u ≠ t) (hat : ∀ a ∈ alts.toList, a ≠ t) :
    PathTo lm hay hs sts t (u, s) e ↔ ∃ a ∈ alts.toList, PathTo lm hay hs sts t (a, s) e := by
  constructor
  · intro hp
    cases hp with
    | last _ _ _ hst =>
      obtain ⟨hv, -⟩ := (step_union_iff h).1 hst
      exact absurd rfl (hat _ hv)
    | step _ y _ _ hst h2 =>
      obtain ⟨v, j⟩ := y
      obtain ⟨hv, rfl⟩ := (step_union_iff h).1 hst
      exact ⟨v, hv, h2⟩
  · rintro ⟨a, ha, hp⟩
    exact .step (u, s) (a, s) e hut ((step_union_iff h).2 ⟨ha, rfl⟩) hp

/-- The invariant of an open union fragment (the state `u` of a union, `e` of an empty state, in
`lo ≤ i < hi`): no state of the range moves to `u`. -/
def UnionOK (sts : Array Builder.State) (u e : StateID) (lo hi : Nat) : Prop :=
  (∃ alts, sts[u.asUsize]? = some (.union alts)) ∧ (∃ x, sts[e.asUsize]? = some (.empty x)) ∧
  ∀ i, lo ≤ i → i < hi → ∀ st, sts[i]? = some st → ∀ n ∈ st.succs, n.asUsize ≠ u.asUsize


/-- A fresh open union: a `union` state with no alternate at `n` and an `empty` state at `n + 1`
(whose stored target `x` is not `u`): a fragment of the empty language. -/
theorem Frag.unionNil {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {Z : Array Builder.State}
    {u e x : StateID} {n : Nat} (hu : Z[u.asUsize]? = some (.union #[]))
    (he : Z[e.asUsize]? = some (.empty x)) (hui : u.asUsize = n) (hei : e.asUsize = n + 1)
    (hsz : n + 2 ≤ Z.size) (hx : x.asUsize ≠ u.asUsize) :
    Frag lm hay hs Z ⟨u, e⟩ n (n + 2) (fun _ _ => False) ∧ UnionOK Z u e n (n + 2) := by
  have hne : u.asUsize ≠ e.asUsize := by omega
  refine ⟨⟨hsz, show InRange n (n + 2) u from ⟨by omega, by omega⟩,
    show InRange n (n + 2) e from ⟨by omega, by omega⟩, ?_, ?_, ?_⟩, ⟨_, hu⟩, ⟨_, he⟩, ?_⟩
  · intro ts hc
    have hc' : Z[e.asUsize]? = some (.sparse ts) := hc
    rw [he] at hc'
    cases hc'
  · intro t w hw1 hw2 st hst k hk
    have hst : (patchAt Z e t)[w]? = some st := hst
    rw [patchAt_getElem?] at hst
    by_cases hwe : e.asUsize = w
    · subst hwe
      simp [he, patchState] at hst
      subst hst
      simp [State.succs] at hk
      exact Or.inr hk
    · simp only [hwe, ite_false] at hst
      have hwu : w = u.asUsize := by omega
      subst hwu
      rw [hu] at hst
      cases hst
      simp [State.succs] at hk
  · intro t sts' ht hag s e'
    have h1 : sts'[u.asUsize]? = some (.union #[]) := by
      rw [hag u.asUsize (by omega) (by omega), patchAt_getElem?]
      simp [Ne.symm hne, hu]
    have hut : u ≠ t := fun h => ht (by subst h; unfold InRange; omega)
    show PathTo lm hay hs sts' t (u, s) e' ↔ False
    rw [pathTo_union_iff h1 hut (by simp)]
    simp
  · intro w hw1 hw2 st hst k hk
    by_cases hwe : e.asUsize = w
    · subst hwe
      rw [he] at hst
      cases hst
      simp [State.succs] at hk
      subst hk
      exact hx
    · have hwu : w = u.asUsize := by omega
      subst hwu
      rw [hu] at hst
      cases hst
      simp [State.succs] at hk

theorem patchAt_patchAt_ne {Z : Array Builder.State} {u f t a : StateID} {i : Nat}
    (h : i ≠ u.asUsize) :
    (patchAt (patchAt Z u a) f t)[i]? = (patchAt Z f t)[i]? := by
  simp [patchAt_getElem?, Ne.symm h]

/-- The union frag only reads its range. -/
theorem UnionOK.mono {Z Z' : Array Builder.State} {u e : StateID} {lo hi : Nat}
    (h : UnionOK Z u e lo hi) (hu : lo ≤ u.asUsize ∧ u.asUsize < hi)
    (he : lo ≤ e.asUsize ∧ e.asUsize < hi) (hag : ∀ i, lo ≤ i → i < hi → Z'[i]? = Z[i]?) :
    UnionOK Z' u e lo hi := by
  obtain ⟨⟨alts, h1⟩, ⟨x, h2⟩, h3⟩ := h
  refine ⟨⟨alts, by rw [hag _ hu.1 hu.2]; exact h1⟩, ⟨x, by rw [hag _ he.1 he.2]; exact h2⟩, ?_⟩
  intro i hi1 hi2 st hst
  exact h3 i hi1 hi2 st (by rw [← hag i hi1 hi2]; exact hst)

/-- Another member joins an open union fragment: its `end` goes to the union's `end` state `e`, and its `start` becomes an alternate of the union state `u`. `X` is the array afterwards: it agrees with `Z` patched at the member's `end` everywhere but at `u`, where the alternates are the old ones and the member's `start`. The two ranges are adjacent. -/
theorem Frag.union_step {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {Z X : Array Builder.State}
    {u e : StateID} {r2 : ThompsonRef} {lo1 hi1 lo2 hi2 lo hi : Nat} {R1 R2 : Nat → Nat → Prop}
    {alts : Array StateID} (hu : Frag lm hay hs Z ⟨u, e⟩ lo1 hi1 R1)
    (hm : Frag lm hay hs Z r2 lo2 hi2 R2) (hU : UnionOK Z u e lo1 hi1)
    (hZu : Z[u.asUsize]? = some (.union alts))
    (hadj : (hi1 = lo2 ∧ lo = lo1 ∧ hi = hi2) ∨ (hi2 = lo1 ∧ lo = lo2 ∧ hi = hi1))
    (hXs : X.size = Z.size)
    (hXo : ∀ i, i ≠ u.asUsize → X[i]? = (patchAt Z r2.end e)[i]?)
    (hXu : ∃ alts', X[u.asUsize]? = some (.union alts') ∧
      ∀ y, y ∈ alts'.toList ↔ y ∈ alts.toList ∨ y = r2.start) :
    Frag lm hay hs X ⟨u, e⟩ lo hi (fun s e' => R1 s e' ∨ R2 s e') ∧ UnionOK X u e lo hi := by
  obtain ⟨alts', hXu1, hXu2⟩ := hXu
  obtain ⟨-, ⟨x, hZe⟩, hnoin⟩ := hU
  have hu_mem : InRange lo1 hi1 u := hu.start_mem
  have he_mem : InRange lo1 hi1 e := hu.end_mem
  have hm_s : InRange lo2 hi2 r2.start := hm.start_mem
  have hm_e : InRange lo2 hi2 r2.end := hm.end_mem
  have hu_le := hu.hi_le
  have hm_le := hm.hi_le
  unfold InRange at hu_mem he_mem hm_s hm_e
  have hne_ue : u.asUsize ≠ e.asUsize := by
    intro h; rw [h, hZe] at hZu; cases hZu
  have hI1 : ∀ n, InRange lo1 hi1 n → InRange lo hi n := by
    intro n h; unfold InRange at h ⊢; omega
  have hI2 : ∀ n, InRange lo2 hi2 n → InRange lo hi n := by
    intro n h; unfold InRange at h ⊢; omega
  have hdisj : ∀ n, InRange lo1 hi1 n → InRange lo2 hi2 n → False := by
    intro n h1 h2; unfold InRange at h1 h2; omega
  have hXe : X[e.asUsize]? = some (.empty x) := by
    rw [hXo _ (Ne.symm hne_ue), patchAt_getElem?]
    have : r2.end.asUsize ≠ e.asUsize := by omega
    simp [this, hZe]
  have hXi1 : ∀ i : Nat, lo1 ≤ i → i < hi1 → i ≠ u.asUsize → X[i]? = Z[i]? := by
    intro i h1 h2 hne
    rw [hXo i hne, patchAt_getElem?]
    have : r2.end.asUsize ≠ i := by omega
    simp [this]
  have hXi2 : ∀ i : Nat, lo2 ≤ i → i < hi2 → X[i]? = (patchAt Z r2.end e)[i]? := by
    intro i h1 h2
    exact hXo i (by omega)
  have halts : ∀ n ∈ alts.toList, InRange lo1 hi1 n := by
    intro n hn
    have := hu.closed e u.asUsize (by omega) (by omega) (.union alts) (by
      rw [patchAt_getElem?]; simp [Ne.symm hne_ue, hZu]) n (by simpa [State.succs] using hn)
    rcases this with h | h
    · exact h
    · subst h; unfold InRange; exact he_mem
  have halts' : ∀ n ∈ alts'.toList, InRange lo hi n := by
    intro n hn
    rcases (hXu2 n).1 hn with h | h
    · exact hI1 _ (halts n h)
    · subst h; exact hI2 _ (by unfold InRange; exact hm_s)
  have hnoinU : ∀ n ∈ alts.toList, n.asUsize ≠ u.asUsize :=
    fun n hn => hnoin u.asUsize hu_mem.1 hu_mem.2 _ hZu n (by simpa [State.succs] using hn)
  refine ⟨?_, ⟨alts', hXu1⟩, ⟨x, hXe⟩, ?_⟩
  · refine ⟨by rw [hXs]; omega, hI1 _ hu_mem, hI1 _ he_mem, ?_, ?_, ?_⟩
    · intro ts hc
      have hc' : X[e.asUsize]? = some (.sparse ts) := hc
      rw [hXe] at hc'; cases hc'
    · intro t w hw1 hw2 st hst n hn
      have hst : (patchAt X e t)[w]? = some st := hst
      rw [patchAt_getElem?] at hst
      by_cases hwe : e.asUsize = w
      · subst hwe
        simp [hXe, patchState] at hst
        subst hst
        simp [State.succs] at hn
        exact Or.inr hn
      · simp only [hwe, ite_false] at hst
        by_cases hwu : w = u.asUsize
        · subst hwu
          rw [hXu1] at hst
          cases hst
          exact Or.inl (halts' n (by simpa [State.succs] using hn))
        · by_cases hw : w < hi1 ∧ lo1 ≤ w
          · rw [hXi1 w hw.2 hw.1 hwu] at hst
            rcases hu.closed t w hw.2 hw.1 st (by
              rw [patchAt_getElem?]; simp [hwe, hst]) n hn with h | h
            · exact Or.inl (hI1 _ h)
            · exact Or.inr h
          · rw [hXi2 w (by omega) (by omega)] at hst
            rcases hm.closed e w (by omega) (by omega) st hst n hn with h | h
            · exact Or.inl (hI2 _ h)
            · subst h; exact Or.inl (hI1 _ (by unfold InRange; exact he_mem))
    · intro t sts' ht hag s e'
      have ht1 : ¬ InRange lo1 hi1 t := fun h => ht (hI1 _ h)
      have ht2 : ¬ InRange lo2 hi2 t := fun h => ht (hI2 _ h)
      have hag : ∀ i : Nat, lo ≤ i → i < hi → sts'[i]? = (patchAt X e t)[i]? := hag
      have hlohi : ∀ i : Nat, lo1 ≤ i → i < hi1 → lo ≤ i ∧ i < hi := by omega
      have hlohi2 : ∀ i : Nat, lo2 ≤ i → i < hi2 → lo ≤ i ∧ i < hi := by omega
      -- the states of `sts'`
      have F1 : sts'[u.asUsize]? = some (.union alts') := by
        have := hag u.asUsize (hlohi _ hu_mem.1 hu_mem.2).1 (hlohi _ hu_mem.1 hu_mem.2).2
        rw [this, patchAt_getElem?]
        simp [hne_ue.symm, hXu1]
      have F2 : sts'[e.asUsize]? = some (.empty t) := by
        have := hag e.asUsize (hlohi _ he_mem.1 he_mem.2).1 (hlohi _ he_mem.1 he_mem.2).2
        rw [this, patchAt_getElem?]
        simp [hXe, patchState]
      have F3 : ∀ i : Nat, lo1 ≤ i → i < hi1 → i ≠ u.asUsize → i ≠ e.asUsize → sts'[i]? = Z[i]? := by
        intro i h1 h2 hu' he'
        rw [hag i (hlohi _ h1 h2).1 (hlohi _ h1 h2).2, patchAt_getElem?]
        simp [Ne.symm he', hXi1 i h1 h2 hu']
      have F4 : ∀ i : Nat, lo2 ≤ i → i < hi2 → sts'[i]? = (patchAt Z r2.end e)[i]? := by
        intro i h1 h2
        rw [hag i (hlohi2 _ h1 h2).1 (hlohi2 _ h1 h2).2, patchAt_getElem?]
        have : e.asUsize ≠ i := by omega
        simp [this, hXi2 i h1 h2]
      -- the old union state
      let sts'' := sts'.modify u.asUsize (fun _ => State.union alts)
      have hget'' : ∀ i : Nat, sts''[i]? = if u.asUsize = i then (sts'[i]?).map (fun _ => State.union alts)
          else sts'[i]? := by
        intro i; simp only [sts'', Array.getElem?_modify]
      have G : ∀ i : Nat, lo1 ≤ i → i < hi1 → sts''[i]? = (patchAt Z e t)[i]? := by
        intro i h1 h2
        rw [hget'', patchAt_getElem?]
        by_cases hiu : u.asUsize = i
        · subst hiu
          simp [F1, Ne.symm hne_ue, hZu]
        · by_cases hie : e.asUsize = i
          · subst hie
            simp [hiu, F2, hZe, patchState]
          · simp [hiu, hie, F3 i h1 h2 (Ne.symm hiu) (Ne.symm hie)]
      have hu_sem := hu.sem t sts'' ht1 G
      have hu_sem' : ∀ s e', PathTo lm hay hs sts'' t (u, s) e' ↔ R1 s e' := hu_sem
      let Y : StateID → Prop := fun v => InRange lo1 hi1 v ∧ v.asUsize ≠ u.asUsize
      have hstepY : ∀ (w : StateID) (st : State), Y w → sts'[w.asUsize]? = some st →
          ∀ n ∈ st.succs, Y n ∨ n = t := by
        intro w st hY hst n hn
        obtain ⟨hw, hwu⟩ := hY
        by_cases hwe : w.asUsize = e.asUsize
        · rw [hwe, F2] at hst
          cases hst
          simp [State.succs] at hn
          exact Or.inr hn
        · rw [F3 _ hw.1 hw.2 hwu hwe] at hst
          have hnu := hnoin _ hw.1 hw.2 st hst n hn
          rcases hu.closed t _ hw.1 hw.2 st (by
            rw [patchAt_getElem?]; simp [Ne.symm hwe, hst]) n hn with h | h
          · exact Or.inl ⟨h, hnu⟩
          · exact Or.inr h
      have hY' : ∀ w i v j, Y w → Step lm hay hs sts' (w, i) (v, j) → Y v ∨ v = t := by
        intro w i v j hw hst
        obtain ⟨st, hst', hv⟩ := hst.succ
        exact hstepY w st hw hst' v hv
      have hagY : ∀ i, Y i → sts'[i.asUsize]? = sts''[i.asUsize]? := by
        intro i hi
        rw [hget'']
        have : u.asUsize ≠ i.asUsize := fun h => hi.2 h.symm
        simp [this]
      have hY'' : ∀ w i v j, Y w → Step lm hay hs sts'' (w, i) (v, j) → Y v ∨ v = t := by
        intro w i v j hw hst
        exact hY' w i v j hw (hst.congr (hagY w hw).symm)
      have hP3 : ∀ a, Y a → ∀ k, PathTo lm hay hs sts' t (a, s) k ↔ PathTo lm hay hs sts'' t (a, s) k := by
        intro a ha k
        constructor
        · exact PathTo.congr_region Y t hagY hY' (x := (a, s)) ha
        · exact PathTo.congr_region Y t (fun i hi => (hagY i hi).symm) hY'' (x := (a, s)) ha
      have hte : t ≠ e := fun h => ht (h ▸ hI1 _ he_mem)
      have hete : e ≠ t := fun h => hte h.symm
      have hP2 : PathTo lm hay hs sts' t (r2.start, s) e' ↔ R2 s e' := by
        have hXreg : ∀ w i v j, InRange lo2 hi2 w → Step lm hay hs sts' (w, i) (v, j) →
            InRange lo2 hi2 v ∨ v = e := by
          intro w i v j hw hst
          obtain ⟨st, hst', hv⟩ := hst.succ
          rw [F4 _ hw.1 hw.2] at hst'
          exact hm.closed e w.asUsize hw.1 hw.2 st hst' v hv
        have hnotI2e : ¬ InRange lo2 hi2 e := fun h => hdisj e he_mem h
        have hmsem := hm.sem e sts' hnotI2e F4
        have hee : ∀ k, PathTo lm hay hs sts' t (e, k) e' ↔ e' = k := by
          intro k
          rw [PathTo.single hete, step_empty_iff F2]
          intro y hy
          obtain ⟨st, hst, hv⟩ := hy.succ
          rw [F2] at hst
          cases hst
          simpa [State.succs] using hv
        constructor
        · intro hp
          obtain ⟨k, hk1, hk2⟩ := PathTo.split (InRange lo2 hi2) e t hte ht2 hnotI2e hXreg
            (x := (r2.start, s)) hm_s hp
          rw [hee] at hk2
          subst hk2
          exact (hmsem s e').1 hk1
        · intro hR
          exact PathTo.append (InRange lo2 hi2) e t ht2 hXreg (x := (r2.start, s)) hm_s
            ((hmsem s e').2 hR) ((hee e').2 rfl)
      have hat' : ∀ a ∈ alts'.toList, a ≠ t := fun a ha h => ht (h ▸ halts' a ha)
      have hat : ∀ a ∈ alts.toList, a ≠ t := fun a ha h => ht (hI1 _ (h ▸ halts a ha))
      have hut : u ≠ t := fun h => ht (h ▸ hI1 _ hu_mem)
      have hYa : ∀ a ∈ alts.toList, Y a := fun a ha => ⟨halts a ha, hnoinU a ha⟩
      have F1'' : sts''[u.asUsize]? = some (.union alts) := by rw [hget'']; simp [F1]
      show PathTo lm hay hs sts' t (u, s) e' ↔ _
      rw [pathTo_union_iff F1 hut hat']
      constructor
      · rintro ⟨a, ha, hp⟩
        rcases (hXu2 a).1 ha with ha | rfl
        · left
          rw [← hu_sem' s e', pathTo_union_iff F1'' hut hat]
          exact ⟨a, ha, (hP3 a (hYa a ha) e').1 hp⟩
        · right; exact hP2.1 hp
      · rintro (h | h)
        · rw [← hu_sem' s e', pathTo_union_iff F1'' hut hat] at h
          obtain ⟨a, ha, hp⟩ := h
          exact ⟨a, (hXu2 a).2 (Or.inl ha), (hP3 a (hYa a ha) e').2 hp⟩
        · exact ⟨r2.start, (hXu2 _).2 (Or.inr rfl), hP2.2 h⟩
  · intro w hw1 hw2 st hst n hn
    by_cases hwu : w = u.asUsize
    · subst hwu
      rw [hXu1] at hst
      cases hst
      rcases (hXu2 n).1 (by simpa [State.succs] using hn) with h | h
      · exact hnoinU n h
      · subst h
        intro hc
        exact hdisj u (by unfold InRange; exact hu_mem) (by unfold InRange; omega)
    · by_cases hw : w < hi1 ∧ lo1 ≤ w
      · rw [hXi1 w hw.2 hw.1 hwu] at hst
        exact hnoin w hw.2 hw.1 st hst n hn
      · rw [hXi2 w (by omega) (by omega)] at hst
        rcases hm.closed e w (by omega) (by omega) st hst n hn with h | h
        · intro hc
          exact hdisj u (by unfold InRange; exact hu_mem) (by unfold InRange at h ⊢; omega)
        · subst h; exact Ne.symm hne_ue

/-- The four patches of `cAltIter`'s base case (`un` gets `a1` then `a2`, the ends `f1`, `f2` go to
`en`) agree, away from `un`, with the patches in the order the union steps use. -/
theorem patch4_comm {W : Array Builder.State} {un f1 f2 en a1 a2 : StateID} {i : Nat}
    (hi : i ≠ un.asUsize) (h12 : f1.asUsize ≠ f2.asUsize) :
    (patchAt (patchAt (patchAt (patchAt W un a1) f1 en) un a2) f2 en)[i]? =
      (patchAt (patchAt (patchAt W un a2) f2 en) f1 en)[i]? := by
  simp only [patchAt_getElem?]
  by_cases h1 : f1.asUsize = i <;> by_cases h2 : f2.asUsize = i
  · exact absurd (h1.trans h2.symm) h12
  · simp [h1, h2, Ne.symm hi]
  · simp [h1, h2, Ne.symm hi]
  · simp [h1, h2, Ne.symm hi]


theorem step_unionReverse_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {id v : StateID} {alts : Array StateID} {s e : Nat} (h : sts[id.asUsize]? = some (.unionReverse alts)) :
    Step lm hay hs sts (id, s) (v, e) ↔ v ∈ alts.toList ∧ e = s := by
  constructor
  · intro hst
    cases hst <;> simp_all
  · rintro ⟨hv, rfl⟩; exact .unionReverse _ _ _ _ h hv

/-- `pathTo_union_iff` for either kind of union state. -/
theorem pathTo_alts_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {u t : StateID} {alts : Array StateID}
    (h : sts[u.asUsize]? = some (.union alts) ∨ sts[u.asUsize]? = some (.unionReverse alts))
    (hut : u ≠ t) (hat : ∀ a ∈ alts.toList, a ≠ t) {s e : Nat} :
    PathTo lm hay hs sts t (u, s) e ↔ ∃ a ∈ alts.toList, PathTo lm hay hs sts t (a, s) e := by
  rcases h with h | h
  · exact pathTo_union_iff h hut hat
  · constructor
    · intro hp
      cases hp with
      | last _ _ _ hst =>
        obtain ⟨hv, -⟩ := (step_unionReverse_iff h).1 hst
        exact absurd rfl (hat _ hv)
      | step _ y _ _ hst h2 =>
        obtain ⟨v, j⟩ := y
        obtain ⟨hv, rfl⟩ := (step_unionReverse_iff h).1 hst
        exact ⟨v, hv, h2⟩
    · rintro ⟨a, ha, hp⟩
      exact .step (u, s) (a, s) e hut ((step_unionReverse_iff h).2 ⟨ha, rfl⟩) hp

/-- A union state in front of a fragment `⟨a, b⟩` whose `end` `b` is an `empty` state: the union's
alternates are `a` and `b`, so the new fragment `⟨un, b⟩` matches what the old one does, or nothing
(`expr?`, `expr??`). `F` is the array afterwards: the old one but for the union state at `n`. After lean-regex's `Path.eq_or_path_next` (correctness/RegexCorrectness/NFA/Semantics/ProofData/Compile.lean): a path from the fragment's start is cut at its first arrival at the exit target. -/
theorem Frag.optional {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {A F : Array Builder.State}
    {un a b : StateID} {n hi : Nat} {R : Nat → Nat → Prop}
    (hA : Frag lm hay hs A ⟨a, b⟩ (n + 1) hi R) (hun : un.asUsize = n)
    (hb : ∃ x, A[b.asUsize]? = some (.empty x)) (hFsz : F.size = A.size)
    (hFo : ∀ i, i ≠ n → F[i]? = A[i]?)
    (hFu : ∃ alts, (F[n]? = some (.union alts) ∨ F[n]? = some (.unionReverse alts)) ∧
      ∀ y, y ∈ alts.toList ↔ y = a ∨ y = b) :
    Frag lm hay hs F ⟨un, b⟩ n hi (fun s e => e = s ∨ R s e) := by
  obtain ⟨x, hbx⟩ := hb
  obtain ⟨alts, hFu1, hFu2⟩ := hFu
  have ha_mem : InRange (n + 1) hi a := hA.start_mem
  have hb_mem : InRange (n + 1) hi b := hA.end_mem
  have hA_le := hA.hi_le
  unfold InRange at ha_mem hb_mem
  have hbn : b.asUsize ≠ n := by omega
  have hFb : F[b.asUsize]? = some (.empty x) := by rw [hFo _ hbn]; exact hbx
  -- F patched at `b` agrees with A patched at `b` away from `n`
  have key : ∀ (t : StateID) i, i ≠ n → (patchAt F b t)[i]? = (patchAt A b t)[i]? := by
    intro t i hi'
    rw [patchAt_getElem?, patchAt_getElem?, hFo i hi']
  have keyn : ∀ t : StateID, (patchAt F b t)[n]? = F[n]? := by
    intro t; rw [patchAt_getElem?]; simp [hbn]
  have hmem : ∀ y ∈ alts.toList, InRange (n + 1) hi y := by
    intro y hy
    rcases (hFu2 y).1 hy with rfl | rfl
    · exact ⟨ha_mem.1, ha_mem.2⟩
    · exact ⟨hb_mem.1, hb_mem.2⟩
  refine ⟨by omega, show n ≤ un.asUsize ∧ un.asUsize < hi from ⟨by omega, by omega⟩,
    show n ≤ b.asUsize ∧ b.asUsize < hi from ⟨by omega, by omega⟩, ?_, ?_, ?_⟩
  · intro ts hc
    rw [hFb] at hc; cases hc
  · intro t u hu1 hu2 st hst k hk
    by_cases hu : u = n
    · subst hu
      rw [keyn] at hst
      rcases hFu1 with h1 | h1 <;> rw [h1] at hst <;> cases hst <;>
        (simp only [State.succs] at hk; have := hmem k hk; exact Or.inl ⟨by have := this.1; omega, this.2⟩)
    · rw [key t u hu] at hst
      rcases hA.closed t u (by omega) hu2 st hst k hk with h | h
      · exact Or.inl ⟨by have := h.1; omega, h.2⟩
      · exact Or.inr h
  · intro t sts' ht hag s e
    have hnt : ¬ InRange (n + 1) hi t := fun h => ht ⟨by have := h.1; omega, h.2⟩
    have hag1 : ∀ u, n + 1 ≤ u → u < hi → sts'[u]? = (patchAt A b t)[u]? :=
      fun u h1 h2 => by rw [hag u (by omega) h2, key t u (by omega)]
    have hsn : sts'[n]? = F[n]? := by rw [hag n (by omega) (by omega), keyn]
    have hut : un ≠ t := fun h => ht (by subst h; unfold InRange; omega)
    have hsb : sts'[b.asUsize]? = some (.empty t) := by
      rw [hag _ (by omega) hb_mem.2, patchAt_getElem?]; simp [hFb, patchState]
    have hsun : sts'[un.asUsize]? = some (.union alts) ∨ sts'[un.asUsize]? = some (.unionReverse alts) := by
      rw [hun, hsn]; exact hFu1
    have hat : ∀ y ∈ alts.toList, y ≠ t := fun y hy h => hnt (h ▸ hmem y hy)
    show PathTo lm hay hs sts' t (un, s) e ↔ _
    rw [pathTo_alts_iff hsun hut hat]
    constructor
    · rintro ⟨y, hy, hp⟩
      rcases (hFu2 y).1 hy with hya | hyb
      · rw [hya] at hp; exact Or.inr ((hA.sem t sts' hnt hag1 s e).1 hp)
      · rw [hyb] at hp
        left
        have hbt : b ≠ t := fun h => hnt (h ▸ ⟨hb_mem.1, hb_mem.2⟩)
        have hall : ∀ y, Step lm hay hs sts' (b, s) y → y.1 = t := by
          intro y hy
          obtain ⟨st', hst', hy'⟩ := Step.succ hy
          rw [hsb] at hst'
          cases hst'
          simpa [State.succs] using hy'
        exact (step_empty_iff hsb).1 ((PathTo.single hbt hall).1 hp)
    · rintro (h | h)
      · refine ⟨b, (hFu2 b).2 (Or.inr rfl), ?_⟩
        exact .last _ _ (fun h' => hnt (h' ▸ ⟨hb_mem.1, hb_mem.2⟩)) (by rw [h]; exact (step_empty_iff hsb).2 rfl)
      · exact ⟨a, (hFu2 a).2 (Or.inl rfl), (hA.sem t sts' hnt hag1 s e).2 h⟩

/-- The moves of either kind of union state. -/
theorem step_alts_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {id v : StateID} {alts : Array StateID} {s e : Nat}
    (h : sts[id.asUsize]? = some (.union alts) ∨ sts[id.asUsize]? = some (.unionReverse alts)) :
    Step lm hay hs sts (id, s) (v, e) ↔ v ∈ alts.toList ∧ e = s := by
  rcases h with h | h
  · exact step_union_iff h
  · exact step_unionReverse_iff h

/-- A path from a union state that first reaches `t`: the union has `t` as an alternate (and the path
stops there), or it goes through another alternate. -/
theorem pathTo_alts_iff' {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {u t : StateID} {alts : Array StateID}
    (h : sts[u.asUsize]? = some (.union alts) ∨ sts[u.asUsize]? = some (.unionReverse alts))
    (hut : u ≠ t) {s e : Nat} :
    PathTo lm hay hs sts t (u, s) e ↔
      (t ∈ alts.toList ∧ e = s) ∨ ∃ a ∈ alts.toList, a ≠ t ∧ PathTo lm hay hs sts t (a, s) e := by
  constructor
  · intro hp
    cases hp with
    | last _ _ _ hst => exact Or.inl ((step_alts_iff h).1 hst)
    | step _ y _ _ hst h2 =>
      obtain ⟨v, j⟩ := y
      obtain ⟨hv, rfl⟩ := (step_alts_iff h).1 hst
      refine Or.inr ⟨v, hv, ?_, h2⟩
      cases h2 with
      | last _ _ hy _ => exact hy
      | step _ _ _ hy _ _ => exact hy
  · rintro (⟨ht, rfl⟩ | ⟨a, ha, hat, hp⟩)
    · exact .last _ _ hut ((step_alts_iff h).2 ⟨ht, rfl⟩)
    · exact .step (u, s) (a, s) e hut ((step_alts_iff h).2 ⟨ha, rfl⟩) hp

/-- A path of zero or more moves that first reaches `E` (zero moves when it starts there). -/
def ReachE (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (sts : Array Builder.State)
    (E q : StateID) (s e : Nat) : Prop :=
  (q = E ∧ e = s) ∨ PathTo lm hay hs sts E (q, s) e

/-- A path to `E` that leaves a region `Y` (never holding `E`) by its first move out of it, to `q`,
is a path inside `Y` to `q` followed by a path from `q` to `E`. After lean-regex's `Path.eq_or_path_next`
(correctness/RegexCorrectness/NFA/Semantics/ProofData/Compile.lean): a path is cut at its first arrival
at the exit. -/
theorem PathTo.reach_cut {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    (Y : StateID → Prop) (E q : StateID) (hE : ¬ Y E) (hq : ¬ Y q)
    (hY : ∀ u i v j, Y u → Step lm hay hs sts (u, i) (v, j) → Y v ∨ v = q)
    {x : StateID × Nat} {e : Nat} (hx : Y x.1) :
    PathTo lm hay hs sts E x e ↔ ∃ k, PathTo lm hay hs sts q x k ∧ ReachE lm hay hs sts E q k e := by
  by_cases hqE : q = E
  · subst hqE
    constructor
    · intro h; exact ⟨e, h, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨k, h, (⟨_, rfl⟩ | h')⟩
      · exact h
      · cases h' with
        | last _ _ hx' _ => exact absurd rfl hx'
        | step _ _ _ hx' _ _ => exact absurd rfl hx'
  · constructor
    · intro h
      obtain ⟨k, h1, h2⟩ := PathTo.split Y q E (Ne.symm hqE) hE hq hY hx h
      exact ⟨k, h1, Or.inr h2⟩
    · rintro ⟨k, h1, (⟨h, _⟩ | h2)⟩
      · exact absurd h hqE
      · exact PathTo.append Y q E hE hY hx h1 h2

/-- What the tail of a bounded repetition (the optional copies, in the array `V` where the last
copy's `end` is already patched to `E`) does: the states `lo ≤ u < hi` have all their moves in the
range or to `E` (which is below the range), and from `q` the paths to `E` are `L`. -/
structure Tail (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (V : Array Builder.State)
    (E q : StateID) (lo hi : Nat) (L : Nat → Nat → Prop) : Prop where
  hi_le : hi ≤ V.size
  E_lt : E.asUsize < lo
  closed : ∀ u, lo ≤ u → u < hi → ∀ st, V[u]? = some st → ∀ n ∈ st.succs, InRange lo hi n ∨ n = E
  sem : ∀ X : Array Builder.State, (∀ u, lo ≤ u → u < hi → X[u]? = V[u]?) →
    ∀ s e, ReachE lm hay hs X E q s e ↔ L s e

/-- The loop of `expr*`, abstractly (the part both forms of `cAtLeast` with `n = 0`, and later
`expr+`, share). `L` is a union state whose alternates are the body's start `a` and the exit
target `t`, the body (the region `Y`, holding `a`, neither `t` nor `L`) moves to `L` when it
ends (`hbody`: the paths from `a` to `L` are `expr`), and `t` is outside. Then the paths from `L`
that first reach `t` are the `expr` repetitions, and from `a` an `expr` and then repetitions.
After lean-regex's `Loop.introAux` (correctness/RegexCorrectness/NFA/Semantics/ProofData/Loop.lean):
induction on the path, cutting it at each return to the loop state; and `Path.eq_or_path_next`
(…/ProofData/Compile.lean): the first arrival at the exit. -/
theorem loop_star {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    (expr : Hir) {L a t : StateID} {alts : Array StateID} (Y : StateID → Prop)
    (hL : sts[L.asUsize]? = some (.union alts) ∨ sts[L.asUsize]? = some (.unionReverse alts))
    (halts : ∀ y, y ∈ alts.toList ↔ y = a ∨ y = t)
    (hLt : L ≠ t) (ha : Y a) (ht : ¬ Y t) (hLY : ¬ Y L)
    (hY : ∀ u i v j, Y u → Step lm hay hs sts (u, i) (v, j) → Y v ∨ v = L)
    (hbody : ∀ s k, PathTo lm hay hs sts L (a, s) k ↔ Matches lm hay hs expr s k) :
    (∀ s e, PathTo lm hay hs sts t (L, s) e ↔ ∃ n, MatchesRep lm hay hs expr n s e) ∧
    (∀ s e, PathTo lm hay hs sts t (a, s) e ↔
      ∃ k, Matches lm hay hs expr s k ∧ ∃ n, MatchesRep lm hay hs expr n k e) := by
  have hat : a ≠ t := fun h => ht (h ▸ ha)
  have hX : ∀ u i v j, Y u → Step lm hay hs sts (u, i) (v, j) → Y v ∨ v = L := hY
  have hLa : ∀ s, Step lm hay hs sts (L, s) (a, s) := fun s =>
    (step_alts_iff hL).2 ⟨(halts a).2 (Or.inl rfl), rfl⟩
  have hLt' : ∀ s, Step lm hay hs sts (L, s) (t, s) := fun s =>
    (step_alts_iff hL).2 ⟨(halts t).2 (Or.inr rfl), rfl⟩
  have hne : ∀ {x : StateID × Nat} {e : Nat}, PathTo lm hay hs sts t x e → x.1 ≠ t := by
    intro x e h; cases h with
    | last _ _ hx _ => exact hx
    | step _ _ _ hx _ _ => exact hx
  -- completeness, from the loop state
  have back : ∀ n s e, MatchesRep lm hay hs expr n s e → PathTo lm hay hs sts t (L, s) e := by
    intro n
    induction n with
    | zero => intro s e h; rw [rep_zero_iff] at h; subst h; exact .last _ _ hLt (hLt' _)
    | succ n ih =>
      intro s e h
      obtain ⟨m, hm, hr⟩ := rep_succ_iff.1 h
      have h1 := (hbody s m).2 hm
      have h2 := ih m e hr
      exact .step (L, s) (a, s) e hLt (hLa s) (PathTo.append Y L t ht hX (x := (a, s)) ha h1 h2)
  -- soundness
  have fwd : ∀ (x : StateID × Nat) (e : Nat), PathTo lm hay hs sts t x e →
      (x.1 = L → ∃ n, MatchesRep lm hay hs expr n x.2 e) ∧
      (Y x.1 → ∃ k, PathTo lm hay hs sts L x k ∧ ∃ n, MatchesRep lm hay hs expr n k e) := by
    intro x e h
    induction h with
    | last x e hx hst =>
      obtain ⟨u, i⟩ := x
      refine ⟨fun hxL => ?_, fun hxY => ?_⟩
      · simp only at hxL hx
        subst hxL
        obtain ⟨_, rfl⟩ := (step_alts_iff hL).1 hst
        exact ⟨0, rep_zero_iff.2 rfl⟩
      · rcases hX u i t e hxY hst with h | h
        · exact absurd h ht
        · exact absurd h.symm hLt
    | step x y e hx hst h2 ih =>
      obtain ⟨u, i⟩ := x
      obtain ⟨v, j⟩ := y
      refine ⟨fun hxL => ?_, fun hxY => ?_⟩
      · simp only at hxL
        subst hxL
        obtain ⟨hv, rfl⟩ := (step_alts_iff hL).1 hst
        have hvt := hne h2
        have hva : v = a := by
          rcases (halts v).1 hv with h | h
          · exact h
          · exact absurd h hvt
        subst hva
        obtain ⟨k, hk1, n, hn⟩ := (ih).2 ha
        have hm := (hbody _ k).1 hk1
        exact ⟨n + 1, rep_succ_iff.2 ⟨k, hm, hn⟩⟩
      · simp only at hxY
        have hxL : u ≠ L := fun h => hLY (h ▸ hxY)
        rcases hX u i v j hxY hst with hvY | hvL
        · obtain ⟨k, hk1, hk2⟩ := (ih).2 hvY
          exact ⟨k, .step (u, i) (v, j) k hxL hst hk1, hk2⟩
        · subst hvL
          obtain ⟨n, hn⟩ := (ih).1 rfl
          exact ⟨j, .last (u, i) j hxL hst, n, hn⟩
  refine ⟨fun s e => ⟨fun h => (fwd (L, s) e h).1 rfl, fun ⟨n, hn⟩ => back n s e hn⟩, fun s e => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨k, hk1, hk2⟩ := (fwd (a, s) e h).2 ha
    exact ⟨k, (hbody s k).1 hk1, hk2⟩
  · rintro ⟨k, hk, n, hn⟩
    exact PathTo.append Y L t ht hX (x := (a, s)) ha ((hbody s k).2 hk) (back n k e hn)

/-- `expr*` or `expr*?` with the loop state in front: a union state `un` at `n`, then the body
fragment `⟨a, b⟩` on `n + 1 ≤ u < hi` (`A` is the array after the body, `un` still an empty union),
`un` patched to `a`, and `b` patched to `un`. The new fragment is `⟨un, un⟩` (its exit alternate
comes with the later patch of `un`). After lean-regex's `Loop.introAux`
(correctness/RegexCorrectness/NFA/Semantics/ProofData/Loop.lean), by `loop_star`. -/
theorem Frag.loopFront {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {A F : Array Builder.State}
    {un a b : StateID} {n hi : Nat} (expr : Hir)
    (hA : Frag lm hay hs A ⟨a, b⟩ (n + 1) hi (Matches lm hay hs expr)) (hun : un.asUsize = n)
    (hAu : A[n]? = some (.union #[]) ∨ A[n]? = some (.unionReverse #[]))
    (hF : F = patchAt (patchAt A un a) b un) :
    Frag lm hay hs F ⟨un, un⟩ n hi (fun s e => ∃ k, MatchesRep lm hay hs expr k s e) := by
  have ha_mem : InRange (n + 1) hi a := hA.start_mem
  have hb_mem : InRange (n + 1) hi b := hA.end_mem
  have hA_le := hA.hi_le
  unfold InRange at ha_mem hb_mem
  have hbn : b.asUsize ≠ n := by omega
  have hFsz : F.size = A.size := by rw [hF, patchAt_size, patchAt_size]
  -- the states of the range but `un`
  have key : ∀ (t : StateID) i, i ≠ n → (patchAt F un t)[i]? = (patchAt A b un)[i]? := by
    intro t i hi'
    have hiu : i ≠ un.asUsize := by omega
    simp only [hF, patchAt_getElem?, Ne.symm hiu, ite_false]
  -- `un` after the exit patch
  have keyn : ∀ t : StateID, (patchAt F un t)[n]? = some (.union #[a, t]) ∨
      (patchAt F un t)[n]? = some (.unionReverse #[a, t]) := by
    intro t
    rw [hF, patchAt_getElem?, patchAt_getElem?, patchAt_getElem?]
    simp only [hun, ite_true, hbn, ite_false]
    rcases hAu with h | h <;> rw [h]
    · left; simp [patchState]
    · right; simp [patchState]
  have keyF : F[n]? = some (.union #[a]) ∨ F[n]? = some (.unionReverse #[a]) := by
    rw [hF, patchAt_getElem?, patchAt_getElem?]
    simp only [hun, ite_true, hbn, ite_false]
    rcases hAu with h | h <;> rw [h]
    · left; simp [patchState]
    · right; simp [patchState]
  refine ⟨by omega, show n ≤ un.asUsize ∧ un.asUsize < hi from ⟨by omega, by omega⟩,
    show n ≤ un.asUsize ∧ un.asUsize < hi from ⟨by omega, by omega⟩, ?_, ?_, ?_⟩
  · intro ts hc
    rw [hun] at hc
    rcases keyF with h | h <;> rw [h] at hc <;> cases hc
  · intro t u hu1 hu2 st hst k hk
    by_cases hu : u = n
    · subst hu
      rcases keyn t with h | h <;> rw [h] at hst <;> cases hst <;>
        (simp [State.succs] at hk
         rcases hk with rfl | rfl
         · exact Or.inl ⟨by omega, ha_mem.2⟩
         · exact Or.inr rfl)
    · rw [key t u hu] at hst
      rcases hA.closed un u (by omega) hu2 st hst k hk with h | h
      · exact Or.inl ⟨by have := h.1; omega, h.2⟩
      · exact Or.inl (by rw [h]; unfold InRange; omega)
  · intro t sts' ht hag s e
    have hnt : ¬ InRange (n + 1) hi t := fun h => ht ⟨by have := h.1; omega, h.2⟩
    have hut : un ≠ t := fun h => ht (by subst h; unfold InRange; omega)
    have hag1 : ∀ u, n + 1 ≤ u → u < hi → sts'[u]? = (patchAt A b un)[u]? :=
      fun u h1 h2 => by rw [hag u (by omega) h2, key t u (by omega)]
    have hsn : sts'[un.asUsize]? = some (.union #[a, t]) ∨ sts'[un.asUsize]? = some (.unionReverse #[a, t]) := by
      rw [hun, hag n (by omega) (by omega)]; exact keyn t
    have hnun : ¬ InRange (n + 1) hi un := by unfold InRange; omega
    have hY : ∀ (u : StateID) i (v : StateID) j, InRange (n + 1) hi u →
        Step lm hay hs sts' (u, i) (v, j) → InRange (n + 1) hi v ∨ v = un := by
      intro u i v j hu hstep
      obtain ⟨st, hst, hv⟩ := hstep.succ
      rw [hag1 _ hu.1 hu.2] at hst
      exact hA.closed un u.asUsize hu.1 hu.2 st hst v hv
    have hbody : ∀ s k, PathTo lm hay hs sts' un (a, s) k ↔ Matches lm hay hs expr s k :=
      fun s k => hA.sem un sts' hnun hag1 s k
    have := (loop_star expr (InRange (n + 1) hi) hsn (by simp) hut ⟨ha_mem.1, ha_mem.2⟩ hnt hnun hY hbody).1 s e
    exact this

/-- `(expr+)?`, the form of `expr*` for an `expr` that can match the empty string: the body
fragment `⟨a, b⟩` on `n ≤ u < m` (`A` the array after it), then the loop union `P` at `m` (alternates
`a` and the exit `Z`: `b` is patched to `P`), a union `Q` at `m + 1` (alternates `a` and `Z`) and an
`empty` state `Z` at `m + 2`. `F` is the array afterwards, given state by state. The new fragment is
`⟨Q, Z⟩`. After lean-regex's `Path.eq_or_path_next`
(correctness/RegexCorrectness/NFA/Semantics/ProofData/Compile.lean): the paths are cut at their first
arrival at `Z`; the loop is `loop_star`. -/
theorem Frag.optPlus {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {A F : Array Builder.State}
    {a b P Q Z : StateID} {n m : Nat} (expr : Hir)
    (hA : Frag lm hay hs A ⟨a, b⟩ n m (Matches lm hay hs expr))
    (hP : P.asUsize = m) (hQ : Q.asUsize = m + 1) (hZ : Z.asUsize = m + 2)
    (hFsz : F.size = m + 3) (hFlow : ∀ i, i < m → F[i]? = (patchAt A b P)[i]?)
    (hFP : F[m]? = some (.union #[a, Z]) ∨ F[m]? = some (.unionReverse #[a, Z]))
    (hFQ : F[m + 1]? = some (.union #[a, Z]) ∨ F[m + 1]? = some (.unionReverse #[a, Z]))
    (hFZ : ∃ x, F[m + 2]? = some (.empty x)) :
    Frag lm hay hs F ⟨Q, Z⟩ n (m + 3)
      (fun s e => e = s ∨ ∃ k, Matches lm hay hs expr s k ∧ ∃ j, MatchesRep lm hay hs expr j k e) := by
  obtain ⟨x, hFZx⟩ := hFZ
  have ha_mem : InRange n m a := hA.start_mem
  have hb_mem : InRange n m b := hA.end_mem
  have hA_le := hA.hi_le
  unfold InRange at ha_mem hb_mem
  -- the exit patch of `Z` only changes `Z`
  have keyZ : ∀ (t : StateID) i, i ≠ m + 2 → (patchAt F Z t)[i]? = F[i]? := by
    intro t i hi'
    rw [patchAt_getElem?]; simp [hZ, Ne.symm hi']
  have keyZ' : ∀ t : StateID, (patchAt F Z t)[m + 2]? = some (.empty t) := by
    intro t; rw [patchAt_getElem?]; simp [hZ, hFZx, patchState]
  refine ⟨by omega, show n ≤ Q.asUsize ∧ Q.asUsize < m + 3 from ⟨by omega, by omega⟩,
    show n ≤ Z.asUsize ∧ Z.asUsize < m + 3 from ⟨by omega, by omega⟩, ?_, ?_, ?_⟩
  · intro ts hc
    rw [hZ, hFZx] at hc; cases hc
  · intro t u hu1 hu2 st hst k hk
    by_cases h2 : u = m + 2
    · subst h2
      rw [keyZ'] at hst; cases hst
      simp only [State.succs, List.mem_singleton] at hk
      exact Or.inr hk
    by_cases h1 : u = m + 1
    · subst h1
      rw [keyZ t _ (by omega)] at hst
      rcases hFQ with h | h <;> rw [h] at hst <;> cases hst <;>
        (simp [State.succs] at hk
         rcases hk with rfl | rfl
         · exact Or.inl ⟨ha_mem.1, by omega⟩
         · exact Or.inl ⟨by omega, by omega⟩)
    by_cases h0 : u = m
    · subst h0
      rw [keyZ t _ (by omega)] at hst
      rcases hFP with h | h <;> rw [h] at hst <;> cases hst <;>
        (simp [State.succs] at hk
         rcases hk with rfl | rfl
         · exact Or.inl ⟨ha_mem.1, by omega⟩
         · exact Or.inl ⟨by omega, by omega⟩)
    · rw [keyZ t _ (by omega), hFlow u (by omega)] at hst
      rcases hA.closed P u hu1 (by omega) st hst k hk with h | h
      · exact Or.inl ⟨h.1, by have := h.2; omega⟩
      · exact Or.inl (by rw [h]; unfold InRange; omega)
  · intro t sts' ht hag s e
    have hag' : ∀ u, n ≤ u → u < m + 3 → sts'[u]? = (patchAt F Z t)[u]? := hag
    have hnt : ¬ InRange n m t := fun h => ht ⟨h.1, by have := h.2; omega⟩
    have hnt' : ¬ InRange n (m + 1) t := fun h => ht ⟨h.1, by have := h.2; omega⟩
    have hZt : Z ≠ t := fun h => ht (by subst h; unfold InRange; omega)
    have hQt : Q ≠ t := fun h => ht (by subst h; unfold InRange; omega)
    have hPZ : P ≠ Z := fun h => by have := congrArg StateID.asUsize h; omega
    have hlow : ∀ u, n ≤ u → u < m → sts'[u]? = (patchAt A b P)[u]? := by
      intro u h1 h2
      rw [hag' u h1 (by omega), keyZ t u (by omega), hFlow u h2]
    have hsZ : sts'[Z.asUsize]? = some (.empty t) := by
      rw [hZ, hag' _ (by omega) (by omega)]; exact keyZ' t
    have hsP : sts'[P.asUsize]? = some (.union #[a, Z]) ∨ sts'[P.asUsize]? = some (.unionReverse #[a, Z]) := by
      rw [hP, hag' _ (by omega) (by omega), keyZ t _ (by omega)]; exact hFP
    have hsQ : sts'[Q.asUsize]? = some (.union #[a, Z]) ∨ sts'[Q.asUsize]? = some (.unionReverse #[a, Z]) := by
      rw [hQ, hag' _ (by omega) (by omega), keyZ t _ (by omega)]; exact hFQ
    have hnP : ¬ InRange n m P := by unfold InRange; omega
    have hnZ : ¬ InRange n m Z := by unfold InRange; omega
    have hnZ' : ¬ InRange n (m + 1) Z := by unfold InRange; omega
    -- the body's moves stay in it or go to `P`
    have hY : ∀ (u : StateID) i (v : StateID) j, InRange n m u →
        Step lm hay hs sts' (u, i) (v, j) → InRange n m v ∨ v = P := by
      intro u i v j hu hstep
      obtain ⟨st, hst, hv⟩ := hstep.succ
      rw [hlow _ hu.1 hu.2] at hst
      exact hA.closed P u.asUsize hu.1 hu.2 st hst v hv
    have hbody : ∀ s k, PathTo lm hay hs sts' P (a, s) k ↔ Matches lm hay hs expr s k :=
      fun s k => hA.sem P sts' hnP hlow s k
    have hloop := (loop_star expr (InRange n m) hsP (by simp) hPZ ⟨ha_mem.1, ha_mem.2⟩ hnZ hnP hY hbody).2
    -- the body and the loop state, as one region, leave only to `Z`
    have hY2 : ∀ (u : StateID) i (v : StateID) j, InRange n (m + 1) u →
        Step lm hay hs sts' (u, i) (v, j) → InRange n (m + 1) v ∨ v = Z := by
      intro u i v j hu hstep
      by_cases hum : u.asUsize = m
      · obtain ⟨st, hst, hv⟩ := hstep.succ
        have hst' : sts'[P.asUsize]? = some st := by rw [hP, ← hum]; exact hst
        rcases hsP with h | h <;> rw [h] at hst' <;> cases hst' <;>
          (simp [State.succs] at hv
           rcases hv with rfl | rfl
           · exact Or.inl ⟨ha_mem.1, by omega⟩
           · exact Or.inr rfl)
      · have hum' : InRange n m u := ⟨hu.1, by have := hu.2; omega⟩
        rcases hY u i v j hum' hstep with h | h
        · exact Or.inl ⟨h.1, by have := h.2; omega⟩
        · exact Or.inl (by rw [h]; unfold InRange; omega)
    have haY2 : InRange n (m + 1) a := ⟨ha_mem.1, by have := ha_mem.2; omega⟩
    have hat : ∀ y ∈ (#[a, Z] : Array StateID).toList, y ≠ t := by
      intro y hy
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl
      · exact fun h => hnt (h ▸ ⟨ha_mem.1, ha_mem.2⟩)
      · exact hZt
    have hZstep : ∀ s, PathTo lm hay hs sts' t (Z, s) s := fun s =>
      .last _ _ hZt ((step_empty_iff hsZ).2 rfl)
    show PathTo lm hay hs sts' t (Q, s) e ↔ _
    rw [pathTo_alts_iff hsQ hQt hat]
    constructor
    · rintro ⟨y, hy, hp⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl
      · obtain ⟨k, h1, h2⟩ := PathTo.split (InRange n (m + 1)) Z t (Ne.symm hZt) hnt' hnZ' hY2
          (x := (y, s)) haY2 hp
        have hall : ∀ y, Step lm hay hs sts' (Z, k) y → y.1 = t := by
          intro y hy
          obtain ⟨st', hst', hy'⟩ := Step.succ hy
          rw [hsZ] at hst'
          cases hst'
          simpa [State.succs] using hy'
        have hek := (step_empty_iff hsZ).1 ((PathTo.single hZt hall).1 h2)
        subst hek
        exact Or.inr ((hloop s e).1 h1)
      · exact Or.inl ((step_empty_iff hsZ).1 ((PathTo.single hZt (by
          intro y hy
          obtain ⟨st', hst', hy'⟩ := Step.succ hy
          rw [hsZ] at hst'
          cases hst'
          simpa [State.succs] using hy')).1 hp))
    · rintro (rfl | ⟨k, hk, j, hj⟩)
      · exact ⟨Z, by simp, hZstep _⟩
      · refine ⟨a, by simp, ?_⟩
        exact PathTo.append (InRange n (m + 1)) Z t hnt' hY2 (x := (a, s)) haY2
          ((hloop s e).2 ⟨k, hk, j, hj⟩) (hZstep e)

/-- `expr+` with the loop state behind the body: the body fragment `⟨a, b⟩` on `n ≤ u < m` (`A` the
array after it and after a union state `un` at `m`, still an empty union), `b` patched to `un`, and
`un` patched to `a`. The new fragment is `⟨a, un⟩` on `n ≤ u < m + 1` (its exit alternate comes with the
later patch of `un`). After lean-regex's `Loop.introAux`
(correctness/RegexCorrectness/NFA/Semantics/ProofData/Loop.lean), by `loop_star`'s second half; and
After lean-regex's `Path.eq_or_path_next` (correctness/RegexCorrectness/NFA/Semantics/ProofData/Compile.lean):
the first arrival at the exit. -/
theorem Frag.loopBack {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {A F : Array Builder.State}
    {un a b : StateID} {n m : Nat} (expr : Hir)
    (hA : Frag lm hay hs A ⟨a, b⟩ n m (Matches lm hay hs expr)) (hun : un.asUsize = m)
    (hAu : A[m]? = some (.union #[]) ∨ A[m]? = some (.unionReverse #[]))
    (hF : F = patchAt (patchAt A b un) un a) :
    Frag lm hay hs F ⟨a, un⟩ n (m + 1)
      (fun s e => ∃ k, Matches lm hay hs expr s k ∧ ∃ j, MatchesRep lm hay hs expr j k e) := by
  have ha_mem : InRange n m a := hA.start_mem
  have hb_mem : InRange n m b := hA.end_mem
  have hA_le := hA.hi_le
  unfold InRange at ha_mem hb_mem
  have hAsz : m < A.size := by
    refine Classical.byContradiction fun hc => ?_
    rcases hAu with h | h <;> (rw [Array.getElem?_eq_none (by omega)] at h; cases h)
  have hbn : b.asUsize ≠ m := by omega
  have hFsz : F.size = A.size := by rw [hF, patchAt_size, patchAt_size]
  -- the states of the body
  have key : ∀ (t : StateID) i, i ≠ m → (patchAt F un t)[i]? = (patchAt A b un)[i]? := by
    intro t i hi'
    have hiu : i ≠ un.asUsize := by omega
    simp only [hF, patchAt_getElem?, Ne.symm hiu, ite_false]
  -- `un` after the exit patch
  have keyn : ∀ t : StateID, (patchAt F un t)[m]? = some (.union #[a, t]) ∨
      (patchAt F un t)[m]? = some (.unionReverse #[a, t]) := by
    intro t
    rw [hF, patchAt_getElem?, patchAt_getElem?, patchAt_getElem?]
    simp only [hun, ite_true, hbn, ite_false]
    rcases hAu with h | h <;> rw [h]
    · left; simp [patchState]
    · right; simp [patchState]
  have keyF : F[m]? = some (.union #[a]) ∨ F[m]? = some (.unionReverse #[a]) := by
    rw [hF, patchAt_getElem?, patchAt_getElem?]
    simp only [hun, ite_true, hbn, ite_false]
    rcases hAu with h | h <;> rw [h]
    · left; simp [patchState]
    · right; simp [patchState]
  refine ⟨by omega, show n ≤ a.asUsize ∧ a.asUsize < m + 1 from ⟨by omega, by omega⟩,
    show n ≤ un.asUsize ∧ un.asUsize < m + 1 from ⟨by omega, by omega⟩, ?_, ?_, ?_⟩
  · intro ts hc
    rw [hun] at hc
    rcases keyF with h | h <;> rw [h] at hc <;> cases hc
  · intro t u hu1 hu2 st hst k hk
    have hst : (patchAt F un t)[u]? = some st := hst
    by_cases hu : u = m
    · subst hu
      rcases keyn t with h | h <;> rw [h] at hst <;> cases hst <;>
        (simp [State.succs] at hk
         rcases hk with rfl | rfl
         · exact Or.inl ⟨by omega, by omega⟩
         · exact Or.inr rfl)
    · rw [key t u hu] at hst
      rcases hA.closed un u hu1 (by omega) st hst k hk with h | h
      · exact Or.inl ⟨h.1, by have := h.2; omega⟩
      · exact Or.inl (by rw [h]; unfold InRange; omega)
  · intro t sts' ht hag s e
    have hnt : ¬ InRange n m t := fun h => ht ⟨h.1, by have := h.2; omega⟩
    have hut : un ≠ t := fun h => ht (by subst h; unfold InRange; omega)
    have hag1 : ∀ u, n ≤ u → u < m → sts'[u]? = (patchAt A b un)[u]? :=
      fun u h1 h2 => by rw [hag u h1 (by omega), key t u (by omega)]
    have hsn : sts'[un.asUsize]? = some (.union #[a, t]) ∨ sts'[un.asUsize]? = some (.unionReverse #[a, t]) := by
      rw [hun, hag m (by omega) (by omega)]; exact keyn t
    have hnun : ¬ InRange n m un := by unfold InRange; omega
    have hY : ∀ (u : StateID) i (v : StateID) j, InRange n m u →
        Step lm hay hs sts' (u, i) (v, j) → InRange n m v ∨ v = un := by
      intro u i v j hu hstep
      obtain ⟨st, hst, hv⟩ := hstep.succ
      rw [hag1 _ hu.1 hu.2] at hst
      exact hA.closed un u.asUsize hu.1 hu.2 st hst v hv
    have hbody : ∀ s k, PathTo lm hay hs sts' un (a, s) k ↔ Matches lm hay hs expr s k :=
      fun s k => hA.sem un sts' hnun hag1 s k
    exact (loop_star expr (InRange n m) hsn (by simp) hut ⟨ha_mem.1, ha_mem.2⟩ hnt hnun hY hbody).2 s e

end Builder

end Leangrep.RegexAutomata.Nfa.Thompson

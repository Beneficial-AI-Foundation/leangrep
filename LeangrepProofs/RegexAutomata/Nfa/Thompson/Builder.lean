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

end Leangrep.RegexAutomata.Nfa.Thompson

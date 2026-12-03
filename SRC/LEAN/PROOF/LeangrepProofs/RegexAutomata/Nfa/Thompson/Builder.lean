import CODE.Leangrep.RegexAutomata.Nfa.Thompson.Builder
import CODE.Leangrep.RegexAutomata.Nfa.Thompson.LiteralTrie
import PROOF.LeangrepProofs.RegexSyntax.Hir
import PROOF.LeangrepProofs.RegexAutomata.Nfa.Thompson.Nfa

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

/-- The NFA state that a builder state `st` that `build` keeps (one without a `goto`) becomes, with
every successor renumbered by `rm`. -/
def Builder.State.Corr (rm : Array StateID) : Builder.State → Thompson.State → Prop
  | .empty _, _ => False
  | .byteRange tr, st' => st' = .byteRange { tr with next := rm[tr.next.asUsize]! }
  | .sparse ts, st' =>
      (ts.size = 0 ∧ st' = .fail) ∨
      (ts.size = 1 ∧ st' = .byteRange { ts[0]! with next := rm[ts[0]!.next.asUsize]! }) ∨
      (2 ≤ ts.size ∧ st' = .sparse ⟨ts.map fun t => { t with next := rm[t.next.asUsize]! }⟩)
  | .look l n, st' => st' = .look l rm[n.asUsize]!
  | .captureStart pid g n, st' => ∃ slot, st' = .capture rm[n.asUsize]! pid g slot
  | .captureEnd pid g n, st' => ∃ slot, st' = .capture rm[n.asUsize]! pid g slot
  | .union alts, st' =>
      (alts.size = 0 ∧ st' = .fail) ∨
      (alts.size = 2 ∧ st' = .binaryUnion rm[alts[0]!.asUsize]! rm[alts[1]!.asUsize]!) ∨
      (3 ≤ alts.size ∧ st' = .union (alts.map fun x => rm[x.asUsize]!))
  | .unionReverse alts, st' =>
      (alts.size = 0 ∧ st' = .fail) ∨
      (alts.size = 2 ∧ st' = .binaryUnion rm[alts[1]!.asUsize]! rm[alts[0]!.asUsize]!) ∨
      (3 ≤ alts.size ∧ st' = .union (alts.reverse.map fun x => rm[x.asUsize]!))
  | .fail, st' => st' = .fail
  | .match pid, st' => st' = .match pid

/-- Every edge of a builder's states goes to a state of the array. -/
def Builder.Closed (sts : Array Builder.State) : Prop :=
  ∀ (sid : Nat) (st : Builder.State), sts[sid]? = some st → ∀ n ∈ st.succs, n.asUsize < sts.size

/-- `z` is reached from `x` through `goto` states: `empty` and unions of one alternate. -/
inductive Builder.GotoPath (sts : Array Builder.State) : StateID → StateID → Prop
  | refl (x : StateID) : Builder.GotoPath sts x x
  | step (x y z : StateID) (h : (sts[x.asUsize]?).bind Builder.State.goto = some y)
      (h2 : Builder.GotoPath sts y z) : Builder.GotoPath sts x z

/-- Every chain of `goto` states ends, at a state of the array that has no `goto`. `build` follows each
chain with a `repeat` loop: all that `h : build … = .ok _` gives of such a loop is its one-step
unfolding (`Lean.Loop.forIn_eq_of_monadTail`), not that it stops, so this is a hypothesis of `build_shape`;
`compileStarts_spec` (P20.13t) proves it of the compiler's builders. -/
def Builder.GotoEnds (sts : Array Builder.State) : Prop :=
  ∀ x : StateID, x.asUsize < sts.size →
    ∃ z, Builder.GotoPath sts x z ∧ z.asUsize < sts.size ∧ (sts[z.asUsize]?).bind Builder.State.goto = none

namespace Builder

theorem StateID.ext_asUsize' {x y : StateID} (h : x.asUsize = y.asUsize) : x = y := by
  obtain ⟨⟨x⟩⟩ := x; obtain ⟨⟨y⟩⟩ := y
  simp only [StateID.asUsize, SmallIndex.asUsize] at h
  have := UInt32.toNat_inj.1 h
  subst this; rfl

theorem arr_get_set_eq {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v : α) (h : i < a.size) :
    (a.set! i v)[i]! = v := by
  simp [Array.set!_eq_setIfInBounds, h]
theorem arr_get_set_ne {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α) (h : i ≠ j) :
    (a.set! i v)[j]! = a[j]! := by
  simp [Array.set!_eq_setIfInBounds, getElem!_def, h]

theorem mem_rng (N i : Nat) : i ∈ [:N] ↔ i < N := by
  constructor
  · intro h; exact h.2.1
  · intro h; exact ⟨Nat.zero_le _, h, Nat.mod_one _⟩
/-- A `for` loop over `[:N]` in `Except` that never exits early keeps an invariant. -/
theorem forIn'_range_inv {α ε : Type} (N : Nat) (F : (i : Nat) → i ∈ [:N] → α → Except ε (ForInStep α))
    (P : Nat → α → Prop)
    (hstep : ∀ i (hi : i ∈ [:N]) a, P i a → ∃ a', F i hi a = .ok (.yield a') ∧ P (i + 1) a')
    (a0 a' : α) (h0 : P 0 a0) (h : forIn' [:N] a0 F = .ok a') : P N a' := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at h
  have key : ∀ (m k : Nat) (l : List Nat) (hl : l = List.range' k m)
      (G : (i : Nat) → i ∈ l → α → Except ε (ForInStep α))
      (hG : ∀ i (hi : i ∈ l) a, P i a → ∃ a', G i hi a = .ok (.yield a') ∧ P (i + 1) a')
      (a : α), P k a → forIn' l a G = .ok a' → P (k + m) a' := by
    intro m
    induction m with
    | zero =>
      intro k l hl G hG a hP h
      subst hl
      simp only [List.range'] at h
      injection h with h
      subst h; exact hP
    | succ m ih =>
      intro k l hl G hG a hP h
      have hl' : l = k :: List.range' (k + 1) m := by rw [hl, List.range'_succ]
      subst hl'
      rw [List.forIn'_cons] at h
      obtain ⟨a1, hf, hP1⟩ := hG k (List.mem_cons_self) a hP
      rw [hf] at h
      simp only [bind, Except.bind] at h
      have := ih (k + 1) _ rfl _ (fun i hi b hb => hG i (List.mem_cons_of_mem _ hi) b hb) a1 hP1 h
      rw [show k + (m + 1) = k + 1 + m by omega]; exact this
  have := key N 0 _ (by simp [Std.Legacy.Range.size]) _
    (fun i hi a hP => hstep i (Std.Legacy.Range.mem_of_mem_range' hi) a hP) a0 h0 h
  simpa using this

/-- A `for` loop over a list in `Except` that never exits early keeps an invariant that records
the prefix of the list already done. -/
theorem forIn_list_inv {α β ε : Type} (L : List α) (f : α → β → Except ε (ForInStep β))
    (P : List α → β → Prop)
    (hstep : ∀ pre x l b, pre ++ x :: l = L → P pre b → ∃ b', f x b = .ok (.yield b') ∧ P (pre ++ [x]) b')
    (b0 b' : β) (h0 : P [] b0) (h : forIn L b0 f = .ok b') : P L b' := by
  have key : ∀ (l pre : List α) (b : β), pre ++ l = L → P pre b → forIn l b f = .ok b' → P L b' := by
    intro l
    induction l with
    | nil =>
      intro pre b hl hP h
      simp only [List.forIn_nil] at h
      injection h with h
      subst h; simp only [List.append_nil] at hl; subst hl; exact hP
    | cons x l ih =>
      intro pre b hl hP h
      rw [List.forIn_cons] at h
      obtain ⟨b1, hf, hP1⟩ := hstep pre x l b hl hP
      rw [hf] at h
      simp only [bind, Except.bind] at h
      exact ih (pre ++ [x]) b1 (by simpa using hl) hP1 h
  exact key L [] b0 (by simp) h0 h

/-- `NFA.add` changes only `byteClassSet`, `lookSetAny`, `hasCapture`, and pushes the state, which
is numbered by the old size. -/
theorem nfa_add_spec (self : NFA) (st : Thompson.State) :
    ∃ bcs lsa hc, (self.add st).1 = 
        { self with byteClassSet := bcs, lookSetAny := lsa, hasCapture := hc, states := self.states.push st } ∧
      (self.add st).2 = StateID.must self.states.size := by
  unfold NFA.add
  cases st <;> exact ⟨_, _, _, rfl, rfl⟩

/-- A state ID made by `StateID.must` below the limit has the value it was made from. -/
theorem stateID_must_asUsize {n : Nat} (h : n < StateID.LIMIT) : (StateID.must n).asUsize = n := by
  have hn : StateID.new n = .ok ⟨SmallIndex.newUnchecked n⟩ := by
    unfold StateID.new SmallIndex.new
    have : n ≤ SmallIndex.MAX.val.toNat := by
      have h2 : StateID.LIMIT = SmallIndex.MAX.val.toNat + 1 := rfl
      omega
    simp [this, SmallIndex.newUnchecked]
  unfold StateID.must
  rw [hn]
  exact StateID.new_asUsize hn

/-- How many of the first `j` states `build` keeps (those without a `goto`). -/
def keptBefore (S : Array Builder.State) (j : Nat) : Nat :=
  ((S.toList.take j).filter fun st => st.goto.isNone).length

theorem keptBefore_zero (S : Array Builder.State) : keptBefore S 0 = 0 := by
  simp [keptBefore]

theorem keptBefore_succ {S : Array Builder.State} {j : Nat} {st : Builder.State}
    (hst : S[j]? = some st) :
    keptBefore S (j + 1) = keptBefore S j + if st.goto.isNone then 1 else 0 := by
  unfold keptBefore
  rw [List.take_add_one]
  have : S.toList[j]? = some st := by simpa using hst
  rw [this]
  simp only [Option.toList_some, List.filter_append, List.length_append]
  by_cases hg : st.goto = none <;> simp [hg]

theorem keptBefore_mono {S : Array Builder.State} {j j' : Nat} (hj : j ≤ j') (hj' : j' ≤ S.size) :
    keptBefore S j ≤ keptBefore S j' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have h1 : S[j + d]? = some (S[j + d]'(by omega)) := by simp [show j + d < S.size by omega]
    have h2 := keptBefore_succ h1
    have := ih (by omega) (by omega)
    rw [← Nat.add_assoc]
    split at h2 <;> omega

theorem keptBefore_size (S : Array Builder.State) :
    keptBefore S S.size = (S.toList.filter fun st => st.goto.isNone).length := by
  unfold keptBefore
  rw [List.take_of_length_le (by simp)]

theorem keptBefore_lt {S : Array Builder.State} {x y : Nat} {st : Builder.State}
    (hst : S[x]? = some st) (hg : st.goto = none) (hxy : x < y) (hy : y ≤ S.size) :
    keptBefore S x < keptBefore S y := by
  have h1 := keptBefore_succ hst
  have h2 := keptBefore_mono (S := S) (j := x + 1) (j' := y) hxy hy
  simp only [hg, Option.isNone_none, ite_true] at h1
  omega

theorem keptBefore_surj {S : Array Builder.State} :
    ∀ j, j ≤ S.size → ∀ k, k < keptBefore S j →
      ∃ sid st, sid < j ∧ S[sid]? = some st ∧ st.goto = none ∧ keptBefore S sid = k := by
  intro j
  induction j with
  | zero => intro _ k hk; rw [keptBefore_zero] at hk; omega
  | succ j ih =>
    intro hj k hk
    have h1 : S[j]? = some (S[j]'(by omega)) := by simp [show j < S.size by omega]
    have h2 := keptBefore_succ h1
    by_cases hg : (S[j]'(by omega)).goto = none
    · simp only [hg, Option.isNone_none, ite_true] at h2
      by_cases hkj : k < keptBefore S j
      · obtain ⟨sid, st, h3, h4, h5, h6⟩ := ih (by omega) k hkj
        exact ⟨sid, st, by omega, h4, h5, h6⟩
      · exact ⟨j, _, by omega, h1, hg, by omega⟩
    · have h3 : keptBefore S (j + 1) = keptBefore S j := by
        rw [h2]
        cases hq : (S[j]'(by omega)).goto with
        | none => exact absurd hq hg
        | some _ => simp
      obtain ⟨sid, st, h4, h5, h6, h7⟩ := ih (by omega) k (by omega)
      exact ⟨sid, st, by omega, h5, h6, h7⟩

/-- The invariant of `build`'s first loop after `j` states (`n` is the NFA the loop starts from). -/
structure BuildLoop1 (S : Array Builder.State) (n : NFA) (j : Nat) (nfa : NFA)
    (em : Array (Nat × StateID)) (rm : Array StateID) : Prop where
  agree : ∃ bcs lsa hc sts, nfa = { n with byteClassSet := bcs, lookSetAny := lsa, hasCapture := hc, states := sts }
  size : nfa.states.size = keptBefore S j
  pushed : ∀ sid st, sid < j → S[sid]? = some st → st.goto = none →
    ∃ ps, nfa.states[keptBefore S sid]? = some ps ∧ ∀ rm' : Array StateID, st.Corr rm' (ps.remap rm')
  rmsize : rm.size = S.size
  rmval : ∀ sid st, sid < j → S[sid]? = some st → st.goto = none →
    rm[sid]! = StateID.must (keptBefore S sid)
  emp1 : ∀ e ∈ em, ∃ st, S[e.1]? = some st ∧ st.goto = some e.2 ∧ e.1 < j
  emp2 : ∀ sid st nx, sid < j → S[sid]? = some st → st.goto = some nx → (sid, nx) ∈ em

theorem BuildLoop1.step_kept {S : Array Builder.State} {n nfa : NFA} {j : Nat}
    {em : Array (Nat × StateID)} {rm : Array StateID} (h : BuildLoop1 S n j nfa em rm)
    {st : Builder.State} (hst : S[j]? = some st) (hg : st.goto = none) (ps : Thompson.State)
    (hps : ∀ rm' : Array StateID, st.Corr rm' (ps.remap rm')) :
    BuildLoop1 S n (j + 1) (nfa.add ps).1 em (rm.set! j (nfa.add ps).2) := by
  obtain ⟨bcs, lsa, hc, sts, hn⟩ := h.agree
  obtain ⟨b2, l2, c2, h1, h2⟩ := nfa_add_spec nfa ps
  have hj : j < S.size := by
    have := (Array.getElem?_eq_some_iff.1 hst).1; exact this
  have hk := keptBefore_succ hst
  simp only [hg, Option.isNone_none, ite_true] at hk
  have hsize : (nfa.add ps).1.states.size = keptBefore S (j + 1) := by
    rw [h1]; simp [h.size, hk]
  refine ⟨⟨b2, l2, c2, nfa.states.push ps, ?_⟩, hsize, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, hn]
  · intro sid st' hsid hst' hg'
    by_cases hlt : sid < j
    · obtain ⟨ps', hps', hc'⟩ := h.pushed sid st' hlt hst' hg'
      refine ⟨ps', ?_, hc'⟩
      rw [h1]
      simp only []
      have hlt' : keptBefore S sid < nfa.states.size := by
        have := keptBefore_lt hst' hg' hlt (by omega)
        rw [h.size]; exact this
      rw [Array.getElem?_push_lt hlt']
      rw [Array.getElem?_eq_getElem hlt'] at hps'
      exact hps'
    · have : sid = j := by omega
      subst this
      have : st' = st := by rw [hst] at hst'; exact (Option.some.inj hst').symm
      subst this
      refine ⟨ps, ?_, hps⟩
      rw [h1]
      simp only []
      rw [Array.getElem?_push]; simp [h.size]
  · rw [Array.size_set!]; exact h.rmsize
  · intro sid st' hsid hst' hg'
    by_cases hlt : sid < j
    · rw [arr_get_set_ne _ _ _ _ (by omega)]
      exact h.rmval sid st' hlt hst' hg'
    · have : sid = j := by omega
      subst this
      rw [arr_get_set_eq _ _ _ (by rw [h.rmsize]; exact hj), h2, h.size]
  · intro e he
    obtain ⟨st', h3, h4, h5⟩ := h.emp1 e he
    exact ⟨st', h3, h4, by omega⟩
  · intro sid st' nx hsid hst' hg'
    by_cases hlt : sid < j
    · exact h.emp2 sid st' nx hlt hst' hg'
    · have : sid = j := by omega
      subst this
      rw [hst] at hst'
      have := Option.some.inj hst'
      subst this
      rw [hg] at hg'; cases hg'

theorem BuildLoop1.step_goto {S : Array Builder.State} {n nfa : NFA} {j : Nat}
    {em : Array (Nat × StateID)} {rm : Array StateID} (h : BuildLoop1 S n j nfa em rm)
    {st : Builder.State} (hst : S[j]? = some st) {nx : StateID} (hg : st.goto = some nx)
    (v : StateID) :
    BuildLoop1 S n (j + 1) nfa (em.push (j, nx)) (rm.set! j v) := by
  have hk := keptBefore_succ hst
  simp only [hg, Option.isNone_some] at hk
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hk
  refine ⟨h.agree, by rw [h.size, hk], ?_, by rw [Array.size_set!]; exact h.rmsize, ?_, ?_, ?_⟩
  · intro sid st' hsid hst' hg'
    have hlt : sid < j := by
      by_cases hlt : sid < j
      · exact hlt
      · have : sid = j := by omega
        subst this
        rw [hst] at hst'
        have := Option.some.inj hst'
        subst this
        rw [hg] at hg'; cases hg'
    exact h.pushed sid st' hlt hst' hg'
  · intro sid st' hsid hst' hg'
    have hlt : sid < j := by
      by_cases hlt : sid < j
      · exact hlt
      · have : sid = j := by omega
        subst this
        rw [hst] at hst'
        have := Option.some.inj hst'
        subst this
        rw [hg] at hg'; cases hg'
    rw [arr_get_set_ne _ _ _ _ (by omega)]
    exact h.rmval sid st' hlt hst' hg'
  · intro e he
    rw [Array.mem_push] at he
    rcases he with he | he
    · obtain ⟨st', h3, h4, h5⟩ := h.emp1 e he
      exact ⟨st', h3, h4, by omega⟩
    · subst he
      exact ⟨st, hst, hg, by omega⟩
  · intro sid st' nx' hsid hst' hg'
    rw [Array.mem_push]
    by_cases hlt : sid < j
    · exact Or.inl (h.emp2 sid st' nx' hlt hst' hg')
    · have : sid = j := by omega
      subst this
      rw [hst] at hst'
      have := Option.some.inj hst'
      subst this
      rw [hg] at hg'
      have := Option.some.inj hg'
      subst this
      exact Or.inr rfl

theorem GotoPath.goto_none {S : Array Builder.State} {x z : StateID} (hp : GotoPath S x z)
    (hx : (S[x.asUsize]?).bind Builder.State.goto = none) : z = x := by
  cases hp with
  | refl => rfl
  | step _ y _ h _ => rw [hx] at h; cases h

theorem GotoPath.unique {S : Array Builder.State} {x z z' : StateID} (hp : GotoPath S x z)
    (hz : (S[z.asUsize]?).bind Builder.State.goto = none) (hp' : GotoPath S x z')
    (hz' : (S[z'.asUsize]?).bind Builder.State.goto = none) : z = z' := by
  induction hp with
  | refl => exact (hp'.goto_none hz).symm
  | step x y z h hp ih =>
    cases hp' with
    | refl => rw [hz'] at h; cases h
    | step _ y' _ h' hp'' =>
      rw [h] at h'
      have := Option.some.inj h'
      subst this
      exact ih hz hp'' 

theorem GotoPath.lt {S : Array Builder.State} {x z : StateID} (hp : GotoPath S x z)
    (hz : z.asUsize < S.size) : x.asUsize < S.size := by
  cases hp with
  | refl => exact hz
  | step _ y _ h _ =>
    cases hq : S[x.asUsize]? with
    | none => rw [hq] at h; cases h
    | some st => exact (Array.getElem?_eq_some_iff.1 hq).1

theorem GotoPath.trans {S : Array Builder.State} {x y z : StateID} (h1 : GotoPath S x y)
    (h2 : GotoPath S y z) : GotoPath S x z := by
  induction h1 with
  | refl => exact h2
  | step x y' z' h hp ih => exact GotoPath.step x y' z h (ih h2)

theorem bang_goto {S : Array Builder.State} {x : StateID} (hx : x.asUsize < S.size) :
    S[x.asUsize]!.goto = (S[x.asUsize]?).bind Builder.State.goto := by
  simp [hx]

/-- The first `repeat` of `build`'s second loop finds the end of a chain of `goto` states. -/
theorem chain_find_eq {ε : Type} {S : Array Builder.State} {x z : StateID} (hp : GotoPath S x z)
    (hz : z.asUsize < S.size) (hn : (S[z.asUsize]?).bind Builder.State.goto = none)
    (f : Unit → StateID → Except ε (ForInStep StateID))
    (hy : ∀ (nn nx : StateID), nn.asUsize < S.size → (S[nn.asUsize]?).bind Builder.State.goto = some nx →
      f () nn = .ok (.yield nx))
    (hd : ∀ nn : StateID, nn.asUsize < S.size → (S[nn.asUsize]?).bind Builder.State.goto = none →
      f () nn = .ok (.done nn)) :
    forIn (m := Except ε) Lean.Loop.mk x f = .ok z := by
  induction hp with
  | refl =>
    simp only [ForIn.forIn]
    rw [Lean.Loop.forIn_eq_of_monadTail, hd _ hz hn]
    rfl
  | step x y z' h hp ih =>
    have hx := GotoPath.lt (GotoPath.step x y z' h hp) hz
    simp only [ForIn.forIn]
    rw [Lean.Loop.forIn_eq_of_monadTail, hy _ _ hx h]
    exact ih hz hn


/-- The chain of `goto` states from `cur` to the end `z` of its chain, `z` itself left out. -/
def OnChain (S : Array Builder.State) (cur z : StateID) (i : Nat) : Prop :=
  ∃ y : StateID, GotoPath S cur y ∧ GotoPath S y z ∧ y ≠ z ∧ y.asUsize = i

/-- The second `repeat` of `build`'s second loop writes the chain's end into each state of the chain. -/
theorem chain_write_eq {ε : Type} {S : Array Builder.State} {cur z : StateID} (hp : GotoPath S cur z)
    (f : Unit → Array StateID × Array Bool × StateID → Except ε (ForInStep (Array StateID × Array Bool × StateID)))
    (hz : z.asUsize < S.size)
    (hn : (S[z.asUsize]?).bind Builder.State.goto = none)
    (hy : ∀ (rm : Array StateID) (rd : Array Bool) (nn nx : StateID), nn.asUsize < S.size →
      (S[nn.asUsize]?).bind Builder.State.goto = some nx →
      f () (rm, rd, nn) = .ok (.yield (rm.set! nn.asUsize rm[z.asUsize]!, rd.set! nn.asUsize true, nx)))
    (hd : ∀ (rm : Array StateID) (rd : Array Bool) (nn : StateID), nn.asUsize < S.size →
      (S[nn.asUsize]?).bind Builder.State.goto = none → f () (rm, rd, nn) = .ok (.done (rm, rd, nn)))
    (rm : Array StateID) (rd : Array Bool) (hrm : rm.size = S.size) (hrd : rd.size = S.size) :
      ∃ r : Array StateID × Array Bool × StateID,
        forIn (m := Except ε) Lean.Loop.mk (rm, rd, cur) f = .ok r ∧
        r.2.2 = z ∧ r.1.size = S.size ∧ r.2.1.size = S.size ∧
        (∀ i, OnChain S cur z i → r.1[i]! = rm[z.asUsize]! ∧ r.2.1[i]! = true) ∧
        (∀ i, ¬ OnChain S cur z i → r.1[i]! = rm[i]! ∧ r.2.1[i]! = rd[i]!) := by
  induction hp generalizing rm rd with
  | refl z =>
    refine ⟨(rm, rd, z), ?_, rfl, hrm, hrd, ?_, fun i _ => ⟨rfl, rfl⟩⟩
    · simp only [ForIn.forIn]
      rw [Lean.Loop.forIn_eq_of_monadTail, hd _ _ _ hz hn]
      rfl
    · rintro i ⟨y, h1, h2, h3, h4⟩
      exact absurd (h1.goto_none hn) (fun h => h3 (h ▸ h2.goto_none (by rw [h]; exact hn) ▸ rfl))
  | step x y z' h hp ih =>
    have hx := GotoPath.lt (GotoPath.step x y z' h hp) hz
    have hne : x.asUsize ≠ z'.asUsize := by
      intro he
      have := StateID.ext_asUsize' he
      subst this
      rw [hn] at h; cases h
    obtain ⟨r, hr, hr1, hr2, hr3, hr4, hr5⟩ :=
      ih hz hn hy (rm.set! x.asUsize rm[z'.asUsize]!) (rd.set! x.asUsize true)
        (by rw [Array.size_set!]; exact hrm) (by rw [Array.size_set!]; exact hrd)
    refine ⟨r, ?_, hr1, hr2, hr3, ?_, ?_⟩
    · simp only [ForIn.forIn]
      rw [Lean.Loop.forIn_eq_of_monadTail, hy _ _ _ _ hx h]
      exact hr
    · intro i hi
      have hz' : (rm.set! x.asUsize rm[z'.asUsize]!)[z'.asUsize]! = rm[z'.asUsize]! :=
        arr_get_set_ne _ _ _ _ hne
      by_cases hc : OnChain S y z' i
      · obtain ⟨a, b⟩ := hr4 i hc
        exact ⟨by rw [a, hz'], b⟩
      · obtain ⟨a, b⟩ := hr5 i hc
        obtain ⟨w, hw1, hw2, hw3, hw4⟩ := hi
        have hix : i = x.asUsize := by
          cases hw1 with
          | refl => exact hw4.symm
          | step _ y' _ h' hp' =>
            rw [h] at h'
            have := Option.some.inj h'
            subst this
            exact absurd ⟨w, hp', hw2, hw3, hw4⟩ hc
        subst hix
        refine ⟨?_, ?_⟩
        · rw [a, arr_get_set_eq _ _ _ (by rw [hrm]; exact hx)]
        · rw [b, arr_get_set_eq _ _ _ (by rw [hrd]; exact hx)]
    · intro i hi
      have hne' : i ≠ x.asUsize := fun he => hi ⟨x, GotoPath.refl x, GotoPath.step x y z' h hp, 
        fun hxz => hne (by rw [hxz]), he.symm⟩
      have hnc : ¬ OnChain S y z' i := fun ⟨w, hw1, hw2, hw3, hw4⟩ =>
        hi ⟨w, GotoPath.step x y w h hw1, hw2, hw3, hw4⟩
      obtain ⟨a, b⟩ := hr5 i hnc
      exact ⟨by rw [a, arr_get_set_ne _ _ _ _ (Ne.symm hne')],
        by rw [b, arr_get_set_ne _ _ _ _ (Ne.symm hne')]⟩

theorem OnChain.goto_some {S : Array Builder.State} {cur z : StateID} {i : Nat}
    (h : OnChain S cur z i) : ∀ st : Builder.State, S[i]? = some st → st.goto ≠ none := by
  obtain ⟨y, h1, h2, h3, h4⟩ := h
  intro st hst hg
  subst h4
  cases h2 with
  | refl => exact h3 rfl
  | step _ w _ hw _ => rw [hst] at hw; simp [hg] at hw

/-- The invariant of `build`'s second loop after the elements `pre` of `empties` (`rm0` is the
renumbering the first loop leaves). -/
structure BuildLoop2 (S : Array Builder.State) (rm0 : Array StateID) (pre : List (Nat × StateID))
    (rm : Array StateID) (rd : Array Bool) : Prop where
  rmsize : rm.size = S.size
  rdsize : rd.size = S.size
  kept : ∀ (sid : Nat) (st : Builder.State), S[sid]? = some st → st.goto = none → rm[sid]! = rm0[sid]!
  done : ∀ x : StateID, x.asUsize < S.size → rd[x.asUsize]! = true →
    ∃ z, GotoPath S x z ∧ z.asUsize < S.size ∧ (S[z.asUsize]?).bind Builder.State.goto = none ∧
      rm[x.asUsize]! = rm0[z.asUsize]!
  proc : ∀ e ∈ pre, rd[e.1]! = true

theorem BuildLoop2.step_skip {S : Array Builder.State} {rm0 : Array StateID} {pre : List (Nat × StateID)}
    {rm : Array StateID} {rd : Array Bool} (h : BuildLoop2 S rm0 pre rm rd) (e : Nat × StateID)
    (he : rd[e.1]! = true) : BuildLoop2 S rm0 (pre ++ [e]) rm rd :=
  ⟨h.rmsize, h.rdsize, h.kept, h.done, fun e' he' => by
    rw [List.mem_append] at he'
    rcases he' with he' | he'
    · exact h.proc e' he'
    · simp only [List.mem_singleton] at he'; subst he'; exact he⟩

theorem BuildLoop2.step_run {S : Array Builder.State} {rm0 : Array StateID} {pre : List (Nat × StateID)}
    {rm rm' : Array StateID} {rd rd' : Array Bool} (h : BuildLoop2 S rm0 pre rm rd)
    {e : Nat} {nx z : StateID} {st : Builder.State} (hst : S[e]? = some st) (hg : st.goto = some nx)
    (hp : GotoPath S nx z) (hz : z.asUsize < S.size)
    (hn : (S[z.asUsize]?).bind Builder.State.goto = none)
    (hr1 : rm'.size = S.size) (hr2 : rd'.size = S.size)
    (hA : ∀ i, OnChain S nx z i →
      rm'[i]! = (rm.set! e rm[z.asUsize]!)[z.asUsize]! ∧ rd'[i]! = true)
    (hB : ∀ i, ¬ OnChain S nx z i →
      rm'[i]! = (rm.set! e rm[z.asUsize]!)[i]! ∧ rd'[i]! = (rd.set! e true)[i]!) :
    BuildLoop2 S rm0 (pre ++ [(e, nx)]) rm' rd' := by
  have he : e < S.size := (Array.getElem?_eq_some_iff.1 hst).1
  have hbind : (S[e]?).bind Builder.State.goto = some nx := by rw [hst]; exact hg
  -- the end state `z` is kept
  obtain ⟨stz, hstz, hgz⟩ : ∃ stz : Builder.State, S[z.asUsize]? = some stz ∧ stz.goto = none := by
    cases hq : S[z.asUsize]? with
    | none => exact absurd (by rw [hq]; rfl : (S[z.asUsize]?).bind Builder.State.goto = none) (by
        have := (Array.getElem?_eq_some_iff.2 ⟨hz, rfl⟩ : S[z.asUsize]? = some S[z.asUsize])
        rw [hq] at this; cases this)
    | some q => rw [hq] at hn; exact ⟨q, rfl, hn⟩
  have hez : e ≠ z.asUsize := by
    intro h'; subst h'; rw [hstz] at hst; cases hst; rw [hgz] at hg; cases hg
  have hrmz : rm[z.asUsize]! = rm0[z.asUsize]! := h.kept _ stz hstz hgz
  have hz1 : (rm.set! e rm[z.asUsize]!)[z.asUsize]! = rm0[z.asUsize]! := by
    rw [arr_get_set_ne _ _ _ _ hez, hrmz]
  refine ⟨hr1, hr2, ?_, ?_, ?_⟩
  · intro sid st' hs hgn
    have hse : e ≠ sid := by
      intro h'; subst h'; rw [hst] at hs; cases hs; rw [hg] at hgn; cases hgn
    have hnc : ¬ OnChain S nx z sid := fun hc => hc.goto_some st' hs hgn
    rw [(hB sid hnc).1, arr_get_set_ne _ _ _ _ hse]
    exact h.kept sid st' hs hgn
  · intro x hx hrd'
    by_cases hc : OnChain S nx z x.asUsize
    · obtain ⟨y, h1, h2, h3, h4⟩ := hc
      have := StateID.ext_asUsize' h4
      subst this
      exact ⟨z, h2, hz, hn, by rw [(hA y.asUsize ⟨y, h1, h2, h3, rfl⟩).1, hz1]⟩
    · obtain ⟨b1, b2⟩ := hB x.asUsize hc
      by_cases hxe : e = x.asUsize
      · subst hxe
        refine ⟨z, GotoPath.step x nx z hbind hp, hz, hn, ?_⟩
        rw [b1, arr_get_set_eq _ _ _ (by rw [h.rmsize]; exact he), hrmz]
      · rw [b2, arr_get_set_ne _ _ _ _ hxe] at hrd'
        obtain ⟨z', hp', hz'', hn', hv⟩ := h.done x hx hrd'
        exact ⟨z', hp', hz'', hn', by rw [b1, arr_get_set_ne _ _ _ _ hxe, hv]⟩
  · intro e' he'
    rw [List.mem_append] at he'
    have hold : e'.1 = e ∨ rd[e'.1]! = true := by
      rcases he' with he' | he'
      · exact Or.inr (h.proc e' he')
      · simp only [List.mem_singleton] at he'; subst he'; exact Or.inl rfl
    by_cases hc : OnChain S nx z e'.1
    · exact (hA e'.1 hc).2
    · obtain ⟨b1, b2⟩ := hB e'.1 hc
      rw [b2]
      by_cases hee : e = e'.1
      · rw [← hee, arr_get_set_eq _ _ _ (by rw [h.rdsize]; exact he)]
      · rw [arr_get_set_ne _ _ _ _ hee]
        rcases hold with h' | h'
        · exact absurd h'.symm hee
        · exact h'

theorem pk_byteRange (tr : Transition) :
    ∀ rm' : Array StateID, (Builder.State.byteRange tr).Corr rm' ((Thompson.State.byteRange tr).remap rm') := by
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap]
theorem pk_sparse0 (ts : Array Transition) (h : ts.size = 0) :
    ∀ rm' : Array StateID, (Builder.State.sparse ts).Corr rm' (Thompson.State.fail.remap rm') := by
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap, h]
theorem pk_sparse1 (ts : Array Transition) (h : ts.size = 1) :
    ∀ rm' : Array StateID, (Builder.State.sparse ts).Corr rm' ((Thompson.State.byteRange ts[0]!).remap rm') := by
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap, h]
theorem pk_sparse2 (ts : Array Transition) (h : 2 ≤ ts.size) :
    ∀ rm' : Array StateID, (Builder.State.sparse ts).Corr rm' ((Thompson.State.sparse ⟨ts⟩).remap rm') := by
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap]; omega
theorem pk_look (l : Look) (n : StateID) :
    ∀ rm' : Array StateID, (Builder.State.look l n).Corr rm' ((Thompson.State.look l n).remap rm') := by
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap]
theorem pk_captureStart (pid : PatternID) (g : SmallIndex) (n : StateID) (slot : SmallIndex) :
    ∀ rm' : Array StateID, (Builder.State.captureStart pid g n).Corr rm' ((Thompson.State.capture n pid g slot).remap rm') := by
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap]
theorem pk_captureEnd (pid : PatternID) (g : SmallIndex) (n : StateID) (slot : SmallIndex) :
    ∀ rm' : Array StateID, (Builder.State.captureEnd pid g n).Corr rm' ((Thompson.State.capture n pid g slot).remap rm') := by
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap]
theorem pk_union0 (alts : Array StateID) (h : alts.size = 0) :
    ∀ rm' : Array StateID, (Builder.State.union alts).Corr rm' (Thompson.State.fail.remap rm') := by
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap, h]
theorem pk_union2 (alts : Array StateID) (h : alts.size = 2) (a0 a1 : StateID) (h0 : alts[0]! = a0)
    (h1 : alts[1]! = a1) :
    ∀ rm' : Array StateID, (Builder.State.union alts).Corr rm' ((Thompson.State.binaryUnion a0 a1).remap rm') := by
  subst h0; subst h1
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap, h]
theorem pk_union3 (alts : Array StateID) (h : 3 ≤ alts.size) :
    ∀ rm' : Array StateID, (Builder.State.union alts).Corr rm' ((Thompson.State.union alts).remap rm') := by
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap]; omega
theorem pk_unionR0 (alts : Array StateID) (h : alts.size = 0) :
    ∀ rm' : Array StateID, (Builder.State.unionReverse alts).Corr rm' (Thompson.State.fail.remap rm') := by
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap, h]
theorem pk_unionR2 (alts : Array StateID) (h : alts.size = 2) (a0 a1 : StateID) (h0 : alts[0]! = a0)
    (h1 : alts[1]! = a1) :
    ∀ rm' : Array StateID, (Builder.State.unionReverse alts).Corr rm' ((Thompson.State.binaryUnion a1 a0).remap rm') := by
  subst h0; subst h1
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap, h]
theorem pk_unionR3 (alts : Array StateID) (h : 3 ≤ alts.size) :
    ∀ rm' : Array StateID, (Builder.State.unionReverse alts).Corr rm' ((Thompson.State.union alts.reverse).remap rm') := by
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap]; omega
theorem pk_fail :
    ∀ rm' : Array StateID, (Builder.State.fail).Corr rm' (Thompson.State.fail.remap rm') := by
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap]
theorem pk_match (pid : PatternID) :
    ∀ rm' : Array StateID, (Builder.State.match pid).Corr rm' ((Thompson.State.match pid).remap rm') := by
  intro rm'; simp [Builder.State.Corr, Thompson.State.remap]

theorem intoNfa_form (self : NFA) :
    ∃ bc he ls, self.intoNfa = { self with byteClasses := bc, hasEmpty := he, lookSetPrefixAny := ls } := by
  unfold NFA.intoNfa
  exact ⟨_, _, _, rfl⟩

theorem setCaptures_form {self n : NFA} {caps : Array (Array (Option String))}
    (h : self.setCaptures caps = .ok n) : ∃ gi, n = { self with groupInfo := gi } := by
  unfold NFA.setCaptures at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i gi _
    cases h
    exact ⟨gi, rfl⟩

theorem goto_union_one (alts : Array StateID) (h : alts.size = 1) :
    (Builder.State.union alts).goto = some alts[0] := by
  show (if h : alts.size = 1 then some alts[0] else none) = _
  simp [h]
theorem goto_union_ne (alts : Array StateID) (h : alts.size ≠ 1) :
    (Builder.State.union alts).goto = none := by
  show (if h : alts.size = 1 then some alts[0] else none) = _
  simp [h]
theorem goto_unionReverse_one (alts : Array StateID) (h : alts.size = 1) :
    (Builder.State.unionReverse alts).goto = some alts[0] := by
  show (if h : alts.size = 1 then some alts[0] else none) = _
  simp [h]
theorem goto_unionReverse_ne (alts : Array StateID) (h : alts.size ≠ 1) :
    (Builder.State.unionReverse alts).goto = none := by
  show (if h : alts.size = 1 then some alts[0] else none) = _
  simp [h]

theorem keptBefore_le (S : Array Builder.State) (j : Nat) : keptBefore S j ≤ j := by
  unfold keptBefore
  calc _ ≤ (S.toList.take j).length := List.length_filter_le _ _
    _ ≤ j := by rw [List.length_take]; exact Nat.min_le_left _ _

theorem goto_mem_succs {st : Builder.State} {nx : StateID} (h : st.goto = some nx) : nx ∈ st.succs := by
  cases st with
  | empty next => simp [Builder.State.goto] at h; subst h; simp [Builder.State.succs]
  | union alts =>
    by_cases h1 : alts.size = 1
    · rw [goto_union_one alts h1] at h
      cases h
      simp only [Builder.State.succs, Array.mem_toList_iff]
      exact Array.getElem_mem _
    · rw [goto_union_ne alts h1] at h; cases h
  | unionReverse alts =>
    by_cases h1 : alts.size = 1
    · rw [goto_unionReverse_one alts h1] at h
      cases h
      simp only [Builder.State.succs, Array.mem_toList_iff]
      exact Array.getElem_mem _
    · rw [goto_unionReverse_ne alts h1] at h; cases h
  | _ => simp [Builder.State.goto] at h

theorem stateID_newUnchecked_asUsize {k : Nat} (h : k < StateID.LIMIT) :
    (StateID.newUnchecked k).asUsize = k := by
  have : k < 2 ^ 32 := by
    have h2 : StateID.LIMIT = SmallIndex.MAX.val.toNat + 1 := rfl
    have : SmallIndex.MAX.val.toNat = 0x7FFF_FFFE := by decide
    omega
  simp [StateID.newUnchecked, SmallIndex.newUnchecked, StateID.asUsize, SmallIndex.asUsize,
    Nat.mod_eq_of_lt this]

theorem chain_write_spec {ε : Type} {S : Array Builder.State} {cur z : StateID} (hp : GotoPath S cur z)
    (f : Unit → Array StateID × Array Bool × StateID → Except ε (ForInStep (Array StateID × Array Bool × StateID)))
    (hz : z.asUsize < S.size)
    (hn : (S[z.asUsize]?).bind Builder.State.goto = none)
    (hy : ∀ (rm : Array StateID) (rd : Array Bool) (nn nx : StateID), nn.asUsize < S.size →
      (S[nn.asUsize]?).bind Builder.State.goto = some nx →
      f () (rm, rd, nn) = .ok (.yield (rm.set! nn.asUsize rm[z.asUsize]!, rd.set! nn.asUsize true, nx)))
    (hd : ∀ (rm : Array StateID) (rd : Array Bool) (nn : StateID), nn.asUsize < S.size →
      (S[nn.asUsize]?).bind Builder.State.goto = none → f () (rm, rd, nn) = .ok (.done (rm, rd, nn)))
    (rm : Array StateID) (rd : Array Bool) (hrm : rm.size = S.size) (hrd : rd.size = S.size)
    (r : Array StateID × Array Bool × StateID)
    (h : forIn (m := Except ε) Lean.Loop.mk (rm, rd, cur) f = .ok r) :
    r.1.size = S.size ∧ r.2.1.size = S.size ∧
      (∀ i, OnChain S cur z i → r.1[i]! = rm[z.asUsize]! ∧ r.2.1[i]! = true) ∧
      (∀ i, ¬ OnChain S cur z i → r.1[i]! = rm[i]! ∧ r.2.1[i]! = rd[i]!) := by
  obtain ⟨r', hr', _, h1, h2, h3, h4⟩ := chain_write_eq hp f hz hn hy hd rm rd hrm hrd
  rw [hr'] at h
  injection h with h
  subst h
  exact ⟨h1, h2, h3, h4⟩

theorem chain_write_noerr {ε : Type} {S : Array Builder.State} {cur z : StateID} (hp : GotoPath S cur z)
    (f : Unit → Array StateID × Array Bool × StateID → Except ε (ForInStep (Array StateID × Array Bool × StateID)))
    (hz : z.asUsize < S.size)
    (hn : (S[z.asUsize]?).bind Builder.State.goto = none)
    (hy : ∀ (rm : Array StateID) (rd : Array Bool) (nn nx : StateID), nn.asUsize < S.size →
      (S[nn.asUsize]?).bind Builder.State.goto = some nx →
      f () (rm, rd, nn) = .ok (.yield (rm.set! nn.asUsize rm[z.asUsize]!, rd.set! nn.asUsize true, nx)))
    (hd : ∀ (rm : Array StateID) (rd : Array Bool) (nn : StateID), nn.asUsize < S.size →
      (S[nn.asUsize]?).bind Builder.State.goto = none → f () (rm, rd, nn) = .ok (.done (rm, rd, nn)))
    (rm : Array StateID) (rd : Array Bool) (hrm : rm.size = S.size) (hrd : rd.size = S.size)
    (err : ε) (h : forIn (m := Except ε) Lean.Loop.mk (rm, rd, cur) f = .error err) : False := by
  obtain ⟨r', hr', _⟩ := chain_write_eq hp f hz hn hy hd rm rd hrm hrd
  rw [hr'] at h
  cases h

theorem shape_tail (S : Array Builder.State) (hcl : Builder.Closed S)
    (hsz : S.size ≤ StateID.LIMIT) (n nfa1 : NFA) (em : Array (Nat × StateID))
    (rm0 rm : Array StateID) (rd : Array Bool) (hL1 : BuildLoop1 S n S.size nfa1 em rm0)
    (hL2 : BuildLoop2 S rm0 em.toList rm rd) :
    (∀ (sid : Nat) (st : Builder.State), S[sid]? = some st →
          match st.goto with
          | some n => rm[sid]! = rm[n.asUsize]!
          | none => ∃ st', (rm[sid]!).asUsize < (nfa1.states.map (·.remap rm)).size ∧
              (nfa1.states.map (·.remap rm))[(rm[sid]!).asUsize]? = some st' ∧ st.Corr rm st') ∧
    (∀ k, k < (nfa1.states.map (·.remap rm)).size → ∃ (sid : Nat) (st : Builder.State) (st' : Thompson.State),
          S[sid]? = some st ∧ st.goto = none ∧ (rm[sid]!).asUsize = k ∧
            (nfa1.states.map (·.remap rm))[k]? = some st' ∧ st.Corr rm st') ∧
    (∀ x y : Nat, ∀ sx sy : Builder.State, S[x]? = some sx → S[y]? = some sy →
          sx.goto = none → sy.goto = none → rm[x]! = rm[y]! → x = y) := by
  -- the number a kept state gets
  have hval : ∀ (sid : Nat) (st : Builder.State), S[sid]? = some st → st.goto = none →
      rm[sid]! = StateID.must (keptBefore S sid) ∧ (rm[sid]!).asUsize = keptBefore S sid ∧
      keptBefore S sid < nfa1.states.size := by
    intro sid st hs hg
    have hlt : sid < S.size := (Array.getElem?_eq_some_iff.1 hs).1
    have h1 : rm[sid]! = StateID.must (keptBefore S sid) := by
      rw [hL2.kept sid st hs hg]; exact hL1.rmval sid st hlt hs hg
    have h2 : keptBefore S sid < nfa1.states.size := by
      rw [hL1.size]; exact keptBefore_lt hs hg hlt (Nat.le_refl _)
    refine ⟨h1, ?_, h2⟩
    rw [h1]
    exact stateID_must_asUsize (by have := keptBefore_le S sid; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro sid st hs
    have hlt : sid < S.size := (Array.getElem?_eq_some_iff.1 hs).1
    cases hg : st.goto with
    | none =>
      simp only []
      obtain ⟨h1, h2, h3⟩ := hval sid st hs hg
      obtain ⟨ps, hps, hc⟩ := hL1.pushed sid st hlt hs hg
      refine ⟨ps.remap rm, ?_, ?_, hc rm⟩
      · rw [h2, Array.size_map]; exact h3
      · rw [h2, Array.getElem?_map, hps]; rfl
    | some nx =>
      simp only []
      -- sid is a goto state: it was remapped
      have hmem : (sid, nx) ∈ em.toList := by
        rw [Array.mem_toList_iff]; exact hL1.emp2 sid st nx hlt hs hg
      have hrd := hL2.proc _ hmem
      have hx : (StateID.newUnchecked sid).asUsize = sid := stateID_newUnchecked_asUsize (by omega)
      obtain ⟨z, hp, hz, hn, hv⟩ := hL2.done (StateID.newUnchecked sid) (by rw [hx]; exact hlt)
        (by rw [hx]; exact hrd)
      rw [hx] at hv
      have hnxlt : nx.asUsize < S.size := hcl sid st hs nx (goto_mem_succs hg)
      have hpn : GotoPath S nx z := by
        cases hp with
        | refl => rw [hx, hs] at hn; simp [hg] at hn
        | step _ y _ h hp' =>
          rw [hx, hs] at h
          simp only [Option.bind_some, hg] at h
          have := Option.some.inj h
          subst this; exact hp'
      rw [hv]
      obtain ⟨stn, hstn⟩ : ∃ stn : Builder.State, S[nx.asUsize]? = some stn :=
        ⟨_, Array.getElem?_eq_getElem hnxlt⟩
      cases hgn : stn.goto with
      | none =>
        have hgn2 : (S[nx.asUsize]?).bind Builder.State.goto = none := by rw [hstn]; exact hgn
        have hzn : z = nx := hpn.goto_none hgn2
        rw [hzn]
        exact (hL2.kept _ stn hstn hgn).symm
      | some m =>
        have hmem' : (nx.asUsize, m) ∈ em.toList := by
          rw [Array.mem_toList_iff]; exact hL1.emp2 nx.asUsize stn m hnxlt hstn hgn
        have hrd' := hL2.proc _ hmem'
        obtain ⟨z', hp', hz', hn', hv'⟩ := hL2.done nx hnxlt hrd'
        have hzz := hpn.unique hn hp' hn'
        rw [hv', hzz]
  · intro k hk
    rw [Array.size_map, hL1.size] at hk
    obtain ⟨sid, st, hlt, hs, hg, hk'⟩ := keptBefore_surj S.size (Nat.le_refl _) k hk
    obtain ⟨h1, h2, h3⟩ := hval sid st hs hg
    obtain ⟨ps, hps, hc⟩ := hL1.pushed sid st hlt hs hg
    refine ⟨sid, st, ps.remap rm, hs, hg, by rw [h2, hk'], ?_, hc rm⟩
    rw [← hk', Array.getElem?_map, hps]; rfl
  · intro x y sx sy hx hy hgx hgy hxy
    obtain ⟨h1, h2, h3⟩ := hval x sx hx hgx
    obtain ⟨h1', h2', h3'⟩ := hval y sy hy hgy
    have hkk : keptBefore S x = keptBefore S y := by rw [← h2, ← h2', hxy]
    have hxl : x < S.size := (Array.getElem?_eq_some_iff.1 hx).1
    have hyl : y < S.size := (Array.getElem?_eq_some_iff.1 hy).1
    rcases Nat.lt_trichotomy x y with hlt | heq | hlt
    · have := keptBefore_lt hx hgx hlt (Nat.le_of_lt hyl); omega
    · exact heq
    · have := keptBefore_lt hy hgy hlt (Nat.le_of_lt hxl); omega

end Builder

/-- What `Builder.build` does, as a renumbering `rm` of the builder's states: the first loop makes one NFA state
for each state that has no `goto` (`empty` and a union of one alternate have one), in order; the second
makes each `goto` state, and each state of a chain of them, take the number of the first state after the
chain. `rm` is one-to-one on the states that are kept. -/
theorem Builder.build_shape (b : Builder) (a u : StateID) (nfa : NFA) (h : b.build a u = .ok nfa)
    (hcl : Builder.Closed b.states) (hge : Builder.GotoEnds b.states)
    (hsz : b.states.size ≤ StateID.LIMIT) :
    ∃ rm : Array StateID, rm.size = b.states.size ∧
      nfa.startAnchored = rm[a.asUsize]! ∧ nfa.startUnanchored = rm[u.asUsize]! ∧
      nfa.startPatterns = b.startPatterns.map (fun x => rm[x.asUsize]!) ∧
      nfa.lookMatcher = b.lookMatcher ∧ nfa.utf8 = b.utf8 ∧ nfa.reverse = b.reverse ∧
      nfa.states.size = (b.states.toList.filter fun st => st.goto.isNone).length ∧
      (∀ (sid : Nat) (st : Builder.State), b.states[sid]? = some st →
        match st.goto with
        | some n => rm[sid]! = rm[n.asUsize]!
        | none => ∃ st', (rm[sid]!).asUsize < nfa.states.size ∧
            nfa.states[(rm[sid]!).asUsize]? = some st' ∧ st.Corr rm st') ∧
      (∀ k, k < nfa.states.size → ∃ (sid : Nat) (st : Builder.State) (st' : Thompson.State),
        b.states[sid]? = some st ∧ st.goto = none ∧ (rm[sid]!).asUsize = k ∧
          nfa.states[k]? = some st' ∧ st.Corr rm st') ∧
      (∀ x y : Nat, ∀ sx sy : Builder.State, b.states[x]? = some sx → b.states[y]? = some sy →
        sx.goto = none → sy.goto = none → rm[x]! = rm[y]! → x = y) := by
  unfold Builder.build at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · rename_i hpat
    exfalso
    split at h
    · cases h
    · rename_i v hv
      simp [panicWithPosWithDecl, panic, panicCore] at hv
  · rename_i hpat
    split at h
    · rename_i n hn
      split at h
      · cases h
      · rename_i v hv
        split at h
        · cases h
        · rename_i v2 hv2
          injection h with h
          obtain ⟨gi, hn'⟩ := Builder.setCaptures_form hn
          have hn1 : n.states = #[] := by rw [hn']; rfl
          have hn2 : n.startAnchored = a := by rw [hn']; rfl
          have hn3 : n.startUnanchored = u := by rw [hn']; rfl
          have hn4 : n.startPatterns = b.startPatterns := by rw [hn']; rfl
          have hn5 : n.utf8 = b.utf8 := by rw [hn']; rfl
          have hn6 : n.reverse = b.reverse := by rw [hn']; rfl
          have hn7 : n.lookMatcher = b.lookMatcher := by rw [hn']; rfl
          have L1v : Builder.BuildLoop1 b.states n b.states.size v.1 v.2.1 v.2.2 := by
            refine Builder.forIn'_range_inv b.states.size _ (fun i a => Builder.BuildLoop1 b.states n i a.1 a.2.1 a.2.2) ?_ _ _ ?_ hv
            · intro i hi s hP
              obtain ⟨nfa1, em, rm⟩ := s
              have hi' : i < b.states.size := (Builder.mem_rng _ _).1 hi
              simp only []
              split
              · rename_i nx heq
                have hst : b.states[i]? = some (Builder.State.empty nx) := by
                  rw [Array.getElem?_eq_getElem hi', heq]
                exact ⟨_, rfl, hP.step_goto hst rfl _⟩
              · rename_i trans heq
                have hst : b.states[i]? = some (Builder.State.byteRange trans) := by
                  rw [Array.getElem?_eq_getElem hi', heq]
                exact ⟨_, rfl, hP.step_kept hst rfl _ (Builder.pk_byteRange trans)⟩
              · rename_i ts heq
                have hst : b.states[i]? = some (Builder.State.sparse ts) := by
                  rw [Array.getElem?_eq_getElem hi', heq]
                split
                · rename_i h0
                  exact ⟨_, rfl, hP.step_kept hst rfl _ (Builder.pk_sparse0 ts h0)⟩
                · rename_i h1
                  exact ⟨_, rfl, hP.step_kept hst rfl _ (Builder.pk_sparse1 ts h1)⟩
                · rename_i hx0 hx1
                  have h2 : 2 ≤ ts.size := by
                    by_cases a0 : ts.size = 0
                    · exact absurd a0 hx0
                    · by_cases a1 : ts.size = 1
                      · exact absurd a1 hx1
                      · omega
                  exact ⟨_, rfl, hP.step_kept hst rfl _ (Builder.pk_sparse2 ts h2)⟩
              · rename_i lk nx heq
                have hst : b.states[i]? = some (Builder.State.look lk nx) := by
                  rw [Array.getElem?_eq_getElem hi', heq]
                exact ⟨_, rfl, hP.step_kept hst rfl _ (Builder.pk_look lk nx)⟩
              · rename_i pid g nx heq
                have hst : b.states[i]? = some (Builder.State.captureStart pid g nx) := by
                  rw [Array.getElem?_eq_getElem hi', heq]
                exact ⟨_, rfl, hP.step_kept hst rfl _ (Builder.pk_captureStart pid g nx _)⟩
              · rename_i pid g nx heq
                have hst : b.states[i]? = some (Builder.State.captureEnd pid g nx) := by
                  rw [Array.getElem?_eq_getElem hi', heq]
                exact ⟨_, rfl, hP.step_kept hst rfl _ (Builder.pk_captureEnd pid g nx _)⟩
              · rename_i alts heq
                have hst : b.states[i]? = some (Builder.State.union alts) := by
                  rw [Array.getElem?_eq_getElem hi', heq]
                split
                · rename_i h0
                  have hg : (Builder.State.union alts).goto = none := by
                    exact Builder.goto_union_ne alts (by omega)
                  exact ⟨_, rfl, hP.step_kept hst hg _ (Builder.pk_union0 alts h0)⟩
                · rename_i h0
                  split
                  · rename_i h1
                    have hg : (Builder.State.union alts).goto = some alts[0] := by
                      exact Builder.goto_union_one alts h1
                    exact ⟨_, rfl, hP.step_goto hst hg _⟩
                  · rename_i h1
                    have hg : (Builder.State.union alts).goto = none := by
                      exact Builder.goto_union_ne alts h1
                    split
                    · rename_i h2
                      exact ⟨_, rfl, hP.step_kept hst hg _ (Builder.pk_union2 alts h2 _ _ (by simp [h2]) (by simp [h2]))⟩
                    · rename_i h2
                      exact ⟨_, rfl, hP.step_kept hst hg _ (Builder.pk_union3 alts (by omega))⟩
              · rename_i alts heq
                have hst : b.states[i]? = some (Builder.State.unionReverse alts) := by
                  rw [Array.getElem?_eq_getElem hi', heq]
                split
                · rename_i h0
                  have hg : (Builder.State.unionReverse alts).goto = none := by
                    exact Builder.goto_unionReverse_ne alts (by omega)
                  exact ⟨_, rfl, hP.step_kept hst hg _ (Builder.pk_unionR0 alts h0)⟩
                · rename_i h0
                  split
                  · rename_i h1
                    have hg : (Builder.State.unionReverse alts).goto = some alts[0] := by
                      exact Builder.goto_unionReverse_one alts h1
                    exact ⟨_, rfl, hP.step_goto hst hg _⟩
                  · rename_i h1
                    have hg : (Builder.State.unionReverse alts).goto = none := by
                      exact Builder.goto_unionReverse_ne alts h1
                    split
                    · rename_i h2
                      exact ⟨_, rfl, hP.step_kept hst hg _ (Builder.pk_unionR2 alts h2 _ _ (by simp [h2]) (by simp [h2]))⟩
                    · rename_i h2
                      exact ⟨_, rfl, hP.step_kept hst hg _ (Builder.pk_unionR3 alts (by omega))⟩
              · rename_i heq
                have hst : b.states[i]? = some Builder.State.fail := by
                  rw [Array.getElem?_eq_getElem hi', heq]
                exact ⟨_, rfl, hP.step_kept hst rfl _ Builder.pk_fail⟩
              · rename_i pid heq
                have hst : b.states[i]? = some (Builder.State.match pid) := by
                  rw [Array.getElem?_eq_getElem hi', heq]
                exact ⟨_, rfl, hP.step_kept hst rfl _ (Builder.pk_match pid)⟩
            · show Builder.BuildLoop1 b.states n 0 n #[] (Array.replicate b.states.size StateID.ZERO)
              refine ⟨⟨n.byteClassSet, n.lookSetAny, n.hasCapture, n.states, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hn1, Builder.keptBefore_zero]; rfl
              · intro sid st hsid; omega
              · simp
              · intro sid st hsid; omega
              · intro e he; simp at he
              · intro sid st nx hsid; omega
          have L2v : Builder.BuildLoop2 b.states v.2.2 v.2.1.toList v2.1 v2.2 := by
            rw [← Array.forIn_toList] at hv2
            refine Builder.forIn_list_inv v.2.1.toList _ (fun pre s => Builder.BuildLoop2 b.states v.2.2 pre s.1 s.2) ?_ _ _ ?_ hv2
            · intro pre x l s hl hP
              obtain ⟨rm, rd⟩ := s
              have hx : x ∈ v.2.1 := by
                rw [← Array.mem_toList_iff, ← hl]; simp
              obtain ⟨st, hst, hg, hxlt⟩ := L1v.emp1 x hx
              simp only []
              split
              · rename_i hrd
                exact ⟨_, rfl, hP.step_skip x hrd⟩
              · rename_i hrd
                have hnxlt : x.2.asUsize < b.states.size := hcl x.1 st hst x.2 (Builder.goto_mem_succs hg)
                obtain ⟨z0, hp0, hz0, hn0⟩ := hge x.2 hnxlt
                split
                · rename_i err heq
                  rw [Builder.chain_find_eq hp0 hz0 hn0 _ ?_ ?_] at heq
                  · cases heq
                  · intro nn nx hnn hg; simp only [Builder.bang_goto hnn, hg]
                  · intro nn hnn hg; simp only [Builder.bang_goto hnn, hg]
                · rename_i z heq
                  rw [Builder.chain_find_eq hp0 hz0 hn0 _ ?_ ?_] at heq
                  · injection heq with heq
                    subst heq
                    split
                    · rename_i err heq2
                      refine (Builder.chain_write_noerr hp0 _ hz0 hn0 (fun rm rd nn nx hnn hg => ?_)
                        (fun rm rd nn hnn hg => ?_) _ _ ?_ ?_ err heq2).elim
                      · simp only [Builder.bang_goto hnn, hg]
                      · simp only [Builder.bang_goto hnn, hg]
                      · rw [Array.size_set!]; exact hP.rmsize
                      · rw [Array.size_set!]; exact hP.rdsize
                    · rename_i r heq2
                      have key := Builder.chain_write_spec hp0 _ hz0 hn0 (fun rm rd nn nx hnn hg => ?_)
                        (fun rm rd nn hnn hg => ?_) _ _ ?_ ?_ r heq2
                      · obtain ⟨hr1, hr2, hA, hB⟩ := key
                        exact ⟨_, rfl, Builder.BuildLoop2.step_run hP hst hg hp0 hz0 hn0 hr1 hr2 hA hB⟩
                      · simp only [Builder.bang_goto hnn, hg]
                      · simp only [Builder.bang_goto hnn, hg]
                      · rw [Array.size_set!]; exact hP.rmsize
                      · rw [Array.size_set!]; exact hP.rdsize
                  · intro nn nx hnn hg; simp only [Builder.bang_goto hnn, hg]
                  · intro nn hnn hg; simp only [Builder.bang_goto hnn, hg]
            · show Builder.BuildLoop2 b.states v.2.2 [] v.2.2 (Array.replicate b.states.size false)
              exact ⟨L1v.rmsize, by simp, fun _ _ _ _ => rfl, fun x hx hrd => by by_cases hi : x.asUsize < b.states.size <;> simp [hi] at hrd, fun e he => by simp at he⟩
          obtain ⟨bc, he, ls, hI⟩ := Builder.intoNfa_form (v.fst.remap v2.fst)
          obtain ⟨bcs, lsa, hc, sts, hv1⟩ := L1v.agree
          have hst : nfa.states = v.fst.states.map (·.remap v2.fst) := by
            rw [← h, hI]; rfl
          have hvA : v.fst.startAnchored = a := by rw [hv1]; exact hn2
          have hvU : v.fst.startUnanchored = u := by rw [hv1]; exact hn3
          have hvP : v.fst.startPatterns = b.startPatterns := by rw [hv1]; exact hn4
          have hvu : v.fst.utf8 = b.utf8 := by rw [hv1]; exact hn5
          have hvr : v.fst.reverse = b.reverse := by rw [hv1]; exact hn6
          have hvl : v.fst.lookMatcher = b.lookMatcher := by rw [hv1]; exact hn7
          have tail := Builder.shape_tail b.states hcl hsz n v.fst v.snd.fst v.snd.snd v2.fst v2.snd L1v L2v
          refine ⟨v2.fst, L2v.rmsize, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← h, hI]
            show v2.fst[v.fst.startAnchored.asUsize]! = _
            rw [hvA]
          · rw [← h, hI]
            show v2.fst[v.fst.startUnanchored.asUsize]! = _
            rw [hvU]
          · rw [← h, hI]
            show v.fst.startPatterns.map (fun x => v2.fst[x.asUsize]!) = _
            rw [hvP]
          · rw [← h, hI]
            show v.fst.lookMatcher = _
            exact hvl
          · rw [← h, hI]
            show v.fst.utf8 = _
            exact hvu
          · rw [← h, hI]
            show v.fst.reverse = _
            exact hvr
          · rw [hst, Array.size_map, L1v.size, Builder.keptBefore_size]
          · rw [hst]; exact tail.1
          · rw [hst]; exact tail.2.1
          · exact tail.2.2
    · cases h

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Builder.build_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Builder.build_shape

namespace Builder

/-- What one move of a thread does from a builder state, apart from where the state is. -/
def State.Mv (lm : LookMatcher) (hay : ByteArray) (hs : Nat) : Builder.State → Nat → StateID → Nat → Prop
  | .empty next, i, v, j => v = next ∧ j = i
  | .byteRange t, i, v, j => ∃ b, BytesAt hay i [b] ∧ (t.start ≤ b ∧ b ≤ t.end) ∧ v = t.next ∧ j = i + 1
  | .sparse ts, i, v, j => ∃ t ∈ ts.toList, ∃ b, BytesAt hay i [b] ∧ (t.start ≤ b ∧ b ≤ t.end) ∧ v = t.next ∧ j = i + 1
  | .look l n, i, v, j => lm.matches l hay i hs = true ∧ v = n ∧ j = i
  | .captureStart _ _ n, i, v, j => v = n ∧ j = i
  | .captureEnd _ _ n, i, v, j => v = n ∧ j = i
  | .union alts, i, v, j => v ∈ alts.toList ∧ j = i
  | .unionReverse alts, i, v, j => v ∈ alts.toList ∧ j = i
  | .fail, _, _, _ => False
  | .match _, _, _, _ => False

theorem step_iff {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {z v : StateID} {i j : Nat} :
    Step lm hay hs sts (z, i) (v, j) ↔ ∃ st, sts[z.asUsize]? = some st ∧ st.Mv lm hay hs i v j := by
  constructor
  · intro h
    cases h with
    | empty _ next _ h => exact ⟨_, h, rfl, rfl⟩
    | byteRange _ t _ b h hb hr => exact ⟨_, h, b, hb, hr, rfl, rfl⟩
    | sparse _ ts t _ b h ht hb hr => exact ⟨_, h, t, ht, b, hb, hr, rfl, rfl⟩
    | look _ l next _ h hl => exact ⟨_, h, hl, rfl, rfl⟩
    | captureStart _ _ _ next _ h => exact ⟨_, h, rfl, rfl⟩
    | captureEnd _ _ _ next _ h => exact ⟨_, h, rfl, rfl⟩
    | union _ alts next _ h hn => exact ⟨_, h, hn, rfl⟩
    | unionReverse _ alts next _ h hn => exact ⟨_, h, hn, rfl⟩
  · rintro ⟨st, hst, hm⟩
    cases st with
    | empty n => obtain ⟨rfl, rfl⟩ := hm; exact .empty _ _ _ hst
    | byteRange t => obtain ⟨b, hb, hr, rfl, rfl⟩ := hm; exact .byteRange _ t _ b hst hb hr
    | sparse ts => obtain ⟨t, ht, b, hb, hr, rfl, rfl⟩ := hm; exact .sparse _ ts t _ b hst ht hb hr
    | look l n => obtain ⟨hl, rfl, rfl⟩ := hm; exact .look _ l _ _ hst hl
    | captureStart pid g n => obtain ⟨rfl, rfl⟩ := hm; exact .captureStart _ pid g _ _ hst
    | captureEnd pid g n => obtain ⟨rfl, rfl⟩ := hm; exact .captureEnd _ pid g _ _ hst
    | union alts => obtain ⟨hn, rfl⟩ := hm; exact .union _ alts _ _ hst hn
    | unionReverse alts => obtain ⟨hn, rfl⟩ := hm; exact .unionReverse _ alts _ _ hst hn
    | fail => exact hm.elim
    | «match» _ => exact hm.elim

end Builder

/-- What one move of a thread does from an NFA state. -/
def State.Mv (lm : LookMatcher) (hay : ByteArray) (hs : Nat) : State → Nat → StateID → Nat → Prop
  | .byteRange t, i, v, j => ∃ b, BytesAt hay i [b] ∧ (t.start ≤ b ∧ b ≤ t.end) ∧ v = t.next ∧ j = i + 1
  | .sparse st, i, v, j => ∃ t ∈ st.transitions.toList, ∃ b, BytesAt hay i [b] ∧ (t.start ≤ b ∧ b ≤ t.end) ∧ v = t.next ∧ j = i + 1
  | .look l n, i, v, j => lm.matches l hay i hs = true ∧ v = n ∧ j = i
  | .union alts, i, v, j => v ∈ alts.toList ∧ j = i
  | .binaryUnion a b, i, v, j => (v = a ∨ v = b) ∧ j = i
  | .capture n _ _ _, i, v, j => v = n ∧ j = i
  | .fail, _, _, _ => False
  | .match _, _, _, _ => False

theorem nfa_step_iff {nfa : NFA} {hay : ByteArray} {hs : Nat} {z v : StateID} {i j : Nat} :
    NFA.Step nfa hay hs (z, i) (v, j) ↔ (nfa.state z).Mv nfa.lookMatcher hay hs i v j := by
  constructor
  · intro h
    cases h with
    | byteRange _ t _ b h hb hr => rw [h]; exact ⟨b, hb, hr, rfl, rfl⟩
    | sparse _ st t _ b h ht hb hr => rw [h]; exact ⟨t, ht, b, hb, hr, rfl, rfl⟩
    | look _ l next _ h hl => rw [h]; exact ⟨hl, rfl, rfl⟩
    | union _ alts next _ h hn => rw [h]; exact ⟨hn, rfl⟩
    | binaryUnion1 _ a b _ h => rw [h]; exact ⟨.inl rfl, rfl⟩
    | binaryUnion2 _ a b _ h => rw [h]; exact ⟨.inr rfl, rfl⟩
    | capture _ next _ _ _ _ h => rw [h]; exact ⟨rfl, rfl⟩
  · intro hm
    generalize hst : nfa.state z = st at hm
    cases st with
    | byteRange t => obtain ⟨b, hb, hr, rfl, rfl⟩ := hm; exact .byteRange _ t _ b hst hb hr
    | sparse s => obtain ⟨t, ht, b, hb, hr, rfl, rfl⟩ := hm; exact .sparse _ s t _ b hst ht hb hr
    | look l n => obtain ⟨hl, rfl, rfl⟩ := hm; exact .look _ l _ _ hst hl
    | union alts => obtain ⟨hn, rfl⟩ := hm; exact .union _ alts _ _ hst hn
    | binaryUnion a b =>
      obtain ⟨h1 | h1, rfl⟩ := hm
      · subst h1; exact .binaryUnion1 _ _ b _ hst
      · subst h1; exact .binaryUnion2 _ a _ _ hst
    | capture n pid g slot => obtain ⟨rfl, rfl⟩ := hm; exact .capture _ _ pid g slot _ hst
    | fail => exact hm.elim
    | «match» _ => exact hm.elim


namespace Builder
theorem arrToList2 {α : Type} [Inhabited α] (a : Array α) (h : a.size = 2) : a.toList = [a[0]!, a[1]!] := by
  obtain ⟨l⟩ := a
  simp at h
  match l, h with
  | [x, y], _ => rfl

theorem arrToList1 {α : Type} [Inhabited α] (a : Array α) (h : a.size = 1) : a.toList = [a[0]!] := by
  obtain ⟨l⟩ := a
  simp at h
  match l, h with
  | [x], _ => rfl

theorem arrToList0 {α : Type} (a : Array α) (h : a.size = 0) : a.toList = [] := by
  obtain ⟨l⟩ := a
  simp at h
  simp [h]


end Builder

namespace Builder

/-- A kept builder state and the NFA state it becomes move alike, up to the renumbering `rm`. -/
theorem corr_mv {rm : Array StateID} {st : Builder.State} {st' : Thompson.State} (hc : st.Corr rm st')
    (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (i : Nat) (y : StateID) (j : Nat) :
    st'.Mv lm hay hs i y j ↔ ∃ v, st.Mv lm hay hs i v j ∧ rm[v.asUsize]! = y := by
  cases st with
  | empty n => exact hc.elim
  | byteRange tr =>
    subst hc
    constructor
    · rintro ⟨b, hb, hr, rfl, rfl⟩; exact ⟨tr.next, ⟨b, hb, hr, rfl, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨b, hb, hr, rfl, rfl⟩, rfl⟩; exact ⟨b, hb, hr, rfl, rfl⟩
  | sparse ts =>
    rcases hc with ⟨h0, rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, rfl⟩
    · simp only [Thompson.State.Mv, Builder.State.Mv, arrToList0 ts h0]
      simp
    · simp only [Thompson.State.Mv, Builder.State.Mv, arrToList1 ts h1]
      constructor
      · rintro ⟨b, hb, hr, rfl, rfl⟩; exact ⟨_, ⟨_, List.mem_singleton_self _, b, hb, hr, rfl, rfl⟩, rfl⟩
      · rintro ⟨v, ⟨t, ht, b, hb, hr, rfl, rfl⟩, rfl⟩
        rw [List.mem_singleton] at ht; subst ht
        exact ⟨b, hb, hr, rfl, rfl⟩
    · simp only [Thompson.State.Mv, Builder.State.Mv, Array.toList_map, List.mem_map]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, b, hb, hr, rfl, rfl⟩; exact ⟨t.next, ⟨t, ht, b, hb, hr, rfl, rfl⟩, rfl⟩
      · rintro ⟨v, ⟨t, ht, b, hb, hr, rfl, rfl⟩, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, b, hb, hr, rfl, rfl⟩
  | look l n =>
    subst hc
    constructor
    · rintro ⟨hl, rfl, rfl⟩; exact ⟨n, ⟨hl, rfl, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨hl, rfl, rfl⟩, rfl⟩; exact ⟨hl, rfl, rfl⟩
  | captureStart pid g n =>
    obtain ⟨slot, rfl⟩ := hc
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨n, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
  | captureEnd pid g n =>
    obtain ⟨slot, rfl⟩ := hc
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨n, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩
  | union alts =>
    rcases hc with ⟨h0, rfl⟩ | ⟨h2, rfl⟩ | ⟨h3, rfl⟩
    · simp only [Thompson.State.Mv, Builder.State.Mv, arrToList0 alts h0]; simp
    · simp only [Thompson.State.Mv, Builder.State.Mv, arrToList2 alts h2]
      constructor
      · rintro ⟨h | h, rfl⟩
        · exact ⟨_, ⟨by simp, rfl⟩, h.symm⟩
        · exact ⟨_, ⟨by simp, rfl⟩, h.symm⟩
      · rintro ⟨v, ⟨hv, rfl⟩, rfl⟩
        simp at hv
        rcases hv with rfl | rfl <;> simp
    · simp only [Thompson.State.Mv, Builder.State.Mv, Array.toList_map, List.mem_map]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, ⟨hx, rfl⟩, rfl⟩
      · rintro ⟨v, ⟨hv, rfl⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, rfl⟩
  | unionReverse alts =>
    rcases hc with ⟨h0, rfl⟩ | ⟨h2, rfl⟩ | ⟨h3, rfl⟩
    · simp only [Thompson.State.Mv, Builder.State.Mv, arrToList0 alts h0]; simp
    · simp only [Thompson.State.Mv, Builder.State.Mv, arrToList2 alts h2]
      constructor
      · rintro ⟨h | h, rfl⟩
        · exact ⟨_, ⟨by simp, rfl⟩, h.symm⟩
        · exact ⟨_, ⟨by simp, rfl⟩, h.symm⟩
      · rintro ⟨v, ⟨hv, rfl⟩, rfl⟩
        simp at hv
        rcases hv with rfl | rfl <;> simp
    · simp only [Thompson.State.Mv, Builder.State.Mv, Array.toList_map, Array.toList_reverse, List.mem_map, List.mem_reverse]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, ⟨hx, rfl⟩, rfl⟩
      · rintro ⟨v, ⟨hv, rfl⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, rfl⟩
  | fail =>
    subst hc
    simp [Thompson.State.Mv, Builder.State.Mv]
  | «match» pid =>
    subst hc
    simp [Thompson.State.Mv, Builder.State.Mv]

end Builder

namespace Builder

theorem goto_mv {st : Builder.State} {n : StateID} (hg : st.goto = some n) (lm : LookMatcher)
    (hay : ByteArray) (hs : Nat) (i : Nat) (v : StateID) (j : Nat) :
    st.Mv lm hay hs i v j ↔ v = n ∧ j = i := by
  cases st with
  | empty nx =>
    simp only [Builder.State.goto, Option.some.injEq] at hg
    subst hg; rfl
  | union alts =>
    simp only [Builder.State.goto] at hg
    split at hg
    · rename_i h1
      simp only [Option.some.injEq] at hg
      subst hg
      simp only [Builder.State.Mv, arrToList1 alts h1, List.mem_singleton]
      simp [h1]
    · cases hg
  | unionReverse alts =>
    simp only [Builder.State.goto] at hg
    split at hg
    · rename_i h1
      simp only [Option.some.injEq] at hg
      subst hg
      simp only [Builder.State.Mv, arrToList1 alts h1, List.mem_singleton]
      simp [h1]
    · cases hg
  | byteRange _ | sparse _ | look _ _ | captureStart _ _ _ | captureEnd _ _ _ | fail | «match» _ =>
    simp [Builder.State.goto] at hg

theorem mv_mem_succs {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {st : Builder.State} {i j : Nat}
    {v : StateID} (h : st.Mv lm hay hs i v j) : v ∈ st.succs := by
  cases st with
  | empty n => obtain ⟨rfl, _⟩ := h; simp [Builder.State.succs]
  | byteRange t => obtain ⟨b, _, _, rfl, _⟩ := h; simp [Builder.State.succs]
  | sparse ts =>
    obtain ⟨t, ht, b, _, _, rfl, _⟩ := h
    simp only [Builder.State.succs, List.mem_map]
    exact ⟨t, ht, rfl⟩
  | look l n => obtain ⟨_, rfl, _⟩ := h; simp [Builder.State.succs]
  | captureStart _ _ n => obtain ⟨rfl, _⟩ := h; simp [Builder.State.succs]
  | captureEnd _ _ n => obtain ⟨rfl, _⟩ := h; simp [Builder.State.succs]
  | union alts => exact h.1
  | unionReverse alts => exact h.1
  | fail => exact h.elim
  | «match» _ => exact h.elim

theorem corr_match {rm : Array StateID} {st : Builder.State} {pid : PatternID}
    (hc : st.Corr rm (.match pid)) : st = .match pid := by
  cases st with
  | empty n => exact hc.elim
  | byteRange tr => cases hc
  | sparse ts => rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | look l n => cases hc
  | captureStart pid g n => obtain ⟨slot, h⟩ := hc; cases h
  | captureEnd pid g n => obtain ⟨slot, h⟩ := hc; cases h
  | union alts => rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | unionReverse alts => rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | fail => cases hc
  | «match» p => cases hc; rfl

theorem corr_match' {rm : Array StateID} {pid : PatternID} {st' : Thompson.State}
    (hc : (Builder.State.match pid).Corr rm st') : st' = .match pid := hc

theorem corr_succs {rm : Array StateID} {st : Builder.State} {st' : Thompson.State}
    (hc : st.Corr rm st') : ∀ n ∈ st'.succs, ∃ n0 ∈ st.succs, rm[n0.asUsize]! = n := by
  intro n hn
  cases st with
  | empty n => exact hc.elim
  | byteRange tr =>
    subst hc
    simp only [Thompson.State.succs, List.mem_singleton] at hn
    subst hn; exact ⟨tr.next, by simp [Builder.State.succs], rfl⟩
  | sparse ts =>
    rcases hc with ⟨h0, rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, rfl⟩
    · simp [Thompson.State.succs] at hn
    · simp only [Thompson.State.succs, List.mem_singleton] at hn
      subst hn
      refine ⟨ts[0]!.next, ?_, rfl⟩
      simp only [Builder.State.succs, arrToList1 ts h1]
      simp
    · simp only [Thompson.State.succs, Array.toList_map, List.map_map, List.mem_map] at hn
      obtain ⟨t, ht, rfl⟩ := hn
      exact ⟨t.next, by simp only [Builder.State.succs, List.mem_map]; exact ⟨t, ht, rfl⟩, rfl⟩
  | look l n0 =>
    subst hc
    simp only [Thompson.State.succs, List.mem_singleton] at hn
    subst hn; exact ⟨n0, by simp [Builder.State.succs], rfl⟩
  | captureStart pid g n0 =>
    obtain ⟨slot, rfl⟩ := hc
    simp only [Thompson.State.succs, List.mem_singleton] at hn
    subst hn; exact ⟨n0, by simp [Builder.State.succs], rfl⟩
  | captureEnd pid g n0 =>
    obtain ⟨slot, rfl⟩ := hc
    simp only [Thompson.State.succs, List.mem_singleton] at hn
    subst hn; exact ⟨n0, by simp [Builder.State.succs], rfl⟩
  | union alts =>
    rcases hc with ⟨h0, rfl⟩ | ⟨h2, rfl⟩ | ⟨h3, rfl⟩
    · simp [Thompson.State.succs] at hn
    · simp only [Thompson.State.succs, List.mem_cons, List.not_mem_nil, or_false] at hn
      simp only [Builder.State.succs, arrToList2 alts h2]
      rcases hn with rfl | rfl
      · exact ⟨alts[0]!, by simp, rfl⟩
      · exact ⟨alts[1]!, by simp, rfl⟩
    · simp only [Thompson.State.succs, Array.toList_map, List.mem_map] at hn
      obtain ⟨x, hx, rfl⟩ := hn
      exact ⟨x, by simpa [Builder.State.succs] using hx, rfl⟩
  | unionReverse alts =>
    rcases hc with ⟨h0, rfl⟩ | ⟨h2, rfl⟩ | ⟨h3, rfl⟩
    · simp [Thompson.State.succs] at hn
    · simp only [Thompson.State.succs, List.mem_cons, List.not_mem_nil, or_false] at hn
      simp only [Builder.State.succs, arrToList2 alts h2]
      rcases hn with rfl | rfl
      · exact ⟨alts[1]!, by simp, rfl⟩
      · exact ⟨alts[0]!, by simp, rfl⟩
    · simp only [Thompson.State.succs, Array.toList_map, Array.toList_reverse, List.mem_map, List.mem_reverse] at hn
      obtain ⟨x, hx, rfl⟩ := hn
      exact ⟨x, by simpa [Builder.State.succs] using hx, rfl⟩
  | fail => subst hc; simp [Thompson.State.succs] at hn
  | «match» pid => subst hc; simp [Thompson.State.succs] at hn

theorem corr_sparse {rm : Array StateID} {st : Builder.State} {s : SparseTransitions}
    (hc : st.Corr rm (.sparse s)) :
    ∃ ts, st = .sparse ts ∧
      s.transitions.toList = ts.toList.map fun t => { t with next := rm[t.next.asUsize]! } := by
  cases st with
  | empty n => exact hc.elim
  | byteRange tr => cases hc
  | sparse ts =>
    rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · cases h
    · cases h; exact ⟨ts, rfl, by simp⟩
  | look l n => cases hc
  | captureStart pid g n => obtain ⟨slot, h⟩ := hc; cases h
  | captureEnd pid g n => obtain ⟨slot, h⟩ := hc; cases h
  | union alts => rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | unionReverse alts => rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | fail => cases hc
  | «match» p => cases hc

end Builder

namespace Builder

theorem patternID_newUnchecked_asUsize {k : Nat} (h : k < PatternID.LIMIT) :
    (PatternID.newUnchecked k).asUsize = k := by
  have : k < 2 ^ 32 := by
    have h2 : PatternID.LIMIT = SmallIndex.MAX.val.toNat + 1 := rfl
    have : SmallIndex.MAX.val.toNat = 0x7FFF_FFFE := by decide
    omega
  simp [PatternID.newUnchecked, SmallIndex.newUnchecked, PatternID.asUsize, SmallIndex.asUsize,
    Nat.mod_eq_of_lt this]

theorem Path.trans' {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {sts : Array Builder.State}
    {x y z : StateID × Nat} (h1 : Path lm hay hs sts x y) (h2 : Path lm hay hs sts y z) :
    Path lm hay hs sts x z := by
  induction h1 with
  | refl => exact h2
  | step x y' z' h hp ih => exact .step _ _ _ h (ih h2)

/-- What `build_shape` says of the renumbering `rm`, in the form the path lemmas use. -/
structure Shaped (S : Array Builder.State) (nfa : NFA) (rm : Array StateID) : Prop where
  hgoto : ∀ (sid : Nat) (n : StateID) (st : Builder.State), S[sid]? = some st → st.goto = some n →
    rm[sid]! = rm[n.asUsize]!
  hkept : ∀ (sid : Nat) (st : Builder.State), S[sid]? = some st → st.goto = none →
    ∃ st', (rm[sid]!).asUsize < nfa.states.size ∧ nfa.states[(rm[sid]!).asUsize]? = some st' ∧
      st.Corr rm st'
  onto : ∀ k, k < nfa.states.size → ∃ (sid : Nat) (st : Builder.State) (st' : Thompson.State),
    S[sid]? = some st ∧ st.goto = none ∧ (rm[sid]!).asUsize = k ∧
      nfa.states[k]? = some st' ∧ st.Corr rm st'

theorem nfa_state_eq {nfa : NFA} {y : StateID} {st' : Thompson.State}
    (h : nfa.states[y.asUsize]? = some st') : nfa.state y = st' := by
  have hlt := (Array.getElem?_eq_some_iff.1 h).1
  simp only [NFA.state, getElem!_pos, hlt]
  exact (Array.getElem?_eq_some_iff.1 h).2

theorem Shaped.gotoPath_eq {S : Array Builder.State} {nfa : NFA} {rm : Array StateID}
    (hsh : Shaped S nfa rm) {x z : StateID} (hp : GotoPath S x z) : rm[x.asUsize]! = rm[z.asUsize]! := by
  induction hp with
  | refl => rfl
  | step x y z h _ ih =>
    cases hx : S[x.asUsize]? with
    | none => rw [hx] at h; cases h
    | some st =>
      rw [hx] at h
      exact (hsh.hgoto _ _ st hx h).trans ih

theorem Shaped.rm_lt {S : Array Builder.State} {nfa : NFA} {rm : Array StateID}
    (hsh : Shaped S nfa rm) (hge : GotoEnds S) {x : StateID} (hx : x.asUsize < S.size) :
    (rm[x.asUsize]!).asUsize < nfa.states.size := by
  obtain ⟨z, hp, hz, hn⟩ := hge x hx
  rw [hsh.gotoPath_eq hp]
  obtain ⟨st, hst⟩ : ∃ st, S[z.asUsize]? = some st := ⟨_, Array.getElem?_eq_getElem hz⟩
  rw [hst] at hn
  exact (hsh.hkept _ st hst hn).choose_spec.1

theorem gotoPath_path {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {S : Array Builder.State}
    {x z : StateID} (hp : GotoPath S x z) (i : Nat) : Path lm hay hs S (x, i) (z, i) := by
  induction hp with
  | refl => exact .refl _
  | step x y z h _ ih =>
    cases hx : S[x.asUsize]? with
    | none => rw [hx] at h; cases h
    | some st =>
      rw [hx] at h
      refine .step _ (y, i) _ ?_ ih
      exact step_iff.2 ⟨st, hx, (goto_mv h lm hay hs i y i).2 ⟨rfl, rfl⟩⟩

/-- Every builder path to a match state is an NFA path from the renumbered start. -/
theorem Shaped.back {S : Array Builder.State} {nfa : NFA} {rm : Array StateID}
    (hsh : Shaped S nfa rm) (hcl : Closed S) {lm : LookMatcher} (hlm : nfa.lookMatcher = lm)
    {hay : ByteArray} {hs : Nat} {x z : StateID × Nat} (hp : Path lm hay hs S x z) {pid : PatternID}
    (hx : x.1.asUsize < S.size) (hm : S[z.1.asUsize]? = some (.match pid)) :
    NFA.Path nfa hay hs (rm[x.1.asUsize]!, x.2) (rm[z.1.asUsize]!, z.2) ∧
      nfa.state rm[z.1.asUsize]! = .match pid := by
  induction hp with
  | refl x =>
    refine ⟨.refl _, ?_⟩
    obtain ⟨st', _, h2, h3⟩ := hsh.hkept x.1.asUsize _ hm rfl
    rw [nfa_state_eq h2]
    exact corr_match' h3
  | step x y z h1 h2 ih =>
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    obtain ⟨st, hst, hmv⟩ := step_iff.1 h1
    have hy : y1.asUsize < S.size := hcl _ st hst _ (mv_mem_succs hmv)
    obtain ⟨ih1, ih2⟩ := ih hy hm
    refine ⟨?_, ih2⟩
    cases hg : st.goto with
    | some n =>
      obtain ⟨rfl, rfl⟩ := (goto_mv hg lm hay hs _ _ _).1 hmv
      rw [hsh.hgoto _ _ st hst hg]
      exact ih1
    | none =>
      obtain ⟨st', _, h4, h5⟩ := hsh.hkept _ st hst hg
      refine .step _ (rm[y1.asUsize]!, y2) _ ?_ ih1
      rw [nfa_step_iff, nfa_state_eq h4, hlm]
      exact (corr_mv h5 lm hay hs _ _ _).2 ⟨y1, hmv, rfl⟩

/-- Every NFA path to a match state from a renumbered state is a builder path from a state that
is renumbered to it. -/
theorem Shaped.fwd {S : Array Builder.State} {nfa : NFA} {rm : Array StateID}
    (hsh : Shaped S nfa rm) (hcl : Closed S) (hge : GotoEnds S) {lm : LookMatcher}
    (hlm : nfa.lookMatcher = lm) {hay : ByteArray} {hs : Nat} {y m : StateID × Nat}
    (hp : NFA.Path nfa hay hs y m) {pid : PatternID} (hm : nfa.state m.1 = .match pid) :
    ∀ x : StateID, x.asUsize < S.size → rm[x.asUsize]! = y.1 →
      ∃ m', Path lm hay hs S (x, y.2) (m', m.2) ∧ S[m'.asUsize]? = some (.match pid) := by
  induction hp with
  | refl y =>
    intro x hx hxy
    obtain ⟨z, hpz, hz, hn⟩ := hge x hx
    obtain ⟨stz, hstz⟩ : ∃ st, S[z.asUsize]? = some st := ⟨_, Array.getElem?_eq_getElem hz⟩
    rw [hstz] at hn
    obtain ⟨st', _, h2, h3⟩ := hsh.hkept _ stz hstz hn
    have hxy' : rm[x.asUsize]! = y.1 := hxy
    rw [← hxy', hsh.gotoPath_eq hpz, nfa_state_eq h2] at hm
    rw [hm] at h3
    exact ⟨z, gotoPath_path hpz _, by rw [hstz, corr_match h3]⟩
  | step y y' m h1 h2 ih =>
    intro x hx hxy
    obtain ⟨y1, y2⟩ := y
    obtain ⟨y1', y2'⟩ := y'
    obtain ⟨z, hpz, hz, hn⟩ := hge x hx
    obtain ⟨stz, hstz⟩ : ∃ st, S[z.asUsize]? = some st := ⟨_, Array.getElem?_eq_getElem hz⟩
    rw [hstz] at hn
    obtain ⟨st', _, h2', h3⟩ := hsh.hkept _ stz hstz hn
    have hxy' : rm[x.asUsize]! = y1 := hxy
    have hy : nfa.state y1 = st' := by
      rw [← hxy', hsh.gotoPath_eq hpz]; exact nfa_state_eq h2'
    rw [nfa_step_iff, hy, hlm] at h1
    obtain ⟨v, hv, hvy⟩ := (corr_mv h3 lm hay hs _ _ _).1 h1
    have hvlt : v.asUsize < S.size := hcl _ stz hstz _ (mv_mem_succs hv)
    obtain ⟨m', hpm, hmm⟩ := ih hm v hvlt hvy
    exact ⟨m', (gotoPath_path hpz _).trans' (.step _ (v, y2') _ (step_iff.2 ⟨stz, hstz, hv⟩) hpm), hmm⟩

end Builder

/-- From `u` at `s`, a path over the builder's states reaches a match state of `pid` at `e`. -/
def Builder.Accepts (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (sts : Array Builder.State)
    (u : StateID) (pid : PatternID) (s e : Nat) : Prop :=
  ∃ m, Builder.Path lm hay hs sts (u, s) (m, e) ∧ sts[m.asUsize]? = some (Builder.State.match pid)

namespace Builder

/-- From a state that `build` renumbers, the NFA accepts what the builder accepts. -/
theorem Shaped.accepts_iff {S : Array Builder.State} {nfa : NFA} {rm : Array StateID}
    (hsh : Shaped S nfa rm) (hcl : Closed S) (hge : GotoEnds S) {lm : LookMatcher}
    (hlm : nfa.lookMatcher = lm) {x : StateID} (hx : x.asUsize < S.size) (hay : ByteArray)
    (hs : Nat) (pid : PatternID) (s e : Nat) :
    NFA.AcceptsFrom nfa hay hs rm[x.asUsize]! pid s e ↔ Builder.Accepts lm hay hs S x pid s e := by
  constructor
  · rintro ⟨m', hp, hm⟩
    exact hsh.fwd hcl hge hlm hp (y := (rm[x.asUsize]!, s)) (m := (m', e)) hm x hx rfl
  · rintro ⟨m, hp, hm⟩
    obtain ⟨h1, h2⟩ := hsh.back hcl hlm hp (x := (x, s)) (z := (m, e)) hx hm
    exact ⟨_, h1, h2⟩

end Builder

/-- primary-spec (regex-automata): `Builder.build` gives a well-formed NFA that accepts from its start states exactly
what the builder accepts from the states they came from.
`Builder.build` keeps the paths: the built NFA accepts from its start states exactly what the builder
accepts from the states they came from, and it is `NFA.WF`. -/
theorem Builder.build_spec (b : Builder) (a u : StateID) (nfa : NFA) (h : b.build a u = .ok nfa)
    (hcl : Builder.Closed b.states) (hge : Builder.GotoEnds b.states) (hsz : b.states.size ≤ StateID.LIMIT)
    (hpn : b.startPatterns.size ≤ PatternID.LIMIT) (hss : Builder.SparseSorted b.states)
    (ha : a.asUsize < b.states.size) (hu : u.asUsize < b.states.size)
    (hsp : ∀ x ∈ b.startPatterns.toList, x.asUsize < b.states.size) :
    nfa.WF ∧ nfa.patternLen = b.patternLen ∧
      (∀ (hay : ByteArray) (hs : Nat) (pid : PatternID) (s e : Nat),
        NFA.AcceptsFrom nfa hay hs nfa.startAnchored pid s e ↔
          Builder.Accepts b.lookMatcher hay hs b.states a pid s e) ∧
      (∀ (hay : ByteArray) (hs : Nat) (pid : PatternID) (s e : Nat),
        NFA.AcceptsFrom nfa hay hs nfa.startUnanchored pid s e ↔
          Builder.Accepts b.lookMatcher hay hs b.states u pid s e) ∧
      (∀ (k : Nat) (hk : k < b.startPatterns.size), ∃ sid,
        nfa.startPattern (PatternID.newUnchecked k) = some sid ∧
        ∀ (hay : ByteArray) (hs : Nat) (pid : PatternID) (s e : Nat),
          NFA.AcceptsFrom nfa hay hs sid pid s e ↔
            Builder.Accepts b.lookMatcher hay hs b.states b.startPatterns[k] pid s e) := by
  obtain ⟨rm, hrm, hA, hU, hP, hL, -, -, hsize, hgo, honto, -⟩ :=
    Builder.build_shape b a u nfa h hcl hge hsz
  have hsh : Builder.Shaped b.states nfa rm := by
    refine ⟨?_, ?_, honto⟩
    · intro sid n st hst hg
      have := hgo sid st hst
      rw [hg] at this
      exact this
    · intro sid st hst hg
      have := hgo sid st hst
      rw [hg] at this
      exact this
  have wf : nfa.WF := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro sid hsid n hn
      obtain ⟨sid0, st, st', hst, hg, -, hnst', hc⟩ := honto sid.asUsize hsid
      rw [Builder.nfa_state_eq hnst'] at hn
      obtain ⟨n0, hn0, rfl⟩ := Builder.corr_succs hc n hn
      exact hsh.rm_lt hge (hcl sid0 st hst n0 hn0)
    · rw [hA]; exact hsh.rm_lt hge ha
    · rw [hU]; exact hsh.rm_lt hge hu
    · intro sid hsid
      rw [hP] at hsid
      simp only [Array.toList_map, List.mem_map] at hsid
      obtain ⟨x, hx, rfl⟩ := hsid
      exact hsh.rm_lt hge (hsp x hx)
    · intro sid st hsid
      by_cases hlt : sid.asUsize < nfa.states.size
      · obtain ⟨sid0, st0, st', hst, hg, -, hnst', hc⟩ := honto sid.asUsize hlt
        rw [Builder.nfa_state_eq hnst'] at hsid
        subst hsid
        obtain ⟨ts, rfl, hts⟩ := Builder.corr_sparse hc
        obtain ⟨hpw, hle⟩ := hss sid0 ts hst
        rw [hts]
        refine ⟨?_, ?_⟩
        · rw [List.pairwise_map]; exact hpw
        · intro t ht
          rw [List.mem_map] at ht
          obtain ⟨t0, ht0, rfl⟩ := ht
          exact hle t0 ht0
      · exfalso
        have : nfa.state sid = default := by
          simp [NFA.state, getElem!_neg, hlt]
        rw [this] at hsid
        cases hsid
  refine ⟨wf, ?_, ?_, ?_, ?_⟩
  · simp [NFA.patternLen, Builder.patternLen, hP]
  · intro hay hs pid s e
    rw [hA]
    exact hsh.accepts_iff hcl hge hL ha hay hs pid s e
  · intro hay hs pid s e
    rw [hU]
    exact hsh.accepts_iff hcl hge hL hu hay hs pid s e
  · intro k hk
    have hkl : k < PatternID.LIMIT := by omega
    refine ⟨rm[b.startPatterns[k].asUsize]!, ?_, ?_⟩
    · simp only [NFA.startPattern, Builder.patternID_newUnchecked_asUsize hkl, hP]
      simp [hk]
    · intro hay hs pid s e
      exact hsh.accepts_iff hcl hge hL (hsp _ (Array.getElem_mem_toList ..)) hay hs pid s e

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Builder.build_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Builder.build_spec

/-- A pattern's fragment: the states `lo ≤ u < hi` have edges only inside (the unpatched `empty` state of
an alternation's end, which nothing reaches, has `ZERO`), and what any array that agrees with `sts`
on them accepts from `r.start` is `R`. -/
structure Builder.Accepting (lm : LookMatcher) (hay : ByteArray) (hs : Nat) (sts : Array Builder.State)
    (r : ThompsonRef) (lo hi : Nat) (R : PatternID → Nat → Nat → Prop) : Prop where
  hi_le : hi ≤ sts.size
  start_mem : lo ≤ r.start.asUsize ∧ r.start.asUsize < hi
  closed : ∀ (u : Nat) (st : Builder.State), lo ≤ u → u < hi → sts[u]? = some st →
    ∀ n ∈ st.succs, (lo ≤ n.asUsize ∧ n.asUsize < hi) ∨ n.asUsize = 0
  sem : ∀ sts' : Array Builder.State, (∀ u, lo ≤ u → u < hi → sts'[u]? = sts[u]?) →
    ∀ (pid : PatternID) (s e : Nat), Builder.Accepts lm hay hs sts' r.start pid s e ↔ R pid s e


/-- A run of the compiler from `s` to `s'` keeps the pattern frame: `patternId` and `startPatterns` are the
same, and no `match` state is new (every `match` state of `s'` was already in `s`, at the same place). -/
def Builder.Pre (s s' : Builder) : Prop :=
  s'.patternId = s.patternId ∧ s'.startPatterns = s.startPatterns ∧
    ∀ (u : Nat) (pid : PatternID), s'.states[u]? = some (Builder.State.match pid) →
      s.states[u]? = some (Builder.State.match pid)

namespace Builder

theorem Pre.refl (s : Builder) : Pre s s := ⟨rfl, rfl, fun _ _ h => h⟩

theorem Pre.trans {a b c : Builder} (h1 : Pre a b) (h2 : Pre b c) : Pre a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun u pid h => h1.2.2 u pid (h2.2.2 u pid h)⟩

/-- A relation on builders that is reflexive and transitive: the closure lemmas below hold for any
such `P` (`Pre` here; P20.13t's size bound is another). -/
structure RT (P : Builder → Builder → Prop) : Prop where
  refl : ∀ s, P s s
  trans : ∀ {a b c : Builder}, P a b → P b c → P a c

theorem RT_Pre : RT Pre := ⟨Pre.refl, Pre.trans⟩

/-- `Pre`, but only from a forward builder, and the direction never changes: the compiler's reverse
branches (which this phase does not follow) are then never reached, as `Builder.reverse` is `false`. -/
def PreF (s s' : Builder) : Prop := s.reverse = false → Pre s s' ∧ s'.reverse = false

theorem PreF.refl (s : Builder) : PreF s s := fun hs => ⟨Pre.refl s, hs⟩

theorem PreF.trans {a b c : Builder} (h1 : PreF a b) (h2 : PreF b c) : PreF a c := fun ha =>
  ⟨Pre.trans (h1 ha).1 (h2 (h1 ha).2).1, (h2 (h1 ha).2).2⟩

theorem RT_F : RT PreF := ⟨PreF.refl, PreF.trans⟩

theorem PreF.of {s s' : Builder} (h : Pre s s') (hr : s'.reverse = s.reverse) : PreF s s' :=
  fun hs => ⟨h, hr.trans hs⟩

/-- Every successful run of `m` from `s` to `s'` has `P s s'`. -/
def PresBy {α : Type} (P : Builder → Builder → Prop) (m : BuilderM α) : Prop :=
  ∀ (s : Builder) (a : α) (s' : Builder), m s = .ok (a, s') → P s s'

/-- Every successful run of `m` keeps the pattern frame and adds no `match` state. -/
abbrev Pres {α : Type} (m : BuilderM α) : Prop := PresBy PreF m

theorem PresBy.pure {α : Type} {P : Builder → Builder → Prop} (hP : RT P) (a : α) :
    PresBy P (pure a : BuilderM α) := by
  intro s b s' h
  simp only [Pure.pure, StateT.pure, Except.pure] at h
  injection h with h; injection h with _ h2
  rw [← h2]; exact hP.refl _

theorem PresBy.bind {α β : Type} {P : Builder → Builder → Prop} (hP : RT P) {x : BuilderM α}
    {f : α → BuilderM β} (hx : PresBy P x) (hf : ∀ a, PresBy P (f a)) : PresBy P (x >>= f) := by
  intro s b s'' h
  simp only [Bind.bind, StateT.bind, Except.bind] at h
  cases hxs : x s with
  | error e => rw [hxs] at h; cases h
  | ok p =>
    rcases p with ⟨a, s1⟩
    rw [hxs] at h
    exact hP.trans (hx s a s1 hxs) (hf a s1 b s'' h)

theorem PresBy.forIn_list {α β : Type} {P : Builder → Builder → Prop} (hP : RT P) (L : List α)
    (f : α → β → BuilderM (ForInStep β)) (hf : ∀ a ∈ L, ∀ b, PresBy P (f a b)) :
    ∀ b, PresBy P (forIn L b f) := by
  induction L with
  | nil => intro b; rw [List.forIn_nil]; exact PresBy.pure hP b
  | cons x l ih =>
    intro b
    rw [List.forIn_cons]
    refine PresBy.bind hP (hf x (by simp) b) (fun r => ?_)
    cases r with
    | done b' => exact PresBy.pure hP b'
    | yield b' => exact ih (fun a ha => hf a (by simp [ha])) b'

theorem PresBy.forIn_array {α β : Type} {P : Builder → Builder → Prop} (hP : RT P) (L : Array α)
    (b : β) (f : α → β → BuilderM (ForInStep β)) (hf : ∀ a ∈ L.toList, ∀ b, PresBy P (f a b)) :
    PresBy P (forIn L b f) := by
  rw [← Array.forIn_toList]; exact PresBy.forIn_list hP _ f hf b

theorem PresBy.forIn_subarray {α β : Type} {P : Builder → Builder → Prop} (hP : RT P)
    (L : Subarray α) (b : β) (f : α → β → BuilderM (ForInStep β))
    (hf : ∀ a ∈ L.toList, ∀ b, PresBy P (f a b)) : PresBy P (forIn L b f) := by
  rw [Subarray.forIn_eq_forIn_toList]; exact PresBy.forIn_list hP _ f hf b

theorem PresBy.forIn_range {β : Type} {P : Builder → Builder → Prop} (hP : RT P) (lo hi : Nat)
    (b : β) (f : Nat → β → BuilderM (ForInStep β)) (hf : ∀ i b, PresBy P (f i b)) :
    PresBy P (forIn [lo:hi] b f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact PresBy.forIn_list hP _ f (fun a _ => hf a) b

end Builder

namespace Builder

/-- A successful add of a state that is not a `match` state: the pattern frame is kept, and the only new
state is that one. -/
theorem addSpec_pre0 {st : Builder.State} (hst : ∀ pid, st ≠ .match pid) :
    PresBy Pre (addSpec st) := by
  intro s id s' h
  obtain ⟨h1, -, -, -⟩ := addSpec_ok h
  unfold addSpec at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h <;> first
      | (cases h; done)
      | (injection h with h; injection h with _ h2; subst h2
         refine ⟨rfl, rfl, fun u pid hu => ?_⟩
         simp only [Array.getElem?_push] at hu
         split at hu
         · rename_i hh; exact absurd (Option.some.inj hu) (hst pid)
         · exact hu)
  · cases h

theorem addSpec_pre {st : Builder.State} (hst : ∀ pid, st ≠ .match pid) : Pres (addSpec st) :=
  fun s id s' h => PreF.of (addSpec_pre0 hst s id s' h) (addSpec_ok h).2.2.1

theorem modify_match {F : Builder.State → Builder.State}
    (hF : ∀ (x : Builder.State) (pid : PatternID), F x = .match pid → x = .match pid)
    {sts : Array Builder.State} {i u : Nat} {pid : PatternID}
    (hu : (sts.modify i F)[u]? = some (.match pid)) : sts[u]? = some (.match pid) := by
  rw [Array.getElem?_modify] at hu
  split at hu
  · cases hq : sts[u]? with
    | none => rw [hq] at hu; cases hu
    | some x => rw [hq] at hu; simp only [Option.map_some, Option.some.injEq] at hu; rw [hF x pid hu]
  · exact hu

/-- `patch` keeps the pattern frame, and a `match` state of the result was one before (a `match` state
is never patched, and no other state becomes one). -/
theorem patch_pre (f t : StateID) : Pres (Builder.patch f t) := by
  intro s a s2 h
  unfold Builder.patch at h
  dsimp only at h
  split at h
  all_goals simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  all_goals (repeat' (split at h))
  all_goals first
    | (cases h; done)
    | (injection h with h; injection h with _ h2; rw [← h2]
       refine PreF.of ⟨rfl, rfl, fun u pid hu => ?_⟩ rfl
       exact modify_match (fun x pid hx => by cases x <;> simp_all) hu)

end Builder

namespace Builder

theorem addEmpty_pre : Pres Builder.addEmpty := addSpec_pre (fun _ => by simp)
theorem addFail_pre : Pres Builder.addFail := addSpec_pre (fun _ => by simp)
theorem addRange_pre (trans : Transition) : Pres (Builder.addRange trans) :=
  addSpec_pre (fun _ => by simp)
theorem addLook_pre (next : StateID) (look : Look) : Pres (Builder.addLook next look) :=
  addSpec_pre (fun _ => by simp)
theorem addUnion_pre (alts : Array StateID) : Pres (Builder.addUnion alts) :=
  addSpec_pre (fun _ => by simp)
theorem addUnionReverse_pre (alts : Array StateID) : Pres (Builder.addUnionReverse alts) :=
  addSpec_pre (fun _ => by simp)
theorem addSparse_pre (ts : Array Transition) : Pres (Builder.addSparse ts) :=
  addSpec_pre (fun _ => by simp)

theorem addCaptureStart_pre (next : StateID) (gi : UInt32) (name : Option String) :
    Pres (Builder.addCaptureStart next gi name) := by
  intro s id s' h
  unfold Builder.addCaptureStart at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h <;> (repeat' split at h) <;>
    first
      | (cases h; done)
      | (have h2 := addSpec_pre (st := _) (fun _ => by simp) _ _ _ h
         exact PreF.trans (PreF.of ⟨rfl, rfl, fun _ _ h => h⟩ rfl) h2)

theorem addCaptureEnd_pre (next : StateID) (gi : UInt32) : Pres (Builder.addCaptureEnd next gi) := by
  intro s id s' h
  unfold Builder.addCaptureEnd at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h <;> (repeat' split at h) <;>
    first
      | (cases h; done)
      | (have h2 := addSpec_pre (st := _) (fun _ => by simp) _ _ _ h
         exact PreF.trans (PreF.of ⟨rfl, rfl, fun _ _ h => h⟩ rfl) h2)

end Builder

/-- A successful `StateID.new n` means `n + 1 ≤ StateID.LIMIT` (`StateID.LIMIT = StateID.MAX + 1`). -/
theorem _root_.Leangrep.RegexAutomata.StateID.new_le {n : Nat} {id : StateID}
    (h : StateID.new n = .ok id) : n + 1 ≤ StateID.LIMIT := by
  unfold StateID.new at h
  split at h
  · rename_i i hi
    unfold SmallIndex.new at hi
    split at hi
    · rename_i hle
      show n + 1 ≤ SmallIndex.MAX.val.toNat + 1
      omega
    · cases hi
  · cases h

/-- `Builder.addSpec` (the body of `Builder.add`, which every adder of the compiler goes through; the sibling of
`Builder.addSpec_ok`) checks `StateID.new self.states.size` before it pushes, so a success leaves at most
`StateID.LIMIT` states (PR-35). -/
theorem Builder.addSpec_size {st : Builder.State} {s s' : Builder} {id : StateID}
    (h : Builder.addSpec st s = .ok (id, s')) : s'.states.size ≤ StateID.LIMIT := by
  obtain ⟨h1, h2, -, -⟩ := Builder.addSpec_ok h
  have hn : StateID.new s.states.size = .ok id := by
    unfold Builder.addSpec at h
    simp only [Bind.bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i id' hid
      split at h <;> first
        | (cases h; done)
        | (injection h with h; injection h with h1 h2; subst h1; exact hid)
    · cases h
  have := StateID.new_le hn
  rw [h1, Array.size_push]
  exact this

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Builder.addSpec_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Builder.addSpec_size


-- ===== P20.13t2: the goto-chain invariant =====

/-- `x` reaches `z` through `goto` states that all lie in `P` (every state of the path but `z` has a `goto`,
and `z` is in `P` too): the path of `Builder.GotoPath` kept inside a region. -/
inductive Builder.GotoPathIn (sts : Array Builder.State) (P : StateID → Prop) : StateID → StateID → Prop
  | refl (x : StateID) (hx : P x) : Builder.GotoPathIn sts P x x
  | step (x y z : StateID) (hx : P x) (h : (sts[x.asUsize]?).bind Builder.State.goto = some y)
      (h2 : Builder.GotoPathIn sts P y z) : Builder.GotoPathIn sts P x z

/-- The `goto` chains of the states `lo ≤ u < hi` of `sts` end inside that range or leave it: from every state of
the range, a path of `goto` steps through the range reaches a state with no `goto`, or one whose `goto` goes out of
the range. (`Builder.GotoEnds` for the whole array is the case `lo = 0`, `hi = sts.size` and `Builder.Closed`:
`Builder.GotoEnds_of_ends`.) `goto` is a function, so a state that reaches such an end is on no cycle. -/
def Builder.GotoEndsIn (sts : Array Builder.State) (lo hi : Nat) : Prop :=
  ∀ x : StateID, Builder.InRange lo hi x → ∃ z, Builder.GotoPathIn sts (Builder.InRange lo hi) x z ∧
    ((sts[z.asUsize]?).bind Builder.State.goto = none ∨
      ∃ y, (sts[z.asUsize]?).bind Builder.State.goto = some y ∧ ¬ Builder.InRange lo hi y)

/-- The `goto` invariant of a fragment `r` that pushed the states `lo ≤ u < hi`: once its `end` is patched to any
state `t` outside the range (a later fragment, or the union a loop goes back to), the chains of `goto` states end
inside the range or leave it. A one-alternate union is a `goto` state until it is patched again, so this is the
form that composes: `Builder.Frag.append`'s two ranges, a loop's union, `cAltIter`'s `end`. -/
def Builder.GotoFrag (sts : Array Builder.State) (r : ThompsonRef) (lo hi : Nat) : Prop :=
  ∀ t : StateID, ¬ Builder.InRange lo hi t → Builder.GotoEndsIn (Builder.patchAt sts r.end t) lo hi

namespace Builder

theorem GotoPathIn.mono {sts : Array Builder.State} {P Q : StateID → Prop} (hPQ : ∀ x, P x → Q x)
    {x z : StateID} (h : GotoPathIn sts P x z) : GotoPathIn sts Q x z := by
  induction h with
  | refl x hx => exact .refl x (hPQ x hx)
  | step x y z hx h h2 ih => exact .step x y z (hPQ x hx) h ih

theorem GotoPathIn.mem_right {sts : Array Builder.State} {P : StateID → Prop} {x z : StateID}
    (h : GotoPathIn sts P x z) : P z := by
  induction h with
  | refl x hx => exact hx
  | step x y z hx h h2 ih => exact ih

theorem GotoPathIn.mem_left {sts : Array Builder.State} {P : StateID → Prop} {x z : StateID}
    (h : GotoPathIn sts P x z) : P x := by
  cases h with
  | refl x hx => exact hx
  | step x y z hx h h2 => exact hx

theorem GotoPathIn.trans {sts : Array Builder.State} {P : StateID → Prop} {x y z : StateID}
    (h1 : GotoPathIn sts P x y) (h2 : GotoPathIn sts P y z) : GotoPathIn sts P x z := by
  induction h1 with
  | refl x hx => exact h2
  | step x a y hx h h' ih => exact .step x a z hx h (ih h2)

/-- A path reads only the states of its region. -/
theorem GotoPathIn.congr {sts sts2 : Array Builder.State} {P : StateID → Prop}
    (hag : ∀ x, P x → sts2[x.asUsize]? = sts[x.asUsize]?) {x z : StateID}
    (h : GotoPathIn sts P x z) : GotoPathIn sts2 P x z := by
  induction h with
  | refl x hx => exact .refl x hx
  | step x y z hx h h2 ih => exact .step x y z hx (by rw [hag x hx]; exact h) ih

theorem GotoPath_of_in {sts : Array Builder.State} {P : StateID → Prop} {x z : StateID}
    (h : GotoPathIn sts P x z) : GotoPath sts x z := by
  induction h with
  | refl x hx => exact .refl x
  | step x y z hx h h2 ih => exact .step x y z h ih

/-- The `goto` successor of a state (`none`: no `goto`, or no such state). -/
abbrev gotoAt (W : Array Builder.State) (u : StateID) : Option StateID :=
  (W[u.asUsize]?).bind Builder.State.goto

/-- The chain from `x` ends inside the range, or leaves it. -/
def GotoReach (W : Array Builder.State) (lo hi : Nat) (x : StateID) : Prop :=
  ∃ z, GotoPathIn W (InRange lo hi) x z ∧
    (gotoAt W z = none ∨ ∃ y, gotoAt W z = some y ∧ ¬ InRange lo hi y)

theorem GotoEndsIn_iff {W : Array Builder.State} {lo hi : Nat} :
    GotoEndsIn W lo hi ↔ ∀ x, InRange lo hi x → GotoReach W lo hi x := Iff.rfl

theorem GotoReach.ofNone {W : Array Builder.State} {lo hi : Nat} {x : StateID} (hx : InRange lo hi x)
    (h : gotoAt W x = none) : GotoReach W lo hi x := ⟨x, .refl x hx, Or.inl h⟩

theorem GotoReach.ofLeave {W : Array Builder.State} {lo hi : Nat} {x y : StateID} (hx : InRange lo hi x)
    (h : gotoAt W x = some y) (hy : ¬ InRange lo hi y) : GotoReach W lo hi x :=
  ⟨x, .refl x hx, Or.inr ⟨y, h, hy⟩⟩

theorem GotoReach.next {W : Array Builder.State} {lo hi : Nat} {x y : StateID} (hx : InRange lo hi x)
    (h : gotoAt W x = some y) (hy : InRange lo hi y → GotoReach W lo hi y) : GotoReach W lo hi x := by
  by_cases hyr : InRange lo hi y
  · obtain ⟨z, hp, hz⟩ := hy hyr
    exact ⟨z, .step x y z hx h hp, hz⟩
  · exact GotoReach.ofLeave hx h hyr

/-- A sub range inside a bigger range: its chains, run in an array that agrees with the one the sub range's
invariant is about, end inside the bigger range or leave it, provided every `goto` out of the sub range
leaves the bigger range or reaches a state whose chain does (`hout`). -/
theorem GotoEndsIn.lift {W W' : Array Builder.State} {a b lo hi : Nat}
    (hab : lo ≤ a ∧ b ≤ hi) (hE : GotoEndsIn W' a b) (hag : ∀ u, a ≤ u → u < b → W[u]? = W'[u]?)
    (hout : ∀ (z y : StateID), InRange a b z → gotoAt W z = some y → ¬ InRange a b y →
      ¬ InRange lo hi y ∨ GotoReach W lo hi y) :
    ∀ x, InRange a b x → GotoReach W lo hi x := by
  intro x hx
  obtain ⟨z, hp, hz⟩ := hE x hx
  have hzr : InRange a b z := hp.mem_right
  have hp' : GotoPathIn W (InRange a b) x z :=
    hp.congr (fun y hy => hag y.asUsize hy.1 hy.2)
  have hsub : ∀ y, InRange a b y → InRange lo hi y := fun y hy => ⟨by have := hy.1; have := hab.1; omega,
    by have := hy.2; have := hab.2; omega⟩
  have hpw := hp'.mono hsub
  have hgz : W[z.asUsize]? = W'[z.asUsize]? := hag _ hzr.1 hzr.2
  rcases hz with hz | ⟨y, hy, hny⟩
  · exact ⟨z, hpw, Or.inl (by unfold gotoAt; rw [hgz]; exact hz)⟩
  · have hy' : gotoAt W z = some y := by unfold gotoAt; rw [hgz]; exact hy
    rcases hout z y hzr hy' hny with h | h
    · exact ⟨z, hpw, Or.inr ⟨y, hy', h⟩⟩
    · obtain ⟨z2, hp2, hz2⟩ := h
      have hyr : InRange lo hi y := by
        have := hp2.mem_left
        exact this
      exact ⟨z2, hpw.trans (.step z y z2 (hsub z hzr) hy' hp2), hz2⟩

/-- `GotoEndsIn.lift` for a fragment whose every edge out of the sub range goes to its exit `X`. -/
theorem GotoEndsIn.liftX {W W' : Array Builder.State} {a b lo hi : Nat} {X : StateID}
    (hab : lo ≤ a ∧ b ≤ hi) (hE : GotoEndsIn W' a b) (hag : ∀ u, a ≤ u → u < b → W[u]? = W'[u]?)
    (hcl : ∀ u, a ≤ u → u < b → ∀ st, W[u]? = some st → ∀ n ∈ st.succs, InRange a b n ∨ n = X)
    (hX : InRange lo hi X → GotoReach W lo hi X) :
    ∀ x, InRange a b x → GotoReach W lo hi x := by
  refine GotoEndsIn.lift hab hE hag ?_
  intro z y hz hy hny
  obtain ⟨st, hst, hgs⟩ := Option.bind_eq_some_iff.1 hy
  have hyX : y = X := by
    rcases hcl z.asUsize hz.1 hz.2 st hst y (goto_mem_succs hgs) with h | h
    · exact absurd h hny
    · exact h
  subst hyX
  by_cases hXr : InRange lo hi y
  · exact Or.inr (hX hXr)
  · exact Or.inl hXr

/-- `goto` of the state at index `u`. -/
abbrev gotoN (W : Array Builder.State) (u : Nat) : Option StateID := (W[u]?).bind Builder.State.goto

/-- Patching leaves a state with no `goto`, or one whose `goto` is the target. -/
theorem patchState_goto (t : StateID) (st : Builder.State) :
    (patchState t st).goto = none ∨ (patchState t st).goto = some t := by
  cases st with
  | union alts =>
    by_cases h : alts.size = 0
    · right
      show (Builder.State.union (alts.push t)).goto = _
      rw [goto_union_one _ (by simp [h])]
      have : alts = #[] := Array.eq_empty_of_size_eq_zero h
      subst this; simp
    · left
      show (Builder.State.union (alts.push t)).goto = _
      rw [goto_union_ne _ (by rw [Array.size_push]; omega)]
  | unionReverse alts =>
    by_cases h : alts.size = 0
    · right
      show (Builder.State.unionReverse (alts.push t)).goto = _
      rw [goto_unionReverse_one _ (by simp [h])]
      have : alts = #[] := Array.eq_empty_of_size_eq_zero h
      subst this; simp
    · left
      show (Builder.State.unionReverse (alts.push t)).goto = _
      rw [goto_unionReverse_ne _ (by rw [Array.size_push]; omega)]
  | empty _ => right; rfl
  | _ => left; rfl

/-- A fragment all of whose states but its `end` have no `goto`: the `goto` chains are the one step of the `end`. -/
theorem GotoFrag.of_shape {W : Array Builder.State} {r : ThompsonRef} {lo hi : Nat}
    (hshape : ∀ u, lo ≤ u → u < hi → u ≠ r.end.asUsize → gotoN W u = none) : GotoFrag W r lo hi := by
  intro t ht x hx
  by_cases hxe : x.asUsize = r.end.asUsize
  · have hg : gotoAt (patchAt W r.end t) x = ((W[x.asUsize]?).map (patchState t)).bind Builder.State.goto := by
      unfold gotoAt
      rw [patchAt_getElem?, hxe]; simp
    rcases hW : W[x.asUsize]? with _ | st
    · exact GotoReach.ofNone hx (by rw [hg, hW]; rfl)
    · rcases patchState_goto t st with h | h
      · exact GotoReach.ofNone hx (by rw [hg, hW]; exact h)
      · exact GotoReach.ofLeave hx (by rw [hg, hW]; exact h) ht
  · refine GotoReach.ofNone hx ?_
    unfold gotoAt
    rw [patchAt_getElem?]
    simp only [show r.end.asUsize ≠ x.asUsize from fun h => hxe h.symm, ite_false]
    exact hshape x.asUsize hx.1 hx.2 hxe


/-- Two fragments one after the other (`Builder.Frag.append`): the second one's chains end in its range or leave
to `t`, the first's end in its range or continue into the second's. `hcl2` is the second fragment's `closed`. -/
theorem GotoFrag.append {A B : Array Builder.State} {r1 r2 : ThompsonRef} {lo m hi : Nat}
    (h1 : GotoFrag A r1 lo m) (h2 : GotoFrag B r2 m hi) (hlm : lo ≤ m)
    (e1 : InRange lo m r1.end) (e2 : InRange m hi r2.end) (s2 : InRange m hi r2.start)
    (hcl2 : ∀ (t : StateID) (u : Nat), m ≤ u → u < hi → ∀ st, (patchAt B r2.end t)[u]? = some st →
      ∀ n ∈ st.succs, InRange m hi n ∨ n = t)
    (hag : ∀ u, lo ≤ u → u < m → B[u]? = A[u]?) :
    GotoFrag (patchAt B r1.end r2.start) ⟨r1.start, r2.end⟩ lo hi := by
  intro t ht
  show GotoEndsIn (patchAt (patchAt B r1.end r2.start) r2.end t) lo hi
  obtain ⟨W, hW⟩ : ∃ W, W = patchAt (patchAt B r1.end r2.start) r2.end t := ⟨_, rfl⟩
  rw [← hW]
  have ht2 : ¬ InRange m hi t := fun h => ht ⟨by have := h.1; omega, h.2⟩
  have hne1 : ∀ u, m ≤ u → r1.end.asUsize ≠ u := fun u hu => by have := e1.2; omega
  have hne2 : ∀ u, u < m → r2.end.asUsize ≠ u := fun u hu => by have := e2.1; omega
  -- range 2
  have hR2 : ∀ x, InRange m hi x → GotoReach W lo hi x := by
    refine GotoEndsIn.lift (W' := patchAt B r2.end t) ⟨hlm, Nat.le_refl _⟩ (h2 t ht2) ?_ ?_
    · intro u hu1 hu2
      rw [hW]
      simp only [patchAt_getElem?, show ¬ (r1.end.asUsize = u) from hne1 u hu1, ite_false]
    · intro z y hz hy hny
      obtain ⟨st, hst, hgs⟩ := Option.bind_eq_some_iff.1 hy
      have hst' : (patchAt B r2.end t)[z.asUsize]? = some st := by
        rw [hW] at hst
        simp only [patchAt_getElem?, show ¬ (r1.end.asUsize = z.asUsize) from hne1 _ hz.1, ite_false] at hst ⊢
        exact hst
      rcases hcl2 t z.asUsize hz.1 hz.2 st hst' y (goto_mem_succs hgs) with h | h
      · exact absurd h hny
      · subst h; exact Or.inl ht
  -- range 1
  intro x hx
  by_cases hx2 : InRange m hi x
  · exact hR2 x hx2
  · have hx1 : InRange lo m x := by
      refine ⟨hx.1, ?_⟩
      have := hx.2; have := e2.1; have := e2.2; unfold InRange at hx2; omega
    refine GotoEndsIn.lift (W' := patchAt A r1.end r2.start) ⟨Nat.le_refl _, by have := e2.1; have := e2.2; omega⟩
      (h1 r2.start (fun h => by have := h.2; have := s2.1; omega)) ?_ ?_ x hx1
    · intro u hu1 hu2
      rw [hW]
      simp only [patchAt_getElem?, show ¬ (r2.end.asUsize = u) from hne2 u hu2, ite_false, hag u hu1 hu2]
    · intro z y hz hy hny
      by_cases hyr : InRange lo hi y
      · right
        apply hR2
        refine ⟨?_, hyr.2⟩
        have := hyr.1; unfold InRange at hny; omega
      · left; exact hyr


/-- What a fragment's compilation promises about the states, without the language of `Builder.Compiled`: the
states below were kept, the builder kept its direction, and the range holds the fragment (`Builder.Frag`'s
fields but `sem`). -/
structure Skel (s s' : Builder) (r : ThompsonRef) : Prop where
  grows : s.states.size ≤ s'.states.size
  frame : ∀ u, u < s.states.size → s'.states[u]? = s.states[u]?
  reverse_eq : s'.reverse = s.reverse
  start_mem : InRange s.states.size s'.states.size r.start
  end_mem : InRange s.states.size s'.states.size r.end
  end_not_sparse : ∀ ts, s'.states[r.end.asUsize]? ≠ some (.sparse ts)
  closed : ∀ (t : StateID) (u : Nat), s.states.size ≤ u → u < s'.states.size → ∀ st,
    (patchAt s'.states r.end t)[u]? = some st → ∀ n ∈ st.succs,
      InRange s.states.size s'.states.size n ∨ n = t

theorem Skel.of_compiled {lm : LookMatcher} {hay : ByteArray} {hs : Nat} {R : Nat → Nat → Prop}
    {s s' : Builder} {r : ThompsonRef} (h : Compiled lm hay hs R s s' r) : Skel s s' r :=
  ⟨h.grows, h.frame, h.reverse_eq, h.frag.start_mem, h.frag.end_mem, h.frag.end_not_sparse, h.frag.closed⟩


/-- The array's state at `u` is a union (forward or reverse) with exactly `k` alternates. -/
def UnionN (W : Array Builder.State) (u k : Nat) : Prop :=
  (∃ alts : Array StateID, W[u]? = some (.union alts) ∧ alts.size = k) ∨
  (∃ alts : Array StateID, W[u]? = some (.unionReverse alts) ∧ alts.size = k)

theorem UnionN.of_union {W : Array Builder.State} {u : Nat} {alts : Array StateID}
    (h : W[u]? = some (.union alts)) : UnionN W u alts.size := Or.inl ⟨alts, h, rfl⟩

theorem UnionN.of_unionReverse {W : Array Builder.State} {u : Nat} {alts : Array StateID}
    (h : W[u]? = some (.unionReverse alts)) : UnionN W u alts.size := Or.inr ⟨alts, h, rfl⟩

theorem UnionN.congr {W W2 : Array Builder.State} {u k : Nat} (h : UnionN W u k)
    (hag : W2[u]? = W[u]?) : UnionN W2 u k := by
  rcases h with ⟨a, h, hk⟩ | ⟨a, h, hk⟩
  · exact Or.inl ⟨a, by rw [hag]; exact h, hk⟩
  · exact Or.inr ⟨a, by rw [hag]; exact h, hk⟩

theorem UnionN.patch_self {W : Array Builder.State} {f : StateID} {k : Nat} (h : UnionN W f.asUsize k)
    (t : StateID) : UnionN (patchAt W f t) f.asUsize (k + 1) := by
  rcases h with ⟨a, h, hk⟩ | ⟨a, h, hk⟩
  · exact Or.inl ⟨a.push t, by rw [patchAt_getElem?]; simp [h, patchState], by simp [hk]⟩
  · exact Or.inr ⟨a.push t, by rw [patchAt_getElem?]; simp [h, patchState], by simp [hk]⟩

theorem UnionN.patch_ne {W : Array Builder.State} {f : StateID} {u k : Nat} (h : UnionN W u k)
    (hne : f.asUsize ≠ u) (t : StateID) : UnionN (patchAt W f t) u k :=
  h.congr (patchAt_getElem? W f t u ▸ by simp [hne])

theorem UnionN.goto_none {W : Array Builder.State} {u k : Nat} (h : UnionN W u k) (hk : k ≠ 1) :
    gotoN W u = none := by
  rcases h with ⟨a, h, hk'⟩ | ⟨a, h, hk'⟩
  · unfold gotoN; rw [h]; exact goto_union_ne a (by omega)
  · unfold gotoN; rw [h]; exact goto_unionReverse_ne a (by omega)


/-- The states of a fragment inside a bigger range `[lo, hi)`: they reach, in an array `W` that agrees with the
fragment's own array with its `end` patched to `X`, if `X` does. -/
theorem body_reach {W : Array Builder.State} {sa sb : Builder} {cr : ThompsonRef} {lo hi : Nat} {X : StateID}
    (hC : Skel sa sb cr) (hG : GotoFrag sb.states cr sa.states.size sb.states.size)
    (hX : ¬ InRange sa.states.size sb.states.size X)
    (hag : ∀ u, sa.states.size ≤ u → u < sb.states.size → W[u]? = (patchAt sb.states cr.end X)[u]?)
    (hab : lo ≤ sa.states.size ∧ sb.states.size ≤ hi) (hXr : InRange lo hi X → GotoReach W lo hi X) :
    ∀ x, InRange sa.states.size sb.states.size x → GotoReach W lo hi x := by
  refine GotoEndsIn.liftX (X := X) hab (hG X hX) hag ?_ hXr
  intro u hu1 hu2 st hst n hn
  rw [hag u hu1 hu2] at hst
  exact hC.closed X u hu1 hu2 st hst n hn


theorem push_lt_aux {W : Array Builder.State} {x : Builder.State} {u : Nat} (h : u < W.size) :
    (W.push x)[u]? = W[u]? := by
  simp [Array.getElem?_push, Nat.ne_of_lt h]

theorem UnionN.push_lt {W : Array Builder.State} {u k : Nat} (h : UnionN W u k) (hu : u < W.size)
    (x : Builder.State) : UnionN (W.push x) u k := h.congr (push_lt_aux hu)

/-- A fresh empty union (forward or reverse) pushed at the end. -/
theorem UnionN.push_new {W W' : Array Builder.State}
    (h : W' = W.push (.union #[]) ∨ W' = W.push (.unionReverse #[])) :
    UnionN W' W.size 0 := by
  rcases h with h | h <;> subst h
  · exact Or.inl ⟨#[], by simp, rfl⟩
  · exact Or.inr ⟨#[], by simp, rfl⟩


theorem GotoEndsIn.congr {W W' : Array Builder.State} {lo hi : Nat} (h : GotoEndsIn W lo hi)
    (hag : ∀ u, lo ≤ u → u < hi → W'[u]? = W[u]?) : GotoEndsIn W' lo hi :=
  GotoEndsIn.lift (a := lo) (b := hi) ⟨Nat.le_refl _, Nat.le_refl _⟩ h hag (fun _ _ _ _ hny => Or.inl hny)

/-- A fragment's invariant reads only the states of its range. -/
theorem GotoFrag.congr {W W' : Array Builder.State} {r : ThompsonRef} {lo hi : Nat} (h : GotoFrag W r lo hi)
    (hag : ∀ u, lo ≤ u → u < hi → W'[u]? = W[u]?) : GotoFrag W' r lo hi := by
  intro t ht
  refine (h t ht).congr ?_
  intro u hu1 hu2
  simp only [patchAt_getElem?, hag u hu1 hu2]

/-- A fragment's edges (with its `end` patched to `t`) stay in its range, go to `t`, or go to the state `E`. -/
def GCl (E : StateID) (sts : Array Builder.State) (r : ThompsonRef) (lo hi : Nat) : Prop :=
  ∀ (t : StateID) (u : Nat), lo ≤ u → u < hi → ∀ st, (patchAt sts r.end t)[u]? = some st →
    ∀ n ∈ st.succs, InRange lo hi n ∨ n = t ∨ n = E

theorem GCl.congr {W W' : Array Builder.State} {E : StateID} {r : ThompsonRef} {lo hi : Nat}
    (h : GCl E W r lo hi) (hag : ∀ u, lo ≤ u → u < hi → W'[u]? = W[u]?) : GCl E W' r lo hi := by
  intro t u hu1 hu2 st hst n hn
  refine h t u hu1 hu2 st ?_ n hn
  simpa only [patchAt_getElem?, hag u hu1 hu2] using hst

theorem Skel.gcl {s s' : Builder} {r : ThompsonRef} (h : Skel s s' r) (E : StateID) :
    GCl E s'.states r s.states.size s'.states.size := by
  intro t u hu1 hu2 st hst n hn
  rcases h.closed t u hu1 hu2 st hst n hn with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- `Builder.GotoFrag.append` for fragments whose edges may also go to states below `b ≤ lo`
(`cBounded`'s shared `empty`, `cAltIter`'s `ZERO`), and its edge invariant. -/
theorem GotoFrag.append2 {A B : Array Builder.State} {r1 r2 : ThompsonRef} {lo m hi : Nat} {E : StateID}
    (h1 : GotoFrag A r1 lo m) (hc1 : GCl E A r1 lo m) (h2 : GotoFrag B r2 m hi) (hc2 : GCl E B r2 m hi)
    (hlm : lo ≤ m) (hE : ¬ InRange lo hi E)
    (e1 : InRange lo m r1.end) (e2 : InRange m hi r2.end) (s2 : InRange m hi r2.start)
    (hag : ∀ u, lo ≤ u → u < m → B[u]? = A[u]?) :
    GotoFrag (patchAt B r1.end r2.start) ⟨r1.start, r2.end⟩ lo hi ∧
      GCl E (patchAt B r1.end r2.start) ⟨r1.start, r2.end⟩ lo hi := by
  have hne1 : ∀ u, m ≤ u → r1.end.asUsize ≠ u := fun u hu => by have := e1.2; omega
  have hne2 : ∀ u, u < m → r2.end.asUsize ≠ u := fun u hu => by have := e2.1; omega
  have agree1 : ∀ (t : StateID) u, lo ≤ u → u < m →
      (patchAt (patchAt B r1.end r2.start) r2.end t)[u]? = (patchAt A r1.end r2.start)[u]? := by
    intro t u hu1 hu2
    simp only [patchAt_getElem?, show ¬ (r2.end.asUsize = u) from hne2 u hu2, ite_false, hag u hu1 hu2]
  have agree2 : ∀ (t : StateID) u, m ≤ u → u < hi →
      (patchAt (patchAt B r1.end r2.start) r2.end t)[u]? = (patchAt B r2.end t)[u]? := by
    intro t u hu1 hu2
    simp only [patchAt_getElem?, show ¬ (r1.end.asUsize = u) from hne1 u hu1, ite_false]
  constructor
  · intro t ht
    show GotoEndsIn (patchAt (patchAt B r1.end r2.start) r2.end t) lo hi
    obtain ⟨W, hW⟩ : ∃ W, W = patchAt (patchAt B r1.end r2.start) r2.end t := ⟨_, rfl⟩
    rw [← hW]
    have ht2 : ¬ InRange m hi t := fun h => ht ⟨by have := h.1; omega, h.2⟩
    have hR2 : ∀ x, InRange m hi x → GotoReach W lo hi x := by
      refine GotoEndsIn.lift (W' := patchAt B r2.end t) ⟨hlm, Nat.le_refl _⟩ (h2 t ht2) ?_ ?_
      · intro u hu1 hu2; rw [hW]; exact agree2 t u hu1 hu2
      · intro z y hz hy hny
        obtain ⟨st, hst, hgs⟩ := Option.bind_eq_some_iff.1 hy
        have hst' : (patchAt B r2.end t)[z.asUsize]? = some st := by
          rw [← agree2 t z.asUsize hz.1 hz.2, ← hW]; exact hst
        rcases hc2 t z.asUsize hz.1 hz.2 st hst' y (goto_mem_succs hgs) with h | h | h
        · exact absurd h hny
        · subst h; exact Or.inl ht
        · subst h; exact Or.inl hE
    intro x hx
    by_cases hx2 : InRange m hi x
    · exact hR2 x hx2
    · have hx1 : InRange lo m x := by
        refine ⟨hx.1, ?_⟩
        have := hx.2; have := e2.1; have := e2.2; unfold InRange at hx2; omega
      refine GotoEndsIn.lift (W' := patchAt A r1.end r2.start)
        ⟨Nat.le_refl _, by have := e2.1; have := e2.2; omega⟩
        (h1 r2.start (fun h => by have := h.2; have := s2.1; omega)) ?_ ?_ x hx1
      · intro u hu1 hu2; rw [hW]; exact agree1 t u hu1 hu2
      · intro z y hz hy hny
        by_cases hyr : InRange lo hi y
        · right
          apply hR2
          refine ⟨?_, hyr.2⟩
          have := hyr.1; unfold InRange at hny; omega
        · left; exact hyr
  · intro t u hu1 hu2 st hst n hn
    by_cases hum : u < m
    · rw [agree1 t u hu1 hum] at hst
      rcases hc1 r2.start u hu1 hum st hst n hn with h | h | h
      · exact Or.inl ⟨h.1, by have := h.2; have := e2.1; have := e2.2; omega⟩
      · exact Or.inl (h ▸ ⟨by have := s2.1; omega, s2.2⟩)
      · exact Or.inr (Or.inr h)
    · rw [agree2 t u (by omega) hu2] at hst
      rcases hc2 t u (by omega) hu2 st hst n hn with h | h | h
      · exact Or.inl ⟨by have := h.1; omega, h.2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)


theorem ifPos {c : Prop} [Decidable c] {α : Type} {x y : α} (h : c) : (if c then x else y) = x := by simp [h]
theorem ifNeg {c : Prop} [Decidable c] {α : Type} {x y : α} (h : ¬ c) : (if c then x else y) = y := by simp [h]


/-- A state that no patch turns into a `goto` state, and that has none itself. -/
def State.Leaf : Builder.State → Prop
  | .empty _ | .union _ | .unionReverse _ => False
  | _ => True

theorem State.Leaf.goto {st : Builder.State} (h : st.Leaf) : st.goto = none := by
  cases st <;> simp_all [State.Leaf, Builder.State.goto]

theorem State.Leaf.patchState {st : Builder.State} (h : st.Leaf) (t : StateID) : (patchState t st).Leaf := by
  cases st <;> simp_all [State.Leaf, Builder.patchState]

/-- The array's state at `u` is a `Leaf` state. -/
def LeafAt (W : Array Builder.State) (u : Nat) : Prop := ∃ st, W[u]? = some st ∧ st.Leaf

theorem LeafAt.goto_none {W : Array Builder.State} {u : Nat} (h : LeafAt W u) : gotoN W u = none := by
  obtain ⟨st, h1, h2⟩ := h
  unfold gotoN; rw [h1]; exact h2.goto

theorem LeafAt.congr {W W2 : Array Builder.State} {u : Nat} (h : LeafAt W u) (hag : W2[u]? = W[u]?) :
    LeafAt W2 u := by
  obtain ⟨st, h1, h2⟩ := h
  exact ⟨st, by rw [hag]; exact h1, h2⟩

theorem LeafAt.patchAt {W : Array Builder.State} {u : Nat} (h : LeafAt W u) (f t : StateID) :
    LeafAt (Builder.patchAt W f t) u := by
  obtain ⟨st, h1, h2⟩ := h
  by_cases hf : f.asUsize = u
  · exact ⟨_, by rw [Builder.patchAt_getElem?, ifPos hf, h1]; rfl, h2.patchState t⟩
  · exact ⟨st, by rw [Builder.patchAt_getElem?, ifNeg hf, h1], h2⟩


/-- `GCl` with the escape given by a predicate. -/
def GClP (Esc : StateID → Prop) (sts : Array Builder.State) (r : ThompsonRef) (lo hi : Nat) : Prop :=
  ∀ (t : StateID) (u : Nat), lo ≤ u → u < hi → ∀ st, (patchAt sts r.end t)[u]? = some st →
    ∀ n ∈ st.succs, InRange lo hi n ∨ n = t ∨ Esc n

theorem Skel.gclP {s s' : Builder} {r : ThompsonRef} (h : Skel s s' r) (Esc : StateID → Prop) :
    GClP Esc s'.states r s.states.size s'.states.size := by
  intro t u hu1 hu2 st hst n hn
  rcases h.closed t u hu1 hu2 st hst n hn with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- The promise of a member of an alternation: the states below were kept, the range holds the fragment, its
`goto` invariant, and its edges stay in it, go to its `end`'s target or are `Esc`. -/
structure MemP (Esc : StateID → Prop) (s s' : Builder) (r : ThompsonRef) : Prop where
  grows : s.states.size ≤ s'.states.size
  frame : ∀ u, u < s.states.size → s'.states[u]? = s.states[u]?
  reverse_eq : s'.reverse = s.reverse
  start_mem : InRange s.states.size s'.states.size r.start
  end_mem : InRange s.states.size s'.states.size r.end
  goto : GotoFrag s'.states r s.states.size s'.states.size
  gcl : GClP Esc s'.states r s.states.size s'.states.size

theorem MemP.of_skel {Esc : StateID → Prop} {s s' : Builder} {r : ThompsonRef} (h : Skel s s' r)
    (hg : GotoFrag s'.states r s.states.size s'.states.size) : MemP Esc s s' r :=
  ⟨h.grows, h.frame, h.reverse_eq, h.start_mem, h.end_mem, hg, h.gclP Esc⟩


/-- Two patches elsewhere leave the state at `u` alone. -/
theorem patch2_ne {W : Array Builder.State} {f1 f2 t1 t2 : StateID} {u : Nat} (h1 : f1.asUsize ≠ u)
    (h2 : f2.asUsize ≠ u) : (patchAt (patchAt W f1 t1) f2 t2)[u]? = W[u]? := by
  simp only [patchAt_getElem?, ifNeg h1, ifNeg h2]

end Builder

/-- A builder whose `goto` chains all end inside the array and whose edges stay in it has `Builder.GotoEnds`: the
hypothesis `build_shape` and `build_spec` take (P20.13p, P20.13q), from the chains of the whole array. -/
theorem Builder.GotoEnds_of_ends {sts : Array Builder.State} (hcl : Builder.Closed sts)
    (h : Builder.GotoEndsIn sts 0 sts.size) : Builder.GotoEnds sts := by
  intro x hx
  obtain ⟨z, hp, hz⟩ := h x ⟨Nat.zero_le _, hx⟩
  have hzr := hp.mem_right
  refine ⟨z, Builder.GotoPath_of_in hp, hzr.2, ?_⟩
  rcases hz with hz | ⟨y, hy, hny⟩
  · exact hz
  · exfalso
    apply hny
    refine ⟨Nat.zero_le _, ?_⟩
    cases hq : sts[z.asUsize]? with
    | none => rw [hq] at hy; simp at hy
    | some st =>
      rw [hq] at hy
      exact hcl z.asUsize st hq y (Builder.goto_mem_succs hy)

/-- info: 'Leangrep.RegexAutomata.Nfa.Thompson.Builder.GotoEnds_of_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Builder.GotoEnds_of_ends


namespace Builder

/-- A fragment whose `end` is the first state of its range and whose other states only lead to earlier states
of the range (the shape `LiteralTrie.compile` builds: every state is pushed after the states it reads): the
`goto` chains go down until they reach the `end`, which `patch` points at `t`, outside the range. -/
theorem GotoFrag.of_back {W : Array Builder.State} {r : ThompsonRef} {lo hi : Nat}
    (hr : r.end.asUsize = lo)
    (hcl : ∀ u st, lo < u → u < hi → W[u]? = some st → ∀ n ∈ st.succs, InRange lo hi n ∧ n.asUsize < u) :
    GotoFrag W r lo hi := by
  intro t ht
  have key : ∀ k : Nat, ∀ x : StateID, x.asUsize = k → InRange lo hi x →
      GotoReach (patchAt W r.end t) lo hi x := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
    intro x hxk hx
    by_cases hxe : x.asUsize = lo
    · have hg : gotoAt (patchAt W r.end t) x = ((W[x.asUsize]?).map (patchState t)).bind Builder.State.goto := by
        unfold gotoAt
        rw [patchAt_getElem?, hr, hxe]; simp
      rcases hW : W[x.asUsize]? with _ | st
      · exact GotoReach.ofNone hx (by rw [hg, hW]; rfl)
      · rcases patchState_goto t st with h | h
        · exact GotoReach.ofNone hx (by rw [hg, hW]; exact h)
        · exact GotoReach.ofLeave hx (by rw [hg, hW]; exact h) ht
    · have hlt : lo < x.asUsize := by have := hx.1; omega
      have hg : gotoAt (patchAt W r.end t) x = gotoAt W x := by
        unfold gotoAt
        rw [patchAt_getElem?, hr]
        simp only [show lo ≠ x.asUsize from fun h => hxe h.symm, ite_false]
      rcases hW : gotoAt W x with _ | y
      · exact GotoReach.ofNone hx (by rw [hg]; exact hW)
      · obtain ⟨st, hst, hgs⟩ := Option.bind_eq_some_iff.1 hW
        obtain ⟨hy1, hy2⟩ := hcl x.asUsize st hlt hx.2 hst y (goto_mem_succs hgs)
        exact GotoReach.next hx (by rw [hg]; exact hW) (fun hy => ih y.asUsize (by omega) y rfl hy)
  exact fun x hx => key _ x rfl hx

end Builder

-- ===== P20.13t3b: the generic framework (a relation `P` with the leaf facts) and its `utf8` instance =====

namespace Builder

/-- What a relation `P` on builders must satisfy for the closure lemmas of `P20.13t3b` (the same induction as
session 357's `Pres`, for any `P`): reflexive and transitive, and true of every successful run of each
primitive the compiler calls (`P20.13t3b` instantiates it for `utf8`; P20.13t4 for the size bounds). -/
structure Leaves (P : Builder → Builder → Prop) : Prop where
  rt : RT P
  addEmpty : PresBy P Builder.addEmpty
  addFail : PresBy P Builder.addFail
  addRange : ∀ t, PresBy P (Builder.addRange t)
  addLook : ∀ n l, PresBy P (Builder.addLook n l)
  addUnion : ∀ a, PresBy P (Builder.addUnion a)
  addUnionReverse : ∀ a, PresBy P (Builder.addUnionReverse a)
  addSparse : ∀ ts, PresBy P (Builder.addSparse ts)
  addCaptureStart : ∀ n gi name, PresBy P (Builder.addCaptureStart n gi name)
  addCaptureEnd : ∀ n gi, PresBy P (Builder.addCaptureEnd n gi)
  patch : ∀ f t, PresBy P (Builder.patch f t)
  startPattern : PresBy P Builder.startPattern
  finishPattern : ∀ x, PresBy P (Builder.finishPattern x)
  addMatch : PresBy P Builder.addMatch
  setSizeLimit : ∀ l, PresBy P (Builder.setSizeLimit l)

/-- A run keeps `utf8` and the direction, from a forward builder. -/
def UtfF (s s' : Builder) : Prop := s.reverse = false → s'.utf8 = s.utf8 ∧ s'.reverse = false

theorem UtfF.refl (s : Builder) : UtfF s s := fun hs => ⟨rfl, hs⟩

theorem UtfF.trans {a b c : Builder} (h1 : UtfF a b) (h2 : UtfF b c) : UtfF a c := fun ha =>
  ⟨(h2 (h1 ha).2).1.trans (h1 ha).1, (h2 (h1 ha).2).2⟩

theorem RT_UtfF : RT UtfF := ⟨UtfF.refl, UtfF.trans⟩

theorem UtfF.of {s s' : Builder} (h1 : s'.utf8 = s.utf8) (h2 : s'.reverse = s.reverse) : UtfF s s' :=
  fun hs => ⟨h1, h2.trans hs⟩

theorem addSpec_utf {st : Builder.State} : PresBy UtfF (addSpec st) := by
  intro s id s' h
  unfold addSpec at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h <;> first
      | (cases h; done)
      | (injection h with h; injection h with _ h2; subst h2; exact UtfF.of rfl rfl)
  · cases h

theorem patch_utf (f t : StateID) : PresBy UtfF (Builder.patch f t) := by
  intro s a s2 h
  unfold Builder.patch at h
  dsimp only at h
  split at h
  all_goals simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  all_goals (repeat' (split at h))
  all_goals first
    | (cases h; done)
    | (injection h with h; injection h with _ h2; rw [← h2]; exact UtfF.of rfl rfl)

theorem addCaptureStart_utf (next : StateID) (gi : UInt32) (name : Option String) :
    PresBy UtfF (Builder.addCaptureStart next gi name) := by
  intro s id s' h
  unfold Builder.addCaptureStart at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h <;> (repeat' split at h) <;>
    first
      | (cases h; done)
      | (have h2 := addSpec_utf (st := _) _ _ _ h
         exact UtfF.trans (UtfF.of rfl rfl) h2)

theorem addCaptureEnd_utf (next : StateID) (gi : UInt32) :
    PresBy UtfF (Builder.addCaptureEnd next gi) := by
  intro s id s' h
  unfold Builder.addCaptureEnd at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h <;> (repeat' split at h) <;>
    first
      | (cases h; done)
      | (have h2 := addSpec_utf (st := _) _ _ _ h
         exact UtfF.trans (UtfF.of rfl rfl) h2)

theorem startPattern_utf : PresBy UtfF Builder.startPattern := by
  intro s pid s' h
  unfold Builder.startPattern at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h <;> (repeat' split at h) <;>
    first
      | (cases h; done)
      | (injection h with h; injection h with _ h2; rw [← h2]; exact UtfF.of rfl rfl)

theorem finishPattern_utf (x : StateID) : PresBy UtfF (Builder.finishPattern x) := by
  intro s pid s' h
  unfold Builder.finishPattern at h
  simp only [pure, Except.pure] at h
  injection h with h; injection h with _ h2; rw [← h2]; exact UtfF.of rfl rfl

theorem addMatch_utf : PresBy UtfF Builder.addMatch := by
  intro s m s' h
  have e : Builder.addMatch s = addSpec (.match s.currentPatternId) s := rfl
  rw [e] at h
  exact addSpec_utf s m s' h

theorem setSizeLimit_utf (l : Option Nat) : PresBy UtfF (Builder.setSizeLimit l) := by
  intro s w s' h
  unfold Builder.setSizeLimit at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · injection h with h; injection h with _ h2; rw [← h2]; exact UtfF.of rfl rfl

theorem Leaves.utf : Leaves UtfF where
  rt := RT_UtfF
  addEmpty := addSpec_utf
  addFail := addSpec_utf
  addRange _ := addSpec_utf
  addLook _ _ := addSpec_utf
  addUnion _ := addSpec_utf
  addUnionReverse _ := addSpec_utf
  addSparse _ := addSpec_utf
  addCaptureStart := addCaptureStart_utf
  addCaptureEnd := addCaptureEnd_utf
  patch := patch_utf
  startPattern := startPattern_utf
  finishPattern := finishPattern_utf
  addMatch := addMatch_utf
  setSizeLimit := setSizeLimit_utf

end Builder

-- ===== P20.13t4: the size and pattern-count relations (instances of `Builder.Leaves`) =====

/-- A successful `PatternID.new n` means `n + 1 ≤ PatternID.LIMIT` (`PatternID.LIMIT = PatternID.MAX + 1`). -/
theorem _root_.Leangrep.RegexAutomata.PatternID.new_le {n : Nat} {pid : PatternID}
    (h : PatternID.new n = .ok pid) : n + 1 ≤ PatternID.LIMIT := by
  unfold PatternID.new at h
  split at h
  · rename_i i hi
    unfold SmallIndex.new at hi
    split at hi
    · rename_i hle
      show n + 1 ≤ SmallIndex.MAX.val.toNat + 1
      omega
    · cases hi
  · cases h

namespace Builder

/-- A run from a forward builder keeps the direction, and a builder of at most `StateID.LIMIT` states stays so.
(`reverse = false` is in the relation, as in `UtfF`, so that `Compiler.CLeaves`' `revBranch` holds.) -/
def SizeW (s s' : Builder) : Prop :=
  s.reverse = false → (s.states.size ≤ StateID.LIMIT → s'.states.size ≤ StateID.LIMIT) ∧ s'.reverse = false

/-- A run from a forward builder keeps the direction, and a builder of at most `PatternID.LIMIT` start patterns
stays so. -/
def PatW (s s' : Builder) : Prop :=
  s.reverse = false →
    (s.startPatterns.size ≤ PatternID.LIMIT → s'.startPatterns.size ≤ PatternID.LIMIT) ∧ s'.reverse = false

theorem SizeW.refl (s : Builder) : SizeW s s := fun hs => ⟨fun h => h, hs⟩

theorem SizeW.trans {a b c : Builder} (h1 : SizeW a b) (h2 : SizeW b c) : SizeW a c := fun ha =>
  ⟨fun h => (h2 (h1 ha).2).1 ((h1 ha).1 h), (h2 (h1 ha).2).2⟩

theorem RT_SizeW : RT SizeW := ⟨SizeW.refl, SizeW.trans⟩

theorem PatW.refl (s : Builder) : PatW s s := fun hs => ⟨fun h => h, hs⟩

theorem PatW.trans {a b c : Builder} (h1 : PatW a b) (h2 : PatW b c) : PatW a c := fun ha =>
  ⟨fun h => (h2 (h1 ha).2).1 ((h1 ha).1 h), (h2 (h1 ha).2).2⟩

theorem RT_PatW : RT PatW := ⟨PatW.refl, PatW.trans⟩

/-- A step that leaves `states` and `reverse` as they were. -/
theorem SizeW.of {s s' : Builder} (h1 : s'.states.size = s.states.size) (h2 : s'.reverse = s.reverse) :
    SizeW s s' :=
  fun hs => ⟨fun h => h1 ▸ h, h2.trans hs⟩

/-- A step that leaves `startPatterns` and `reverse` as they were. -/
theorem PatW.of {s s' : Builder} (h1 : s'.startPatterns.size = s.startPatterns.size)
    (h2 : s'.reverse = s.reverse) : PatW s s' :=
  fun hs => ⟨fun h => h1 ▸ h, h2.trans hs⟩

theorem addSpec_sizeW {st : Builder.State} : PresBy SizeW (addSpec st) := by
  intro s id s' h
  have h1 := Builder.addSpec_size h
  have h2 := (Builder.addSpec_ok h).2.2.1
  exact fun hs => ⟨fun _ => h1, h2.trans hs⟩

theorem addSpec_patW {st : Builder.State} : PresBy PatW (addSpec st) := by
  intro s id s' h
  unfold addSpec at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h <;> first
      | (cases h; done)
      | (injection h with h; injection h with _ h2; subst h2; exact PatW.of rfl rfl)
  · cases h

theorem patch_sizeW (f t : StateID) : PresBy SizeW (Builder.patch f t) := by
  intro s a s2 h
  unfold Builder.patch at h
  dsimp only at h
  split at h
  all_goals simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  all_goals (repeat' (split at h))
  all_goals first
    | (cases h; done)
    | (injection h with h; injection h with _ h2; rw [← h2]; exact SizeW.of (by simp) rfl)

theorem patch_patW (f t : StateID) : PresBy PatW (Builder.patch f t) := by
  intro s a s2 h
  unfold Builder.patch at h
  dsimp only at h
  split at h
  all_goals simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  all_goals (repeat' (split at h))
  all_goals first
    | (cases h; done)
    | (injection h with h; injection h with _ h2; rw [← h2]; exact PatW.of rfl rfl)

theorem addCaptureStart_sizeW (next : StateID) (gi : UInt32) (name : Option String) :
    PresBy SizeW (Builder.addCaptureStart next gi name) := by
  intro s id s' h
  unfold Builder.addCaptureStart at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h <;> (repeat' split at h) <;>
    first
      | (cases h; done)
      | (have h2 := addSpec_sizeW (st := _) _ _ _ h
         exact SizeW.trans (SizeW.of rfl rfl) h2)

theorem addCaptureEnd_sizeW (next : StateID) (gi : UInt32) :
    PresBy SizeW (Builder.addCaptureEnd next gi) := by
  intro s id s' h
  unfold Builder.addCaptureEnd at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h <;> (repeat' split at h) <;>
    first
      | (cases h; done)
      | (have h2 := addSpec_sizeW (st := _) _ _ _ h
         exact SizeW.trans (SizeW.of rfl rfl) h2)

theorem addCaptureStart_patW (next : StateID) (gi : UInt32) (name : Option String) :
    PresBy PatW (Builder.addCaptureStart next gi name) := by
  intro s id s' h
  unfold Builder.addCaptureStart at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h <;> (repeat' split at h) <;>
    first
      | (cases h; done)
      | (have h2 := addSpec_patW (st := _) _ _ _ h
         exact PatW.trans (PatW.of rfl rfl) h2)

theorem addCaptureEnd_patW (next : StateID) (gi : UInt32) :
    PresBy PatW (Builder.addCaptureEnd next gi) := by
  intro s id s' h
  unfold Builder.addCaptureEnd at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h <;> (repeat' split at h) <;>
    first
      | (cases h; done)
      | (have h2 := addSpec_patW (st := _) _ _ _ h
         exact PatW.trans (PatW.of rfl rfl) h2)

theorem startPattern_sizeW : PresBy SizeW Builder.startPattern := by
  intro s pid s' h
  unfold Builder.startPattern at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h <;> (repeat' split at h) <;>
    first
      | (cases h; done)
      | (injection h with h; injection h with _ h2; rw [← h2]; exact SizeW.of rfl rfl)

/-- `startPattern` checks `PatternID.new self.startPatterns.size` before it pushes, so a success leaves at most
`PatternID.LIMIT` start patterns (PR-41). -/
theorem startPattern_patW : PresBy PatW Builder.startPattern := by
  intro s pid s' h
  unfold Builder.startPattern at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h <;> (repeat' split at h) <;>
    first
      | (cases h; done)
      | (rename_i hb; simp [throw, throwThe, MonadExceptOf.throw] at hb; done)
      | (rename_i hp
         injection h with h; injection h with _ h2; rw [← h2]
         exact fun hs => ⟨fun _ => by simpa using PatternID.new_le hp, hs⟩)

theorem finishPattern_sizeW (x : StateID) : PresBy SizeW (Builder.finishPattern x) := by
  intro s pid s' h
  unfold Builder.finishPattern at h
  simp only [pure, Except.pure] at h
  injection h with h; injection h with _ h2; rw [← h2]; exact SizeW.of rfl rfl

theorem finishPattern_patW (x : StateID) : PresBy PatW (Builder.finishPattern x) := by
  intro s pid s' h
  unfold Builder.finishPattern at h
  simp only [pure, Except.pure] at h
  injection h with h; injection h with _ h2; rw [← h2]; exact PatW.of (by simp) rfl

theorem addMatch_sizeW : PresBy SizeW Builder.addMatch := by
  intro s m s' h
  have e : Builder.addMatch s = addSpec (.match s.currentPatternId) s := rfl
  rw [e] at h
  exact addSpec_sizeW s m s' h

theorem addMatch_patW : PresBy PatW Builder.addMatch := by
  intro s m s' h
  have e : Builder.addMatch s = addSpec (.match s.currentPatternId) s := rfl
  rw [e] at h
  exact addSpec_patW s m s' h

theorem setSizeLimit_sizeW (l : Option Nat) : PresBy SizeW (Builder.setSizeLimit l) := by
  intro s w s' h
  unfold Builder.setSizeLimit at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · injection h with h; injection h with _ h2; rw [← h2]; exact SizeW.of rfl rfl

theorem setSizeLimit_patW (l : Option Nat) : PresBy PatW (Builder.setSizeLimit l) := by
  intro s w s' h
  unfold Builder.setSizeLimit at h
  simp only [Bind.bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · injection h with h; injection h with _ h2; rw [← h2]; exact PatW.of rfl rfl

theorem Leaves.size : Leaves SizeW where
  rt := RT_SizeW
  addEmpty := addSpec_sizeW
  addFail := addSpec_sizeW
  addRange _ := addSpec_sizeW
  addLook _ _ := addSpec_sizeW
  addUnion _ := addSpec_sizeW
  addUnionReverse _ := addSpec_sizeW
  addSparse _ := addSpec_sizeW
  addCaptureStart := addCaptureStart_sizeW
  addCaptureEnd := addCaptureEnd_sizeW
  patch := patch_sizeW
  startPattern := startPattern_sizeW
  finishPattern := finishPattern_sizeW
  addMatch := addMatch_sizeW
  setSizeLimit := setSizeLimit_sizeW

theorem Leaves.pat : Leaves PatW where
  rt := RT_PatW
  addEmpty := addSpec_patW
  addFail := addSpec_patW
  addRange _ := addSpec_patW
  addLook _ _ := addSpec_patW
  addUnion _ := addSpec_patW
  addUnionReverse _ := addSpec_patW
  addSparse _ := addSpec_patW
  addCaptureStart := addCaptureStart_patW
  addCaptureEnd := addCaptureEnd_patW
  patch := patch_patW
  startPattern := startPattern_patW
  finishPattern := finishPattern_patW
  addMatch := addMatch_patW
  setSizeLimit := setSizeLimit_patW

end Builder

end Leangrep.RegexAutomata.Nfa.Thompson

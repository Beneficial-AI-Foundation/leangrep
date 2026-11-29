import Leangrep.RegexAutomata.Hybrid.Dfa
import Leangrep.RegexAutomata.Hybrid.Search
import LeangrepProofs.RegexAutomata.Nfa.Thompson.Compiler
import LeangrepProofs.RegexAutomata.Util.Determinize
import LeangrepProofs.AhoCorasick.Nfa.Noncontiguous

/-!
# The lazy DFA's cache (PLAN.md P20.17d to P20.17g)

`Leangrep/RegexAutomata/Hybrid/Dfa.lean`'s `Cache` as the proofs read it. This module holds the definitions the
statements of P20.17f and P20.17g use, compiled in session 310 (no theorem yet, so no axiom guard):

* `DFA.Wf`: what the cache operations read of a built DFA (`buildFromNfa_wf` proves it);
* `Cache.IdOk` and `Cache.Ok`: the cache's invariant (table sizes, the three sentinels, every state a `State.Ok`
  state, `statesToId` sound, every known transition the state `next` gives, the start table, the sparse sets);
* `Cache.StartTagged P`, `Cache.Pres` and `Cache.Keeps`: what an operation keeps (`Ok`, the progress, and that
  every start-tagged ID names a state satisfying `P`, which the loop task (P20.17h) chooses).

The theorems of P20.17d (`compile_*`) and P20.17f and P20.17g are added here by their tasks. No file of the port
changes.
-/
namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)

/-- The NFA start state a search in the anchored mode `anchored` begins from (`Lazy.cacheStartGroup`; the other
mode, `pattern`, is not used: PLAN.md P20.17g). -/
def DFA.startIdOf (dfa : DFA) (anchored : Anchored) : StateID :=
  match anchored with
  | .yes => dfa.nfa.startAnchored
  | _ => dfa.nfa.startUnanchored

/-- What the cache operations read of a built DFA (`Builder.buildFromNfa` gives it): the stride, the start map,
the quit set and the byte classes as the builder computes them, and an ID for each of the minimum number of states.
(The cache capacity is not read: it only decides when the cache clears, and a clear is `Cache.Ok` either way.) -/
def DFA.Wf (dfa : DFA) : Prop :=
  dfa.stride2 = dfa.classes.stride2 ∧ dfa.startMap = StartByteMap.new dfa.nfa.lookMatcher ∧
  dfa.config.quitSetFromNfa dfa.nfa = .ok dfa.quitset ∧
  dfa.classes = dfa.config.byteClassesFromNfa dfa.nfa dfa.quitset ∧
  (∃ id, minimumLazyStateId dfa.classes = .ok id)

/-- An ID the cache holds (in its table, its start table or its map) names one of its rows, and its tags say
what the row is: a match ID is the ID of a match state and no other is; the unknown, dead and quit tags are those
of the three sentinels (rows 0, 1 and 2), whose IDs carry them. The start tag says nothing here (PLAN.md P20.17h). -/
def Cache.IdOk (dfa : DFA) (c : Cache) (j : LazyStateID) : Prop :=
  j.asUsizeUntagged % dfa.stride = 0 ∧ j.asUsizeUntagged / dfa.stride < c.states.size ∧
  (j.isMatch = true ↔ (dfa.getCachedState c j).isMatch = true) ∧
  (j.isUnknown = true → j = dfa.unknownId) ∧ (j.isDead = true → j = dfa.deadId) ∧
  (j.isQuit = true → j = dfa.quitId) ∧
  (j.asUsizeUntagged / dfa.stride < 3 → j.isUnknown = true ∨ j.isDead = true ∨ j.isQuit = true)

/-- The cache's invariant (what every operation of P20.17g keeps, an error exit included):
* `shape`: a row of `stride` IDs for each state, the three sentinels, and the start table's size;
* `sentinels`: rows 0 to 2 are the dead state, and loop to the unknown, dead and quit ID;
* `states_ok`: every state was built as `State.Ok`;
* `map_sound`: an ID `statesToId` gives names a row holding that state (the map may lack a state: only soundness);
* `dead_mapped`: the dead state is mapped to the dead ID;
* `trans_ok`: a known transition of a state that is not a sentinel is the quit ID of a class of quit bytes, or an ID
  that is not the quit ID (A-48, PR-42) whose state is what `next` gives from the source on some unit of the class
  (the first one the search met: two bytes of a class can differ outside `State.Equiv`);
* `quit_ok`: a quit byte's transition from a state that is not a sentinel is the quit ID (`pushState` sets it, and a
  known transition is never computed again);
* `starts_ok`: every start table entry is unknown or an ID of the cache, and one for the unanchored (anchored)
  mode and a `Start` is the start state of that start in that mode;
* `sparses_ok`: the two sparse sets the determinizer takes are valid;
* `saver_ok`: a state waiting to be saved across a clear is a `State.Ok` state (an operation that fails in the
  middle leaves it). -/
structure Cache.Ok (dfa : DFA) (c : Cache) : Prop where
  shape : c.trans.size = c.states.size * dfa.stride ∧ 3 ≤ c.states.size ∧ dfa.classes.alphabetLen ≤ dfa.stride ∧
    c.starts.size = Start.len * 2 + (if dfa.config.getStartsForEachPattern then Start.len * dfa.patternLen else 0)
  sentinels : c.states[0]! = State.dead ∧ c.states[1]! = State.dead ∧ c.states[2]! = State.dead ∧
    ∀ cls, cls < dfa.classes.alphabetLen →
      c.trans[cls]! = dfa.unknownId ∧ c.trans[dfa.stride + cls]! = dfa.deadId ∧
        c.trans[2 * dfa.stride + cls]! = dfa.quitId
  states_ok : ∀ i, i < c.states.size → (c.states[i]!).Ok dfa.nfa
  map_sound : ∀ s j, c.statesToId.get? s = some j → Cache.IdOk dfa c j ∧ dfa.getCachedState c j = s
  dead_mapped : c.statesToId.get? State.dead = some dfa.deadId
  trans_ok : ∀ i, 3 ≤ i → i < c.states.size → ∀ cls, cls < dfa.classes.alphabetLen →
    (c.trans[i * dfa.stride + cls]!).isUnknown = true ∨
    (c.trans[i * dfa.stride + cls]! = dfa.quitId ∧
      ∃ b : UInt8, dfa.quitset.contains b = true ∧ (dfa.classes.get b).toNat = cls) ∨
    ((c.trans[i * dfa.stride + cls]!).isQuit = false ∧ Cache.IdOk dfa c (c.trans[i * dfa.stride + cls]!) ∧
      ∃ u : Util.Alphabet.Unit, dfa.classes.getByUnit u = cls ∧
        (∀ b, u = .u8 b → dfa.quitset.contains b = false) ∧
        dfa.getCachedState c (c.trans[i * dfa.stride + cls]!) =
          succState dfa.nfa dfa.config.getMatchKind c.states[i]! u)
  quit_ok : ∀ i, 3 ≤ i → i < c.states.size → ∀ b : UInt8, dfa.quitset.contains b = true →
    c.trans[i * dfa.stride + (dfa.classes.get b).toNat]! = dfa.quitId
  starts_ok : (∀ j ∈ c.starts.toList, j.isUnknown = true ∨ Cache.IdOk dfa c j) ∧
    (∀ i st, i < Start.len → Start.fromUsize i = some st →
      (c.starts[i]!).isUnknown = true ∨
        dfa.getCachedState c c.starts[i]! = startState0 dfa.nfa dfa.nfa.startUnanchored st) ∧
    (∀ i st, i < Start.len → Start.fromUsize i = some st →
      (c.starts[Start.len + i]!).isUnknown = true ∨
        dfa.getCachedState c c.starts[Start.len + i]! = startState0 dfa.nfa dfa.nfa.startAnchored st)
  sparses_ok : c.sparses.set1.Wf dfa.nfa.states.size ∧ c.sparses.set2.Wf dfa.nfa.states.size
  saver_ok : ∀ id st, c.stateSaver = .toSave id st → st.Ok dfa.nfa

/-- Every start-tagged ID the cache holds (in its table, its start table, its map, or the saver) names a state
satisfying `P`. The loop's jump to the prefilter's next candidate is taken at such an ID (PLAN.md P20.17h chooses
`P`; the operations of P20.17g only copy a tag or, in `startState`, add one for a start state). -/
def Cache.StartTagged (dfa : DFA) (c : Cache) (P : State → Prop) : Prop :=
  (∀ j ∈ c.trans.toList, j.isStart = true → P (dfa.getCachedState c j)) ∧
  (∀ j ∈ c.starts.toList, j.isStart = true → P (dfa.getCachedState c j)) ∧
  (∀ s j, c.statesToId.get? s = some j → j.isStart = true → P s) ∧
  (∀ id st, c.stateSaver = .toSave id st → id.isStart = true → P st)

/-- The cache after an operation is `Cache.Ok` and has a search in progress exactly when it had. -/
def Cache.Pres (dfa : DFA) (c c' : Cache) : Prop := Cache.Ok dfa c' ∧ c'.progress.isSome = c.progress.isSome

/-- Every start tag the cache `c'` holds is as good as those of `c`: for each `P`, if the tagged IDs of `c`
name states with `P`, so do those of `c'`. -/
def Cache.Keeps (dfa : DFA) (c c' : Cache) : Prop :=
  ∀ P : Util.Determinize.State → Prop, Cache.StartTagged dfa c P → Cache.StartTagged dfa c' P

/-! ## Definitions for the loop tasks P20.17h to P20.17n (session 334) -/

open Leangrep.RegexAutomata (PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkips)

/-- What the forward search must answer (the second conjunct of `DFA.trySearchFwd_spec`): the end of a match that
starts where the leftmost matches start (when the search is not `earliest`), and a match exists exactly when one is
returned. -/
def FwdPost (nfa : NFA) (input : Input) (m : Option HalfMatch) : Prop :=
  (input.earliest = false → nfa.HalfSpec input m) ∧ (m.isSome = true ↔ ∃ pid s e, nfa.InputMatch input pid s e)

/-- A start state of an unanchored search, whatever the look-behind: the `P` of `Cache.StartTagged` that the loop
uses (PLAN.md P20.17h; DECISIONS.md A-47, PR-37 option A). -/
def DFA.UStart (dfa : DFA) (S : State) : Prop :=
  ∃ st, S = startState0 dfa.nfa dfa.nfa.startUnanchored st

/-- What `DFA.nextState` gives for the state `S` on the byte `b` (the last conjunct of `DFA.nextState_spec`), and
what a known entry of the table gives (`trans_res`): an ID of the cache, the quit ID for a quit byte, else a state
`next` makes on some byte of `b`'s class that is no quit byte. -/
def NextRes (dfa : DFA) (c : Cache) (S : State) (b : UInt8) (j : LazyStateID) : Prop :=
  Cache.IdOk dfa c j ∧ (dfa.quitset.contains b = true → j.isQuit = true) ∧
    (dfa.quitset.contains b = false → j.isQuit = false ∧ j.isUnknown = false ∧
      ∃ b' : UInt8, dfa.classes.get b' = dfa.classes.get b ∧ dfa.quitset.contains b' = false ∧
        dfa.getCachedState c j = succState dfa.nfa dfa.config.getMatchKind S (.u8 b'))

/-- What the loop keeps from one position to the next: at `k`, in the state `sid` of the cache `c`, with `mat` the
match recorded so far. The cache is `Cache.Ok` with a search in progress and every start tag meaning an unanchored
start state; `sid` is a row of the cache that is no sentinel (the dead ID is allowed: an always-anchored NFA's start
state can be empty). For a valid unanchored input (only then does `Rep` mean anything): unless the byte at `k` is a
quit byte (the next transition then errors) the state is `Rep` at `k`; and after a match the state is no start
state, and, with an unanchored prefix, does not hold the prefix's loop state (the match drops it; a start state holds it: the
jump to the prefilter's next candidate is never taken then, PR-37). -/
structure FwdInv (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid : LazyStateID) (k : Nat)
    (mat : Option HalfMatch) : Prop where
  cache : Cache.Ok dfa c
  tags : Cache.StartTagged dfa c dfa.UStart
  prog : c.progress.isSome = true
  id : Cache.IdOk dfa c sid ∧ (3 ≤ sid.asUsizeUntagged / dfa.stride ∨ sid = dfa.deadId)
  rep : input.Valid ∧ input.anchored = .no →
    (k < input.haystack.size → dfa.quitset.contains input.haystack[k]! = false) →
      ∃ th rs, Rep dfa.nfa input anch k (dfa.getCachedState c sid) mat th rs
  nostart : input.Valid ∧ input.anchored = .no → mat.isSome = true →
    ¬ dfa.UStart (dfa.getCachedState c sid)
  noprefix : input.Valid ∧ input.anchored = .no → anch = false → mat.isSome = true →
    dfa.nfa.prefixState ∉ (dfa.getCachedState c sid).decode.ids

/-- The state of the loop between the transition at `k` and `fwdAfter`'s action on its tag: `sid` is what the
transition gave (an ID of the cache that is not unknown), `mat` the match recorded before it. Unless `sid` is the
quit ID: the state is `Rep` at `k + 1` with the match the transition records (the exclusive end `k`), unless the
byte at `k + 1` is a quit byte, and a match or a recorded match means no start state and no prefix loop state (as `FwdInv`). -/
structure FwdMid (dfa : DFA) (input : Input) (anch : Bool) (c : Cache) (sid : LazyStateID) (k : Nat)
    (mat : Option HalfMatch) : Prop where
  cache : Cache.Ok dfa c
  tags : Cache.StartTagged dfa c dfa.UStart
  prog : c.progress.isSome = true
  id : Cache.IdOk dfa c sid ∧ sid.isUnknown = false ∧
    (3 ≤ sid.asUsizeUntagged / dfa.stride ∨ sid = dfa.deadId ∨ sid = dfa.quitId)
  rep : input.Valid ∧ input.anchored = .no → sid.isQuit = false →
    (k + 1 < input.haystack.size → dfa.quitset.contains input.haystack[k + 1]! = false) →
      ∃ th rs, Rep dfa.nfa input anch (k + 1) (dfa.getCachedState c sid)
        (if sid.isMatch then some (HalfMatch.new (dfa.matchPattern c sid 0) k) else mat) th rs
  nostart : input.Valid ∧ input.anchored = .no → sid.isQuit = false → (sid.isMatch = true ∨ mat.isSome = true) →
    ¬ dfa.UStart (dfa.getCachedState c sid)
  noprefix : input.Valid ∧ input.anchored = .no → sid.isQuit = false → anch = false →
    (sid.isMatch = true ∨ mat.isSome = true) → dfa.nfa.prefixState ∉ (dfa.getCachedState c sid).decode.ids

/-- What a finished operation leaves of the cache: `Cache.Ok` and every start tag meaning an unanchored start state
(`Cache.Pres` without the search in progress, which `searchFinish` ends). -/
def FwdOut (dfa : DFA) (c' : Cache) : Prop := Cache.Ok dfa c' ∧ Cache.StartTagged dfa c' dfa.UStart

/-- What a forward search needs of the DFA and its NFA, whatever the input: they are what the compiler and the
builder make (the hypotheses of P20.17d to P20.17g, which P20.18 gets from `hcomp` and `hok`). `hpid` says a match
state that a search reaches names a pattern the DFA has (`DFA.matchPattern` is `ZERO` for one pattern); `hquit`
that the quit set holds 0x80 to 0xFF when the NFA has a Unicode word look (`buildFromNfa_quit`). -/
structure FwdNfa (dfa : DFA) : Prop where
  hdfa : dfa.Wf
  hwf : dfa.nfa.WF
  hsz : dfa.nfa.states.size ≤ StateID.LIMIT
  hpre : dfa.nfa.PrefixShape
  hsum : dfa.nfa.LookSummary
  hpl : dfa.nfa.PrefixLooks
  hbyte : dfa.nfa.ByteSummary
  hrev : dfa.nfa.reverse = false
  hkind : dfa.config.getMatchKind = .leftmostFirst
  hsa : dfa.nfa.StartsAnchored
  hpid : ∀ (hay : ByteArray) (hs : Nat) (pid : PatternID) (s e : Nat),
    NFA.AcceptsFrom dfa.nfa hay hs dfa.nfa.startAnchored pid s e → pid.asUsize < dfa.patternLen
  hquit : dfa.nfa.lookSetAny.containsWordUnicode = true → ∀ b : UInt8, 0x80 ≤ b → dfa.quitset.contains b = true

/-- What the answer's claim needs of the input and the prefilter: the input is valid and unanchored, and the
prefilter meets `PrefilterSkips` and stays inside the span (P20.18's `hskip`; `prefilter_find_le`). -/
structure FwdIn (dfa : DFA) (input : Input) (pre : Option Util.Prefilter) : Prop where
  hv : input.Valid
  hno : input.anchored = .no
  hskip : ∀ p, pre = some p → PrefilterSkips p input (dfa.nfa.Starts input)
  hle : ∀ p, pre = some p → ∀ pos sp, input.start ≤ pos → pos ≤ input.end →
    p.find input.haystack ⟨pos, input.end⟩ = some sp → sp.start ≤ input.end

/-- `fwdLoop` is right from position `k ≤ input.end`, for every state it can be in there: it leaves the cache
`FwdOut`, and (for the input `FwdIn` describes) every answer it gives is `FwdPost`. `anch`, `earliest` and `univ` are
what `findFwdImp` computes. -/
def FwdLoopOk (dfa : DFA) (input : Input) (anch : Bool) (pre : Option Util.Prefilter) (earliest univ : Bool)
    (k : Nat) : Prop :=
  k ≤ input.end → ∀ (c : Cache) (sid : LazyStateID) (mat : Option HalfMatch), FwdInv dfa input anch c sid k mat →
    FwdOut dfa ((Search.fwdLoop dfa input pre earliest univ k sid mat).runOn c).2 ∧
      (FwdIn dfa input pre → ∀ m, ((Search.fwdLoop dfa input pre earliest univ k sid mat).runOn c).1 = .ok m →
        FwdPost dfa.nfa input m)

end Leangrep.RegexAutomata.Hybrid

/-! ## P20.17f: the DFA's byte classes refine the NFA's, no class crosses the quit set, and the quit set holds 0x80 to 0xFF
(session 346)

`ByteClassSet.byteClasses` numbers a byte by the number of marked bytes before it (`cnt`, P20.15's `bc_toNat` from the
Aho-Corasick proofs), so two bytes share a class iff no byte between them is marked (`cnt_sub`, `cnt_eq_sub`). The marks
`addSet` adds are the ends of the runs of the quit set and the byte before each start (`iterRanges_spec`, the loop of
`iterRanges` unfolded with `loop_inv`). -/
namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA)
open Leangrep.RegexAutomata.Util.Alphabet (ByteSet)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Alphabet (ByteClassSet ByteClasses)


theorem foldl_add_keep (l : List Nat) (acc : ByteSet) (c : UInt8) (h : acc.contains c = true) :
    (l.foldl (fun (b : ByteSet) (a : Nat) => b.add a.toUInt8) acc).contains c = true := by
  induction l generalizing acc with
  | nil => exact h
  | cons a l ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [Leangrep.AhoCorasick.Nfa.Noncontiguous.contains_add]; simp [h]

theorem foldl_add_mem (l : List Nat) (acc : ByteSet) (c : UInt8) (h : c.toNat ∈ l) :
    (l.foldl (fun (b : ByteSet) (a : Nat) => b.add a.toUInt8) acc).contains c = true := by
  induction l generalizing acc with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with h | h
    · apply foldl_add_keep
      rw [Leangrep.AhoCorasick.Nfa.Noncontiguous.contains_add]
      have : a.toUInt8 = c := by rw [← h]; exact UInt8.ofNat_toNat
      simp [this]
    · exact ih _ h

theorem quitSetFromNfa_spec (cfg : Config) (nfa : NFA) (q : ByteSet)
    (h : cfg.quitSetFromNfa nfa = .ok q) :
    nfa.lookSetAny.containsWordUnicode = true → ∀ b : UInt8, 0x80 ≤ b → q.contains b = true := by
  intro hw b hb
  unfold Config.quitSetFromNfa at h
  simp only [hw, ite_true] at h
  have hb' : 128 ≤ b.toNat := by simpa [UInt8.le_iff_toNat_le] using hb
  by_cases hu : cfg.getUnicodeWordBoundary = true
  · simp only [hu, ite_true] at h
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
    simp only [List.forIn_pure_yield_eq_foldl] at h
    simp only [pure, bind, Except.bind, Except.pure] at h
    have hq := Except.ok.inj h
    rw [← hq]
    apply foldl_add_mem
    have := b.toNat_lt
    simp only [List.mem_range', Std.Legacy.Range.size]
    refine ⟨b.toNat - 128, by omega, by omega⟩
  · simp only [hu, Bool.false_eq_true, ite_false] at h
    by_cases hc : (!(cfg.quitset.getD ByteSet.empty).containsRange 128 255) = true
    · simp [hc, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at h
    · simp only [hc, Bool.false_eq_true, ite_false] at h
      simp only [pure, Except.pure] at h
      have hq := Except.ok.inj h
      rw [← hq]
      have e1 : (255 : UInt8).toNat = 255 := rfl
      have e2 : (128 : UInt8).toNat = 128 := rfl
      have hc' : (cfg.quitset.getD ByteSet.empty).containsRange 128 255 = true := by simpa using hc
      unfold ByteSet.containsRange at hc'
      rw [e1, e2, List.all_eq_true] at hc'
      have := hc' b.toNat (by
        have := b.toNat_lt
        simp only [List.mem_range']
        exact ⟨b.toNat - 128, by omega, by omega⟩)
      simpa using this



/-- The inner loop of `iterRanges`: it extends the run while the bytes are members. -/
theorem iterRanges_inner (q : ByteSet) (start : Nat) (hs : start < 256) (hm : q.contains start.toUInt8 = true) :
    let r := forIn (m := Id) Lean.Loop.mk ((start + 1 : Nat), start)
      (fun _ (__s : Nat × Nat) =>
        if (decide (__s.1 ≤ 255) && q.contains __s.1.toUInt8) = true then
          pure (ForInStep.yield (__s.1 + 1, __s.1))
        else pure (ForInStep.done (__s.1, __s.2)))
    r.1 ≤ 256 ∧ start + 1 ≤ r.1 ∧ r.2 + 1 = r.1 ∧ start ≤ r.2 ∧ (∀ i, start ≤ i → i < r.1 → q.contains i.toUInt8 = true) ∧
      (r.1 = 256 ∨ q.contains r.1.toUInt8 = false) := by
  intro r
  have := loop_inv (fun s' s : Nat × Nat => 256 - s'.1 < 256 - s.1)
    (InvImage.wf (fun s : Nat × Nat => 256 - s.1) Nat.lt_wfRel.wf)
    (fun s => s.1 ≤ 256 ∧ start + 1 ≤ s.1 ∧ s.2 + 1 = s.1 ∧ start ≤ s.2 ∧ ∀ i, start ≤ i → i < s.1 → q.contains i.toUInt8 = true)
    (fun s => s.1 ≤ 256 ∧ start + 1 ≤ s.1 ∧ s.2 + 1 = s.1 ∧ start ≤ s.2 ∧ (∀ i, start ≤ i → i < s.1 → q.contains i.toUInt8 = true) ∧
      (s.1 = 256 ∨ q.contains s.1.toUInt8 = false))
    (fun _ (__s : Nat × Nat) =>
        if (decide (__s.1 ≤ 255) && q.contains __s.1.toUInt8) = true then
          pure (ForInStep.yield (__s.1 + 1, __s.1))
        else pure (ForInStep.done (__s.1, __s.2))) ?_ ((start + 1 : Nat), start)
    ⟨by omega, by omega, rfl, Nat.le_refl _, fun i h1 h2 => by
      have : i = start := by omega
      subst this; exact hm⟩
  · exact this
  · rintro ⟨b, e⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at *
    by_cases hc : (decide (b ≤ 255) && q.contains b.toUInt8) = true
    · simp only [hc, ite_true]
      have hb : b ≤ 255 := by simpa using (Bool.and_eq_true_iff.mp hc).1
      have hcb : q.contains b.toUInt8 = true := (Bool.and_eq_true_iff.mp hc).2
      refine ⟨⟨by omega, by omega, rfl, by omega, fun i hi1 hi2 => ?_⟩, by omega⟩
      by_cases hib : i = b
      · subst hib; exact hcb
      · exact h5 i hi1 (by omega)
    · simp only [hc]
      refine ⟨h1, h2, h3, h4, h5, ?_⟩
      by_cases hb : b ≤ 255
      · right
        have : ¬ q.contains b.toUInt8 = true := by
          intro h; apply hc; simp [hb, h]
        simpa using this
      · left; omega

/-- The ends and the starts of the maximal runs of a byte set are among the ranges `iterRanges` gives. -/
def RunsIn (q : ByteSet) (out : Array (UInt8 × UInt8)) : Prop :=
  (∀ i : Nat, i < 255 → q.contains i.toUInt8 = true → q.contains (i + 1).toUInt8 = false →
      ∃ r ∈ out, r.2 = i.toUInt8) ∧
    (∀ j : Nat, 0 < j → j < 256 → q.contains j.toUInt8 = true → q.contains (j - 1).toUInt8 = false →
      ∃ r ∈ out, r.1 = j.toUInt8)

theorem iterRanges_spec (q : ByteSet) : RunsIn q q.iterRanges := by
  unfold ByteSet.iterRanges
  show RunsIn q (forIn (m := Id) Lean.Loop.mk ((#[] : Array (UInt8 × UInt8)), (0 : Nat)) _).1
  refine loop_inv (fun s' s : Array (UInt8 × UInt8) × Nat => 256 - s'.2 < 256 - s.2)
    (InvImage.wf (fun s : Array (UInt8 × UInt8) × Nat => 256 - s.2) Nat.lt_wfRel.wf)
    (fun s => s.2 ≤ 256 ∧
      (∀ i : Nat, i < s.2 → i < 255 → q.contains i.toUInt8 = true → q.contains (i + 1).toUInt8 = false →
        ∃ r ∈ s.1, r.2 = i.toUInt8) ∧
      (∀ j : Nat, j < s.2 → 0 < j → q.contains j.toUInt8 = true → q.contains (j - 1).toUInt8 = false →
        ∃ r ∈ s.1, r.1 = j.toUInt8) ∧
      (0 < s.2 → s.2 ≤ 255 → q.contains s.2.toUInt8 = true → q.contains (s.2 - 1).toUInt8 = false))
    (fun s => RunsIn q s.1) _ ?_ _ ?_
  · rintro ⟨out, b⟩ ⟨hb, hA, hB, hC⟩
    dsimp only at *
    by_cases hb255 : b ≤ 255
    · simp only [hb255, ite_true]
      by_cases hm : q.contains b.toUInt8 = true
      · simp only [hm, ite_true]
        have hin := iterRanges_inner q b (by omega) hm
        dsimp only at hin
        generalize forIn (m := Id) Lean.Loop.mk ((b + 1 : Nat), b)
          (fun _ (__s : Nat × Nat) =>
            if (decide (__s.1 ≤ 255) && q.contains __s.1.toUInt8) = true then
              pure (ForInStep.yield (__s.1 + 1, __s.1))
            else pure (ForInStep.done (__s.1, __s.2))) = r at hin ⊢
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hin
        obtain ⟨b', e⟩ := r
        dsimp only at r1 r2 r3 r4 r5 r6 ⊢
        refine ⟨⟨r1, ?_, ?_, ?_⟩, by omega⟩
        · intro i hi1 hi2 hi3 hi4
          by_cases hib : i < b
          · obtain ⟨r, hr, hr2⟩ := hA i hib hi2 hi3 hi4
            exact ⟨r, Array.mem_push_of_mem _ hr, hr2⟩
          · have : i + 1 = b' := by
              refine Classical.byContradiction fun hne => ?_
              have := r5 (i + 1) (by omega) (by omega)
              rw [this] at hi4; exact absurd hi4 (by simp)
            have : i = e := by omega
            subst this
            exact ⟨_, Array.mem_push_self, rfl⟩
        · intro j hj1 hj2 hj3 hj4
          by_cases hjb : j < b
          · obtain ⟨r, hr, hr2⟩ := hB j hjb hj2 hj3 hj4
            exact ⟨r, Array.mem_push_of_mem _ hr, hr2⟩
          · have : j = b := by
              refine Classical.byContradiction fun hne => ?_
              have := r5 (j - 1) (by omega) (by omega)
              rw [this] at hj4; exact absurd hj4 (by simp)
            subst this
            exact ⟨_, Array.mem_push_self, rfl⟩
        · intro _ h255 hc
          rcases r6 with h | h
          · omega
          · rw [h] at hc; exact absurd hc (by simp)
      · simp only [hm]
        have hm' : q.contains b.toUInt8 = false := by simpa using hm
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
        · intro i hi1 hi2 hi3 hi4
          by_cases hib : i < b
          · exact hA i hib hi2 hi3 hi4
          · have : i = b := by omega
            subst this; rw [hm'] at hi3; exact absurd hi3 (by simp)
        · intro j hj1 hj2 hj3 hj4
          by_cases hjb : j < b
          · exact hB j hjb hj2 hj3 hj4
          · have : j = b := by omega
            subst this; rw [hm'] at hj3; exact absurd hj3 (by simp)
        · intro _ _ _
          simpa using hm'
    · simp only [hb255]
      have : b = 256 := by omega
      subst this
      exact ⟨fun i hi1 => hA i (by omega) hi1, fun j hj1 hj2 => hB j hj2 hj1⟩
  · exact ⟨by omega, fun i hi => absurd hi (by omega), fun j hj => absurd hj (by omega), fun h => absurd h (by omega)⟩

open Leangrep.AhoCorasick.Nfa.Noncontiguous (cnt cnt_mono cnt_succ bc_toNat contains_add ite_pos' ite_neg')

theorem setRange_keep (X : ByteClassSet) (s e i : UInt8) (h : X.set.contains i = true) :
    (X.setRange s e).set.contains i = true := by
  unfold ByteClassSet.setRange
  simp only
  rw [contains_add]
  split
  · rw [contains_add]; simp [h]
  · simp [h]

theorem setRange_end (X : ByteClassSet) (s e : UInt8) : (X.setRange s e).set.contains e = true := by
  unfold ByteClassSet.setRange
  simp only
  rw [contains_add]; simp

theorem setRange_start (X : ByteClassSet) (s e : UInt8) (hs : 0 < s) :
    (X.setRange s e).set.contains (s - 1) = true := by
  unfold ByteClassSet.setRange
  simp only
  rw [ite_pos' hs, contains_add, contains_add]; simp

theorem foldl_setRange (l : List (UInt8 × UInt8)) : ∀ (X : ByteClassSet),
    (∀ i, X.set.contains i = true → (l.foldl (fun acc (r : UInt8 × UInt8) => acc.setRange r.1 r.2) X).set.contains i = true) ∧
    (∀ r ∈ l, (l.foldl (fun acc (r : UInt8 × UInt8) => acc.setRange r.1 r.2) X).set.contains r.2 = true ∧
      (0 < r.1 → (l.foldl (fun acc (r : UInt8 × UInt8) => acc.setRange r.1 r.2) X).set.contains (r.1 - 1) = true)) := by
  induction l with
  | nil => intro X; exact ⟨fun i h => h, fun r hr => absurd hr (by simp)⟩
  | cons a l ih =>
    intro X
    simp only [List.foldl_cons]
    obtain ⟨k, m⟩ := ih (X.setRange a.1 a.2)
    refine ⟨fun i h => k i (setRange_keep _ _ _ _ h), fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨k _ (setRange_end _ _ _), fun h0 => k _ (setRange_start _ _ _ h0)⟩
    · exact m r hr

theorem addSet_marks (X : ByteClassSet) (q : ByteSet) :
    (∀ i, X.set.contains i = true → (X.addSet q).set.contains i = true) ∧
    (∀ r ∈ q.iterRanges, (X.addSet q).set.contains r.2 = true ∧
      (0 < r.1 → (X.addSet q).set.contains (r.1 - 1) = true)) := by
  have := foldl_setRange q.iterRanges.toList X
  unfold ByteClassSet.addSet
  rw [← Array.foldl_toList]
  simpa [Array.mem_toList_iff] using this

theorem cnt_sub (X Y : ByteSet) (hsub : ∀ i : Nat, i < 255 → Y.contains i.toUInt8 = true → X.contains i.toUInt8 = true)
    (j : Nat) : ∀ k, j ≤ k → cnt Y k + cnt X j ≤ cnt X k + cnt Y j := by
  intro k
  induction k with
  | zero => intro h; have : j = 0 := by omega
            subst this; omega
  | succ k ih =>
    intro hjk
    by_cases hj : j ≤ k
    · have := ih hj
      simp only [cnt]
      by_cases hy : k < 255 ∧ Y.contains k.toUInt8 = true
      · have hx := hsub k hy.1 hy.2
        rw [ite_pos' hy, ite_pos' ⟨hy.1, hx⟩]; omega
      · rw [ite_neg' hy]; split <;> omega
    · have : j = k + 1 := by omega
      subst this; omega

theorem isEmpty_contains (q : ByteSet) (h : q.isEmpty = true) (b : UInt8) : q.contains b = false := by
  rw [ByteSet.isEmpty_eq] at h
  rw [ByteSet.contains_eq]
  have : q.toNat = 0 := by simpa using h
  rw [this]; simp

theorem singletons_get (a : UInt8) : ByteClasses.singletons.get a = a := by
  unfold ByteClasses.get ByteClasses.singletons
  have h : a.toNat < 256 := a.toNat_lt
  have h2 : ({ data := Array.ofFn fun (i : Fin 256) => (i.val).toUInt8 } : ByteArray)[a.toNat]? = some a := by
    rw [getElem?_pos _ _ (by simpa [ByteArray.size] using h)]
    simp [ByteArray.getElem_eq_getElem_data]
  simp only [getElem!_def, h2]

/-- The set the DFA's byte classes come from, when the classes are not one per byte. -/
def classSet (nfa : NFA) (quit : ByteSet) : ByteClassSet :=
  if !quit.isEmpty then nfa.byteClassSet?.addSet quit else nfa.byteClassSet?

theorem byteClassesFromNfa_eq (cfg : Config) (nfa : NFA) (quit : ByteSet) (h : cfg.getByteClasses = true) :
    cfg.byteClassesFromNfa nfa quit = (classSet nfa quit).byteClasses := by
  unfold Config.byteClassesFromNfa classSet
  simp [h]

theorem classSet_mono (nfa : NFA) (quit : ByteSet) (i : UInt8)
    (h : nfa.byteClassSet?.set.contains i = true) : (classSet nfa quit).set.contains i = true := by
  unfold classSet
  split
  · exact (addSet_marks _ _).1 i h
  · exact h

theorem cnt_eq_sub (X Y : ByteSet) (hsub : ∀ i : Nat, i < 255 → Y.contains i.toUInt8 = true → X.contains i.toUInt8 = true)
    (a b : Nat) (h : cnt X a = cnt X b) : cnt Y a = cnt Y b := by
  rcases Nat.le_total a b with hab | hab
  · have := cnt_sub X Y hsub a b hab
    have := cnt_mono Y hab
    omega
  · have := cnt_sub X Y hsub b a hab
    have := cnt_mono Y hab
    omega

theorem byteClassesFromNfa_refines (cfg : Config) (nfa : NFA) (quit : ByteSet) (a b : UInt8)
    (h : (cfg.byteClassesFromNfa nfa quit).get a = (cfg.byteClassesFromNfa nfa quit).get b) :
    nfa.byteClassSet.byteClasses.get a = nfa.byteClassSet.byteClasses.get b := by
  by_cases hb : cfg.getByteClasses = true
  · rw [byteClassesFromNfa_eq cfg nfa quit hb] at h
    have h1 := congrArg UInt8.toNat h
    rw [bc_toNat, bc_toNat] at h1
    apply UInt8.toNat_inj.mp
    show (nfa.byteClassSet?.byteClasses.get a).toNat = (nfa.byteClassSet?.byteClasses.get b).toNat
    rw [bc_toNat, bc_toNat]
    exact cnt_eq_sub _ _ (fun i _ hi => by
      have := classSet_mono nfa quit i.toUInt8 hi
      exact this) _ _ h1
  · have hb' : cfg.getByteClasses = false := by simpa using hb
    unfold Config.byteClassesFromNfa at h
    simp only [hb', Bool.not_false, ite_true, singletons_get] at h
    rw [h]



/-- info: 'Leangrep.RegexAutomata.Hybrid.byteClassesFromNfa_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byteClassesFromNfa_refines

/-- Some member of `q` in `[a, b)` is followed by a non-member, when `a` is a member and `b` is not. -/
theorem last_member (q : ByteSet) : ∀ (d a : Nat), a + d < 256 → q.contains a.toUInt8 = true →
    q.contains (a + d).toUInt8 = false → 0 < d → ∃ i, a ≤ i ∧ i < a + d ∧ q.contains i.toUInt8 = true ∧
      q.contains (i + 1).toUInt8 = false := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro a hlt ha hb hd
  by_cases h1 : q.contains (a + 1).toUInt8 = true
  · have hne : 1 < d := by
      refine Classical.byContradiction fun hne => ?_
      have : d = 1 := by omega
      subst this; rw [h1] at hb; exact absurd hb (by simp)
    obtain ⟨i, hi1, hi2, hi3, hi4⟩ := ih (d - 1) (by omega) (a + 1) (by omega) h1
      (by rw [show a + 1 + (d - 1) = a + d by omega]; exact hb) (by omega)
    exact ⟨i, by omega, by omega, hi3, hi4⟩
  · exact ⟨a, Nat.le_refl _, by omega, ha, by simpa using h1⟩

/-- Some member of `q` in `(a, b]` has a non-member before it, when `a` is not a member and `b` is. -/
theorem first_member (q : ByteSet) : ∀ (d a : Nat), a + d < 256 → q.contains a.toUInt8 = false →
    q.contains (a + d).toUInt8 = true → 0 < d → ∃ j, a < j ∧ j ≤ a + d ∧ q.contains j.toUInt8 = true ∧
      q.contains (j - 1).toUInt8 = false := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro a hlt ha hb hd
  by_cases h1 : q.contains (a + 1).toUInt8 = true
  · exact ⟨a + 1, by omega, by omega, h1, by simpa using ha⟩
  · have hne : 1 < d := by
      refine Classical.byContradiction fun hne => ?_
      have : d = 1 := by omega
      subst this; exact h1 hb
    obtain ⟨j, hj1, hj2, hj3, hj4⟩ := ih (d - 1) (by omega) (a + 1) (by omega) (by simpa using h1)
      (by rw [show a + 1 + (d - 1) = a + d by omega]; exact hb) (by omega)
    exact ⟨j, by omega, by omega, hj3, hj4⟩

/-- Two bytes of one class of the set `quit` was added to are both members of `quit` or both not. -/
theorem quit_core (q : ByteSet) (X : ByteClassSet) (a b : Nat) (hab : a < b) (hb : b < 255 + 1)
    (hcnt : cnt (X.addSet q).set a = cnt (X.addSet q).set b) :
    q.contains a.toUInt8 = q.contains b.toUInt8 := by
  have hb255 : b < 256 := by omega
  obtain ⟨hR1, hR2⟩ := iterRanges_spec q
  obtain ⟨_, hM⟩ := addSet_marks X q
  by_cases hna : q.contains a.toUInt8 = true
  · by_cases hnb : q.contains b.toUInt8 = true
    · rw [hna, hnb]
    · exfalso
      have hnb' : q.contains b.toUInt8 = false := by simpa using hnb
      obtain ⟨i, hi1, hi2, hi3, hi4⟩ := last_member q (b - a) a (by omega) hna
        (by rw [show a + (b - a) = b by omega]; exact hnb') (by omega)
      obtain ⟨r, hr, hr2⟩ := hR1 i (by omega) hi3 hi4
      have hmk := (hM r hr).1
      rw [hr2] at hmk
      have e1 := cnt_succ (X.addSet q).set (j := i) (by omega) hmk
      have e2 := cnt_mono (X.addSet q).set hi1
      have e3 := cnt_mono (X.addSet q).set (show i + 1 ≤ b by omega)
      omega
  · have hna' : q.contains a.toUInt8 = false := by simpa using hna
    by_cases hnb : q.contains b.toUInt8 = true
    · exfalso
      obtain ⟨j, hj1, hj2, hj3, hj4⟩ := first_member q (b - a) a (by omega) hna'
        (by rw [show a + (b - a) = b by omega]; exact hnb) (by omega)
      obtain ⟨r, hr, hr2⟩ := hR2 j (by omega) (by omega) hj3 hj4
      have hmk := (hM r hr).2 (by rw [hr2]; rw [UInt8.lt_iff_toNat_lt]; simp [UInt8.toNat_ofNat']; omega)
      have hj : (j - 1).toUInt8 = r.1 - 1 := by
        rw [hr2]
        apply UInt8.toNat_inj.mp
        simp only [Nat.toUInt8, UInt8.toNat_ofNat']
        rw [UInt8.toNat_sub]
        simp [UInt8.toNat_ofNat']
        omega
      rw [← hj] at hmk
      have e1 := cnt_succ (X.addSet q).set (j := j - 1) (by omega) hmk
      have e2 := cnt_mono (X.addSet q).set (show a ≤ j - 1 by omega)
      have e3 := cnt_mono (X.addSet q).set (show j ≤ b by omega)
      rw [show j - 1 + 1 = j by omega] at e1
      omega
    · rw [hna', show q.contains b.toUInt8 = false by simpa using hnb]

theorem byteClassesFromNfa_quit (cfg : Config) (nfa : NFA) (quit : ByteSet) (a b : UInt8)
    (h : (cfg.byteClassesFromNfa nfa quit).get a = (cfg.byteClassesFromNfa nfa quit).get b) :
    quit.contains a = quit.contains b := by
  by_cases hb : cfg.getByteClasses = true
  · rw [byteClassesFromNfa_eq cfg nfa quit hb] at h
    have h1 := congrArg UInt8.toNat h
    rw [bc_toNat, bc_toNat] at h1
    by_cases hq : quit.isEmpty = true
    · rw [isEmpty_contains quit hq, isEmpty_contains quit hq]
    · have hq' : (!quit.isEmpty) = true := by simpa using hq
      have hcs : classSet nfa quit = nfa.byteClassSet?.addSet quit := by
        unfold classSet; rw [ite_pos' hq']
      rw [hcs] at h1
      have key : ∀ x y : UInt8, x.toNat < y.toNat → cnt (nfa.byteClassSet?.addSet quit).set x.toNat =
          cnt (nfa.byteClassSet?.addSet quit).set y.toNat → quit.contains x = quit.contains y := by
        intro x y hxy hc
        have := quit_core quit nfa.byteClassSet? x.toNat y.toNat hxy (by have := y.toNat_lt; omega) hc
        simpa [UInt8.ofNat_toNat] using this
      rcases Nat.lt_trichotomy a.toNat b.toNat with hl | he | hg
      · exact key a b hl h1
      · rw [UInt8.toNat_inj.mp he]
      · exact (key b a hg h1.symm).symm
  · have hb' : cfg.getByteClasses = false := by simpa using hb
    unfold Config.byteClassesFromNfa at h
    simp only [hb', Bool.not_false, ite_true, singletons_get] at h
    rw [h]


/-- info: 'Leangrep.RegexAutomata.Hybrid.byteClassesFromNfa_quit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms byteClassesFromNfa_quit

theorem buildFromNfa_quit (cfg : Config) (nfa : NFA) (dfa : DFA)
    (hok : (Builder.new.configure cfg).buildFromNfa nfa = .ok dfa) :
    nfa.lookSetAny.containsWordUnicode = true → ∀ b : UInt8, 0x80 ≤ b → dfa.quitset.contains b = true := by
  unfold Builder.buildFromNfa at hok
  cases hq : (Builder.new.configure cfg).config.quitSetFromNfa nfa with
  | error e => simp [hq, bind, Except.bind] at hok
  | ok q =>
    simp only [hq, bind, Except.bind] at hok
    have hdq : dfa.quitset = q := by
      revert hok
      repeat' split
      all_goals first
        | (intro h; simp [pure, Except.pure] at h; try (rw [← h]))
    intro hw b hb
    rw [hdq]
    exact quitSetFromNfa_spec _ nfa q hq hw b hb

/-- info: 'Leangrep.RegexAutomata.Hybrid.buildFromNfa_quit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms buildFromNfa_quit

end Leangrep.RegexAutomata.Hybrid

/-! ## P20.17h: the exits that make no transition: `rep_post_dead`, `rep_post_some` (session 350)

`State.dead` has no NFA states and no look-around to need (`dead_ids`, `dead_lookNeed`), so `recomp` of it is empty
and `Rep.ids` leaves no thread (`recomp_dead`). With no thread, `Rep.covers` and `Rep.accounted` say every match is
accounted for by the recorded one (`rep_dead_acc`, the argument of `PikeVM.LoopInv.acc_of_empty`; the path of a match
that is still to come at `k` is cut at its last non-capture state at `k`, `match_cut`), so the record is the answer.
No lean-regex theorem is followed. -/
namespace Leangrep.RegexAutomata.Hybrid
open Leangrep.RegexAutomata (StateID PatternID MatchKind)
open Leangrep.RegexAutomata.Nfa.Thompson (NFA PrefilterSkips)
open Leangrep.RegexAutomata.Util.Determinize
open Leangrep.RegexAutomata.Util.Start (Start StartByteMap)

theorem dead_wf : StateBuilderEmpty.new.intoMatches.Wf := by
  unfold StateBuilderMatches.Wf
  refine ⟨by decide +kernel, fun _ => by decide +kernel, fun h => absurd h (by decide +kernel)⟩

theorem dead_closed : StateBuilderEmpty.new.intoMatches.intoNfa.Closed ∧
    StateBuilderEmpty.new.intoMatches.intoNfa.prevNfaStateId = StateID.ZERO :=
  StateBuilderMatches.intoNfa_closed _ dead_wf (by decide +kernel)

/-- The dead state holds no NFA state. -/
theorem dead_ids : State.dead.decode.ids = [] :=
  State.decode_ids_addNfaStateIds _ [] dead_closed.1 dead_closed.2 (fun x hx => absurd hx (by simp))

/-- The dead state needs no look-around. -/
theorem dead_lookNeed : State.dead.lookNeed.isEmpty = true := by decide +kernel

theorem sparseSet_members_new (cap : Nat) : Util.SparseSet.members (Util.SparseSet.new cap) = [] := by
  unfold Util.SparseSet.new Util.SparseSet.resize
  split
  · simp [Util.SparseSet.members]
  · have : (default : Util.SparseSet).len = 0 := rfl
    simp [Util.SparseSet.members, this]

/-- `recomp` of the dead state is empty, for every unit. -/
theorem recomp_dead (nfa : NFA) (u : Leangrep.RegexAutomata.Util.Alphabet.Unit) : recomp nfa State.dead u = [] := by
  have h1 : State.dead.iterNfaStateIds = #[] := Array.toList_eq_nil_iff.mp dead_ids
  unfold recomp
  simp [h1, dead_lookNeed, sparseSet_members_new]

/-- A match that is still to come at `k` (`s ≤ k ≤ e`) passes `k` at a non-capture state from which a match is
still reachable: the match state itself when `e = k`, else the source of the byte move that leaves position `k`. -/
theorem match_cut (nfa : NFA) (input : Input) (pid : PatternID) (s e k : Nat) (hs : s ≤ k) (hk : k ≤ e)
    (he : e ≤ input.end)
    (hacc : NFA.AcceptsFrom nfa input.haystack input.haystackStart nfa.startAnchored pid s e) :
    ∃ q, nfa.isCaptureState q = false ∧
      NFA.Path nfa input.haystack input.haystackStart (nfa.startAnchored, s) (q, k) ∧ nfa.Useful input q k := by
  obtain ⟨m, hpath, hm⟩ := hacc
  by_cases hke : k = e
  · subst hke
    refine ⟨m, ?_, hpath, pid, k, he, m, .refl _, hm⟩
    simp [NFA.isCaptureState, hm]
  · obtain ⟨q1, p1, p2⟩ := NFA.Path.split_at hpath (Nat.le_succ_of_le hs) (show k + 1 ≤ e by omega)
    obtain ⟨q0, t, p3, hst, hr⟩ := NFA.Path.byte_split p1 hs
    refine ⟨q0, ?_, p3, NFA.Useful.of_step ⟨pid, e, he, m, p2, hm⟩ hst hr⟩
    rcases NFA.Step.succ_cases hst with ⟨tr, b, h, _⟩ | ⟨sp, tr, b, h, _⟩ <;> simp [NFA.isCaptureState, h]

/-- In the dead state every match of the search is accounted for by the recorded match's start. -/
theorem rep_dead_acc (nfa : NFA) (input : Input) (anch : Bool) (k : Nat) (mat : Option HalfMatch)
    (th : List (StateID × Nat)) (rs : Option Nat) (hsa : nfa.StartsAnchored)
    (hanch : anch = nfa.isAlwaysStartAnchored) (hv : input.Valid) (hno : input.anchored = .no)
    (hrep : Rep nfa input anch k State.dead mat th rs) :
    ∀ pid s e, nfa.InputMatch input pid s e → ∃ r, rs = some r ∧ r ≤ s := by
  have hth : th = [] := by
    have h := hrep.ids
    rw [recomp_dead] at h
    exact List.map_eq_nil_iff.mp h.symm
  intro pid s e hm
  have hrange := hrep.pos_range
  by_cases h1 : e < k
  · exact hrep.accounted pid s e hm h1
  · have hanch' := NFA.anch_start hv hno hsa hanch hm
    by_cases h2 : k < s
    · rcases hrep.record with ⟨hm0, hrs⟩ | ⟨r, p, e0, hm0, hrs, hmr, hlt, _⟩
      · exfalso
        by_cases ha : anch = true
        · have := hanch' ha
          omega
        · have ha' : anch = false := by simpa using ha
          have := hrep.alive ha' hm0
          rw [dead_ids] at this
          simp at this
      · exact ⟨r, hrs, by have := hmr.start_le; omega⟩
    · obtain ⟨hs1, hend, hacc⟩ := hm
      rw [hno] at hacc
      obtain ⟨q, hq, p1, hu⟩ := match_cut nfa input pid s e k (by omega) (by omega) hend hacc
      rcases hrep.covers s q hs1 (by omega) hanch' hq p1 hu with ⟨s', hmem, _⟩ | h
      · subst hth
        simp at hmem
      · exact h

theorem rep_post_dead (nfa : NFA) (input : Input) (anch : Bool) (k : Nat) (mat : Option HalfMatch)
    (th : List (StateID × Nat)) (rs : Option Nat) (hsa : nfa.StartsAnchored)
    (hanch : anch = nfa.isAlwaysStartAnchored) (hv : input.Valid) (hno : input.anchored = .no)
    (hrep : Rep nfa input anch k State.dead mat th rs) : FwdPost nfa input mat := by
  have hacc := rep_dead_acc nfa input anch k mat th rs hsa hanch hv hno hrep
  rcases hrep.record with ⟨hm0, hrs⟩ | ⟨r, p, e0, hm0, hrs, hmr, hlt, _⟩
  · subst hm0
    have hnone : ∀ pid s e, ¬ nfa.InputMatch input pid s e := by
      intro pid s e h
      obtain ⟨r, hr, _⟩ := hacc pid s e h
      rw [hrs] at hr
      cases hr
    refine ⟨fun _ => by simpa [NFA.HalfSpec] using hnone, ?_⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨pid, s, e, h⟩
    exact hnone pid s e h
  · subst hm0
    refine ⟨fun _ => ⟨r, hmr, fun pid s' e' h => ?_⟩, ?_⟩
    · obtain ⟨r', hr', hle⟩ := hacc pid s' e' h
      rw [hrs] at hr'
      cases hr'
      exact hle
    · simp only [Option.isSome_some, true_iff]
      exact ⟨p, r, e0, hmr⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.rep_post_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rep_post_dead

theorem rep_post_some (nfa : NFA) (input : Input) (anch : Bool) (k : Nat) (S : State) (mat : Option HalfMatch)
    (th : List (StateID × Nat)) (rs : Option Nat) (hrep : Rep nfa input anch k S mat th rs)
    (hm : mat.isSome = true) : ∃ pid s e, nfa.InputMatch input pid s e := by
  rcases hrep.record with ⟨hm0, _⟩ | ⟨r, p, e0, _, _, hmr, _⟩
  · subst hm0
    simp at hm
  · exact ⟨p, r, e0, hmr⟩

/-- info: 'Leangrep.RegexAutomata.Hybrid.rep_post_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rep_post_some

end Leangrep.RegexAutomata.Hybrid

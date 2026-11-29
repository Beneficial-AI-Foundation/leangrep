import Leangrep.RegexAutomata.Hybrid.Dfa
import Leangrep.RegexAutomata.Hybrid.Search
import LeangrepProofs.RegexAutomata.Nfa.Thompson.Compiler
import LeangrepProofs.RegexAutomata.Util.Determinize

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
  whose state is what `next` gives from the source on some unit of the class (the first one the search met: two
  bytes of a class can differ outside `State.Equiv`);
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
    (Cache.IdOk dfa c (c.trans[i * dfa.stride + cls]!) ∧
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
